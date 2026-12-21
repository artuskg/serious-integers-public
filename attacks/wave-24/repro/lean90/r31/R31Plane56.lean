import R31Effective
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace R31Plane56

abbrev I := Fin 3
local notation "𝒜" => homogeneousSubmodule I ℤ
abbrev P := Proj 𝒜

def form {R : Type} [CommRing R] (a : I → R) : R :=
  a 0 * a 1 * a 2 * (a 0 + a 1 + a 2)

theorem map_form {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : I → R) :
    f (form a) = form (f ∘ a) := by
  simp only [form, map_mul, map_add, Function.comp_apply]

theorem scale_form {R : Type} [CommRing R] (c : R) (a : I → R) :
    form (fun i => c * a i) = c ^ 4 * form a := by
  unfold form
  ring

def chart (i : I) : P.Opens := Proj.basicOpen 𝒜 (X i)

def ratio (i j : I) : Γ(P, chart i) :=
  Proj.awayToSection 𝒜 (X i) (HomogeneousLocalization.mk
    ⟨1, ⟨X j, isHomogeneous_X _ _⟩, ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)

theorem adjoin_all : Algebra.adjoin (↥(𝒜 0)) (Set.range (X : I → MvPolynomial I ℤ)) = ⊤ := by
  apply top_unique
  intro p hp0
  clear hp0
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact (Algebra.adjoin (↥(𝒜 0)) (Set.range (X : I → MvPolynomial I ℤ))).algebraMap_mem
      ⟨C a, isHomogeneous_C I a⟩
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)

theorem covers (x : P) : ∃ i, x ∈ chart i := by
  have e : ⨆ i, chart i = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜 X (fun i => ⟨1,isHomogeneous_X _ i⟩) adjoin_all
  apply (TopologicalSpace.Opens.mem_iSup (s := chart)).mp
  rw [e]
  exact trivial

def good : P.Opens := ⨆ i, P.basicOpen (form (ratio i))

variable {F : Type} [Field F]

abbrev cp (F : Type) [Field F] : Spec (.of F) := IsLocalRing.closedPoint F

def get {U : P.Opens} (x : Spec (.of F) ⟶ P) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(P,U) →+* F :=
  (Scheme.ΓSpecIso (.of F)).hom.hom.comp (x.appLE U ⊤ h).hom

theorem get_ne {U : P.Opens} (x : Spec (.of F) ⟶ P) (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(P,U)) :
    x (cp F) ∈ P.basicOpen s ↔ get x h s ≠ 0 := by
  let t := x.appLE U ⊤ h s
  let e := (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv
  change x (cp F) ∈ P.basicOpen s ↔ e t ≠ 0
  have he : (Spec (.of F)).basicOpen t = x ⁻¹ᵁ P.basicOpen s := by
    rw [show t = x.appLE U ⊤ h s from rfl, Scheme.basicOpen_appLE, top_inf_eq]
  change cp F ∈ x ⁻¹ᵁ P.basicOpen s ↔ e t ≠ 0
  rw [← he]
  by_cases ht : e t = 0
  · have ht' : t = 0 := e.injective (by rw [ht, map_zero])
    rw [ht, ht', Scheme.basicOpen_zero]
    simp
  · have ht' : IsUnit t := by simpa only [RingEquiv.symm_apply_apply] using
      (isUnit_iff_ne_zero.mpr ht).map e.symm
    rw [Scheme.basicOpen_of_isUnit _ ht']
    exact iff_of_true trivial ht

theorem on_chart (x : Spec (.of F) ⟶ P) (i : I) (h : x (cp F) ∈ chart i) :
    ⊤ ≤ x ⁻¹ᵁ chart i := by
  intro y _
  rw [Subsingleton.elim y (cp F)]
  exact h

theorem criterion (x : Spec (.of F) ⟶ P) (a : I → F)
    (span : Ideal.span (Set.range a) = ⊤)
    (coord : ∀ i j (h : ⊤ ≤ x ⁻¹ᵁ chart i), a i * get x h (ratio i j) = a j) :
    x (cp F) ∈ good ↔ form a ≠ 0 := by
  have local_test (i : I) (hi : x (cp F) ∈ chart i) :
      x (cp F) ∈ P.basicOpen (form (ratio i)) ↔ form a ≠ 0 := by
    let h := on_chart x i hi
    have hai : a i ≠ 0 := by
      intro hz
      have az : ∀ j, a j = 0 := by
        intro j
        rw [← coord i j h, hz, zero_mul]
      have eq : Ideal.span (Set.range a) = ⊥ :=
        Ideal.span_eq_bot.mpr (by rintro _ ⟨j,rfl⟩; exact az j)
      exact bot_ne_top (eq.symm.trans span)
    have he : form a = a i ^ 4 * get x h (form (ratio i)) := by
      rw [map_form, ← scale_form]
      exact congrArg form (funext fun j => (coord i j h).symm)
    rw [get_ne x h,he]
    simp [hai]
  unfold good
  rw [TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨i,hi⟩
    exact (local_test i (P.basicOpen_le _ hi)).mp hi
  · intro hn
    obtain ⟨i,hi⟩ := covers (x (cp F))
    exact ⟨i,(local_test i hi).mpr hn⟩

/-- Every degree-zero homogeneous polynomial over the integers is an integer. -/
theorem deg_zero (z : ↥(𝒜 0)) : ∃ a : ℤ, (a : ↥(𝒜 0)) = z := by
  have h : z.val ∈ (1 : Submodule ℤ (MvPolynomial I ℤ)) :=
    (homogeneousSubmodule_zero I (R := ℤ)) ▸ z.property
  obtain ⟨a,ha⟩ := Submodule.mem_one.mp h
  refine ⟨a, Subtype.ext ?_⟩
  change ((algebraMap (↥(𝒜 0)) (MvPolynomial I ℤ)) (a : ↥(𝒜 0))) = z.val
  rw [map_intCast]
  simpa using ha

theorem unique_zero {S : Scheme.{0}} (f g : S ⟶ Spec (.of (↥(𝒜 0)))) : f = g := by
  apply (ΓSpec.adjunction.homEquiv S (Opposite.op (.of (↥(𝒜 0))))).symm.injective
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨n,rfl⟩ := deg_zero z
  simp only [map_intCast]

variable (K : Type) [Field K]
abbrev Base := Spec (.of K)
abbrev Space := Base K ⨯ P
def π : Space K ⟶ Base K := prod.fst
def j : Space K ⟶ P := prod.snd

theorem proper : IsProper (π K) := by
  let : Algebra.FiniteType (↥(𝒜 0)) (MvPolynomial I ℤ) :=
    ⟨⟨Finset.univ.image (X : I → MvPolynomial I ℤ), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact adjoin_all⟩⟩
  let f : Base K ⟶ Spec (.of (↥(𝒜 0))) :=
    Spec.map (CommRingCat.ofHom ((Int.castRingHom K).comp
      ((constantCoeff : MvPolynomial I ℤ →+* ℤ).comp (algebraMap (↥(𝒜 0)) _))))
  have sq : IsPullback (j K) (π K) (Proj.toSpecZero 𝒜) f := by
    apply IsPullback.mk' (unique_zero _ _)
    · intro T a b h₁ h₂
      exact prod.hom_ext h₂ h₁
    · intro T a b _
      exact ⟨prod.lift b a, prod.lift_snd _ _, prod.lift_fst _ _⟩
  exact MorphismProperty.of_isPullback (P := @IsProper) sq (by infer_instance)

theorem closed : IsClosedImmersion (prod.lift (π K) (j K)) := by
  unfold π j
  rw [prod.lift_fst_snd]
  infer_instance

def boundary : (Space K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨((j K ⁻¹ᵁ good : (Space K).Opens) : Set (Space K))ᶜ, (j K ⁻¹ᵁ good).isOpen.isClosed_compl⟩

theorem boundary_iff (x : Space K) : x ∈ (boundary K).support ↔ j K x ∉ good := by
  change x ∈ ((boundary K).support : Set (Space K)) ↔ _
  unfold boundary
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta
open NumberField IsDedekindDomain
open R31Effective

def embedding : ProjectiveEmbedding (π K) where
  ι := I
  n := 3
  index := Equiv.refl _
  j := j K
  closed := closed K

theorem projective : Projective (𝟙 (Space K) ≫ π K) := by
  rw [Category.id_comp]
  exact ⟨I,inferInstance,j K,closed K⟩

theorem id_over (U : (Space K).Opens) : IsIso (𝟙 (Space K) ∣_ U) := by
  infer_instance

def quartic : MvPolynomial I K := form X

theorem homogeneous : (quartic K).IsHomogeneous 4 :=
  ((isHomogeneous_X K (0 : I)).mul (isHomogeneous_X _ 1) |>.mul
    (isHomogeneous_X _ 2)).mul
      (((isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)).add (isHomogeneous_X _ 2))

theorem decode (α : K) : Plane.divisor.val α 3 = quartic K := by
  simp [Plane.divisor, Plane.mon, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly,
    Coeff.eval, quartic, form]
  ring

theorem eval_quartic (r : K →+* F) (u : I → F) :
    eval₂ r u (quartic K) = form u := by
  change eval₂Hom r u (quartic K) = _
  simp [quartic, form]

theorem chart_coords (x : (Space K).pt F) (u : I → F)
    (hu : (embedding K).HasCoordinates x u)
    (i l : I) (h : ⊤ ≤ (x.hom ≫ j K) ⁻¹ᵁ chart i) :
    u i * get (x.hom ≫ j K) h (ratio i l) = u l := by
  have e : ((j K).pt x).map (RingHom.id F) = (j K).pt x := by
    change Scheme.pt.mk (Spec.map (𝟙 (CommRingCat.of F)) ≫ _) = _
    rw [Spec.map_id, Category.id_comp]
  have v := hu.2 (RingHom.id F) i l
  change ∀ h : ⊤ ≤ (((j K).pt x).map (RingHom.id F)).hom ⁻¹ᵁ chart i,
    u i * get (((j K).pt x).map (RingHom.id F)).hom h (ratio i l) = u l at v
  rw [e] at v
  exact v h

theorem cuts : (embedding K).CutsOut (boundary K).support [quartic K] := by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨4,homogeneous K⟩
  · intro E _ x u hu
    change x.support ∈ (boundary K).support ↔ ∀ p ∈ [quartic K], eval₂ ((π K).pt x).toRingHom (u : I → E) p = 0
    rw [boundary_iff]
    have h : Ideal.span (Set.range u) = ⊤ := hu.1
    change (x.hom ≫ j K) (cp E) ∉ good ↔ _
    rw [criterion _ u h (chart_coords K x u hu)]
    simp only [List.mem_singleton, forall_eq, not_ne_iff]
    exact (congrArg (· = 0) (eval_quartic K ((π K).pt x).toRingHom u).symm).to_iff

variable [NumberField K]

def bad : Finset (FinPlace K) :=
  (HeightOneSpectrum.Support.finite (𝓞 K) ((2 : K)⁻¹)).toFinset

theorem bad_iff (w : FinPlace K) : w ∈ bad K ↔ w.valuation K 2 < 1 := by
  rw [bad, Set.Finite.mem_toFinset]
  change 1 < w.valuation K ((2 : K)⁻¹) ↔ _
  rw [map_inv₀, one_lt_inv₀ (by exact (w.valuation K).pos_iff.mpr (by norm_num))]

theorem bad_ideal (w : FinPlace K) : w ∈ bad K ↔ (2 : 𝓞 K) ∈ w.asIdeal := by
  rw [bad_iff, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  change w.valuation K (2 : K) < 1 ↔ w.valuation K (algebraMap (𝓞 K) K 2) < 1
  rw [map_ofNat (algebraMap (𝓞 K) K)]

def contactCode : ContactCode :=
  ([[(2,1)]], true, [(Code.recipe Plane.linear, [Plane.divisor])])

theorem guard (α : K) : contactCode.Excludes α (bad K) := by
  intro v hv
  refine ⟨[(2,1)], by simp [contactCode, ContactCode.guards], ?_⟩
  have h := (bad_iff K v).mp hv
  norm_num [Coeff.eval]
  exact h.ne

def model : Homogeneous (π K) (boundary K).support where
  S := bad K
  embedding := embedding K
  equations := [quartic K]
  cuts := cuts K

def contact : Contact (π K) (boundary K).support := Sum.inr (model K)

theorem no_bad_hit [NumberField F] (x : (Space K).pt F) (w : FinPlace F)
    (hw : w.comap ((π K).pt x).toRingHom ∈ bad K) :
    ¬ (contact K).hit x w := fun hh => hh.1 hw

namespace Quadratic

def q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X + 2

theorem q_degree : q.natDegree = 2 := by
  unfold q
  compute_degree!

theorem q_monic : q.Monic := by
  unfold q
  monicity!

theorem irr : Irreducible q := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [q_degree]
    decide
  · intro x hx
    simp [Polynomial.IsRoot, q] at hx
    nlinarith [sq_nonneg (2*x - 1)]

local instance irreducibleFact : Fact (Irreducible q) := ⟨irr⟩

abbrev L := AdjoinRoot q
abbrev α : L := AdjoinRoot.root q

theorem relation : α ^ 2 - α + 2 = 0 := by
  have h := AdjoinRoot.mk_self (f := q)
  change (AdjoinRoot.mk q) (Polynomial.X ^ 2 - Polynomial.X + 2) = 0 at h
  rw [map_add,map_sub,map_pow,map_ofNat] at h
  exact h

theorem represented : Plane.query.1.1.Represents α := by
  constructor
  · rw [Plane.parameters.2.2.2]
    have h := AdjoinRoot.minpoly_root irr.ne_zero
    rw [q_monic.leadingCoeff, inv_one, map_one, mul_one] at h
    exact h.symm
  · apply IntermediateField.adjoin_eq_top_of_algebra
    exact (AdjoinRoot.powerBasis irr.ne_zero).adjoin_gen_eq_top

theorem realization : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (a : E),
    Plane.query.1.1.Represents a ∧ a ^ 2 - a + 2 = 0 ∧ Module.finrank ℚ E = 2 := by
  let b := AdjoinRoot.powerBasis irr.ne_zero
  let : FiniteDimensional ℚ L := b.finite
  let : NumberField L := {}
  exact ⟨L,inferInstance,inferInstance,α,represented,relation,b.finrank.trans q_degree⟩

end Quadratic

section Coefficients
variable (E : Type) [Field E]
def exponent (i : I) : I →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single i 1

theorem expand_quartic : quartic E =
    monomial (exponent 0) 1 + monomial (exponent 1) 1 + monomial (exponent 2) 1 := by
  simp only [quartic, form, mul_add, X, monomial_mul_monomial, one_mul, exponent]

theorem exponent_ne {i l : I} (h : i ≠ l) : exponent i ≠ exponent l := by
  intro e
  have he := congrArg (fun d : I →₀ ℕ => d i) e
  simp [exponent, Finsupp.single_apply, Ne.symm h] at he

theorem coeff_unit (i : I) : (quartic E).coeff (exponent i) = 1 := by
  rw [expand_quartic]
  fin_cases i <;> simp [coeff_monomial, exponent_ne (show (0:I) ≠ 1 by decide),
    exponent_ne (show (1:I) ≠ 0 by decide), exponent_ne (show (0:I) ≠ 2 by decide),
    exponent_ne (show (2:I) ≠ 0 by decide), exponent_ne (show (1:I) ≠ 2 by decide),
    exponent_ne (show (2:I) ≠ 1 by decide)]

theorem coeff_01 (m : I →₀ ℕ) : (quartic E).coeff m = 0 ∨ (quartic E).coeff m = 1 := by
  by_cases h : ∃ i, m = exponent i
  · obtain ⟨i,rfl⟩ := h
    exact Or.inr (coeff_unit E i)
  · push Not at h
    left
    rw [expand_quartic]
    simp [coeff_monomial, Ne.symm (h 0), Ne.symm (h 1), Ne.symm (h 2)]

theorem quartic_ne : quartic E ≠ 0 := by
  intro h
  have he := coeff_unit E 0
  simp [h] at he

end Coefficients

section Valued
open HomogContact
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ) (r : K →+* F)
omit [NumberField K] in
theorem primitive_iff (a : F) :
    PrimitiveScale v r (quartic K) a ↔ v a = 1 := by
  constructor
  · rintro ⟨_,m,h⟩
    rcases coeff_01 K m with h0 | h1
    · simp [h0] at h
    · simpa only [h1,map_one,mul_one] using h
  · intro ha
    constructor
    · intro m
      rcases coeff_01 K m with h0 | h1
      · simp [h0]
      · simp [h1,ha]
    · exact ⟨exponent 0, by simp [coeff_unit,ha]⟩
end Valued

variable [NumberField F]
theorem hit_iff (x : (Space K).pt F) (w : FinPlace F) :
    (contact K).hit x w ↔
    w.comap ((π K).pt x).toRingHom ∉ bad K ∧
    ∃ u : I → F, (embedding K).HasCoordinates x u ∧
      HomogContact.Primitive (w.valuation F) u ∧ w.valuation F (form u) < 1 := by
  let r := ((π K).pt x).toRingHom
  let v := w.valuation F
  constructor
  · rintro ⟨hs,u,hu,hp,he⟩
    obtain ⟨a,ha,hlt⟩ := he (quartic K) (List.mem_singleton_self _) (quartic_ne K)
    have ve : v a = 1 := (primitive_iff K v r a).mp ha
    change v (a * eval₂ r (u : I → F) (quartic K)) < 1 at hlt
    rw [map_mul,ve,one_mul] at hlt
    erw [eval_quartic K r u] at hlt
    exact ⟨hs,u,hu,hp,hlt⟩
  · rintro ⟨hs,u,hu,hp,hlt⟩
    refine ⟨hs,u,hu,hp,?_⟩
    intro p h _
    have e : p = quartic K := List.mem_singleton.mp h
    subst p
    refine ⟨1,(primitive_iff K v r 1).mpr (map_one v),?_⟩
    change v (1 * eval₂ r u (quartic K)) < 1
    rw [one_mul,eval_quartic]
    exact hlt

section Overlap
omit [NumberField F] [NumberField K]
open HomogeneousLocalization

theorem degree_X (i : I) : X i ∈ 𝒜 1 := isHomogeneous_X ℤ i

def fraction (i l : I) : Away 𝒜 (X i) :=
  mk ⟨1, ⟨X l, isHomogeneous_X _ _⟩, ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩

theorem frac_alt (i l : I) :
    fraction i l = Away.mk 𝒜 (degree_X i) 1 (X l)
      (by rw [one_smul]; exact isHomogeneous_X _ _) := by
  apply val_injective _
  rw [Away.val_mk, fraction, val_mk]
  congr 1
  exact Subtype.ext (pow_one _).symm

theorem ratio_self (i : I) : ratio i i = 1 := by
  have e : fraction i i = 1 := by
    apply val_injective _
    rw [fraction,val_mk,val_one]
    exact Localization.mk_self (⟨X i,Submonoid.mem_powers _⟩ : Submonoid.powers (X i : MvPolynomial I ℤ))
  change (Proj.awayToSection 𝒜 (X i)).hom (fraction i i) = 1
  rw [e,map_one]

theorem frac_mul (a i l : I) :
    awayMap 𝒜 (degree_X i) (rfl : X a * X i = X a * X i) (fraction a i) *
      awayMap 𝒜 (degree_X a) (mul_comm (X a) (X i)) (fraction i l) =
    awayMap 𝒜 (degree_X i) (rfl : X a * X i = X a * X i) (fraction a l) := by
  rw [frac_alt,frac_alt,frac_alt,awayMap_mk,awayMap_mk,awayMap_mk]
  apply val_injective _
  rw [val_mul,Away.val_mk,Away.val_mk,Away.val_mk,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul, pow_one]
  ring

def meet (a i : I) := Proj.basicOpen 𝒜 (X a * X i)

theorem ratio_mul (a i l : I) (ha : meet a i ≤ chart a) (hi : meet a i ≤ chart i) :
    (P.presheaf.map (homOfLE ha).op) (ratio a i) *
    (P.presheaf.map (homOfLE hi).op) (ratio i l) =
    (P.presheaf.map (homOfLE ha).op) (ratio a l) := by
  have e₁ := Proj.awayMap_awayToSection 𝒜 (degree_X i)
    (rfl : X a * X i = X a * X i)
  have e₂ := Proj.awayMap_awayToSection 𝒜 (degree_X a) (mul_comm (X a) (X i))
  have e := congrArg (Proj.awayToSection 𝒜 (X a * X i)).hom (frac_mul a i l)
  rw [map_mul] at e
  have f₁ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e₁) (fraction a i)
  have f₂ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e₂) (fraction i l)
  have f₃ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e₁) (fraction a l)
  exact (congrArg₂ (· * ·) f₁ f₂).symm.trans (e.trans f₃)

theorem get_res {U V : P.Opens} (x : Sp F ⟶ P) (h : ⊤ ≤ x ⁻¹ᵁ U) (e : U ≤ V)
    (h' : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(P,V)) :
    get x h (P.presheaf.map (homOfLE e).op s) = get x h' s := by
  have w := x.map_appLE h (homOfLE e).op
  exact congrArg (Scheme.ΓSpecIso (.of F)).hom.hom
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w) s)

theorem get_mul (x : Sp F ⟶ P) (a i l : I)
    (ha : ⊤ ≤ x ⁻¹ᵁ chart a) (hi : ⊤ ≤ x ⁻¹ᵁ chart i) :
    get x ha (ratio a i) * get x hi (ratio i l) = get x ha (ratio a l) := by
  have h : meet a i = chart a ⊓ chart i := Proj.basicOpen_mul 𝒜 _ _
  have h₁ : meet a i ≤ chart a := h.le.trans inf_le_left
  have h₂ : meet a i ≤ chart i := h.le.trans inf_le_right
  have hm : ⊤ ≤ x ⁻¹ᵁ meet a i := by rw [h,Scheme.Hom.preimage_inf]; exact le_inf ha hi
  rw [← get_res x hm h₁ ha, ← get_res x hm h₂ hi, ← get_res x hm h₁ ha (ratio a l),
      ← map_mul, ratio_mul]

end Overlap

section Torus
omit [NumberField F] [NumberField K]

theorem one_top {R : Type} [CommRing R] (J : Ideal R) (hj : 1 ∈ J) : J = ⊤ :=
  top_unique (fun r _ => by simpa using J.mul_mem_left r hj)

def torus : (Space K).Opens := j K ⁻¹ᵁ (chart 0 ⊓ chart 1 ⊓ chart 2)

theorem in_torus (x : Space K) : x ∈ torus K ↔ ∀ i, j K x ∈ chart i := by
  change (j K x ∈ chart 0 ∧ j K x ∈ chart 1) ∧ j K x ∈ chart 2 ↔ _
  constructor
  · rintro ⟨⟨hu,hv⟩,hw⟩ i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩

theorem affine : IsAffineOpen (torus K) := by
  let f : Base K ⟶ Spec (.of (↥(𝒜 0))) :=
    Spec.map (CommRingCat.ofHom ((Int.castRingHom K).comp
      ((constantCoeff : MvPolynomial I ℤ →+* ℤ).comp (algebraMap (↥(𝒜 0)) _))))
  have sq : IsPullback (π K) (j K) f (Proj.toSpecZero 𝒜) := by
    apply IsPullback.mk' (unique_zero _ _)
    · intro T a b h₁ h₂
      exact prod.hom_ext h₁ h₂
    · intro T a b _
      exact ⟨prod.lift a b, prod.lift_fst _ _, prod.lift_snd _ _⟩
  have : IsAffineHom (j K) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) sq (by infer_instance)
  have h := Proj.isAffineOpen_basicOpen 𝒜 (X (0:I) * X 1 * X 2)
    (((isHomogeneous_X ℤ 0).mul (isHomogeneous_X ℤ 1)).mul (isHomogeneous_X ℤ 2))
    (by decide)
  rw [Proj.basicOpen_mul,Proj.basicOpen_mul] at h
  exact h.preimage (j K)

theorem torus_point : ∃ x : (Space K).pt K, (π K).pt x = Sp.pt (RingHom.id K) ∧
    x.support ∈ torus K := by
  let f : MvPolynomial I ℤ →+* Γ(Base K, ⊤) := eval₂Hom (Int.castRingHom _) (fun _ => 1)
  have e (i : I) : f (X i) = 1 := by simp [f]
  have h : Ideal.map f (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤ := by
    apply one_top
    rw [← e 0]
    exact Ideal.mem_map_of_mem f (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by decide) (degree_X 0))
  let u := Proj.fromOfGlobalSections 𝒜 f h
  let x : (Space K).pt K := ⟨prod.lift (Sp.map (RingHom.id K)) u⟩
  refine ⟨x,?_,(in_torus K _).mpr ?_⟩
  · exact congrArg Scheme.pt.mk (prod.lift_fst _ _)
  · intro i
    change (x.hom ≫ j K) (cp K) ∈ chart i
    have ej : x.hom ≫ j K = u := prod.lift_snd _ _
    rw [ej]
    change cp K ∈ u ⁻¹ᵁ chart i
    unfold u chart
    rw [Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f h (by decide) (degree_X i),
      e,Scheme.basicOpen_one]
    trivial

theorem get_base {T : Type} [CommRing T] {U : P.Opens} (x : Sp F ⟶ P) (f : F →+* T)
    (h : ⊤ ≤ x ⁻¹ᵁ U) (h' : ⊤ ≤ (Sp.map f ≫ x) ⁻¹ᵁ U) (s : Γ(P,U)) :
    Sp.global.symm ((Sp.map f ≫ x).appLE U ⊤ h' s) = f (get x h s) := by
  have e : (Sp.map f ≫ x).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (.of T)).hom =
      x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of F)).hom ≫ CommRingCat.ofHom f := by
    rw [← Scheme.ΓSpecIso_naturality]
    have eq : (Sp.map f).appLE ⊤ ⊤ le_rfl = (Sp.map f).appTop :=
      (Sp.map f).appLE_eq_app
    unfold Sp.map at eq ⊢
    rw [← Category.assoc, ← eq]
    exact congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of T)).hom)
      (Scheme.Hom.appLE_comp_appLE (Sp.map f) x U ⊤ ⊤ h le_rfl).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s

theorem atChart (x : (Space K).pt F) (hx : x.support ∈ torus K) (i : I) :
    ⊤ ≤ (x.hom ≫ j K) ⁻¹ᵁ chart i :=
  on_chart _ _ ((in_torus K _).mp hx i)

def vector (x : (Space K).pt F) (hx : x.support ∈ torus K) : I → F :=
  fun i => get (x.hom ≫ j K) (atChart K x hx 0) (ratio 0 i)

theorem first (x : (Space K).pt F) (hx : x.support ∈ torus K) : vector K x hx 0 = 1 := by
  unfold vector
  rw [ratio_self,map_one]

theorem nowhere_zero (x : (Space K).pt F) (hx : x.support ∈ torus K) (i : I) :
    vector K x hx i ≠ 0 := by
  have e := get_mul _ 0 i 0 (atChart K x hx 0) (atChart K x hx i)
  rw [ratio_self,map_one] at e
  exact left_ne_zero_of_mul_eq_one e

theorem coords (x : (Space K).pt F) (hx : x.support ∈ torus K) :
    (embedding K).HasCoordinates x (vector K x hx) := by
  constructor
  · apply one_top
    change (1:F) ∈ Ideal.span (Set.range (vector K x hx))
    exact Ideal.subset_span ⟨0, first K x hx⟩
  · intro T _ _ f i l _ h
    change f (vector K x hx i) * Sp.global.symm
      ((Sp.map f ≫ x.hom ≫ j K).appLE (chart i) ⊤ h (ratio i l)) =
      f (vector K x hx l)
    erw [get_base _ f (atChart K x hx i) h (ratio i l), ← map_mul]
    exact congrArg f (get_mul _ 0 i l (atChart K x hx 0) (atChart K x hx i))

end Torus

section Lift
omit [NumberField F] [NumberField K]
open HomogeneousLocalization
abbrev A := Away 𝒜 (X (0:I))
abbrev iso0 := Proj.basicOpenIsoSpec 𝒜 (X (0:I)) (degree_X 0) (by decide)
abbrev incl := Proj.awayι 𝒜 (X (0:I)) (degree_X 0) (by decide)

theorem app0 (h : ⊤ ≤ incl ⁻¹ᵁ chart 0) :
    Proj.awayToSection 𝒜 (X (0:I)) ≫ incl.appLE (chart 0) ⊤ h =
      (Scheme.ΓSpecIso (.of A)).inv := by
  have hu : ⊤ ≤ (chart 0).ι ⁻¹ᵁ chart 0 := (Scheme.Opens.ι_preimage_self _).ge
  have hι : (chart 0).ι.appLE (chart 0) ⊤ hu = (chart 0).topIso.inv := by
    rw [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
    rfl
  have hi : incl.appLE (chart 0) ⊤ h = (chart 0).topIso.inv ≫ iso0.inv.appTop := by
    rw [← hι]
    exact (Scheme.Hom.appLE_comp_appLE iso0.inv (chart 0).ι _ ⊤ ⊤ hu le_rfl).symm
  have e := Scheme.Hom.comp_appTop iso0.inv iso0.hom
  rw [Iso.inv_hom_id, Scheme.Hom.id_appTop] at e
  have e' : iso0.hom.appTop =
      (Scheme.ΓSpecIso (.of A)).hom ≫ Proj.awayToSection 𝒜 (X (0:I)) ≫ (chart 0).topIso.inv :=
    Proj.basicOpenToSpec_app_top 𝒜 _
  rw [hi, ← cancel_epi (Scheme.ΓSpecIso (.of A)).hom, Iso.hom_inv_id]
  rw [e'] at e
  erw [Category.assoc,Category.assoc] at e
  exact e.symm

def lift0 (r : A →+* F) : Sp F ⟶ P := Sp.map r ≫ incl

theorem get_lift (r : A →+* F) (h : ⊤ ≤ lift0 r ⁻¹ᵁ chart 0) (l : I) :
    get (lift0 r) h (ratio 0 l) = r (fraction 0 l) := by
  have hi : ⊤ ≤ incl ⁻¹ᵁ chart 0 := by
    intro y _
    exact (iso0.inv y).property
  have e : Proj.awayToSection 𝒜 (X (0:I)) ≫ (lift0 r).appLE (chart 0) ⊤ h ≫
      (Scheme.ΓSpecIso (.of F)).hom = CommRingCat.ofHom r := by
    have hh : (lift0 r).appLE (chart 0) ⊤ h = incl.appLE (chart 0) ⊤ hi ≫
        (Spec.map (CommRingCat.ofHom r)).appTop :=
      (Scheme.Hom.appLE_comp_appLE (Sp.map r) incl _ ⊤ ⊤ hi le_rfl).symm
    erw [hh,Category.assoc,Scheme.ΓSpecIso_naturality,← Category.assoc, app0, Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (fraction 0 l)

theorem specialize (u : I → F) (h : u 0 = 1) :
    ∃ r : A →+* F, ∀ i, r (fraction 0 i) = u i := by
  let f := eval₂Hom (Int.castRingHom F) u
  have ef (i : I) : f (X i) = u i := by simp [f]
  have e : f (X 0) * 1 = 1 := by rw [ef,h,one_mul]
  let g := Localization.awayLift f (X 0) (show IsUnit (f (X 0)) by rw [ef,h]; exact isUnit_one)
  refine ⟨g.comp (algebraMap A (Localization.Away (X (0:I) : MvPolynomial I ℤ))),?_⟩
  intro i
  change g (fraction 0 i).val = _
  rw [frac_alt, Away.val_mk]
  exact (Localization.awayLift_mk f (X 0) (X i) 1 e 1).trans (by rw [one_pow,mul_one,ef])

theorem lift_mem (r : A →+* F) (i : I) (h : r (fraction 0 i) ≠ 0) :
    lift0 r (cp F) ∈ chart i := by
  have fr : Away.isLocalizationElem (degree_X 0) (degree_X i) = fraction 0 i := by
    rw [frac_alt]
    unfold Away.isLocalizationElem
    congr 1
    exact pow_one _
  change cp F ∈ Spec.map (CommRingCat.ofHom r) ⁻¹ᵁ
    (incl ⁻¹ᵁ Proj.basicOpen 𝒜 (X i))
  unfold incl
  rw [Proj.awayι_preimage_basicOpen 𝒜 _ _ (degree_X i) (by decide),fr,
    SpecMap_preimage_basicOpen]
  change IsLocalRing.closedPoint F ∈ PrimeSpectrum.basicOpen (r (fraction 0 i))
  rw [PrimeSpectrum.mem_basicOpen]
  exact fun hn => (IsLocalRing.closedPoint F).isPrime.ne_top
    (one_top _ (by
      have hh := (IsLocalRing.closedPoint F).asIdeal.mul_mem_left (r (fraction 0 i))⁻¹ hn
      simpa [h] using hh))

theorem lift_vector [Algebra K F] (u : I → F) (h : u 0 = 1) (hn : ∀ i, u i ≠ 0) :
    ∃ x : (Space K).pt F, (π K).pt x = Sp.pt (algebraMap K F) ∧
      ∃ hx : x.support ∈ torus K, vector K x hx = u := by
  obtain ⟨r,hr⟩ := specialize u h
  let x : (Space K).pt F := ⟨prod.lift (Sp.map (algebraMap K F)) (lift0 r)⟩
  have e : x.hom ≫ j K = lift0 r := prod.lift_snd _ _
  have hx : x.support ∈ torus K := by
    apply (in_torus K _).mpr
    intro i
    change (x.hom ≫ j K) (cp F) ∈ chart i
    rw [e]
    exact lift_mem _ i (by rw [hr]; exact hn i)
  refine ⟨x, congrArg Scheme.pt.mk (prod.lift_fst _ _),hx,?_⟩
  funext i
  unfold vector
  generalize_proofs hp
  revert hp
  rw [e]
  intro hi
  exact (get_lift r hi i).trans (hr i)

end Lift

section Raw
omit [NumberField F] [NumberField K]
open scoped Classical

def extend {Y : Scheme.{0}} (U : Y.Opens) (s : Γ(Y,U)) : Y.Raw :=
  fun y => if hy : y ∈ U then Y.germOs U y hy s else 0

theorem regular {Y : Scheme.{0}} (U : Y.Opens) (s : Γ(Y,U)) :
    Y.RegOn U (extend U s) := by
  intro x hx
  exact ⟨U,hx,s,fun y hy => dite_eq_left hy⟩

theorem readout {Y : Scheme.{0}} {U : Y.Opens} (s : Γ(Y,U)) (x : Y.pt F)
    (hx : x.support ∈ U) (h : ⊤ ≤ x.hom ⁻¹ᵁ U) :
    x.eval (extend U s) = Sp.global.symm (x.hom.appLE U ⊤ h s) := by
  change x.evalOs (extend U s x.support) = _
  rw [extend,dite_eq_left hx]
  have e : Y.presheaf.germ U x.support hx ≫ Scheme.stalkClosedPointTo x.hom =
      x.hom.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of F)).hom := by
    erw [Scheme.germ_stalkClosedPointTo x.hom U hx,Scheme.Hom.appLE,Category.assoc]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s

def pulled (a i : I) : Γ(Space K, torus K) :=
  (j K).appLE (chart a) (torus K) (fun y hy => (in_torus K y).mp hy a) (ratio a i)

def generators : I → Γ(Space K, torus K) :=
  ![pulled K 0 1, pulled K 0 2, pulled K 1 0 * pulled K 2 0]

def z : I → (Space K).Raw := fun i => extend (torus K) (generators K i)

theorem reg (i : I) : (Space K).RegOn (torus K) (z K i) :=
  regular _ _

def tuple (x : (Space K).pt F) := List.ofFn (fun i => x.eval (z K i))

theorem tuple_eq (x : (Space K).pt F) (hx : x.support ∈ torus K) :
    tuple K x = [vector K x hx 1,vector K x hx 2,(vector K x hx 1 * vector K x hx 2)⁻¹] := by
  have h : ⊤ ≤ x.hom ⁻¹ᵁ torus K := by
    intro y _
    rw [Subsingleton.elim y (cp F)]
    exact hx
  let ev : Γ(Space K, torus K) →+* F := Sp.global.symm.toRingHom.comp (x.hom.appLE _ _ h).hom
  have e (a i : I) : ev (pulled K a i) = get (x.hom ≫ j K) (atChart K x hx a) (ratio a i) := by
    have w := Scheme.Hom.appLE_comp_appLE x.hom (j K) (chart a) (torus K) ⊤
      (fun y hy => (in_torus K y).mp hy a) h
    exact congrArg (Scheme.ΓSpecIso (.of F)).hom.hom
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w) (ratio a i))
  have inv (i : I) : ev (pulled K i 0) = (vector K x hx i)⁻¹ := by
    rw [e]
    have e' := get_mul _ 0 i 0 (atChart K x hx 0) (atChart K x hx i)
    rw [ratio_self,map_one] at e'
    exact (inv_eq_of_mul_eq_one_right e').symm
  have he (i : I) : x.eval (z K i) = ev (generators K i) :=
    readout _ _ hx h
  change List.ofFn (n := 3) (fun i => x.eval (z K i)) = _
  simp only [List.ofFn_succ,List.ofFn_zero,he]
  change [ev (pulled K 0 1),ev (pulled K 0 2),ev (pulled K 1 0 * pulled K 2 0)] = _
  rw [map_mul,inv,inv,e,e,mul_inv]
  rfl

theorem tuples [Algebra K F] (α : K) (xs : List F) :
    (Code.equation 2).Holds (algebraMap K F α) xs ↔
    ∃ x : (Space K).pt F, (π K).pt x = Sp.pt (algebraMap K F) ∧
      x.support ∈ torus K ∧ tuple K x = xs := by
  constructor
  · intro ht
    obtain ⟨hl,hp⟩ := (Code.equation_spec _ _ _).mp ht
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
    simp only [List.prod_cons,List.prod_nil,mul_one,← mul_assoc] at hp
    have hn := (left_ne_zero_of_mul_eq_one hp)
    have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    have hw : ∀ i : I, (![1,a,b] : I → F) i ≠ 0 := by
      intro i
      fin_cases i
      · exact one_ne_zero
      · exact ha
      · exact hb
    obtain ⟨x,he,hx,hv⟩ := lift_vector K _ rfl hw
    refine ⟨x,he,hx,?_⟩
    rw [tuple_eq K x hx,hv]
    change [a,b,(a*b)⁻¹] = _
    rw [inv_eq_of_mul_eq_one_right hp]
  · rintro ⟨x,_,hx,rfl⟩
    rw [tuple_eq K x hx]
    exact (Plane.values _ _ _ (nowhere_zero K x hx 1) (nowhere_zero K x hx 2)).1

def patch (g : AChart.Gen (π K) (z K) (torus K)) : Patch (π K) where
  U := torus K
  aff := affine K
  n := 3
  z := z K
  reg := reg K
  gen := g

theorem encodes (g : AChart.Gen (π K) (z K) (torus K)) (α : K) :
    (Code.equation 2).Encodes α (patch K g) := by
  refine ⟨rfl,?_⟩
  intro E _ _ xs
  exact tuples K α xs

end Raw

section Presentation
omit [NumberField F]

omit [NumberField K] in
theorem torus_code (α : K) (x : (Space K).pt F) (hx : x.support ∈ torus K) :
    let outputs := (Code.recipe Plane.linear).eval (((π K).pt x).toRingHom α) (tuple K x)
    outputs.Nonempty ∧ ∀ ys ∈ outputs, ∃ u, (embedding K).HasCoordinates x u ∧
      List.ofFn u = ys := by
  dsimp only
  rw [tuple_eq K x hx]
  have h := Plane.values (((π K).pt x).toRingHom α) _ _
    (nowhere_zero K x hx 1) (nowhere_zero K x hx 2)
  rw [h.2.2.1]
  refine ⟨Set.singleton_nonempty _,?_⟩
  intro ys hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨vector K x hx,coords K x hx,?_⟩
  change List.ofFn (n := 3) (vector K x hx) = _
  simp only [List.ofFn_succ,List.ofFn_zero,first]
  rfl

theorem presented (g : AChart.Gen (π K) (z K) (torus K)) (α : K) :
    (contact K).Presented α (patch K g) contactCode := by
  change (model K).HasCode α (patch K g) contactCode
  refine ⟨guard K α,rfl,Code.recipe Plane.linear,[Plane.divisor],rfl,?_,?_⟩
  · intro E _ x hx
    exact torus_code K α x hx
  · exact congrArg (fun p => [p]) (decode K α)

omit [NumberField K] in
theorem support_eq (x : (Space K).pt F) (hx : x.support ∈ torus K) :
    x.support ∈ (boundary K).support ↔ 1 + vector K x hx 1 + vector K x hx 2 = 0 := by
  have h := (cuts K).2 x _ (coords K x hx)
  change x.support ∈ (boundary K).support ↔
    ∀ p ∈ [quartic K],eval₂ ((π K).pt x).toRingHom (vector K x hx) p = 0 at h
  rw [h]
  simp only [List.mem_singleton,forall_eq,eval_quartic,form,first,one_mul,mul_eq_zero,
    nowhere_zero K x hx, false_or]

end Presentation

section Gen
omit [NumberField F] [NumberField K]
open HomogeneousLocalization

theorem glue {Y : Scheme.{0}} (U : Y.Opens) (s : Y.Raw) (hs : Y.RegOn U s) :
    ∃ t : Γ(Y,U), ∀ y (hy : y ∈ U), Y.germOs U y hy t = s y := by
  classical
  have h : ∀ y : ↥U, ∃ V : Y.Opens, V ≤ U ∧ y.val ∈ V ∧ ∃ t : Γ(Y,V),
      ∀ x (hx : x ∈ V), Y.germOs V x hx t = s x := by
    intro y
    obtain ⟨V,hy,t,ht⟩ := hs y.val y.property
    refine ⟨U ⊓ V,inf_le_left,⟨y.property,hy⟩,
      Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t,?_⟩
    intro x hx
    exact (Y.presheaf.germ_res_apply _ x hx t).trans (ht _ hx.2).symm
  choose W hw hy t ht using h
  have hc : U ≤ iSup W := fun x hx =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hy ⟨x,hx⟩⟩
  have compat : TopCat.Presheaf.IsCompatible Y.presheaf W t := by
    intro i j
    apply TopCat.Presheaf.section_ext Y.sheaf (W i ⊓ W j)
    intro x hx
    exact (Y.presheaf.germ_res_apply _ x hx (t i)).trans
      ((ht i x hx.1).trans ((ht j x hx.2).symm.trans
        (Y.presheaf.germ_res_apply _ x hx (t j)).symm))
  obtain ⟨v,hv,_⟩ := Y.sheaf.existsUnique_gluing' W U (fun i => homOfLE (hw i)) hc t compat
  refine ⟨v,?_⟩
  intro x hx
  let i : ↥U := ⟨x,hx⟩
  exact (Y.presheaf.germ_res_apply (homOfLE (hw i)) x (hy i) v).symm.trans
    ((congrArg (Y.germOs (W i) x (hy i)) (hv i)).trans (ht _ _ _))

abbrev Loc := Localization.Away (X (0:I) : MvPolynomial I ℤ)

theorem mono_fraction (n : ℕ) (b : I → ℕ) (hb : ∑ i, b i = n)
    (hm : ∏ i, (X i : MvPolynomial I ℤ) ^ b i ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 (degree_X 0) n _ hm = ∏ i, fraction 0 i ^ b i := by
  let φ := algebraMap (MvPolynomial I ℤ) Loc
  let ψ := algebraMap A Loc
  have e (i : I) : ψ (fraction 0 i) * φ (X 0) = φ (X i) := by
    change (fraction 0 i).val * φ (X 0) = _
    rw [fraction, val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  apply val_injective _
  rw [Away.val_mk,Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  change φ (∏ i, X i ^ b i) = ψ (∏ i, fraction 0 i ^ b i) * φ (X 0 ^ n)
  rw [map_prod,map_prod,map_pow,← hb,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow,map_pow,← mul_pow,e]

theorem gen_A {R : Type} [CommRing R] (f : A →+* R) (S : Subring R)
    (h : ∀ i, f (fraction 0 i) ∈ S) (a : A) : f a ∈ S := by
  have ht := Away.span_mk_prod_pow_eq_top (degree_X 0) X adjoin_all (fun _ => 1) degree_X
  have ha : a ∈ (⊤ : Submodule (↥(𝒜 0)) A) := trivial
  rw [← ht] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,b,hb,rfl⟩ := hx
    have e : ∑ i, b i = n := by simpa using hb
    rw [mono_fraction n b e, map_prod]
    exact S.prod_mem fun i _ => by rw [map_pow]; exact S.pow_mem (h i) _
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul c x _ hx =>
    obtain ⟨k,rfl⟩ := deg_zero c
    rw [Algebra.smul_def,map_intCast,map_mul,map_intCast]
    exact S.mul_mem (by simp) hx

abbrev B := Γ(Space K, torus K)
def baseMap : K →+* B K := (Spec.preimage ((affine K).fromSpec ≫ π K)).hom
def polyMap : MvPolynomial I K →+* B K := eval₂Hom (baseMap K) (generators K)
def ratMap : A →+* B K :=
  (Proj.awayToSection 𝒜 (X (0:I)) ≫ (j K).appLE (chart 0) (torus K)
    (fun y hy => (in_torus K y).mp hy 0)).hom

theorem ratMap_frac (i : I) : ratMap K (fraction 0 i) = pulled K 0 i := rfl

theorem ratMap_in (a : A) : ratMap K a ∈ (polyMap K).range := by
  apply gen_A _ _ _ a
  intro i
  rw [ratMap_frac]
  fin_cases i
  · change pulled K 0 0 ∈ _
    unfold pulled
    rw [ratio_self]
    change ((j K).appLE _ _ _).hom 1 ∈ _
    rw [map_one]
    exact Subring.one_mem _
  · exact ⟨X 0,by rw [polyMap,eval₂Hom_X']; rfl⟩
  · exact ⟨X 1,by rw [polyMap,eval₂Hom_X']; rfl⟩

end Gen

section Factor
omit [NumberField K]
open HomogeneousLocalization

theorem pulled_inverse (i : I) : pulled K 0 i * pulled K i 0 = 1 := by
  have h : meet 0 i = chart 0 ⊓ chart i := Proj.basicOpen_mul 𝒜 _ _
  have h₁ : meet 0 i ≤ chart 0 := h.le.trans inf_le_left
  have h₂ : meet 0 i ≤ chart i := h.le.trans inf_le_right
  have hm : torus K ≤ j K ⁻¹ᵁ meet 0 i := by
    rw [h,Scheme.Hom.preimage_inf]
    exact le_inf (fun y hy => (in_torus K y).mp hy 0) (fun y hy => (in_torus K y).mp hy i)
  let q := (j K).appLE _ _ hm
  have e (a l : I) (ha : meet 0 i ≤ chart a) :
      q.hom (P.presheaf.map (homOfLE ha).op (ratio a l)) = pulled K a l :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      ((j K).map_appLE hm (homOfLE ha).op)) (ratio a l)
  rw [← e 0 i h₁,← e i 0 h₂,← map_mul, ratio_mul,ratio_self]
  exact (congrArg q.hom (map_one (P.presheaf.map (homOfLE h₁).op).hom)).trans (map_one q.hom)

theorem inv_in (i : I) : pulled K i 0 ∈ (polyMap K).range := by
  have h (l : I) : pulled K 0 l ∈ (polyMap K).range := ratMap_in K (fraction 0 l)
  have ht : pulled K 1 0 * pulled K 2 0 ∈ (polyMap K).range :=
    ⟨X 2,by rw [polyMap,eval₂Hom_X']; rfl⟩
  fin_cases i
  · exact h 0
  · have e := (polyMap K).range.mul_mem ht (h 2)
    rw [mul_assoc,mul_comm (pulled K 2 0),pulled_inverse,mul_one] at e
    exact e
  · have e := (polyMap K).range.mul_mem (h 1) ht
    rw [← mul_assoc,pulled_inverse,one_mul] at e
    exact e

theorem factor0 : Spec.map (CommRingCat.ofHom (ratMap K)) ≫ incl = (affine K).fromSpec ≫ j K := by
  have ha : IsAffineOpen (chart 0) := Proj.isAffineOpen_basicOpen 𝒜 _ (degree_X 0) (by decide)
  have hid : Spec.map (Proj.awayToSection 𝒜 (X (0:I))) ≫ incl = ha.fromSpec := by
    erw [← cancel_epi ha.isoSpec.hom, ha.isoSpec_hom_fromSpec]
    change (chart 0).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 (X (0:I))) ≫ incl = _
    erw [← Category.assoc]
    change iso0.hom ≫ iso0.inv ≫ (chart 0).ι = _
    erw [Iso.hom_inv_id_assoc]
  let h : torus K ≤ j K ⁻¹ᵁ chart 0 := fun y hy => (in_torus K y).mp hy 0
  change Spec.map (Proj.awayToSection 𝒜 (X (0:I)) ≫ (j K).appLE (chart 0) (torus K) h) ≫ _ = _
  erw [Spec.map_comp,Category.assoc,hid]
  exact IsAffineOpen.SpecMap_appLE_fromSpec (j K) ha (affine K) h

abbrev S := (polyMap K).range
def rr : A →+* S K := (ratMap K).codRestrict (S K) (ratMap_in K)
def kk : K →+* S K := (baseMap K).codRestrict (S K) (fun a => ⟨C a,by simp [polyMap]⟩)

def descend : Sp (S K) ⟶ Space K := prod.lift (Sp.map (kk K)) (Sp.map (rr K) ≫ incl)

theorem desc_comp : Sp.map (S K).subtype ≫ descend K = (affine K).fromSpec := by
  apply prod.hom_ext
  · rw [Category.assoc,descend,prod.lift_fst]
    change Spec.map (CommRingCat.ofHom (S K).subtype) ≫ Spec.map (CommRingCat.ofHom (kk K)) = _
    rw [← Spec.map_comp]
    exact Spec.map_preimage ((affine K).fromSpec ≫ π K)
  · rw [Category.assoc,descend,prod.lift_snd,← Category.assoc]
    change (Spec.map (CommRingCat.ofHom (S K).subtype) ≫
      Spec.map (CommRingCat.ofHom (rr K))) ≫ _ = _
    rw [← Spec.map_comp]
    exact factor0 K

theorem desc_range : Set.range ⇑(descend K) ⊆ (torus K : Set (Space K)) := by
  rintro _ ⟨x,rfl⟩
  apply (in_torus K _).mpr
  intro i
  change (descend K ≫ prod.snd) x ∈ chart i
  rw [descend,prod.lift_snd]
  have fr : Away.isLocalizationElem (degree_X 0) (degree_X i) = fraction 0 i := by
    rw [frac_alt]
    unfold Away.isLocalizationElem
    congr 1
    exact pow_one _
  change x ∈ Spec.map (CommRingCat.ofHom (rr K)) ⁻¹ᵁ
    (incl ⁻¹ᵁ Proj.basicOpen 𝒜 (X i))
  unfold incl
  rw [Proj.awayι_preimage_basicOpen 𝒜 _ _ (degree_X i) (by decide),fr,
    SpecMap_preimage_basicOpen]
  let y : PrimeSpectrum (S K) := x
  change y ∈ PrimeSpectrum.basicOpen (rr K (fraction 0 i))
  rw [PrimeSpectrum.mem_basicOpen]
  intro hm
  let inv : S K := ⟨pulled K i 0,inv_in K i⟩
  have he : inv * rr K (fraction 0 i) = 1 := by
    rw [mul_comm]
    exact Subtype.ext (pulled_inverse K i)
  apply y.isPrime.ne_top
  apply one_top
  rw [← he]
  exact y.asIdeal.mul_mem_left inv hm

theorem poly_surj : Function.Surjective (polyMap K) := by
  let f := (affine K).fromSpec
  have hr : Set.range ⇑(descend K) ⊆ Set.range ⇑f := by
    rw [show f = _ from rfl,IsAffineOpen.range_fromSpec]
    exact desc_range K
  let g := IsOpenImmersion.lift f (descend K) hr
  have hg : g ≫ f = descend K := IsOpenImmersion.lift_fac _ _ hr
  have he : Sp.map (S K).subtype ≫ g = 𝟙 _ := by
    rw [← cancel_mono f,Category.assoc,hg,desc_comp,Category.id_comp]
  have ht : Spec.preimage g ≫ CommRingCat.ofHom (S K).subtype = 𝟙 (B K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage,Spec.map_id]
    exact he
  intro b
  have hb : ((Spec.preimage g).hom b : B K) = b :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ht) b
  exact hb ▸ ((Spec.preimage g).hom b).property

end Factor

section Fill
omit [NumberField K] [NumberField F]

theorem stalk_base (x : Space K) (hx : x ∈ torus K) :
    ((Space K).germOs (torus K) x hx).comp (baseMap K) =
      (Pi.evalRingHom (Space K).Os x).comp (π K).spCoord := by
  let u := (Space K).presheaf.germ (torus K) x hx
  let t := (π K).stalkMap x
  let b := Spec.preimage ((affine K).fromSpec ≫ π K)
  let d := Spec.preimage ((Sp K).fromSpecStalk (π K x))
  have e : b ≫ u = d ≫ t := by
    apply Spec.map_injective
    unfold b d
    rw [Spec.map_comp,Spec.map_comp,Spec.map_preimage,Spec.map_preimage,
      Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc]
    exact congrArg (fun f => f ≫ π K) ((affine K).fromSpecStalk_eq_fromSpecStalk hx)
  exact congrArg CommRingCat.Hom.hom e

theorem stalk_poly (p : MvPolynomial I K) (x : Space K) (hx : x ∈ torus K) :
    eval₂ (π K).spCoord (z K) p x = (Space K).germOs (torus K) x hx (polyMap K p) := by
  let v := Pi.evalRingHom (Space K).Os x
  let g := (Space K).germOs (torus K) x hx
  have e : (fun i => v (z K i)) = fun i => g (generators K i) := by
    funext i
    exact dite_eq_left hx
  change v (eval₂Hom (π K).spCoord (z K) p) = g (eval₂Hom (baseMap K) (generators K) p)
  rw [map_eval₂Hom,map_eval₂Hom,e]
  exact congrArg (fun k => eval₂Hom k (fun i => g (generators K i)) p) (stalk_base K x hx).symm

theorem generation : AChart.Gen (π K) (z K) (torus K) := by
  intro s hs
  obtain ⟨v,hv⟩ := glue (torus K) s hs
  obtain ⟨p,rfl⟩ := poly_surj K v
  exact ⟨p,fun x hx => (stalk_poly K p x hx).trans (hv x hx)⟩

def atlas := patch K (generation K)

theorem exact_chart (α : K) : (Code.equation 2).Encodes α (atlas K) :=
  encodes K _ α

theorem populated : ((atlas K).U : Set (Space K)).Nonempty := by
  obtain ⟨x,_,hx⟩ := torus_point K
  exact ⟨x.support,hx⟩

end Fill

theorem exact_contact (α : K) : (contact K).Presented α (atlas K) contactCode :=
  presented K _ α

theorem hit_torus (x : (Space K).pt F) (hx : x.support ∈ torus K) (w : FinPlace F)
    (h1 : w.valuation F (vector K x hx 1) = 1) (h2 : w.valuation F (vector K x hx 2) = 1) :
    (contact K).hit x w ↔ w.comap ((π K).pt x).toRingHom ∉ bad K ∧
      w.valuation F (1 + vector K x hx 1 + vector K x hx 2) < 1 := by
  let u := vector K x hx
  let v := w.valuation F
  have hv (i : I) : v (u i) = 1 := by
    fin_cases i
    · change v (vector K x hx 0) = _
      rw [first,map_one]
    · exact h1
    · exact h2
  have eq : v (form u) = v (1 + vector K x hx 1 + vector K x hx 2) := by
    unfold form
    rw [map_mul,map_mul,map_mul,hv,hv,hv,one_mul,one_mul,one_mul]
    unfold u
    rw [first]
  rw [hit_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,ha,hp,hlt⟩
    have e : a = fun i => a 0 * u i :=
      funext fun i => (chart_coords K x a ha 0 i (atChart K x hx 0)).symm
    obtain ⟨i,hi⟩ := hp.2
    have va : v (a 0) = 1 := by
      have h : v (a 0 * u i) = 1 := (congrArg v (congrFun e i).symm).trans hi
      rwa [map_mul,hv,mul_one] at h
    change v (form a) < 1 at hlt
    rw [e,scale_form,map_mul,map_pow,va,one_pow,one_mul,eq] at hlt
    exact hlt
  · intro h
    refine ⟨u,coords K x hx,⟨fun i => (hv i).le,0,hv _⟩,?_⟩
    exact eq.trans_lt h

theorem plane_exists :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (a : E),
      Plane.query.1.1.Represents a ∧ Module.finrank ℚ E = 2 ∧
      IsProper (π E) ∧ Projective (𝟙 (Space E) ≫ π E) ∧
      IsIso (𝟙 (Space E) ∣_ (atlas E).U) ∧
      ((atlas E).U : Set (Space E)).Nonempty ∧
      (Code.equation 2).Encodes a (atlas E) ∧
      (contact E).Presented a (atlas E) contactCode ∧
      Plane.query.2.1 = 1 ∧ Plane.query.2.2.val = 1 / 960 := by
  obtain ⟨E,hf,hn,a,ha,_,hd⟩ := Quadratic.realization
  exact ⟨E,hf,hn,a,ha,hd,proper E,projective E,id_over E _,populated E,
    exact_chart E a,exact_contact E a,Plane.parameters.1,Plane.parameters.2.1⟩

section Clear
omit [NumberField K] [NumberField F]
abbrev Bi (k : Type) [Field k] := Polynomial (Polynomial k)
open Polynomial (eval₂RingHom)
def plug {R : Type} [CommRing R] (f : K →+* R) (x y : R) : Bi K →+* R :=
  eval₂RingHom (eval₂RingHom f x) y

def Clears (p : MvPolynomial I K) (d : ℕ) (H : Bi K) : Prop :=
  ∀ (R : Type) [CommRing R] (f : K →+* R) (a : I → R),
    a 0 * a 1 * a 2 = 1 →
      plug K f (a 0) (a 1) H = (a 0 * a 1)^d * eval₂Hom f a p

theorem clear_exists (p : MvPolynomial I K) : ∃ d H, Clears K p d H := by
  let Z : Bi K := Polynomial.C Polynomial.X
  let T : Bi K := Polynomial.X
  have zv {R : Type} [CommRing R] (f : K →+* R) (x y : R) : plug K f x y Z = x := by
    change Polynomial.eval₂ _ _ (Polynomial.C Polynomial.X) = _
    rw [Polynomial.eval₂_C]
    exact Polynomial.eval₂_X _ _
  have tv {R : Type} [CommRing R] (f : K →+* R) (x y : R) : plug K f x y T = y :=
    Polynomial.eval₂_X _ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,Polynomial.C (Polynomial.C a),?_⟩
    intro R _ f u _
    rw [eval₂Hom_C,pow_zero,one_mul]
    change Polynomial.eval₂ _ _ (Polynomial.C _) = _
    rw [Polynomial.eval₂_C]
    exact Polynomial.eval₂_C _ _
  | add p q hp hq =>
    obtain ⟨d,H,hH⟩ := hp
    obtain ⟨e,G,hG⟩ := hq
    refine ⟨d+e,H*(Z*T)^e+G*(Z*T)^d,?_⟩
    intro R _ f u hu
    rw [map_add,map_mul,map_mul,map_pow,map_pow,map_mul,zv,tv,hH R f u hu,hG R f u hu,
        map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨d,H,hH⟩ := hp
    fin_cases i
    · refine ⟨d,H*Z,?_⟩
      intro R _ f u hu
      rw [map_mul,hH R f u hu,zv,map_mul,eval₂Hom_X',mul_assoc]
      rfl
    · refine ⟨d,H*T,?_⟩
      intro R _ f u hu
      rw [map_mul,hH R f u hu,tv,map_mul,eval₂Hom_X',mul_assoc]
      rfl
    · refine ⟨d+1,H,?_⟩
      intro R _ f u hu
      rw [hH R f u hu,map_mul,eval₂Hom_X',pow_succ]
      change _ = _ * (_ * u 2)
      linear_combination -((u 0 * u 1)^d * eval₂Hom f u p) * hu

theorem product_one : generators K 0 * generators K 1 * generators K 2 = 1 := by
  change pulled K 0 1 * pulled K 0 2 * (pulled K 1 0 * pulled K 2 0) = 1
  rw [mul_mul_mul_comm,pulled_inverse,pulled_inverse,mul_one]

theorem proper_cut (α : K) (p : Poly)
    (ho : ((atlas K).outside α p : Set (Space K)).Nonempty) :
    ∃ d H, Clears K (p.val α 3) d H ∧ H ≠ 0 := by
  obtain ⟨d,H,hH⟩ := clear_exists K (p.val α 3)
  refine ⟨d,H,hH,?_⟩
  intro hz
  have e := hH (B K) (baseMap K) (generators K) (product_one K)
  rw [hz,map_zero] at e
  have hp : polyMap K (p.val α 3) = 0 := by
    have h := congrArg (fun b => b * generators K 2 ^ d) e.symm
    rw [mul_right_comm,← mul_pow, product_one, one_pow,one_mul,zero_mul] at h
    exact h
  obtain ⟨x,hx⟩ := ho
  have hu : IsUnit (eval₂ (π K).spCoord (z K) (p.val α 3) x) :=
    @interior_subset (Space K) _ {y | IsUnit (eval₂ (π K).spCoord (z K) (p.val α 3) y)} x hx.2
  have h0 := stalk_poly K (p.val α 3) x hx.1
  rw [hp,map_zero] at h0
  let : Nontrivial ((Space K).Os x) := inferInstanceAs (Nontrivial ((Space K).presheaf.stalk x))
  exact hu.ne_zero h0

end Clear

section Lead
omit [NumberField K]
abbrev Value := WithZero (Multiplicative ℤ)

theorem above (a c : Value) (hc : 1 < c) : ∃ b : ℕ, a < c ^ b := by
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0,by simp⟩
  have h0 : c ≠ 0 := (lt_trans zero_lt_one hc).ne'
  generalize hb : WithZero.unzero ha = A' at *
  generalize hd : WithZero.unzero h0 = D' at *
  have ha' : (A' : Value) = a := hb ▸ WithZero.coe_unzero ha
  have hc' : (D' : Value) = c := hd ▸ WithZero.coe_unzero h0
  refine ⟨A'.toAdd.toNat + 1,?_⟩
  rw [← ha', ← hc', ← WithZero.coe_pow, WithZero.coe_lt_coe]
  rw [← hc',WithZero.one_lt_coe] at hc
  have ht : 0 < D'.toAdd := hc
  change A'.toAdd < (A'.toAdd.toNat+1) • D'.toAdd
  rw [nsmul_eq_mul]
  have hle : A'.toAdd ≤ (A'.toAdd.toNat : ℤ) := Int.self_le_toNat _
  have hd' : 1 ≤ D'.toAdd := by omega
  exact lt_of_lt_of_le (by omega : A'.toAdd < (↑(A'.toAdd.toNat+1) : ℤ) * 1)
    (mul_le_mul_of_nonneg_left hd' (by positivity))

theorem avoid_lead (v : Valuation K Value) (l : K) (hl : 1 < v l)
    (q : Polynomial K) (hq : q ≠ 0) :
    ∃ b : ℕ, (∀ i < q.natDegree, v (q.coeff i / q.leadingCoeff) < v l ^ b) ∧
      ∀ n ≥ b, q.eval (-(l^n)) ≠ 0 := by
  choose m hm using fun i : ℕ => above (v (q.coeff i / q.leadingCoeff)) (v l) hl
  let d := q.natDegree
  let b := (Finset.range d).sup m
  have h (i : ℕ) (hi : i < d) : v (q.coeff i / q.leadingCoeff) < v l ^ b :=
    (hm i).trans_le (pow_le_pow_right₀ hl.le (Finset.le_sup (f := m) (Finset.mem_range.mpr hi)))
  refine ⟨b,h,?_⟩
  intro n hn he
  have hl' : 0 < v l := lt_trans zero_lt_one hl
  have hd : 0 < v q.leadingCoeff := v.pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
  let a := -(l ^ n)
  have ha : v a = v l ^ n := by rw [show a = _ from rfl,v.map_neg,map_pow]
  have hn' : 1 ≤ v a := ha ▸ one_le_pow₀ hl.le
  have ha' : 0 < v a := lt_of_lt_of_le zero_lt_one hn'
  have ht : 0 < v (q.leadingCoeff * a^d) := by
    rw [map_mul,map_pow]
    exact mul_pos hd (pow_pos ha' _)
  have hlower : v (∑ i ∈ Finset.range d, q.coeff i * a^i) < v (q.leadingCoeff * a^d) := by
    apply v.map_sum_lt ht.ne'
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hlt := (h i hi').trans_le (pow_le_pow_right₀ hl.le hn)
    rw [← ha,map_div₀,div_lt_iff₀ hd] at hlt
    rw [map_mul,map_mul,map_pow,map_pow]
    refine (mul_lt_mul_of_pos_right hlt (pow_pos ha' i)).trans_le ?_
    rw [mul_comm (v a) _,mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' hi') hd.le
  rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ,Polynomial.coeff_natDegree] at he
  rw [eq_neg_of_add_eq_zero_left he,v.map_neg] at hlower
  exact lt_irrefl _ hlower

theorem ratio_growth (v : Valuation K Value) (α : K) (hv : v (1-α) < 1)
    (hb : 1-α ≠ 0) : 1 < v (α / (1-α)) := by
  have h : 1 ≤ v α := by
    by_contra! h'
    have e := v.map_add_lt hv h'
    rw [sub_add_cancel,map_one] at e
    exact lt_irrefl _ e
  rw [map_div₀,one_lt_div₀ (v.pos_iff.mpr hb)]
  exact hv.trans_le h

end Lead

section Grid

omit [NumberField K] in
theorem shift_avoid [CharZero K] (α l : K) (v : Valuation K Value) (hv : 1 < v l)
    (p : Poly) (ho : ((atlas K).outside α p : Set (Space K)).Nonempty) :
    ∃ (d : ℕ) (H : Bi K) (b : ℕ), Clears K (p.val α 3) d H ∧ H ≠ 0 ∧
      (∀ j < H.leadingCoeff.natDegree, v (H.leadingCoeff.coeff j / H.leadingCoeff.leadingCoeff) < v l ^ b) ∧
      ∀ n ≥ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ H.natDegree + 2 ∧
        let z₀ := -(l ^ n)
        let t := (4:K)⁻¹ ^ n * i
        eval₂Hom (RingHom.id K) ![z₀,t,(z₀*t)⁻¹] (p.val α 3) ≠ 0 ∧
        1 + z₀ + t ≠ 0 := by
  obtain ⟨d,H,hH,hn⟩ := proper_cut K α p ho
  have hl := v.pos_iff.mp (lt_trans zero_lt_one hv)
  obtain ⟨b,hb₀,hb⟩ := avoid_lead K v l hv H.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hn)
  refine ⟨d,H,b,hH,hn,hb₀,?_⟩
  intro n hnb
  let a := -(l ^ n)
  let e := Polynomial.evalRingHom a
  have hne : H.map e ≠ 0 := by
    intro he
    apply hb n hnb
    have hg := congrArg (fun q : Polynomial K => q.coeff H.natDegree) he
    simp only [Polynomial.coeff_map,Polynomial.coeff_natDegree,Polynomial.coeff_zero] at hg
    exact hg
  let c := (4:K)⁻¹ ^ n
  have hc : c ≠ 0 := pow_ne_zero _ (inv_ne_zero (by norm_num))
  obtain ⟨i,hi,hi',hp,hg⟩ := grid _ hne (1+a) c hc
  refine ⟨i,hi,hi'.trans (Nat.add_le_add_right Polynomial.natDegree_map_le 2),?_,hg⟩
  let t := c * (i:K)
  have hat : a * t ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n hl)) (mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi)))
  have h := hH K (RingHom.id K) ![a,t,(a*t)⁻¹] (mul_inv_cancel₀ hat)
  have hu : plug K (RingHom.id K) a t H ≠ 0 := by
    rw [Polynomial.eval_map] at hp
    exact hp
  intro hz
  apply hu
  exact h.trans (by rw [show eval₂Hom (RingHom.id K) ![a,t,(a*t)⁻¹] (p.val α 3) = 0 from hz,
    mul_zero])

end Grid

section Avoid
omit [NumberField K] [NumberField F]

theorem scalar (x : (Space K).pt F) :
    x.eval.comp (π K).spCoord = ((π K).pt x).toRingHom := by
  let y := x.hom ≫ π K
  let c := Spec.preimage ((Sp K).fromSpecStalk (y (IsLocalRing.closedPoint F)))
  have e : c ≫ Scheme.stalkClosedPointTo y = Spec.preimage y := by
    apply Spec.map_injective
    unfold c
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk y
  have h := Scheme.stalkClosedPointTo_comp x.hom (π K)
  exact congrArg CommRingCat.Hom.hom ((congrArg (fun f => c ≫ f) h.symm).trans e)

theorem pass (α : K) (p : Poly) (x : (Space K).pt K) (hx : x.support ∈ torus K)
    (hπ : (π K).pt x = Sp.pt (RingHom.id K))
    (hp : eval₂Hom (RingHom.id K) (fun i => x.eval (z K i)) (p.val α 3) ≠ 0) :
    x.support ∈ (atlas K).outside α p := by
  let q := p.val α 3
  let s := polyMap K q
  have e : x.eval.comp (π K).spCoord = RingHom.id K := by
    rw [scalar,hπ]
    exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom (RingHom.id K)))
  have he : x.eval (eval₂Hom (π K).spCoord (z K) q) ≠ 0 := by
    rw [map_eval₂Hom,e]
    exact hp
  have hu : IsUnit ((Space K).germOs (torus K) x.support hx s) := by
    have : IsLocalHom x.evalOs := Scheme.isLocalHom_stalkClosedPointTo' _
    apply isUnit_of_map_unit x.evalOs
    rw [isUnit_iff_ne_zero]
    exact (congrArg x.evalOs (stalk_poly K q x.support hx)) ▸ he
  refine ⟨hx,?_⟩
  change x.support ∈ interior {y | IsUnit (eval₂ (π K).spCoord (z K) q y)}
  refine mem_interior.mpr ⟨(Space K).basicOpen s,?_,((Space K).basicOpen s).isOpen,
    ((Space K).mem_basicOpen s x.support hx).mpr hu⟩
  intro y hy
  have h := (Space K).basicOpen_le s hy
  change IsUnit (eval₂ (π K).spCoord (z K) q y)
  rw [stalk_poly K q y h]
  exact ((Space K).mem_basicOpen s y h).mp hy

theorem escape [CharZero K] (α l : K) (v : Valuation K Value) (hv : 1 < v l)
    (p : Poly) (ho : ((atlas K).outside α p : Set (Space K)).Nonempty) :
    ∃ (d : ℕ) (H : Bi K) (b : ℕ), Clears K (p.val α 3) d H ∧ H ≠ 0 ∧
      (∀ j < H.leadingCoeff.natDegree, v (H.leadingCoeff.coeff j / H.leadingCoeff.leadingCoeff) < v l ^ b) ∧
      ∀ n ≥ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ H.natDegree + 2 ∧
        ∃ x : (Space K).pt K, (π K).pt x = Sp.pt (RingHom.id K) ∧
          x.support ∈ (atlas K).outside α p ∧ x.support ∉ (boundary K).support ∧
          (embedding K).HasCoordinates x ![1,-(l^n),(4:K)⁻¹ ^ n * i] := by
  obtain ⟨d,H,b,hH,hn,hb₀,h⟩ := shift_avoid K α l v hv p ho
  refine ⟨d,H,b,hH,hn,hb₀,?_⟩
  intro n hnb
  obtain ⟨i,hi,hN,hp,hg⟩ := h n hnb
  let a := -(l^n)
  let t := (4:K)⁻¹ ^ n * i
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero n (v.pos_iff.mp (lt_trans zero_lt_one hv)))
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero n (inv_ne_zero (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi))
  have hw : ∀ k : I, (![1,a,t] : I → K) k ≠ 0 := by
    intro k
    fin_cases k
    · exact one_ne_zero
    · exact ha
    · exact ht
  obtain ⟨x,he,hx,hv'⟩ := lift_vector K _ rfl hw
  have hc : (fun k => x.eval (z K k)) = ![a,t,(a*t)⁻¹] := by
    apply List.ofFn_injective
    change tuple K x = _
    rw [tuple_eq K x hx,hv']
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  refine ⟨i,hi,hN,x,he,pass K α p x hx he (by rw [hc]; exact hp),?_,?_⟩
  · rw [support_eq K x hx,hv']
    exact hg
  · change (embedding K).HasCoordinates x ![1,a,t]
    rw [← hv']
    exact coords K x hx

end Avoid

section Arithmetic

theorem quadratic_trace (a : K) (eq : a^2 - a + 2 = 0) (b : Module.Basis (Fin 2) ℚ K)
    (h0 : b 0 = 1) (h1 : b 1 = a) :
    Algebra.trace ℚ K a = 1 ∧ Algebra.norm ℚ a = 2 := by
  have e₀ : a * b 0 = b 1 := by rw [h0,h1,mul_one]
  have e₁ : a * b 1 = b 1 - (2:ℚ) • b 0 := by
    rw [h1,h0,Algebra.smul_def,map_ofNat]
    linear_combination eq
  rw [Algebra.trace_eq_matrix_trace b,Algebra.norm_eq_matrix_det b]
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.det_fin_two,Algebra.leftMulMatrix_eq_repr_mul,
    e₀,e₁,Module.Basis.repr_self]

theorem disc_factor (D d : ℤ) (e : -7 = d^2 * D) : D = -7 := by
  have h : d.natAbs ^ 2 ∣ 7 := by
    have hd : d^2 ∣ (-7:ℤ) := ⟨D,e⟩
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h with h1 | h7
  · have d1 : d^2 = 1 := by rw [← Int.natAbs_sq]; exact_mod_cast h1
    rwa [d1,one_mul,eq_comm] at e
  · have hb : d.natAbs < 3 := by nlinarith
    have : d.natAbs ^ 2 ≤ 4 := Nat.pow_le_pow_left (by omega : d.natAbs ≤ 2) 2
    omega

theorem discr_of_tr (a : 𝓞 K) (hd : Module.finrank ℚ K = 2)
    (ha : a^2 - a + 2 = 0) (ht : Algebra.trace ℤ (𝓞 K) a = 1) :
    NumberField.discr K = -7 := by
  have hr := (RingOfIntegers.rank K).trans hd
  have h1 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
    simpa [hr] using Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) 1
  have h2 : Algebra.trace ℤ (𝓞 K) (a*a) = -3 := by
    have h : a*a = a - (1+1) := by linear_combination ha
    rw [h,map_sub,map_add,ht,h1]
    norm_num
  let u : Fin 2 → 𝓞 K := ![1,a]
  have hu : Algebra.discr ℤ u = -7 := by
    rw [Algebra.discr_def,Matrix.det_fin_two]
    simp [u,Algebra.traceMatrix_apply,Algebra.traceForm_apply,h1,h2,ht]
  let b := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr hr)
  let M := Matrix.of (fun i j => b.repr (u i) j)
  have hm : (M.map (algebraMap ℤ (𝓞 K))).mulVec b = u := by
    funext i
    change (∑ j, algebraMap ℤ (𝓞 K) (b.repr (u i) j) * b j) = u i
    simp only [← Algebra.smul_def,b.sum_repr]
  have e := Algebra.discr_of_matrix_mulVec (⇑b) M
  rw [hm,hu,NumberField.discr_eq_discr] at e
  exact disc_factor _ _ e

theorem norm_two_place (a : 𝓞 K) (hn : Algebra.norm ℤ a = 2) :
    ∃ w : FinPlace K, w.asIdeal = Ideal.span {a} ∧ w.asIdeal.absNorm = 2 := by
  have h : (Ideal.span {a}).absNorm = 2 := by rw [Ideal.absNorm_span_singleton,hn]; rfl
  have h0 : Ideal.span {a} ≠ ⊥ := by
    intro e
    have z := Ideal.absNorm_eq_zero_iff.mpr e
    omega
  have ha := mt Ideal.span_singleton_eq_bot.mpr h0
  have hp : (Ideal.span {a}).IsPrime :=
    (Ideal.span_singleton_prime ha).mpr
      (Ideal.prime_of_irreducible_absNorm_span ha (h.symm ▸ Nat.prime_iff.mp Nat.prime_two |>.irreducible))
  exact ⟨⟨_,hp,h0⟩,rfl,h⟩

theorem two_places (a : 𝓞 K) (hd : Module.finrank ℚ K = 2)
    (ha : a * (1-a) = 2) (hn : Algebra.norm ℤ a = 2) :
    ∃ u v : FinPlace K, u ≠ v ∧ u.asIdeal = Ideal.span {a} ∧
      v.asIdeal = Ideal.span {1-a} ∧ u.asIdeal.absNorm = 2 ∧ v.asIdeal.absNorm = 2 ∧
      (∀ w, w ∈ bad K ↔ w = u ∨ w = v) ∧ v.valuation K (1-(a:K)) < 1 := by
  have e : Algebra.norm ℤ (1-a) = 2 := by
    have h := congrArg (Algebra.norm ℤ) ha
    rw [map_mul,hn] at h
    have h2 : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
      simpa [RingOfIntegers.rank,hd] using Algebra.norm_natCast ℤ (S := 𝓞 K) 2
    rw [h2] at h
    omega
  obtain ⟨u,eu,hu⟩ := norm_two_place K a hn
  obtain ⟨v,ev,hv⟩ := norm_two_place K (1-a) e
  have hmu : a ∈ u.asIdeal := by rw [eu]; exact Ideal.subset_span (Set.mem_singleton _)
  have hmv : 1-a ∈ v.asIdeal := by rw [ev]; exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨u,v,?_,eu,ev,hu,hv,?_,?_⟩
  · intro eq
    subst u
    apply v.isPrime.ne_top
    apply one_top
    simpa using v.asIdeal.add_mem hmv hmu
  · intro w
    rw [bad_ideal,← ha]
    constructor
    · intro h
      rcases w.isPrime.mem_or_mem h with h | h
      · left
        exact HeightOneSpectrum.ext (u.isMaximal.eq_of_le w.isPrime.ne_top
          (by rw [eu]; exact (Ideal.span_singleton_le_iff_mem _).mpr h)).symm
      · right
        exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
          (by rw [ev]; exact (Ideal.span_singleton_le_iff_mem _).mpr h)).symm
    · rintro (rfl|rfl)
      · exact w.asIdeal.mul_mem_right _ hmu
      · exact w.asIdeal.mul_mem_left _ hmv
  · have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).mpr hmv
    change v.valuation K (algebraMap (𝓞 K) K (1-a)) < 1 at h
    rw [map_sub,map_one] at h
    exact h

end Arithmetic

section Assembly
theorem arithmetic (a : K) (h : a^2 - a + 2 = 0) (b : Module.Basis (Fin 2) ℚ K)
    (h0 : b 0 = 1) (h1 : b 1 = a) :
    NumberField.discr K = -7 ∧ ∃ (r : 𝓞 K) (u v : FinPlace K), (r:K) = a ∧ u ≠ v ∧
      u.asIdeal = Ideal.span {r} ∧ v.asIdeal = Ideal.span {1-r} ∧
      u.asIdeal.absNorm = 2 ∧ v.asIdeal.absNorm = 2 ∧
      (∀ w, w ∈ bad K ↔ w = u ∨ w = v) ∧ 1 < v.valuation K (a / (1-a)) := by
  have hint : IsIntegral ℤ a := by
    refine ⟨Polynomial.X^2-Polynomial.X+2,by monicity!,?_⟩
    simpa [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_pow] using h
  let r : 𝓞 K := ⟨a,hint⟩
  have hd : Module.finrank ℚ K = 2 := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have er : r^2 - r + 2 = 0 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_sub,map_pow,map_ofNat,
      RingOfIntegers.coe_eq_algebraMap,map_zero]
    exact h
  obtain ⟨ht,hn⟩ := quadratic_trace K a h b h0 h1
  have htr : Algebra.trace ℤ (𝓞 K) r = 1 := by
    have he := (Algebra.coe_trace_int r).trans ht
    exact_mod_cast he
  have hnr : Algebra.norm ℤ r = 2 := by
    have he := (Algebra.coe_norm_int r).trans hn
    exact_mod_cast he
  have he : r * (1-r) = 2 := by linear_combination -er
  obtain ⟨u,v,huv,hu,hv,nu,nv,hw,hβ⟩ := two_places K r hd he hnr
  refine ⟨discr_of_tr K r hd er htr,r,u,v,rfl,huv,hu,hv,nu,nv,hw,
    ratio_growth K (v.valuation K) a hβ ?_⟩
  intro hz
  have h' : a*(1-a) = 2 := by linear_combination -h
  rw [hz,mul_zero] at h'
  norm_num at h'

namespace Quadratic
local instance irreducibleFactAgain : Fact (Irreducible q) := ⟨irr⟩

theorem basis_pair : ∃ b : Module.Basis (Fin 2) ℚ L, b 0 = 1 ∧ b 1 = α := by
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  have hd : pb.dim = 2 := q_degree
  refine ⟨pb.basis.reindex (finCongr hd),?_,?_⟩
  · rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
    exact pow_zero _
  · rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
    exact pow_one _

theorem geometric_packet :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (a : E),
      Plane.query.1.1.Represents a ∧ a^2 - a + 2 = 0 ∧ Module.finrank ℚ E = 2 ∧
      NumberField.discr E = -7 ∧
      IsProper (π E) ∧ Projective (𝟙 (Space E) ≫ π E) ∧
      IsIso (𝟙 (Space E) ∣_ (atlas E).U) ∧
      ((atlas E).U : Set (Space E)).Nonempty ∧
      (Code.equation 2).Encodes a (atlas E) ∧
      (contact E).Presented a (atlas E) contactCode ∧
      Plane.query.2.1 = 1 ∧ Plane.query.2.2.val = 1 / 960 ∧
      ∃ (r : 𝓞 E) (u v : FinPlace E), (r:E) = a ∧ u ≠ v ∧
        u.asIdeal = Ideal.span {r} ∧ v.asIdeal = Ideal.span {1-r} ∧
        u.asIdeal.absNorm = 2 ∧ v.asIdeal.absNorm = 2 ∧
        (∀ w, w ∈ bad E ↔ w = u ∨ w = v) ∧ 1 < v.valuation E (a / (1-a)) := by
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  let : FiniteDimensional ℚ L := pb.finite
  let : NumberField L := {}
  obtain ⟨b,h0,h1⟩ := basis_pair
  obtain ⟨hd,hp⟩ := arithmetic L α relation b h0 h1
  exact ⟨L,inferInstance,inferInstance,α,represented,relation,pb.finrank.trans q_degree,hd,
    proper L,projective L,id_over L _,populated L,exact_chart L α,exact_contact L α,
    Plane.parameters.1,Plane.parameters.2.1,hp⟩

end Quadratic
end Assembly

section Affine
omit [NumberField K] [NumberField F]
open HomogeneousLocalization

abbrev J (a : I) := { i : I // i ≠ a }
abbrev R (a : I) := MvPolynomial (J a) K
abbrev H (a : I) := Away 𝒜 (X a)
def U (a : I) : (Space K).Opens := j K ⁻¹ᵁ chart a
abbrev inclA (a : I) := Proj.awayι 𝒜 (X a) (degree_X a) (by decide)

theorem affine_U (a : I) : IsAffineOpen (U K a) := by
  let f : Base K ⟶ Spec (.of (↥(𝒜 0))) :=
    Spec.map (CommRingCat.ofHom ((Int.castRingHom K).comp
      ((constantCoeff : MvPolynomial I ℤ →+* ℤ).comp (algebraMap (↥(𝒜 0)) _))))
  have sq : IsPullback (π K) (j K) f (Proj.toSpecZero 𝒜) := by
    apply IsPullback.mk' (unique_zero _ _)
    · intro T x y h₁ h₂
      exact prod.hom_ext h₁ h₂
    · intro T x y _
      exact ⟨prod.lift x y, prod.lift_fst _ _, prod.lift_snd _ _⟩
  have : IsAffineHom (j K) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) sq (by infer_instance)
  exact (Proj.isAffineOpen_basicOpen 𝒜 _ (degree_X a) (by decide)).preimage _

theorem frac_self (a : I) : fraction a a = 1 := by
  apply val_injective _
  rw [fraction,val_mk,val_one]
  exact Localization.mk_self (⟨X a,Submonoid.mem_powers _⟩ : Submonoid.powers (X a : MvPolynomial I ℤ))

theorem monos (a : I) (n : ℕ) (b : I → ℕ) (hb : ∑ i, b i = n)
    (hm : ∏ i, (X i : MvPolynomial I ℤ) ^ b i ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 (degree_X a) n _ hm = ∏ i, fraction a i ^ b i := by
  let φ := algebraMap (MvPolynomial I ℤ) (Localization.Away (X a : MvPolynomial I ℤ))
  let ψ := algebraMap (H a) (Localization.Away (X a : MvPolynomial I ℤ))
  have e (i : I) : ψ (fraction a i) * φ (X a) = φ (X i) := by
    change (fraction a i).val * φ (X a) = _
    rw [fraction, val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  apply val_injective _
  rw [Away.val_mk,Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  change φ (∏ i, X i ^ b i) = ψ (∏ i, fraction a i ^ b i) * φ (X a ^ n)
  rw [map_prod,map_prod,map_pow,← hb,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow,map_pow,← mul_pow,e]

theorem H_ext (a : I) {T : Type} [CommRing T] (f g : H a →+* T)
    (h : ∀ i : J a, f (fraction a i) = g (fraction a i)) : f = g := by
  have hv (i : I) : f (fraction a i) = g (fraction a i) := by
    by_cases hi : i = a
    · rw [hi,frac_self,map_one,map_one]
    · exact h ⟨i,hi⟩
  have ht := Away.span_mk_prod_pow_eq_top (degree_X a) X adjoin_all (fun _ => 1) degree_X
  apply RingHom.ext
  intro u
  have hu : u ∈ (⊤ : Submodule (↥(𝒜 0)) (H a)) := trivial
  rw [← ht] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,b,hb,rfl⟩ := hx
    have e : ∑ i, b i = n := by simpa using hb
    rw [monos a n b e,map_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow,map_pow,hv]
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul c x _ hx =>
    obtain ⟨k,rfl⟩ := deg_zero c
    rw [Algebra.smul_def,map_intCast,map_mul,map_mul,map_intCast,map_intCast,hx]

def vars (a : I) (i : I) : R K a := if hi : i ≠ a then X (⟨i,hi⟩ : J a) else 1

theorem make_vars (a : I) : ∃ f : H a →+* R K a, ∀ i : J a, f (fraction a i) = X i := by
  let f := eval₂Hom (Int.castRingHom (R K a)) (vars K a)
  have ef (i : I) : f (X i) = vars K a i := by simp [f]
  have e : f (X a) * 1 = 1 := by simp [ef,vars]
  let g := Localization.awayLift f (X a) (show IsUnit (f (X a)) by simp [ef,vars])
  refine ⟨g.comp (algebraMap (H a) (Localization.Away (X a : MvPolynomial I ℤ))),?_⟩
  intro i
  change g (fraction a i).val = _
  rw [frac_alt,Away.val_mk]
  exact (Localization.awayLift_mk f (X a) (X i) 1 e 1).trans (by simp [ef,vars,i.property])

def variableMap (a : I) := (make_vars K a).choose
theorem variableMap_X (a : I) (i : J a) : variableMap K a (fraction a i) = X i :=
  (make_vars K a).choose_spec i

def position (a : I) : Sp (R K a) ⟶ Space K :=
  prod.lift (Sp.map C) (Sp.map (variableMap K a) ≫ inclA a)

theorem position_range (a : I) : Set.range ⇑(position K a) ⊆ (U K a : Set (Space K)) := by
  rintro _ ⟨x,rfl⟩
  change (position K a ≫ prod.snd) x ∈ chart a
  rw [position,prod.lift_snd]
  exact ((Proj.basicOpenIsoSpec 𝒜 (X a) (degree_X a) (by decide)).inv
    (Sp.map (variableMap K a) x)).property

theorem Sp_pre_comp {D T V : Type} [CommRing D] [CommRing T] [CommRing V]
    (f : Sp D ⟶ Sp T) (g : V →+* T) :
    Sp.pre (f ≫ Sp.map g) = (Sp.pre f).comp g := by
  have e : Spec.preimage (f ≫ Sp.map g) = CommRingCat.ofHom g ≫ Spec.preimage f := by
    apply Spec.map_injective
    rw [Spec.map_preimage,Spec.map_comp,Spec.map_preimage]
    rfl
  exact congrArg CommRingCat.Hom.hom e

theorem position_ext (a : I) {D : Type} [CommRing D] (f g : Sp D ⟶ Sp (R K a))
    (h : f ≫ position K a = g ≫ position K a) : f = g := by
  have e₁ := congrArg (fun t => t ≫ π K) h
  have e₂ := congrArg (fun t => t ≫ j K) h
  simp only [position,π,Category.assoc,prod.lift_fst] at e₁
  simp only [position,j,Category.assoc,prod.lift_snd] at e₂
  have hmono : Mono (inclA a) := by unfold inclA Proj.awayι; infer_instance
  rw [← Category.assoc,← Category.assoc g,cancel_mono] at e₂
  have hc := congrArg Sp.pre e₁
  have hv := congrArg Sp.pre e₂
  rw [Sp_pre_comp,Sp_pre_comp] at hc hv
  have e : Sp.pre f = Sp.pre g := by
    apply MvPolynomial.ringHom_ext' hc
    intro i
    rw [← variableMap_X K a i]
    exact DFunLike.congr_fun hv _
  exact (Spec.map_preimage f).symm.trans
    ((congrArg Spec.map (CommRingCat.hom_ext e)).trans (Spec.map_preimage g))

theorem position_lift (a : I) {T : Type} [CommRing T] (f : Sp T ⟶ Space K)
    (h : Set.range ⇑f ⊆ (U K a : Set (Space K))) :
    ∃ g : Sp T ⟶ Sp (R K a), g ≫ position K a = f := by
  have ho : IsOpenImmersion (inclA a) := by unfold inclA Proj.awayι; infer_instance
  have hr : Set.range ⇑(f ≫ j K) ⊆ Set.range ⇑(inclA a) := by
    rintro _ ⟨x,rfl⟩
    let e := Proj.basicOpenIsoSpec 𝒜 (X a) (degree_X a) (by decide)
    let y : ↥(chart a) := ⟨j K (f x), h ⟨x,rfl⟩⟩
    refine ⟨e.hom y,?_⟩
    change ((e.hom ≫ e.inv) ≫ (chart a).ι) y = _
    erw [Iso.hom_inv_id,Category.id_comp]
    rfl
  let t := IsOpenImmersion.lift (inclA a) (f ≫ j K) hr
  let φ := eval₂Hom (Sp.pre (f ≫ π K)) (fun i : J a => Sp.pre t (fraction a i))
  have h₁ : φ.comp C = Sp.pre (f ≫ π K) := by
    ext k
    exact eval₂Hom_C _ _ _
  have h₂ : φ.comp (variableMap K a) = Sp.pre t := by
    apply H_ext
    intro i
    rw [RingHom.comp_apply,variableMap_X]
    exact eval₂Hom_X' _ _ _
  have c₁ : Sp.map φ ≫ Sp.map C = f ≫ π K := by
    unfold Sp.map
    rw [← Spec.map_comp]
    exact (congrArg Spec.map (CommRingCat.hom_ext h₁)).trans (Spec.map_preimage _)
  have c₂ : Sp.map φ ≫ Sp.map (variableMap K a) = t := by
    unfold Sp.map
    rw [← Spec.map_comp]
    exact (congrArg Spec.map (CommRingCat.hom_ext h₂)).trans (Spec.map_preimage _)
  refine ⟨Sp.map φ,prod.hom_ext ?_ ?_⟩
  · rw [Category.assoc,position,prod.lift_fst,c₁]
    rfl
  · rw [Category.assoc,position,prod.lift_snd,← Category.assoc,c₂]
    exact IsOpenImmersion.lift_fac _ _ hr

theorem standard (a : I) : ∃ e : Sp (R K a) ≅ (U K a).toScheme,
    e.hom ≫ (U K a).ι = position K a := by
  let b := affine_U K a
  let f := b.fromSpec
  have hf : Set.range ⇑f = (U K a : Set (Space K)) := b.range_fromSpec
  let g := IsOpenImmersion.lift f (position K a) (by rw [hf]; exact position_range K a)
  have hg : g ≫ f = position K a := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨l,hl⟩ := position_lift K a f (le_of_eq hf)
  have i₁ : g ≫ l = 𝟙 _ := by
    apply position_ext K a
    rw [Category.assoc,hl,hg,Category.id_comp]
  have i₂ : l ≫ g = 𝟙 _ := by rw [← cancel_mono f,Category.assoc,hg,hl,Category.id_comp]
  let e : Sp (R K a) ≅ Spec Γ(Space K, U K a) := ⟨g,l,i₁,i₂⟩
  refine ⟨e ≪≫ b.isoSpec.symm,?_⟩
  change (g ≫ b.isoSpec.inv) ≫ (U K a).ι = _
  rw [Category.assoc, ← b.isoSpec_hom_fromSpec, Iso.inv_hom_id_assoc]
  exact hg

theorem chart_cover : ⨆ a, U K a = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨i,hi⟩ := covers (j K y)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩

theorem smooth : Smooth (π K) := by
  have : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) (U K) (chart_cover K)).mpr
  intro i
  obtain ⟨e,he⟩ := standard K i
  have hs : Smooth (position K i ≫ π K) := by
    rw [position,π,prod.lift_fst]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      ((RingHom.smooth_algebraMap (R := K) (S := R K i)).mpr (by infer_instance))
  have hh := HasRingHomProperty.comp_of_isOpenImmersion (@Smooth) e.inv _ hs
  rw [← he,Category.assoc,Iso.inv_hom_id_assoc] at hh
  exact hh

theorem integral_U (a : I) : AlgebraicGeometry.IsIntegral (U K a).toScheme := by
  obtain ⟨e,_⟩ := standard K a
  exact AlgebraicGeometry.IsIntegral.of_isIso e.hom

theorem all_intersect : ∃ y : Space K, ∀ i, y ∈ U K i := by
  obtain ⟨x,_,hx⟩ := torus_point K
  exact ⟨x.support,(in_torus K _).mp hx⟩

theorem integral : AlgebraicGeometry.IsIntegral (Space K) := by
  have hi (a : I) : IsPreirreducible (U K a : Set (Space K)) := by
    have := integral_U K a
    exact isPreirreducible_iff_preirreducibleSpace.mpr (inferInstanceAs
      (PreirreducibleSpace (U K a).toScheme))
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · obtain ⟨y,hy⟩ := all_intersect K
    have hp {s t : Set (Space K)} (hs : IsOpen s) (ht : IsOpen t)
        (sn : s.Nonempty) (tn : t.Nonempty) : (s ∩ t).Nonempty := by
      obtain ⟨x,hx⟩ := sn
      obtain ⟨w,hw⟩ := tn
      obtain ⟨i,hi'⟩ := covers (j K x)
      obtain ⟨l,hl'⟩ := covers (j K w)
      obtain ⟨z',hz',hzs,hzl⟩ := hi i s (U K l) hs (U K l).isOpen ⟨x,hi',hx⟩ ⟨y,hy i,hy l⟩
      obtain ⟨p,_,hps,hpt⟩ := hi l s t hs ht ⟨z',hzl,hzs⟩ ⟨w,hl',hw⟩
      exact ⟨p,hps,hpt⟩
    refine @IrreducibleSpace.mk _ _ ⟨?_⟩ ⟨y⟩
    intro s t hs ht sn tn
    simpa only [Set.univ_inter] using hp hs ht (by simpa only [Set.univ_inter] using sn)
      (by simpa only [Set.univ_inter] using tn)
  · let c := (Space K).openCoverOfIsOpenCover (U K) (chart_cover K)
    have hred : ∀ i, AlgebraicGeometry.IsReduced (c.X i) := by
      intro i
      have := integral_U K i
      exact inferInstanceAs (AlgebraicGeometry.IsReduced (U K i).toScheme)
    exact AlgebraicGeometry.IsReduced.of_openCover _ c

end Affine

theorem minors :
    (!![1,0,0;0,1,0;0,0,1] : Matrix I I ℤ).det = 1 ∧
    (!![1,0,0;0,1,0;1,1,1] : Matrix I I ℤ).det = 1 ∧
    (!![1,0,0;0,0,1;1,1,1] : Matrix I I ℤ).det = -1 ∧
    (!![0,1,0;0,0,1;1,1,1] : Matrix I I ℤ).det = 1 := by
  norm_num [Matrix.det_fin_three]

theorem plane_and_escape :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (a : E),
      Plane.query.1.1.Represents a ∧ a^2 - a + 2 = 0 ∧ Module.finrank ℚ E = 2 ∧
      NumberField.discr E = -7 ∧ IsProper (π E) ∧ Smooth (π E) ∧
      AlgebraicGeometry.IsIntegral (Space E) ∧ Projective (𝟙 (Space E) ≫ π E) ∧
      IsIso (𝟙 (Space E) ∣_ (atlas E).U) ∧
      ((atlas E).U : Set (Space E)).Nonempty ∧
      (Code.equation 2).Encodes a (atlas E) ∧
      (contact E).Presented a (atlas E) contactCode ∧
      Plane.query.2.1 = 1 ∧ Plane.query.2.2.val = 1 / 960 ∧
      ∃ (r : 𝓞 E) (u v : FinPlace E), (r:E) = a ∧ u ≠ v ∧
        u.asIdeal = Ideal.span {r} ∧ v.asIdeal = Ideal.span {1-r} ∧
        u.asIdeal.absNorm = 2 ∧ v.asIdeal.absNorm = 2 ∧
        (∀ w, w ∈ bad E ↔ w = u ∨ w = v) ∧
        let l := a / (1-a)
        1 < v.valuation E l ∧
        ∀ p : Poly, ((atlas E).outside a p : Set (Space E)).Nonempty →
          ∃ (d : ℕ) (H : Bi E) (b : ℕ), Clears E (p.val a 3) d H ∧ H ≠ 0 ∧
            (∀ j < H.leadingCoeff.natDegree, v.valuation E
              (H.leadingCoeff.coeff j / H.leadingCoeff.leadingCoeff) < v.valuation E l ^ b) ∧
            ∀ n ≥ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ H.natDegree + 2 ∧
              ∃ x : (Space E).pt E, (π E).pt x = Sp.pt (RingHom.id E) ∧
                x.support ∈ (atlas E).outside a p ∧ x.support ∉ (boundary E).support ∧
                (embedding E).HasCoordinates x ![1,-(l^n),(4:E)⁻¹ ^ n * i] := by
  obtain ⟨E,hf,hn,a,ha,hq,hd,hd',hp,hj,hi,hu,hc,hk,hb,he,r,u,v,hr,hne,hu',hv',
    nu,nv,hw,hg⟩ := Quadratic.geometric_packet
  exact ⟨E,hf,hn,a,ha,hq,hd,hd',hp,smooth E,integral E,hj,hi,hu,hc,hk,hb,he,r,u,v,
    hr,hne,hu',hv',nu,nv,hw,hg,escape E a _ (v.valuation E) hg⟩

def limitN (b₀ N C : ℕ) := max (max b₀ N) (max 59 (charge 60 1 (3*N+7+C)))

theorem paid {b₀ N C n : ℕ} (hN : 1 ≤ N) (hn : limitN b₀ N C < n) :
    b₀ ≤ n ∧ N ≤ n ∧ 59 ≤ n ∧
    Real.log N + 7 + (4 * (n:ℝ) + Real.log N)/960 + C < (n:ℝ)/60 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (and_congr max_lt_iff max_lt_iff).mp (max_lt_iff.mp hn)
  refine ⟨h₁.le,h₂.le,h₃.le,?_⟩
  have ha := budget (by decide : 0 < 60) h₄
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < N by exact_mod_cast hN)
  have hn' := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hN.trans h₂.le)
  push_cast at ha
  linarith [show (0:ℝ) ≤ N by positivity]

section Parameters
open IsLocalRing
variable {S : Type} [CommRing S] [IsRegularLocalRing S]

theorem from_tangent {n : ℕ} (u : Fin n → maximalIdeal S)
    (h : LinearIndependent (ResidueField S) (fun i => (maximalIdeal S).toCotangent (u i))) :
    Crossing (Ideal.span {∏ i, (u i : S)}) := by
  classical
  let m := maximalIdeal S
  let f := m.toCotangent
  let M := CotangentSpace S
  let v : Fin n → M := fun i => f (u i)
  let H := h.linearIndepOn_id
  let ι := ↥(H.extend (Set.subset_univ _))
  let b : Module.Basis ι (ResidueField S) M := Module.Basis.extend H
  let j : Fin n → ι := fun i => ⟨v i,H.subset_extend (Set.subset_univ _) (Set.mem_range_self i)⟩
  have hj : Function.Injective j := fun _ _ e => h.injective (congrArg Subtype.val e)
  choose l hl using m.toCotangent_surjective
  let z := Function.extend j u (fun i => l (b i))
  have hz : f ∘ z = b := by
    funext i
    by_cases he : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := he
      rw [Function.comp_apply,show z (j k) = _ from hj.extend_apply u _ k]
      exact (Module.Basis.extend_apply_self H (j k)).symm
    · rw [Function.comp_apply,show z i = _ from Function.extend_apply' u _ i he]
      exact hl _
  have hs : Submodule.span S (Set.range z) = ⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp,show m.toCotangent ∘ z = _ from hz]
    exact b.span_eq
  have hf : Finite ι := Module.Finite.finite_basis b
  refine ⟨ι,hf,fun i => (z i : S),?_,?_,?_,n,j,hj,?_⟩
  · apply Subtype.val_injective.comp
    exact Function.Injective.of_comp (f := f) (g := z) (hz.symm ▸ b.injective)
  · have hw := congrArg (Submodule.map m.subtype) hs
    rw [Submodule.map_span,Submodule.map_subtype_top,← Set.range_comp] at hw
    exact hw.symm
  · let _ := Fintype.ofFinite ι
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance,
      Module.finrank_eq_card_basis b,Nat.card_eq_fintype_card]
  · have he (i : Fin n) : z (j i) = u i := hj.extend_apply u _ i
    simp only [he]

end Parameters
section Jacobian
open IsLocalRing
variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  (P : Ideal A) [P.IsPrime] (S : Type) [CommRing S] [IsRegularLocalRing S]
  [Algebra A S] [IsLocalization.AtPrime S P]

theorem tangent_nonzero (D : Derivation k A A) {x y : A} (hx : x ∈ P) (hy : y ∈ P)
    (hd : D x = 1) (he : D y = 0) (r : S) :
    algebraMap A S x - r * algebraMap A S y ∉ (maximalIdeal S)^2 := by
  intro hm
  let f := algebraMap A S
  have inj : Function.Injective f :=
    IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P S,← Ideal.map_pow] at hm
  obtain ⟨⟨s,t⟩,ht⟩ := IsLocalization.surj P.primeCompl r
  change r * f t = f s at ht
  have hm' : f (x*t-s*y) ∈ Ideal.map f (P^2) := by
    rw [map_sub,map_mul,map_mul,← ht,show r*f t*f y = r*f y*f t by ring,← sub_mul]
    exact Ideal.mul_mem_right _ _ hm
  obtain ⟨⟨a,u⟩,hu⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hm'
  have hm'' : (x*t-s*y)*u ∈ P^2 := by
    have h : (x*t-s*y)*u = (a:A) := inj ((map_mul f _ _).trans hu)
    exact h.symm ▸ a.property
  have aux : ∀ z : A, z ∈ P^2 → D z ∈ P := by
    intro z hz
    rw [pow_two] at hz
    refine Submodule.mul_induction_on (C := fun w => D w ∈ P) hz ?_ ?_
    · intro b hb c hc
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      exact P.add_mem (P.mul_mem_right _ hb) (P.mul_mem_right _ hc)
    · intro b c hb hc
      rw [map_add]
      exact P.add_mem hb hc
  have h := aux _ hm''
  have q := P.sub_mem (P.mul_mem_right (t:A) hx) (P.mul_mem_left s hy)
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_sub,D.leibniz,D.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hd,he,mul_one,mul_zero,zero_add] at h
  have h' : (u:A) * t ∈ P := by
    convert P.sub_mem (P.sub_mem h (P.mul_mem_right (D u) q))
      (P.mul_mem_left (u:A) (P.sub_mem (P.mul_mem_right (D t) hx) (P.mul_mem_right (D s) hy))) using 1
    ring
  exact ((inferInstance : P.IsPrime).mem_or_mem h').elim u.property t.property


def parameter (x : A) (hx : x ∈ P) : maximalIdeal S :=
  ⟨algebraMap A S x,(IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mpr hx⟩

theorem class_ne (D : Derivation k A A) {x : A} (hx : x ∈ P) (hd : D x = 1) :
    (maximalIdeal S).toCotangent (parameter P S x hx) ≠ 0 := by
  rw [Ne,Ideal.toCotangent_eq_zero]
  simpa only [parameter,map_zero,mul_zero,sub_zero] using
    (tangent_nonzero P S D hx (P.zero_mem) hd (map_zero D) 0)

theorem single (D : Derivation k A A) {x : A} (hx : x ∈ P) (hd : D x = 1) :
    Crossing (Ideal.span {algebraMap A S x}) := by
  have h := from_tangent (fun _ : Fin 1 => parameter P S x hx)
    (linearIndependent_unique_iff.mpr (class_ne P S D hx hd))
  rw [Fin.prod_univ_one] at h
  exact h

theorem double (D E : Derivation k A A) {x y : A} (hx : x ∈ P) (hy : y ∈ P)
    (hd : D x = 1) (he : D y = 0) (hh : E y = 1) :
    Crossing (Ideal.span {algebraMap A S x * algebraMap A S y}) := by
  let u := ![parameter P S x hx,parameter P S y hy]
  let m := maximalIdeal S
  have lin : LinearIndependent (ResidueField S) (fun i => m.toCotangent (u i)) := by
    refine linearIndependent_fin2.mpr ⟨class_ne P S E hy hh,?_⟩
    intro a ha
    obtain ⟨r,rfl⟩ := residue_surjective a
    rw [← ResidueField.algebraMap_eq,IsScalarTower.algebraMap_smul] at ha
    have h : m.toCotangent (u 0 - r • u 1) = 0 := by rw [map_sub,map_smul,ha,sub_self]
    exact tangent_nonzero P S D hx hy hd he r ((m.toCotangent_eq_zero _).mp h)
  have h := from_tangent u lin
  rw [Fin.prod_univ_two] at h
  exact h

theorem empty_crossing : Crossing (⊤ : Ideal S) := by
  have h := from_tangent (fun i : Fin 0 => (Fin.elim0 i : maximalIdeal S))
    (linearIndependent_empty_type)
  simpa using h

end Jacobian
section Triangle
open IsLocalRing MvPolynomial
variable {k σ : Type} [Field k] {i j : σ} (hij : i ≠ j)
abbrev triform (k : Type) [Field k] (i j : σ) : MvPolynomial σ k := X i * X j * (1 + X i + X j)

include hij in
theorem triangle (P : Ideal (MvPolynomial σ k)) [P.IsPrime] (S : Type) [CommRing S]
    [IsRegularLocalRing S] [Algebra (MvPolynomial σ k) S] [IsLocalization.AtPrime S P] :
    Crossing (Ideal.span {algebraMap (MvPolynomial σ k) S (triform k i j)}) := by
  let f := algebraMap (MvPolynomial σ k) S
  let g : MvPolynomial σ k := 1 + X i + X j
  have hi : pderiv i g = 1 := by simp [g,pderiv_X_of_ne hij.symm]
  have hj : pderiv j g = 1 := by simp [g,pderiv_X_of_ne hij]
  have hu {z : MvPolynomial σ k} (h : z ∉ P) : IsUnit (f z) :=
    notMem_maximalIdeal.mp (mt (IsLocalization.AtPrime.to_map_mem_maximal_iff S P z).mp h)
  change Crossing (Ideal.span {f (X i * X j * g)})
  rw [map_mul,map_mul]
  by_cases hx : X i ∈ P
  · by_cases hy : X j ∈ P
    · have hg : g ∉ P := by
        intro he
        have h : (1 : MvPolynomial σ k) ∈ P := by
          simpa [g] using P.sub_mem (P.sub_mem he hy) hx
        exact (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h)
      rw [Ideal.span_singleton_mul_right_unit (hu hg)]
      exact double P S (pderiv i) (pderiv j) hx hy (pderiv_X_self _)
        (pderiv_X_of_ne hij.symm) (pderiv_X_self _)
    · rw [mul_right_comm,Ideal.span_singleton_mul_right_unit (hu hy),mul_comm]
      by_cases hg : g ∈ P
      · exact double P S (pderiv j) (pderiv i) hg hx hj (pderiv_X_of_ne hij) (pderiv_X_self _)
      · rw [Ideal.span_singleton_mul_left_unit (hu hg)]
        exact single P S (pderiv i) hx (pderiv_X_self _)
  · rw [mul_assoc,Ideal.span_singleton_mul_left_unit (hu hx)]
    by_cases hy : X j ∈ P
    · by_cases hg : g ∈ P
      · rw [mul_comm]
        exact double P S (pderiv i) (pderiv j) hg hy hi (pderiv_X_of_ne hij.symm) (pderiv_X_self _)
      · rw [Ideal.span_singleton_mul_right_unit (hu hg)]
        exact single P S (pderiv j) hy (pderiv_X_self _)
    · rw [Ideal.span_singleton_mul_left_unit (hu hy)]
      by_cases hg : g ∈ P
      · exact single P S (pderiv i) hg hi
      · rw [Ideal.span_singleton_eq_top.mpr (hu hg)]
        exact empty_crossing S
end Triangle
section Reduced
open MvPolynomial
variable {σ : Type} (k : Type) [Field k] {i j : σ}

theorem reduced_triangle (hij : i ≠ j) : (Ideal.span {triform k i j}).IsRadical := by
  classical
  let g : MvPolynomial σ k := 1 + X i + X j
  have hg : g.totalDegree = 1 := by
    have hle : g.totalDegree ≤ 1 := (totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (by simp)) (by simp))
    have hn : g.totalDegree ≠ 0 := by
      intro h
      have e := congrArg (pderiv i) (totalDegree_eq_zero_iff_eq_C.mp h)
      simp [g,pderiv_X_of_ne hij.symm] at e
    omega
  have hp : Prime g := by
    apply Irreducible.prime
    apply irreducible_of_totalDegree_eq_one hg
    intro x hx
    apply isUnit_of_dvd_one
    have hc : g.coeff 0 = 1 := by
      change constantCoeff g = 1
      simp [g]
    exact hc ▸ hx 0
  have rel (l : σ) : IsRelPrime (X l) g := by
    apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have e := map_dvd (constantCoeff : MvPolynomial σ k →+* k) h
    simp [g] at e
  have hr : IsRelPrime (X i : MvPolynomial σ k) (X j) := by
    apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
    intro h
    have e := map_dvd (eval (fun r => if r = i then 0 else (1:k))) h
    simp [hij.symm] at e
  have hs : Squarefree (triform k i j) :=
    squarefree_mul_iff.mpr ⟨(rel i).mul_left (rel j),
      squarefree_mul_iff.mpr ⟨hr,X_prime.squarefree,X_prime.squarefree⟩,hp.squarefree⟩
  rintro x ⟨n,hn⟩
  exact Ideal.mem_span_singleton.mpr (hs.isRadical n x (Ideal.mem_span_singleton.mp hn))

end Reduced
section Stalk
open Scheme.IdealSheafData
variable {Y : Scheme.{0}} {A : Type} [CommRing A]

theorem top_stalk (D : (Sp A).IdealSheafData) (x : Sp A) :
    idealAt D x = (D.ideal ⟨⊤, isAffineOpen_top _⟩).map
      ((Sp A).presheaf.germ ⊤ x trivial).hom := by
  unfold idealAt
  refine le_antisymm (iSup_le fun U => iSup_le fun hx => ?_)
    (le_iSup₂_of_le ⟨⊤,isAffineOpen_top _⟩ trivial le_rfl)
  have i : U ≤ (⟨⊤,isAffineOpen_top _⟩ : (Sp A).affineOpens) := le_top (a := U.val)
  rw [← D.map_ideal i,Ideal.map_map]
  have h := (Sp A).presheaf.germ_res (homOfLE (show U.val ≤ ⊤ from le_top)) x hx
  exact (congrArg (fun f => Ideal.map (CommRingCat.Hom.hom f)
    (D.ideal ⟨⊤,isAffineOpen_top _⟩)) h).le

theorem reduced_pull (Z : TopologicalSpace.Closeds Y) (p : Sp A ⟶ Y) [IsOpenImmersion p] :
    (vanishingIdeal Z).comap p = vanishingIdeal (Z.preimage p.continuous) := by
  have h : ((vanishingIdeal Z).comap p).support = Z.preimage p.continuous := by
    rw [support_comap]
    have he : (vanishingIdeal Z).support = Z := SetLike.coe_injective (coe_support_vanishingIdeal Z)
    rw [he]
  rw [← h,vanishingIdeal_support]
  apply Scheme.IdealSheafData.ext
  funext U
  rw [radical_ideal,ideal_comap_of_isOpenImmersion,← Ideal.comap_radical,vanishingIdeal_ideal,
    (PrimeSpectrum.isRadical_vanishingIdeal _).radical]

theorem affine_pull (Z : TopologicalSpace.Closeds Y) (p : Sp A ⟶ Y) [IsOpenImmersion p]
    (q : A) (hq : (Ideal.span {q}).IsRadical)
    (h : p ⁻¹' (Z : Set Y) = PrimeSpectrum.zeroLocus ({q} : Set A)) :
    ((vanishingIdeal Z).comap p).ideal ⟨⊤,isAffineOpen_top _⟩ =
      Ideal.span {Sp.global q} := by
  rw [reduced_pull,vanishingIdeal_ideal,IsAffineOpen.fromSpec_top]
  change PrimeSpectrum.vanishingIdeal ((Sp A).isoSpec.inv ⁻¹' (p ⁻¹' (Z : Set Y))) = _
  rw [h,Scheme.isoSpec_Spec_inv]
  let f := (Sp.global (R := A)).toRingHom
  change PrimeSpectrum.vanishingIdeal (PrimeSpectrum.comap f ⁻¹'
    PrimeSpectrum.zeroLocus ({q} : Set A)) = _
  rw [PrimeSpectrum.preimage_comap_zeroLocus,← PrimeSpectrum.zeroLocus_span,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,← Ideal.map_span,
    ← Ideal.map_radical_of_surjective (show Function.Surjective f from Sp.global.surjective)
      (by
        intro z hz
        have he : z = 0 := Sp.global.injective ((RingHom.mem_ker.mp hz).trans (map_zero f).symm)
        rw [he]
        exact Ideal.zero_mem _),
    hq.radical,Ideal.map_span,Set.image_singleton]
  rfl


theorem stalk_eq (x : PrimeSpectrum A) (a : A) :
    ((Sp A).presheaf.germ ⊤ x trivial).hom (Sp.global a) =
      (Spec.stalkIso (.of A) x).inv.hom (algebraMap A (Localization.AtPrime x.asIdeal) a) := by
  have h := congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := .of A) x)
  exact DFunLike.congr_fun h.symm a

theorem ideal_on_chart {σ k : Type} [Field k] [Finite σ] {i j : σ} (hij : i ≠ j)
    (Z : TopologicalSpace.Closeds Y) (p : Sp (MvPolynomial σ k) ⟶ Y) [IsOpenImmersion p]
    (h : p ⁻¹' (Z : Set Y) = PrimeSpectrum.zeroLocus {triform k i j})
    (x : Sp (MvPolynomial σ k)) :
    Crossing (idealAt ((vanishingIdeal Z).comap p) x) := by
  let B := MvPolynomial σ k
  let X := Sp B
  let P : PrimeSpectrum B := x
  let S := O (X := X) x
  let e : Localization.AtPrime P.asIdeal ≃+* S :=
    (Spec.stalkIso (.of B) P).symm.commRingCatIsoToRingEquiv
  let f := e.toRingHom.comp (algebraMap B (Localization.AtPrime P.asIdeal))
  let _ : Algebra B S := f.toAlgebra
  let g : Localization.AtPrime P.asIdeal ≃ₐ[B] S :=
    AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl)
  have : IsRegularLocalRing (Localization.AtPrime P.asIdeal) :=
    IsRegularRing.isRegularLocalRing_localization P.asIdeal
  have : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv e
  have : IsLocalization.AtPrime S P.asIdeal :=
    IsLocalization.isLocalization_of_algEquiv P.asIdeal.primeCompl g
  rw [top_stalk,affine_pull Z p _ (reduced_triangle k hij) h,Ideal.map_span,Set.image_singleton]
  erw [stalk_eq P (triform k i j)]
  exact triangle hij P.asIdeal S

end Stalk

section Preimage
omit [NumberField K] [NumberField F]
abbrev isoA (a : I) := Proj.basicOpenIsoSpec 𝒜 (X a) (degree_X a) (by decide)
variable (a : I)

theorem appA (h : ⊤ ≤ inclA a ⁻¹ᵁ chart a) :
    Proj.awayToSection 𝒜 (X (a:I)) ≫ (inclA a).appLE (chart a) ⊤ h =
      (Scheme.ΓSpecIso (.of (H a))).inv := by
  have hu : ⊤ ≤ (chart a).ι ⁻¹ᵁ chart a := (Scheme.Opens.ι_preimage_self _).ge
  have hι : (chart a).ι.appLE (chart a) ⊤ hu = (chart a).topIso.inv := by
    rw [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
    rfl
  have hi : (inclA a).appLE (chart a) ⊤ h = (chart a).topIso.inv ≫ (isoA a).inv.appTop := by
    rw [← hι]
    exact (Scheme.Hom.appLE_comp_appLE (isoA a).inv (chart a).ι _ ⊤ ⊤ hu le_rfl).symm
  have e := Scheme.Hom.comp_appTop (isoA a).inv (isoA a).hom
  rw [Iso.inv_hom_id, Scheme.Hom.id_appTop] at e
  have e' : (isoA a).hom.appTop =
      (Scheme.ΓSpecIso (.of (H a))).hom ≫ Proj.awayToSection 𝒜 (X (a:I)) ≫ (chart a).topIso.inv :=
    Proj.basicOpenToSpec_app_top 𝒜 _
  rw [hi, ← cancel_epi (Scheme.ΓSpecIso (.of (H a))).hom, Iso.hom_inv_id]
  rw [e'] at e
  erw [Category.assoc,Category.assoc] at e
  exact e.symm

def liftA (r : (H a) →+* F) : Sp F ⟶ P := Sp.map r ≫ inclA a

theorem get_liftA (r : (H a) →+* F) (h : ⊤ ≤ liftA a r ⁻¹ᵁ chart a) (l : I) :
    get (liftA a r) h (ratio a l) = r (fraction a l) := by
  have hi : ⊤ ≤ inclA a ⁻¹ᵁ chart a := by
    intro y _
    exact ((isoA a).inv y).property
  have e : Proj.awayToSection 𝒜 (X (a:I)) ≫ (liftA a r).appLE (chart a) ⊤ h ≫
      (Scheme.ΓSpecIso (.of F)).hom = CommRingCat.ofHom r := by
    have hh : (liftA a r).appLE (chart a) ⊤ h = (inclA a).appLE (chart a) ⊤ hi ≫
        (Spec.map (CommRingCat.ofHom r)).appTop :=
      (Scheme.Hom.appLE_comp_appLE (Sp.map r) (inclA a) _ ⊤ ⊤ hi le_rfl).symm
    erw [hh,Category.assoc,Scheme.ΓSpecIso_naturality,← Category.assoc, appA, Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (fraction a l)

theorem field_at {B : Type} [CommRing B] (x : PrimeSpectrum B) :
    ∃ (T : Type) (_ : Field T) (r : B →+* T),
      Sp.map r (cp T) = x ∧ ∀ b : B, r b = 0 ↔ b ∈ x.asIdeal := by
  let Q := B ⧸ x.asIdeal
  let T := FractionRing Q
  let r := (algebraMap Q T).comp (Ideal.Quotient.mk x.asIdeal)
  have e (b : B) : r b = 0 ↔ b ∈ x.asIdeal := by
    rw [RingHom.comp_apply,IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨T,inferInstance,r,?_,e⟩
  apply PrimeSpectrum.ext
  change Ideal.comap r (IsLocalRing.maximalIdeal T) = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  ext b
  exact e b

theorem open_position : IsOpenImmersion (position K a) := by
  obtain ⟨e,he⟩ := standard K a
  rw [← he]
  infer_instance

theorem image_position : Set.range ⇑(position K a) = (U K a : Set (Space K)) := by
  obtain ⟨e,he⟩ := standard K a
  rw [← he,← Scheme.Opens.range_ι]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨e.hom x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨e.inv x,?_⟩
    change (e.inv ≫ e.hom ≫ (U K a).ι) x = _
    rw [Iso.inv_hom_id_assoc]

theorem vars_frac (l : I) : variableMap K a (fraction a l) = vars K a l := by
  by_cases h : l = a
  · subst l; simp [vars,frac_self]
  · rw [vars,dite_eq_left h]
    exact variableMap_X K a ⟨l,h⟩

def locus : TopologicalSpace.Closeds (Space K) :=
  ⟨((j K ⁻¹ᵁ good : (Space K).Opens) : Set (Space K))ᶜ, (j K ⁻¹ᵁ good).isOpen.isClosed_compl⟩

theorem preimage_position : position K a ⁻¹' (locus K : Set (Space K)) =
    PrimeSpectrum.zeroLocus {form (vars K a)} := by
  ext x
  obtain ⟨T,_,r,hr,hr'⟩ := field_at (B := R K a) x
  let s := r.comp (variableMap K a)
  let y := liftA a s
  have ey : Sp.map r ≫ position K a ≫ j K = y := by
    unfold j position
    rw [prod.lift_snd,← Category.assoc]
    unfold Sp.map
    rw [← Spec.map_comp]
    rfl
  have hya : ⊤ ≤ y ⁻¹ᵁ chart a := by
    intro t _
    exact ((isoA a).inv (Sp.map s t)).property
  have hs : Ideal.span (Set.range (r ∘ vars K a)) = ⊤ := by
    apply one_top
    exact Ideal.subset_span ⟨a,by simp [vars]⟩
  have he (l : I) : get y hya (ratio a l) = (r ∘ vars K a) l := by
    rw [get_liftA]
    change r (variableMap K a (fraction a l)) = _
    rw [vars_frac]
    rfl
  have hc : y (cp T) ∈ good ↔ r (form (vars K a)) ≠ 0 := by
    rw [map_form]
    refine criterion y _ hs ?_
    intro i l hi
    rw [← he,← he]
    exact get_mul y a i l hya hi
  change j K (position K a x) ∉ good ↔ x ∈ PrimeSpectrum.zeroLocus {form (vars K a)}
  have eq : j K (position K a x) = y (cp T) := by
    rw [← hr]
    exact congrArg (fun f : Sp T ⟶ P => f (cp T)) ey
  rw [eq,hc,not_not,hr']
  exact (PrimeSpectrum.mem_zeroLocus (R := R K a) x {form (vars K a)}).trans Set.singleton_subset_iff |>.symm

theorem affine_formula : ∃ i l : J a, i ≠ l ∧ form (vars K a) = triform K i l := by
  fin_cases a
  · refine ⟨⟨1,by decide⟩,⟨2,by decide⟩,by decide,?_⟩
    simp [form,vars,triform]
  · refine ⟨⟨0,by decide⟩,⟨2,by decide⟩,by decide,?_⟩
    simp [form,vars,triform]
    ring
  · refine ⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide,?_⟩
    simp [form,vars,triform]
    ring

theorem crossing_chart (x : Sp (R K a)) :
    Crossing (idealAt ((boundary K).comap (position K a)) x) := by
  have := open_position K a
  obtain ⟨i,l,hil,hf⟩ := affine_formula K a
  apply ideal_on_chart hil (locus K) (position K a)
  rw [preimage_position,hf]

theorem normal_crossings (x : Space K) :
    ∃ (T : Scheme.{0}) (p : T ⟶ Space K), Etale p ∧
      ∃ y, p y = x ∧ Crossing (idealAt ((boundary K).comap p) y) := by
  obtain ⟨i,hi⟩ := covers (j K x)
  have := open_position K i
  obtain ⟨y,hy⟩ := (show x ∈ Set.range ⇑(position K i) by rw [image_position]; exact hi)
  exact ⟨_,position K i,by infer_instance,y,hy,crossing_chart K i y⟩

end Preimage

section Negative
open scoped FixedRank
attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk
variable (Y : Scheme.{0})
abbrev trivialLine : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
theorem trivial_isLine : IsLine (trivialLine Y) := by
  intro y
  exact ⟨⊤,trivial,⟨Iso.refl _⟩⟩
def oneSection : Γ(trivialLine Y, ⊤) := (1 : Γ(Y,⊤))
theorem one_generates (y : Y) : Generates (trivialLine Y) (oneSection Y) y trivial := by
  apply top_unique
  intro m _
  apply (Submodule.mem_span_singleton (R := O y)).mpr
  obtain ⟨U,hy,t,ht⟩ := (trivialLine Y).presheaf.exists_germ_eq (x := y) m
  refine ⟨Y.germOs U y hy t,?_⟩
  have h := PresheafOfModules.germ_smul (trivialLine Y).val y U hy t (1 : Γ(Y,U))
  rw [← ht]
  have hs := (trivialLine Y).presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) y hy
    (oneSection Y)
  have e : (trivialLine Y).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (oneSection Y) =
      (1 : Γ(Y,U)) := PresheafOfModules.unit_map_one _ _
  rw [e] at hs
  unfold germ
  rw [← hs]
  refine h.symm.trans ?_
  exact congrArg (fun a : Γ(Y,U) => (trivialLine Y).presheaf.germ U y hy a)
    (show _ * (1 : Γ(Y,U)) = _ from mul_one _)
def negative : Generator Y where
  L := trivialLine Y
  line := trivial_isLine Y
  n := 1
  s := fun _ => oneSection Y
  gen := fun y => ⟨0,one_generates Y y⟩
variable {Y} {T : Type} [Field T] (x : Sp T ⟶ Y)
local instance arrowAdj :
    (SheafOfModules.pushforward.{0,0,0,0,0} x.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction x).isRightAdjoint

def unitArrow : pb x (trivialLine Y) ⟶ trivialLine (Sp T) :=
  SheafOfModules.pullbackObjUnitToUnit x.toRingCatSheafHom
theorem arrowIso : IsIso (unitArrow x) := by
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal x.toRingCatSheafHom

def arrowAt : Γ(pb x (trivialLine Y), ⊤) ≅ Γ(trivialLine (Sp T), ⊤) := by
  have := arrowIso x
  refine ⟨(unitArrow x).app ⊤, (inv (unitArrow x)).app ⊤,?_,?_⟩
  · rw [← Scheme.Modules.Hom.comp_app,IsIso.hom_inv_id,Scheme.Modules.Hom.id_app]
  · rw [← Scheme.Modules.Hom.comp_app,IsIso.inv_hom_id,Scheme.Modules.Hom.id_app]

theorem value_unit :
    (arrowAt x).hom (FixedRank.value (oneSection Y) x le_rfl) = (1 : Γ(Sp T,⊤)) := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (R := (Sp T).ringCatSheaf) x.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  have e := congrArg (fun g => g.val.app (Opposite.op ⊤) (oneSection Y)) h
  have h' : FixedRank.value (oneSection Y) x le_rfl = FixedRank.pull x (oneSection Y) := by
    unfold FixedRank.value
    exact ConcreteCategory.congr_hom ((pb x (trivialLine Y)).presheaf.map_id (Opposite.op ⊤)) _
  rw [h']
  refine e.trans ?_
  exact map_one (x.app ⊤).hom

def unitLin : Γ(pb x (trivialLine Y), ⊤) →ₗ[Γ(Sp T,⊤)] Γ(Sp T,⊤) :=
  ((unitArrow x).val.app (Opposite.op ⊤)).hom

theorem unitLin_bijective : Function.Bijective (unitLin x) := by
  exact (ConcreteCategory.bijective_of_isIso (arrowAt x).hom)

def fibreMap : FixedRank.Fibre (trivialLine Y) x →ₗ[T] T where
  toFun s := Sp.global.symm (unitLin x s)
  map_add' s t := by rw [map_add,map_add]
  map_smul' a b := by
    let u := Scheme.ΓSpecIso (.of T)
    let r : Γ(Sp T,⊤) := (u.inv ≫ (Sp T).presheaf.map (𝟙 ⊤).op) a
    have hr : r = Sp.global a := by
      change (u.inv ≫ (Sp T).presheaf.map (𝟙 (Opposite.op ⊤))) a = _
      rw [CategoryTheory.Functor.map_id,Category.comp_id]
      rfl
    change Sp.global.symm (unitLin x (r • b)) = a * Sp.global.symm (unitLin x b)
    rw [map_smul,hr,smul_eq_mul,map_mul,RingEquiv.symm_apply_apply]

def fibreUnit : FixedRank.Fibre (trivialLine Y) x ≃ₗ[T] T :=
  LinearEquiv.ofBijective (fibreMap x) (Sp.global.symm.bijective.comp (unitLin_bijective x))

theorem negative_value (y : Y.pt T) : [1] ∈ (negative Y).valueLists y := by
  refine ⟨fibreUnit y.hom,?_⟩
  change [1] = List.ofFn (n := 1) (fun _ => Sp.global.symm (unitLin y.hom
    (FixedRank.value (oneSection Y) y.hom le_rfl)))
  have e : unitLin y.hom (FixedRank.value (oneSection Y) y.hom le_rfl) = 1 := value_unit y.hom
  rw [List.ofFn_succ,List.ofFn_zero,e,map_one]
end Negative
section UnitTensor
open CategoryTheory.MonoidalCategory
variable {Y : Scheme.{0}}

def tensorUnit (L : Y.Modules) : tensor L (trivialLine Y) ≅ L := by
  let a := PresheafOfModules.sheafificationAdjunction.{0} (𝟙 Y.ringCatSheaf.obj)
  let e : presheaf L ⊗ presheaf (trivialLine Y) ≅ presheaf L := ρ_ _
  refine (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso e ≪≫ ?_
  let F := SheafOfModules.forget.{0} Y.ringCatSheaf
  let R := F ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  have hf : R.Full := by
    refine ⟨fun {M N} f => ?_⟩
    exact ⟨⟨f⟩,rfl⟩
  have hg : R.Faithful := by
    refine ⟨fun {M N f g} h => ?_⟩
    exact F.map_injective h
  have h : IsIso a.counit := by infer_instance
  exact (asIso a.counit).app L

def present {L : Y.Modules} (G : Generator Y) (h : L ≅ G.L) :
    Presentation (pb (𝟙 Y) L) where
  pos := G
  neg := negative Y
  presents := ⟨tensorUnit _ ≪≫ (Scheme.Modules.pullbackId Y).app L ≪≫ h⟩

end UnitTensor
section Sections
open scoped FixedRank

structure Triple (Y : Scheme.{0}) where
  L : Y.Modules
  line : IsLine L
  s : Fin 3 → Γ(L,⊤)
  gen (y : Y) : ∃ i, Generates L (s i) y trivial

namespace Triple
variable {Y : Scheme.{0}} (G : Triple Y)
def three : Generator Y := ⟨G.L,G.line,3,G.s,G.gen⟩

def extended (i : Fin 4) : Γ(G.L,⊤) :=
  Fin.lastCases (G.s 0 + G.s 1 + G.s 2) G.s i

def four : Generator Y where
  L := G.L
  line := G.line
  n := 4
  s := G.extended
  gen y := by
    obtain ⟨i,hi⟩ := G.gen y
    exact ⟨i.castSucc,by rw [extended,Fin.lastCases_castSucc]; exact hi⟩

variable {T : Type} [Field T] (y : Y.pt T)
theorem add_value (u v : Γ(G.L,⊤)) :
    FixedRank.value (u+v) y.hom le_rfl =
    FixedRank.value u y.hom le_rfl + FixedRank.value v y.hom le_rfl := by
  unfold FixedRank.value FixedRank.pull
  erw [map_add,map_add]

theorem fourth {a b : T} (h : [1,a,b] ∈ G.three.valueLists y) :
    [1,a,b,1+a+b] ∈ G.four.valueLists y := by
  obtain ⟨e,he⟩ := h
  let E : FixedRank.Fibre G.L y.hom ≃ₗ[T] T := e
  let q (i : Fin 3) := E (FixedRank.value (G.s i) y.hom le_rfl)
  change [1,a,b] = List.ofFn q at he
  simp only [List.ofFn_succ,List.ofFn_zero,List.cons.injEq, and_true] at he
  refine ⟨E,?_⟩
  change [1,a,b,1+a+b] =
    List.ofFn (n := 4) (fun i => E (FixedRank.value (G.extended i) y.hom le_rfl))
  simp only [List.ofFn_succ,List.ofFn_zero]
  change _ = [q 0,q 1,q 2,E (FixedRank.value (G.s 0 + G.s 1 + G.s 2) y.hom le_rfl)]
  rw [G.add_value,G.add_value,map_add,map_add]
  change _ = [q 0,q 1,q 2,q 0+q 1+q 2]
  have h' : 1 = q 0 ∧ a = q 1 ∧ b = q 2 := he
  rw [h'.1,h'.2.1,h'.2.2]

end Triple
end Sections

namespace Frames
open scoped Classical
variable {Y : Scheme.{0}}
structure Data (Y : Scheme.{0}) where
  U : Fin 3 → Y.Opens
  cover : ∀ y, ∃ i, y ∈ U i
  s : Fin 3 → Y.Raw
  t : Fin 3 → Y.Raw
  unit (i) (y : Y) : y ∈ U i → t i y * s i y = 1
  reg (i j) : Y.RegOn (U i) (t i * s j)

variable (D : Data Y)
abbrev Sections (V : Y.Opens) := (x : ↥V) → Y.Os x.val
def germMap (V : Y.Opens) : Γ(Y,V) →+* Sections V :=
  RingHom.pi fun x : ↥V => Y.germOs V x.val x.property
local instance modSec (V : Y.Opens) : Module Γ(Y,V) (Sections V) :=
  Module.compHom _ (germMap V)

def Nice (V : Y.Opens) (m : Sections V) : Prop :=
  ∀ i : Fin 3, ∀ y : Y, y ∈ V → y ∈ D.U i →
    ∃ W : Y.Opens, y ∈ W ∧ ∃ r : Γ(Y,W), ∀ (z : Y) (hz : z ∈ W) (h : z ∈ V),
      D.t i z * m ⟨z,h⟩ = Y.germOs W z hz r

def sub (V : Y.Opens) : Submodule Γ(Y,V) (Sections V) where
  carrier := {m | Nice D V m}
  zero_mem' := by
    intro i y hy _
    refine ⟨V,hy,0,?_⟩
    intro z hz _
    change _ * 0 = _
    rw [mul_zero,map_zero]
  add_mem' := by
    intro m n hm hn i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    obtain ⟨U,hu,s,hs⟩ := hn i y hy hi
    refine ⟨W ⊓ U,⟨hw,hu⟩,Y.presheaf.map (homOfLE inf_le_left).op r +
      Y.presheaf.map (homOfLE inf_le_right).op s,?_⟩
    intro z hz h
    rw [Pi.add_apply,mul_add,map_add,hr z hz.1 h,hs z hz.2 h]
    exact congrArg₂ (· + ·) (Y.presheaf.germ_res_apply _ z hz r).symm
      (Y.presheaf.germ_res_apply _ z hz s).symm
  smul_mem' := by
    intro c m hm i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    refine ⟨V ⊓ W,⟨hy,hw⟩,Y.presheaf.map (homOfLE inf_le_left).op c *
      Y.presheaf.map (homOfLE inf_le_right).op r,?_⟩
    intro z hz h
    change D.t i z * (Y.germOs V z h c * m ⟨z,h⟩) = _
    rw [mul_left_comm,hr z hz.2 h,map_mul]
    exact congrArg₂ (· * ·) (Y.presheaf.germ_res_apply _ z hz c).symm
      (Y.presheaf.germ_res_apply _ z hz r).symm

def res {U V : Y.Opens} (f : V ⟶ U) (s : sub D U) : sub D V := by
  refine ⟨fun x => s.val ⟨x.val,f.le x.property⟩,?_⟩
  intro i y hy hi
  obtain ⟨W,hw,r,hr⟩ := s.property i y (f.le hy) hi
  exact ⟨W,hw,r,fun z hz h => hr z hz (f.le h)⟩

def pres : Y.Opensᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ↥(sub D U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := res D f.unop
      map_zero' := rfl
      map_add' := by intros; rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def pre : PresheafOfModules.{0} Y.ringCatSheaf.obj := by
  let _ : ∀ U, Module (Y.ringCatSheaf.obj.obj U) ((pres D).obj U) :=
    fun U => inferInstanceAs (Module Γ(Y,U.unop) ↥(sub D U.unop))
  refine PresheafOfModules.ofPresheaf (pres D) ?_
  intro U V f r m
  let a : sub D U.unop := m
  refine Subtype.ext (funext fun z => ?_)
  exact congrArg (fun c => c * a.val ⟨z.val,f.unop.le z.property⟩)
    (Y.presheaf.germ_res_apply f.unop z.val z.property r).symm

theorem sheaf : TopCat.Presheaf.IsSheaf (X := Y) (pre D).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  let s (i : ι) : sub D (U i) := sf i
  have hl (x : ↥(iSup U)) : ∃ i, x.val ∈ U i :=
    TopologicalSpace.Opens.mem_iSup.mp x.property
  choose k hk using hl
  let m : Sections (iSup U) := fun x => (s (k x)).val ⟨x.val,hk x⟩
  have hm (i : ι) (x : Y) (hx : x ∈ U i) (h : x ∈ iSup U) : m ⟨x,h⟩ = (s i).val ⟨x,hx⟩ := by
    let t := k ⟨x,h⟩
    exact congrArg (fun v : sub D (U t ⊓ U i) => v.val ⟨x,hk ⟨x,h⟩,hx⟩) (hc t i)
  have hv : Nice D (iSup U) m := by
    intro i y hy hi
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    obtain ⟨W,hw,r,hr⟩ := (s j).property i y hj hi
    refine ⟨W ⊓ U j,⟨hw,hj⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
    intro z hz h
    rw [hm j z hz.2 h,hr z hz.1 hz.2]
    exact (Y.presheaf.germ_res_apply _ z hz r).symm
  let g : sub D (iSup U) := ⟨m,hv⟩
  refine ⟨g,?_,?_⟩
  · intro i
    exact Subtype.ext (funext fun x => hm i x.val x.property (le_iSup U i x.property))
  · intro b hb
    apply Subtype.ext
    funext x
    exact congrArg (fun v : sub D (U (k x)) => v.val ⟨x.val,hk x⟩) (hb (k x))

def bundle : Y.Modules := ⟨pre D,sheaf D⟩


def basic (i : Fin 3) (V : Y.Opens) : sub D V := by
  refine ⟨fun x => D.s i x.val,?_⟩
  intro j y _ hy
  obtain ⟨W,hw,r,hr⟩ := D.reg j i y hy
  exact ⟨W,hw,r,fun z hz _ => hr z hz⟩

def mult (i : Fin 3) (V : Y.Opens) : Γ(Y,V) →ₗ[Γ(Y,V)] ↥(sub D V) :=
  (LinearMap.id : Γ(Y,V) →ₗ[Γ(Y,V)] Γ(Y,V)).smulRight (basic D i V)

def sectionMap (i : Fin 3) : trivialLine Y ⟶ bundle D := by
  refine ⟨⟨fun U => ModuleCat.ofHom (R := Γ(Y,U.unop)) (X := ↥Γ(Y,U.unop)) (Y := ↥(sub D U.unop)) (mult D i U.unop),?_⟩⟩
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine Subtype.ext (funext fun x => ?_)
  exact congrArg (fun r => r * D.s i x.val)
    (Y.presheaf.germ_res_apply f.unop x.val x.property c)

theorem on_open (i : Fin 3) (V : Y.Opens) (hv : V ≤ D.U i) :
    Function.Bijective (mult D i V) := by
  constructor
  · intro c d he
    apply TopCat.Presheaf.section_ext Y.sheaf V
    intro x hx
    have eq : Y.germOs V x hx c * D.s i x = Y.germOs V x hx d * D.s i x :=
      congrArg (fun s : sub D V => s.val ⟨x,hx⟩) he
    have h := congrArg (· * D.t i x) eq
    rw [mul_assoc,mul_assoc,mul_comm (D.s i x),D.unit i x (hv hx),mul_one,mul_one] at h
    exact h
  · intro m
    let s : Y.Raw := fun x => if h : x ∈ V then D.t i x * m.val ⟨x,h⟩ else 0
    have h : Y.RegOn V s := by
      intro x hx
      obtain ⟨W,hw,r,hr⟩ := m.property i x hx (hv hx)
      refine ⟨W ⊓ V,⟨hw,hx⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
      intro z hz
      rw [show s z = _ from dite_eq_left hz.2,hr z hz.1 hz.2]
      exact (Y.presheaf.germ_res_apply _ z hz r).symm
    obtain ⟨c,hc⟩ := glue V s h
    refine ⟨c,Subtype.ext (funext fun x => ?_)⟩
    change Y.germOs V x.val x.property c * D.s i x.val = m.val x
    rw [hc x.val x.property,show s x.val = _ from dite_eq_left x.property,mul_right_comm,
      D.unit i x.val (hv x.property),one_mul]

theorem line : IsLine (bundle D) := by
  intro x
  obtain ⟨i,hx⟩ := D.cover x
  let R := Y.ringCatSheaf.over (D.U i)
  let f := (SheafOfModules.overFunctor Y.ringCatSheaf (D.U i)).map (sectionMap D i)
  have : IsIso f := by
    let H := SheafOfModules.forget.{0} R ⋙ PresheafOfModules.toPresheaf R.obj
    have : ∀ V, IsIso ((H.map f).app V) := by
      intro V
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact on_open D i V.unop.left V.unop.hom.le
    have := NatIso.isIso_of_isIso_app (H.map f)
    exact isIso_of_reflects_iso f H
  exact ⟨D.U i,hx,⟨(asIso f).symm⟩⟩

attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk
def sec (i : Fin 3) : Γ(bundle D,⊤) := basic D i ⊤

theorem generator (x : Y) (i : Fin 3) (hx : x ∈ D.U i) :
    Generates (bundle D) (sec D i) x trivial := by
  apply top_unique
  intro m _
  apply Submodule.mem_span_singleton.mpr
  obtain ⟨W,hw,s,hs⟩ := (bundle D).presheaf.exists_germ_eq (x := x) m
  let V := W ⊓ D.U i
  have hv : x ∈ V := ⟨hw,hx⟩
  let j := homOfLE (show V ≤ W from inf_le_left)
  let k := homOfLE (show V ≤ ⊤ from le_top)
  obtain ⟨c,hc⟩ := (on_open D i V inf_le_right).2 ((bundle D).presheaf.map j.op s)
  refine ⟨Y.germOs V x hv c,?_⟩
  have h := PresheafOfModules.germ_smul (bundle D).val x V hv c
    ((bundle D).presheaf.map k.op (sec D i))
  unfold germ
  rw [← (bundle D).presheaf.germ_res_apply k x hv]
  refine h.symm.trans ?_
  exact (congrArg (fun a : sub D V => (bundle D).presheaf.germ V x hv a) hc).trans
    (((bundle D).presheaf.germ_res_apply j x hv s).trans hs)

def triple : Triple Y where
  L := bundle D
  line := line D
  s := sec D
  gen x := by
    obtain ⟨i,hx⟩ := D.cover x
    exact ⟨i,generator D x i hx⟩


open Scheme.Modules
open scoped FixedRank

theorem pull_iso (i : Fin 3) {T : Type} [Field T] (x : Y.pt T)
    (hx : x.support ∈ D.U i) : IsIso ((Scheme.Modules.pullback x.hom).map (sectionMap D i)) := by
  let U := D.U i
  have h : Set.range ⇑x.hom ⊆ Set.range ⇑U.ι := by
    rw [U.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint T)]
    exact hx
  let t := IsOpenImmersion.lift U.ι x.hom h
  have et : t ≫ U.ι = x.hom := IsOpenImmersion.lift_fac _ _ _
  rw [← et, ← NatIso.isIso_map_iff (pullbackComp t U.ι)]
  have hc : IsIso ((Scheme.Modules.pullback U.ι).map (sectionMap D i)) := by
    rw [← NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι)]
    let R := U.toScheme.ringCatSheaf
    let H := SheafOfModules.forget.{0} R ⋙ PresheafOfModules.toPresheaf R.obj
    have hRefl : H.ReflectsIsomorphisms := by
      unfold H
      infer_instance
    let f := (restrictFunctor U.ι).map (sectionMap D i)
    have : ∀ V, IsIso ((H.map f).app V) := by
      intro V
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact on_open D i (U.ι ''ᵁ V.unop)
        ((U.ι.image_mono le_top).trans (Scheme.Opens.ι_image_top U).le)
    have hIso := NatIso.isIso_of_isIso_app (H.map f)
    exact @isIso_of_reflects_iso _ _ _ _ _ _ f H hIso hRefl
  exact (Scheme.Modules.pullback t).map_isIso _

def mapFibre {L M : Y.Modules} (f : L ⟶ M) {T : Type} [Field T] (x : Sp T ⟶ Y) :
    FixedRank.Fibre L x →ₗ[T] FixedRank.Fibre M x where
  toFun := ((Scheme.Modules.pullback x).map f).app ⊤
  map_add' := map_add _
  map_smul' r s := Hom.app_smul _ (((Scheme.ΓSpecIso (.of T)).inv ≫
    (Sp T).presheaf.map (𝟙 ⊤).op) r) s

theorem map_value {L M : Y.Modules} (f : L ⟶ M) {T : Type} [Field T] (x : Sp T ⟶ Y)
    (s : Γ(L,⊤)) :
    mapFibre f x (FixedRank.value s x le_rfl) = FixedRank.value (f.app ⊤ s) x le_rfl := by
  have e := (pullbackPushforwardAdjunction x).unit_naturality f
  have he := congrArg (fun g => (Scheme.Modules.Hom.app g ⊤) s) e
  unfold FixedRank.value
  have left := ConcreteCategory.congr_hom ((pb x L).presheaf.map_id (Opposite.op ⊤))
    (FixedRank.pull x s)
  have right := ConcreteCategory.congr_hom ((pb x M).presheaf.map_id (Opposite.op ⊤))
    (FixedRank.pull x (f.app ⊤ s))
  exact (congrArg (mapFibre f x) left).trans (he.trans right.symm)

def fibreBasis (i : Fin 3) {T : Type} [Field T] (x : Y.pt T)
    (hx : x.support ∈ D.U i) : FixedRank.Fibre (bundle D) x.hom ≃ₗ[T] T := by
  have := pull_iso D i x hx
  let a := asIso ((Scheme.Modules.pullback x.hom).map (sectionMap D i))
  have h : Function.Bijective (mapFibre (sectionMap D i) x.hom) := by
    have h₁ : IsIso (a.hom.app ⊤) := by
      exact ⟨a.inv.app ⊤,by rw [← Hom.comp_app,Iso.hom_inv_id,Hom.id_app],
        by rw [← Hom.comp_app,Iso.inv_hom_id,Hom.id_app]⟩
    exact ConcreteCategory.bijective_of_isIso (a.hom.app ⊤)
  exact (LinearEquiv.ofBijective _ h).symm.trans (fibreUnit x.hom)

theorem basic_one (i : Fin 3) {T : Type} [Field T] (x : Y.pt T) (hx : x.support ∈ D.U i) :
    fibreBasis D i x hx (FixedRank.value (sec D i) x.hom le_rfl) = 1 := by
  have he : (sectionMap D i).app ⊤ (oneSection Y) = sec D i :=
    one_smul Γ(Y,⊤) (basic D i ⊤)
  rw [← he,← map_value]
  unfold fibreBasis
  rw [LinearEquiv.trans_apply]
  have cancel {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module T A] [Module T B]
      (f : A →ₗ[T] B) (h : Function.Bijective f) (a : A) :
      (LinearEquiv.ofBijective f h).symm (f a) = a :=
    (LinearEquiv.ofBijective f h).symm_apply_apply a
  erw [cancel]
  change Sp.global.symm (unitLin x.hom (FixedRank.value (oneSection Y) x.hom le_rfl)) = 1
  rw [show unitLin x.hom (FixedRank.value (oneSection Y) x.hom le_rfl) = 1 from value_unit x.hom,
    map_one]

theorem value_res {L : Y.Modules} {T : Type} [Field T] (x : Sp T ⟶ Y)
    {V : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(L,⊤)) :
    FixedRank.value (L.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s) x h =
      FixedRank.value s x le_rfl := by
  let k := homOfLE (show V ≤ ⊤ from le_top)
  let η := (pullbackPushforwardAdjunction x).unit.app L
  have e := ConcreteCategory.congr_hom (η.val.naturality k.op) s
  have eq : FixedRank.pull x (L.presheaf.map k.op s) =
      (pb x L).presheaf.map (homOfLE (show x ⁻¹ᵁ V ≤ ⊤ from le_top)).op (FixedRank.pull x s) := e
  unfold FixedRank.value
  rw [eq]
  exact (ConcreteCategory.congr_hom ((pb x L).presheaf.map_comp
    (homOfLE (show x ⁻¹ᵁ V ≤ ⊤ from le_top)).op (homOfLE h).op)
    (FixedRank.pull x s)).symm

theorem value_smul {L : Y.Modules} {T : Type} [Field T] (x : Sp T ⟶ Y)
    {V : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(L,V)) (c : Γ(Y,V)) :
    FixedRank.value (c • s) x h = Sp.global.symm (x.appLE V ⊤ h c) • FixedRank.value s x h := by
  have e : FixedRank.pull x (c • s) = x.app V c • FixedRank.pull x s :=
    Hom.app_smul ((pullbackPushforwardAdjunction x).unit.app L) c s
  unfold FixedRank.value
  rw [e]
  let b := x.appLE V ⊤ h c
  have hr : ((Scheme.ΓSpecIso (.of T)).inv ≫ (Sp T).presheaf.map
      (𝟙 (Opposite.op ⊤))) (Sp.global.symm b) = b := by
    rw [CategoryTheory.Functor.map_id,Category.comp_id]
    exact Sp.global.apply_symm_apply b
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun a : Γ(Sp T,⊤) => a •
    (pb x L).presheaf.map (homOfLE h).op (FixedRank.pull x s)) hr.symm

theorem evaluate (i j : Fin 3) {T : Type} [Field T] (x : Y.pt T) (hx : x.support ∈ D.U i)
    (V : Y.Opens) (h : ⊤ ≤ x.hom ⁻¹ᵁ V) (c : Γ(Y,V))
    (he : ∀ z (hz : z ∈ V), Y.germOs V z hz c * D.s i z = D.s j z) :
    fibreBasis D i x hx (FixedRank.value (sec D j) x.hom le_rfl) =
      Sp.global.symm (x.hom.appLE V ⊤ h c) := by
  let f := homOfLE (show V ≤ ⊤ from le_top)
  have e : (bundle D).presheaf.map f.op (sec D j) =
      c • (bundle D).presheaf.map f.op (sec D i) :=
    Subtype.ext (funext fun z => (he z.val z.property).symm)
  erw [← value_res x.hom h (sec D j),e,value_smul,
    value_res x.hom h (sec D i),_root_.map_smul,basic_one,smul_eq_mul,mul_one]


end Frames

section Oone
omit [NumberField K] [NumberField F]
open scoped Classical
theorem germ_ratio_mul (x : P) (a i l : I) (ha : x ∈ chart a) (hi : x ∈ chart i) :
    P.germOs (chart a) x ha (ratio a i) * P.germOs (chart i) x hi (ratio i l) =
      P.germOs (chart a) x ha (ratio a l) := by
  have h : meet a i = chart a ⊓ chart i := Proj.basicOpen_mul 𝒜 _ _
  have h₁ : meet a i ≤ chart a := h.le.trans inf_le_left
  have h₂ : meet a i ≤ chart i := h.le.trans inf_le_right
  have hm : x ∈ meet a i := h.symm ▸ (show x ∈ chart a ⊓ chart i from ⟨ha,hi⟩)
  have he := congrArg (P.germOs (meet a i) x hm) (ratio_mul a i l h₁ h₂)
  rw [map_mul] at he
  exact (congrArg₂ (· * ·)
    (P.presheaf.germ_res_apply (homOfLE h₁) x hm (ratio a i))
    (P.presheaf.germ_res_apply (homOfLE h₂) x hm (ratio i l))).symm.trans
      (he.trans (P.presheaf.germ_res_apply (homOfLE h₁) x hm (ratio a l)))

def localCoeff (i l : I) : Γ(Space K,U K i) := (j K).app (chart i) (ratio i l)
def atRatio (i l : I) (x : Space K) (hx : x ∈ U K i) :=
  (Space K).germOs (U K i) x hx (localCoeff K i l)
theorem ratio_trans (a i l : I) (x : Space K) (ha : x ∈ U K a) (hi : x ∈ U K i) :
    atRatio K a i x ha * atRatio K i l x hi = atRatio K a l x ha := by
  have eq (m n : I) (h : x ∈ U K m) : atRatio K m n x h =
      (j K).mapOs x (P.germOs (chart m) (j K x) h (ratio m n)) :=
    ((j K).germ_stalkMap_apply (chart m) x h (ratio m n)).symm
  rw [eq,eq,eq,← map_mul]
  exact congrArg ((j K).mapOs x) (germ_ratio_mul (j K x) a i l ha hi)

theorem diagonal (i : I) (x : Space K) (hi : x ∈ U K i) : atRatio K i i x hi = 1 := by
  unfold atRatio localCoeff
  rw [ratio_self]
  exact (congrArg ((Space K).germOs (U K i) x hi) (map_one ((j K).app (chart i)).hom)).trans
    (map_one _)

def chooseChart (x : Space K) := (covers (j K x)).choose
theorem chosen (x : Space K) : x ∈ U K (chooseChart K x) := (covers (j K x)).choose_spec
def coordinates : Frames.Data (Space K) where
  U := U K
  cover x := covers (j K x)
  s i x := atRatio K (chooseChart K x) i x (chosen K x)
  t i x := if hx : x ∈ U K i then atRatio K i (chooseChart K x) x hx else 0
  unit i x hx := by
    rw [dite_eq_left hx,ratio_trans,diagonal]
  reg i l x hx := by
    refine ⟨U K i,hx,localCoeff K i l,?_⟩
    intro y hy
    rw [Pi.mul_apply,dite_eq_left hy,ratio_trans]
    rfl

def hyperplane := Frames.triple (coordinates K)

theorem coordinate_values (x : (Space K).pt F) (hx : x.support ∈ torus K) :
    [1,vector K x hx 1,vector K x hx 2] ∈ (hyperplane K).three.valueLists x := by
  have hi : x.support ∈ (coordinates K).U 0 := (in_torus K _).mp hx 0
  let e := Frames.fibreBasis (coordinates K) 0 x hi
  have h (l : I) : e (FixedRank.value ((hyperplane K).s l) x.hom le_rfl) =
      vector K x hx l := by
    have h0 : ⊤ ≤ x.hom ⁻¹ᵁ U K 0 := atChart K x hx 0
    refine (Frames.evaluate (coordinates K) 0 l x hi (U K 0) h0 (localCoeff K 0 l) ?_).trans ?_
    · intro y hy
      rw [mul_comm]
      exact ratio_trans K (chooseChart K y) 0 l y (chosen K y) hy
    · have w := Scheme.Hom.appLE_comp_appLE x.hom (j K) (chart 0) (U K 0) ⊤ le_rfl h0
      erw [Scheme.Hom.appLE_eq_app] at w
      exact congrArg (Scheme.ΓSpecIso (.of F)).hom.hom
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w) (ratio 0 l))
  refine ⟨e,?_⟩
  change _ = List.ofFn (n := 3) (fun l => e (FixedRank.value ((hyperplane K).s l) x.hom le_rfl))
  rw [show (fun l => e (FixedRank.value ((hyperplane K).s l) x.hom le_rfl)) =
    vector K x hx from funext h]
  simp only [List.ofFn_succ,List.ofFn_zero,first]
  rfl

end Oone

section Residual
omit [NumberField K]

def Lists (G : Generator (Space K)) (f : ∀ {T : Type} [Field T], T → T → List T) : Prop :=
  ∀ {T : Type} [Field T] [Algebra K T] (y : (Space K).pt T),
    (π K).pt y = Sp.pt (algebraMap K T) → ∀ hy : y.support ∈ torus K,
      f (vector K y hy 1) (vector K y hy 2) ∈ G.valueLists y

theorem realizes_iff (G : Generator (Space K)) (f : ∀ {T : Type} [Field T], T → T → List T)
    (a : K) (r : Recipe)
    (h : ∀ {T : Type} [Field T] (α u v : T), u ≠ 0 → v ≠ 0 →
      r.eval α [u,v,(u*v)⁻¹] = {f u v}) :
    G.Realizes (𝟙 (Space K)) (atlas K) a r ↔ Lists K G @f := by
  have idpt {T : Type} [Field T] (y : (Space K).pt T) : Scheme.Hom.pt (𝟙 (Space K)) y = y :=
    congrArg Scheme.pt.mk (Category.comp_id _)
  constructor
  · intro hh T _ _ y he hy
    have ht := hh y
    rw [idpt] at ht
    have hm := (ht he hy).2
    change r.eval _ (tuple K y) ⊆ _ at hm
    rw [tuple_eq K y hy,h _ _ _ (nowhere_zero K y hy 1) (nowhere_zero K y hy 2)] at hm
    exact hm (Set.mem_singleton _)
  · intro hh T _ _ y
    rw [idpt]
    intro he hy
    have ht : y.support ∈ torus K := hy
    change (r.eval _ (tuple K y)).Nonempty ∧ r.eval _ (tuple K y) ⊆ _
    rw [tuple_eq K y ht,h _ _ _ (nowhere_zero K y ht 1) (nowhere_zero K y ht 2)]
    exact ⟨Set.singleton_nonempty _,Set.singleton_subset_iff.mpr (hh y he ht)⟩

def kd : HeightCode := (Code.recipe (Plane.linear ++ [Plane.plus]),Code.recipe [Plane.mon []])
def ample : HeightCode := (Code.recipe Plane.linear,Code.recipe [Plane.mon []])

theorem list_iff {L M : (Space K).Modules} (A : Presentation L) (B : Presentation M) (a : K) :
    A.Realizes (𝟙 (Space K)) (atlas K) a kd ∧ B.Realizes (𝟙 (Space K)) (atlas K) a ample ↔
    (Lists K A.pos (fun u v => [1,u,v,1+u+v]) ∧ Lists K A.neg (fun _ _ => [1])) ∧
    (Lists K B.pos (fun u v => [1,u,v]) ∧ Lists K B.neg (fun _ _ => [1])) := by
  exact and_congr (and_congr
    (realizes_iff K _ _ _ _ fun α u v hu hv => (Plane.values α u v hu hv).2.1)
    (realizes_iff K _ _ _ _ fun α u v hu hv => (Plane.values α u v hu hv).2.2.2.1))
    (and_congr
    (realizes_iff K _ _ _ _ fun α u v hu hv => (Plane.values α u v hu hv).2.2.1)
    (realizes_iff K _ _ _ _ fun α u v hu hv => (Plane.values α u v hu hv).2.2.2.1))

def err := (hyperplane K).L
def errP := present (hyperplane K).three (Iso.refl (err K))
def logP (e : FixedRank.logCanonicalBundle (π K) (boundary K) ≅ err K) :=
  present (hyperplane K).four e

theorem line : IsLine (err K) := (hyperplane K).line

theorem three_values : Lists K (hyperplane K).three (fun u v => [1,u,v]) := by
  intro T _ _ y _ hy
  exact coordinate_values K y hy

theorem four_values : Lists K (hyperplane K).four (fun u v => [1,u,v,1+u+v]) := by
  intro T _ _ y he hy
  exact (hyperplane K).fourth y (three_values K y he hy)

theorem neg_values : Lists K (negative (Space K)) (fun _ _ => [1]) :=
  fun y _ _ => negative_value y

theorem ample_realizes (a : K) : (errP K).Realizes (𝟙 (Space K)) (atlas K) a ample := by
  refine ⟨?_,?_⟩
  · exact (realizes_iff K (hyperplane K).three (fun u v => [1,u,v]) a ample.1
      (fun α u v hu hv => (Plane.values α u v hu hv).2.2.1)).mpr (three_values K)
  · exact (realizes_iff K (negative (Space K)) (fun _ _ => [1]) a ample.2
      (fun α u v hu hv => (Plane.values α u v hu hv).2.2.2.1)).mpr (neg_values K)

theorem log_realizes (a : K) (e : FixedRank.logCanonicalBundle (π K) (boundary K) ≅ err K) :
    (logP K e).Realizes (𝟙 (Space K)) (atlas K) a kd :=
  ((list_iff K (logP K e) (errP K) a).mpr
    ⟨⟨four_values K,neg_values K⟩,three_values K,neg_values K⟩).1

structure Remaining where
  logIso : FixedRank.logCanonicalBundle (π K) (boundary K) ≅ err K

end Residual

section Dimension
omit [NumberField K]
open TopologicalSpace

theorem dim_U (a : I) : topologicalKrullDim ↥(U K a) = 2 := by
  obtain ⟨e,_⟩ := standard K a
  have hc : Nat.card (J a) = 2 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {i : I // ¬ i = a} = _
    rw [Fintype.card_subtype_compl (fun i => i = a),Fintype.card_subtype_eq]
    rfl
  refine (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans ?_
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (J a) K)) = 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_isField
      (Field.toIsField K),hc]
  norm_num

theorem restrict_length {T : Type} [TopologicalSpace T] (p : LTSeries (IrreducibleCloseds T))
    (W : Set T) (ho : IsOpen W) (x : T) (hx : x ∈ p.toFun 0) (hw : x ∈ W) :
    (p.length : WithBot ℕ∞) ≤ topologicalKrullDim W := by
  have h (i : Fin (p.length+1)) : x ∈ p.toFun i :=
    (show (p.toFun 0 : Set T) ⊆ p.toFun i from p.strictMono.monotone (Fin.zero_le i)) hx
  let q (i : Fin (p.length+1)) : IrreducibleCloseds W :=
    ⟨Subtype.val ⁻¹' (p.toFun i : Set T),
      (p.toFun i).isIrreducible.preimage ho.isOpenEmbedding_subtypeVal
        ⟨x,h i,⟨x,hw⟩,rfl⟩,(p.toFun i).isClosed.preimage continuous_subtype_val⟩
  have step (i : Fin p.length) : q i.castSucc < q i.succ := by
    have hs : p.toFun i.castSucc < p.toFun i.succ := p.step i
    have sub : (p.toFun i.castSucc : Set T) ⊆ p.toFun i.succ := hs.le
    refine lt_of_le_not_ge (show q i.castSucc ≤ q i.succ from fun _ ht => sub ht) ?_
    intro contra
    apply hs.not_ge
    intro y hy
    by_contra hn
    obtain ⟨z,hz,hzw,hz'⟩ := (p.toFun i.succ).isIrreducible.2 W
      (p.toFun i.castSucc : Set T)ᶜ ho (p.toFun i.castSucc).isClosed.isOpen_compl
      ⟨x,h _,hw⟩ ⟨y,hy,hn⟩
    exact hz' (show (⟨z,hzw⟩ : W) ∈ q i.castSucc from
      (show (q i.succ : Set W) ⊆ q i.castSucc from contra) hz)
  let l : LTSeries (IrreducibleCloseds W) := ⟨p.length,q,step⟩
  exact le_iSup (fun s : LTSeries (IrreducibleCloseds W) => (s.length : WithBot ℕ∞)) l

theorem dimension : topologicalKrullDim (Space K) = 2 := by
  refine le_antisymm ?_ ((dim_U K 0).symm.le.trans
    (U K 0).isOpen.isOpenEmbedding_subtypeVal.isInducing.topologicalKrullDim_le)
  apply iSup_le
  intro p
  obtain ⟨x,hx⟩ := (p.toFun 0).isIrreducible.1
  obtain ⟨i,hi⟩ := covers (j K x)
  exact (restrict_length p _ (U K i).isOpen x hx hi).trans (dim_U K i).le

end Dimension

namespace Powers
open CategoryTheory.MonoidalCategory
variable {Y : Scheme.{0}} {L M : Y.Modules}
abbrev rawTensor (L M : Y.Modules) := (presheaf L ⊗ presheaf M : PresheafOfModules.{0} _)
def raw (s : Γ(L,⊤)) (V : Y.Opens) := L.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s
def FreeOn (s : Γ(L,⊤)) (U : Y.Opens) : Prop :=
  ∀ V : Y.Opens, V ≤ U → Function.Bijective (fun c : Γ(Y,V) => c • raw s V)
abbrev site (Y : Scheme.{0}) := Opens.grothendieckTopology Y
def η (L M : Y.Modules) : (rawTensor L M).presheaf ⟶ (tensor L M).presheaf :=
  toSheafify (site Y) (rawTensor L M).presheaf
def mul {U : Y.Opens} (s : Γ(L,U)) (t : Γ(M,U)) : Γ(tensor L M,U) :=
  (η L M).app (Opposite.op U) (TensorProduct.tmul Γ(Y,U) s t)

theorem raw_res (s : Γ(L,⊤)) {U V : Y.Opens} (i : V ⟶ U) :
    L.presheaf.map i.op (raw s U) = raw s V :=
  (ConcreteCategory.congr_hom (L.presheaf.map_comp (homOfLE (show U ≤ ⊤ from le_top)).op i.op) s).symm

theorem raw_mul (s : Γ(L,⊤)) (t : Γ(M,⊤)) (U : Y.Opens) :
    raw (mul s t) U = mul (raw s U) (raw t U) :=
  (ConcreteCategory.congr_hom ((η L M).naturality (homOfLE (show U ≤ ⊤ from le_top)).op)
    (TensorProduct.tmul Γ(Y,⊤) s t)).symm

theorem smul_eta {V : Y.Opens} (a : Γ(Y,V))
    (u : TensorProduct Γ(Y,V) Γ(L,V) Γ(M,V)) :
    (η L M).app (Opposite.op V) (a • u) =
      a • (show Γ(tensor L M,V) from (η L M).app (Opposite.op V) u) := by
  let h := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
    (rawTensor L M)
  exact LinearMap.map_smul (h.app (Opposite.op V)).hom a u

theorem mul_smul {V : Y.Opens} (s : Γ(L,V)) (t : Γ(M,V)) (a b : Γ(Y,V)) :
    mul (a • s) (b • t) = (a*b) • mul s t := by
  unfold mul
  erw [TensorProduct.smul_tmul_smul a b s t,smul_eta]
  rfl

theorem bijective_pure {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (a : A) (b : B)
    (ha : Function.Bijective (fun c : R => c • a))
    (hb : Function.Bijective (fun c : R => c • b)) :
    Function.Bijective (fun c : R => c • TensorProduct.tmul R a b) := by
  let f := LinearEquiv.ofBijective ((LinearMap.id : R →ₗ[R] R).smulRight a) ha
  let g := LinearEquiv.ofBijective ((LinearMap.id : R →ₗ[R] R).smulRight b) hb
  let e := (TensorProduct.lid R R).symm.trans (TensorProduct.congr f g)
  have h (x : R) : e x = x • TensorProduct.tmul R a b := by
    change TensorProduct.tmul R ((1:R) • a) (x • b) = _
    rw [one_smul,TensorProduct.tmul_smul]
  rw [← funext h]
  exact e.bijective

theorem local_injective (s : Γ(L,⊤)) (t : Γ(M,⊤)) {U : Y.Opens}
    (hs : FreeOn s U) (ht : FreeOn t U) (V : Y.Opens) (hv : V ≤ U) :
    Function.Injective (fun c : Γ(Y,V) => c • raw (mul s t) V) := by
  intro a b he
  dsimp only at he
  rw [raw_mul] at he
  unfold mul at he
  erw [← smul_eta,← smul_eta] at he
  have h : Presheaf.IsLocallyInjective (site Y) (η L M) := by
    exact ((site Y).W_toSheafify (rawTensor L M).presheaf).isLocallyInjective
  have H := h.equalizerSieve_mem (X := Opposite.op V) _ _ he
  apply TopCat.Presheaf.section_ext Y.sheaf V
  intro x hx
  obtain ⟨W,i,hi,hx'⟩ := H x hx
  have hxw := i.le.trans hv
  let u := TensorProduct.tmul Γ(Y,V) (raw s V) (raw t V)
  have rel (c : Γ(Y,V)) :
      (rawTensor L M).presheaf.map i.op (c • u) =
      Y.presheaf.map i.op c • TensorProduct.tmul Γ(Y,W) (raw s W) (raw t W) := by
    have ee := (rawTensor L M).map_smul i.op c u
    rw [← raw_res s i,← raw_res t i]
    exact ee
  have H' := (rel a).symm.trans (Eq.trans hi (rel b))
  have E := (bijective_pure (raw s W) (raw t W) (hs W hxw) (ht W hxw)).1 H'
  exact (Y.presheaf.germ_res_apply i x hx' a).symm.trans
    ((congrArg (Y.germOs W x hx') E).trans (Y.presheaf.germ_res_apply i x hx' b))


theorem local_section (s : Γ(L,⊤)) (t : Γ(M,⊤)) {U : Y.Opens}
    (hs : FreeOn s U) (ht : FreeOn t U) (V : Y.Opens) (hv : V ≤ U)
    (z : Γ(tensor L M,V)) (x : ↥V) :
    ∃ W : Y.Opens, ∃ i : W ⟶ V, x.val ∈ W ∧ ∃ c : Γ(Y,W),
      c • raw (mul s t) W = (tensor L M).presheaf.map i.op z := by
  have h : Presheaf.IsLocallySurjective (site Y) (η L M) :=
    ((site Y).W_toSheafify (rawTensor L M).presheaf).isLocallySurjective
  obtain ⟨W,i,⟨u,hu⟩,hw⟩ := h.imageSieve_mem (U := V) z x.val x.property
  have hx := i.le.trans hv
  obtain ⟨c,hc⟩ := (bijective_pure (raw s W) (raw t W) (hs W hx) (ht W hx)).2 u
  refine ⟨W,i,hw,c,?_⟩
  rw [raw_mul]
  refine (smul_eta c (TensorProduct.tmul Γ(Y,W) (raw s W) (raw t W))).symm.trans ?_
  exact (congrArg (fun a : TensorProduct Γ(Y,W) Γ(L,W) Γ(M,W) =>
    (η L M).app (Opposite.op W) a) hc).trans hu

theorem combine (s : Γ(L,⊤)) (t : Γ(M,⊤)) {U : Y.Opens}
    (hs : FreeOn s U) (ht : FreeOn t U) : FreeOn (mul s t) U := by
  intro V hv
  refine ⟨local_injective s t hs ht V hv,?_⟩
  intro z
  choose W i hx c hc using local_section s t hs ht V hv z
  have hl : V ≤ iSup W := fun x h =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  have he (x : ↥V) {O : Y.Opens} (j : O ⟶ W x) :
      Y.presheaf.map j.op (c x) • raw (mul s t) O =
        (tensor L M).presheaf.map (j ≫ i x).op z := by
    rw [← raw_res (mul s t) j,← Scheme.Modules.map_smul,hc]
    exact (ConcreteCategory.congr_hom ((tensor L M).presheaf.map_comp (i x).op j.op) z).symm
  have hcomp : TopCat.Presheaf.IsCompatible Y.presheaf W c := by
    intro x y
    apply local_injective s t hs ht (W x ⊓ W y) (inf_le_left.trans ((i x).le.trans hv))
    exact (he x (homOfLE inf_le_left)).trans (he y (homOfLE inf_le_right)).symm
  obtain ⟨a',ha',_⟩ := Y.sheaf.existsUnique_gluing' W V i hl c hcomp
  let a : Γ(Y,V) := a'
  have ha (p : ↥V) : Y.presheaf.map (i p).op a = c p := ha' p
  refine ⟨a,?_⟩
  let Z : TopCat.Sheaf AddCommGrpCat Y :=
    ⟨(tensor L M).presheaf,(tensor L M).isSheaf⟩
  apply TopCat.Presheaf.section_ext Z V
  intro x h
  let p : ↥V := ⟨x,h⟩
  have eq : (tensor L M).presheaf.map (i p).op (a • raw (mul s t) V) =
      (tensor L M).presheaf.map (i p).op z := by
    rw [Scheme.Modules.map_smul,ha,raw_res,hc]
  exact ((tensor L M).presheaf.germ_res_apply (i p) x (hx p) _).symm.trans
    ((congrArg ((tensor L M).presheaf.germ (W p) x (hx p)) eq).trans
      ((tensor L M).presheaf.germ_res_apply (i p) x (hx p) _))

def tp (L : Y.Modules) : ℕ → Y.Modules
  | 0 => trivialLine Y
  | n+1 => tensor (tp L n) L

theorem tp_eq (L : Y.Modules) (n : ℕ) : tensorPow L n = tp L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold tensorPow at *
    erw [Function.iterate_succ_apply',ih]
    rfl

variable (Y)

def power (s : Γ(L,⊤)) : (n : ℕ) → Γ(tp L n,⊤)
  | 0 => oneSection Y
  | n+1 => mul (power s n) s

variable {Y}
theorem raw_one (V : Y.Opens) : raw (oneSection Y) V = (1 : Γ(Y,V)) :=
  PresheafOfModules.unit_map_one _ _

theorem power_free (s : Γ(L,⊤)) {U : Y.Opens} (h : FreeOn s U) (n : ℕ) :
    FreeOn (power Y s n) U := by
  induction n with
  | zero =>
    intro V _
    have e : (fun r : Γ(Y,V) => r • raw (power Y s 0) V) = (fun r : Γ(Y,V) => r) := by
      funext r
      change r * (show Γ(Y,V) from raw (oneSection Y) V) = r
      erw [raw_one,mul_one]
    rw [e]
    exact Function.bijective_id
  | succ n ih =>
    exact combine (power Y s n) s ih h

theorem scale_power (s t : Γ(L,⊤)) (V : Y.Opens) (c : Γ(Y,V))
    (he : raw s V = c • raw t V) (n : ℕ) :
    raw (power Y s n) V = c^n • raw (power Y t n) V := by
  induction n with
  | zero =>
    rw [pow_zero,one_smul]
    rfl
  | succ n ih =>
    change raw (mul (power Y s n) s) V = c^(n+1) • raw (mul (power Y t n) t) V
    rw [raw_mul,raw_mul,ih,he,mul_smul,pow_succ]

theorem monomial_section (a b c : Γ(L,⊤)) (V : Y.Opens) (x y : Γ(Y,V))
    (hb : raw b V = x • raw a V) (hc : raw c V = y • raw a V)
    (m n d : ℕ) (h : m+n ≤ d) :
    ∃ w : Γ(tp L d,⊤), raw w V = (x^m*y^n) • raw (power Y a d) V := by
  induction d generalizing m n with
  | zero =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    exact ⟨power Y a 0,by rw [hm,hn,pow_zero,pow_zero,one_mul,one_smul]⟩
  | succ d ih =>
    cases n with
    | succ n =>
      obtain ⟨w,hw⟩ := ih m n (by omega)
      refine ⟨mul w c,?_⟩
      change raw (mul w c) V = _ • raw (mul (power Y a d) a) V
      rw [raw_mul,raw_mul,hw,hc,mul_smul,pow_succ,mul_assoc]
      rfl
    | zero =>
      cases m with
      | zero => exact ⟨power Y a (d+1),by rw [pow_zero,pow_zero,one_mul,one_smul]⟩
      | succ m =>
        obtain ⟨w,hw⟩ := ih m 0 (by omega)
        refine ⟨mul w b,?_⟩
        change raw (mul w b) V = _ • raw (mul (power Y a d) a) V
        rw [raw_mul,raw_mul,hw,hb,mul_smul,pow_zero,mul_one,mul_one,pow_succ]
        rfl


def coeff {U : Y.Opens} {s : Γ(L,⊤)} (h : FreeOn s U) (w : Γ(L,⊤)) : Γ(Y,U) :=
  ((h U le_rfl).2 (raw w U)).choose

theorem coeff_spec {U : Y.Opens} {s : Γ(L,⊤)} (h : FreeOn s U) (w : Γ(L,⊤)) :
    coeff h w • raw s U = raw w U := ((h U le_rfl).2 _).choose_spec

theorem restrict_coeff {U V : Y.Opens} {s : Γ(L,⊤)} (h : FreeOn s U) (w : Γ(L,⊤))
    (i : V ⟶ U) : Y.presheaf.map i.op (coeff h w) • raw s V = raw w V := by
  rw [← raw_res s i,← Scheme.Modules.map_smul,coeff_spec,raw_res]

theorem compare {U V W : Y.Opens} {s t : Γ(L,⊤)} (h : FreeOn s U) (g : FreeOn t V)
    (w : Γ(L,⊤)) (i : W ⟶ U) (j : W ⟶ V) (c : Γ(Y,W)) (e : raw t W = c • raw s W) :
    Y.presheaf.map i.op (coeff h w) = Y.presheaf.map j.op (coeff g w) * c := by
  apply (h W i.le).1
  dsimp only
  rw [restrict_coeff,← smul_smul,← e,restrict_coeff]

theorem coeff_inj [AlgebraicGeometry.IsIntegral Y] {U : Y.Opens} {s : Γ(L,⊤)}
    (h : FreeOn s U) (hu : (U : Set Y).Nonempty)
    (hc : ∀ y : Y, ∃ (V : Y.Opens) (t : Γ(L,⊤)), y ∈ V ∧ FreeOn t V) :
    Function.Injective (coeff h) := by
  intro w w' he
  have e : raw w U = raw w' U := by rw [← coeff_spec h w,← coeff_spec h w',he]
  let Z : TopCat.Sheaf AddCommGrpCat Y := ⟨L.presheaf,L.isSheaf⟩
  apply TopCat.Presheaf.section_ext Z ⊤
  intro x _
  obtain ⟨V,t,hx,hg⟩ := hc x
  let i := homOfLE (show V ⊓ U ≤ V from inf_le_left)
  let j := homOfLE (show V ⊓ U ≤ U from inf_le_right)
  obtain ⟨z,hz,hz'⟩ := nonempty_preirreducible_inter V.isOpen U.isOpen ⟨x,hx⟩ hu
  have ec : coeff hg w = coeff hg w' := by
    apply @map_injective_of_isIntegral Y _ _ _ i ⟨⟨z,hz,hz'⟩⟩
    apply (hg (V ⊓ U) i.le).1
    dsimp only
    rw [restrict_coeff,restrict_coeff,← raw_res w j,← raw_res w' j,e]
  have ev : raw w V = raw w' V := by rw [← coeff_spec hg w,← coeff_spec hg w',ec]
  let k := homOfLE (show V ≤ ⊤ from le_top)
  exact (L.presheaf.germ_res_apply k x hx w).symm.trans
    ((congrArg (L.presheaf.germ V x hx) ev).trans (L.presheaf.germ_res_apply k x hx w'))

end Powers
namespace Degree
open Powers
omit [NumberField K] [NumberField F]

def read {Y : Scheme.{0}} {B : Type} [CommRing B] {V : Y.Opens}
    (p : Sp B ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y,V) →+* B :=
  Sp.global.symm.toRingHom.comp (p.appLE V ⊤ h).hom

theorem read_comp {Y Z : Scheme.{0}} {B : Type} [CommRing B] (p : Sp B ⟶ Y)
    (g : Y ⟶ Z) {V : Z.Opens} (h : ⊤ ≤ p ⁻¹ᵁ (g ⁻¹ᵁ V)) (s : Γ(Z,V)) :
    read p h (g.app V s) = read (p ≫ g) h s := by
  have w := Scheme.Hom.appLE_comp_appLE p g V (g ⁻¹ᵁ V) ⊤ le_rfl h
  rw [Scheme.Hom.appLE_eq_app] at w
  exact congrArg (Scheme.ΓSpecIso (.of B)).hom.hom
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w) s)

theorem read_base {Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    (r : A →+* B) {V : Y.Opens} (p : Sp A ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (h' : ⊤ ≤ (Sp.map r ≫ p) ⁻¹ᵁ V) (s : Γ(Y,V)) :
    read (Sp.map r ≫ p) h' s = r (read p h s) := by
  have e : (Sp.map r ≫ p).appLE V ⊤ h' = p.appLE V ⊤ h ≫ (Sp.map r).appTop := by
    have eq : (Sp.map r).appLE ⊤ ⊤ le_rfl = (Sp.map r).appTop :=
      (Sp.map r).appLE_eq_app
    rw [← eq]
    exact (Scheme.Hom.appLE_comp_appLE (Sp.map r) p V ⊤ ⊤ h le_rfl).symm
  have hh : (Sp.map r ≫ p).appLE V ⊤ h' ≫ (Scheme.ΓSpecIso (.of B)).hom =
      p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom r := by
    rw [e,Category.assoc]
    exact congrArg (fun g => p.appLE V ⊤ h ≫ g) (Scheme.ΓSpecIso_naturality _)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) s

theorem read_restrict {Y : Scheme.{0}} {B : Type} [CommRing B] {W V : Y.Opens}
    (p : Sp B ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ W) (i : W ⟶ V) (h' : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y,V)) :
    read p h (Y.presheaf.map i.op s) = read p h' s :=
  congrArg (Scheme.ΓSpecIso (.of B)).hom.hom
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (p.map_appLE h i.op)) s)

theorem all (i : I) : ⊤ ≤ position K i ⁻¹ᵁ U K i :=
  fun x _ => position_range K i ⟨x,rfl⟩

def asPoly (i : I) : Γ(Space K,U K i) →+* R K i := read (position K i) (all K i)

theorem injective_read {X Y : Scheme.{0}} (p : X ⟶ Y) [IsOpenImmersion p] (V : Y.Opens)
    (hv : Set.range ⇑p = (V : Set Y)) (h : ⊤ ≤ p ⁻¹ᵁ V) :
    Function.Injective ⇑(p.appLE V ⊤ h).hom := by
  have he : p ''ᵁ ⊤ = V := by
    apply SetLike.coe_injective
    change p '' Set.univ = _
    rw [Set.image_univ,hv]
  subst V
  have ee : p.appLE (p ''ᵁ ⊤) ⊤ h = (p.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom,Scheme.Hom.appLE]
    rfl
  rw [ee]
  exact (p.appIso ⊤).commRingCatIsoToRingEquiv.injective

theorem asPoly_inj (i : I) : Function.Injective (asPoly K i) := by
  have := open_position K i
  exact Sp.global.symm.injective.comp
    (injective_read (position K i) (U K i) (image_position K i) (all K i))

theorem asPoly_ratio (a l : I) : asPoly K a (localCoeff K a l) = vars K a l := by
  unfold asPoly localCoeff
  refine (read_comp (position K a) (j K) (all K a) (ratio a l)).trans ?_
  generalize_proofs hp
  revert hp
  rw [j,position,prod.lift_snd]
  intro h
  have hi : ⊤ ≤ inclA a ⁻¹ᵁ chart a := fun y _ => ((isoA a).inv y).property
  rw [read_base (variableMap K a) (inclA a) hi,← vars_frac]
  apply congrArg (variableMap K a)
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (appA a hi)) (fraction a l)
  exact (congrArg Sp.global.symm e).trans (Sp.global.symm_apply_apply _)

def basec (k : K) : Γ(Space K,⊤) := (π K).appTop (Sp.global k)

theorem asPoly_constant (a : I) (k : K) :
    asPoly K a ((Space K).presheaf.map (homOfLE (show U K a ≤ ⊤ from le_top)).op (basec K k)) =
      C k := by
  unfold asPoly
  rw [read_restrict (position K a) (all K a) _ le_rfl]
  have he : (π K).appTop ≫ (position K a).appTop ≫ (Scheme.ΓSpecIso (.of (R K a))).hom =
      (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom C := by
    rw [← Category.assoc,← Scheme.Hom.comp_appTop,π,position,prod.lift_fst]
    exact Scheme.ΓSpecIso_naturality _
  have hr := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) (Sp.global k)
  unfold read
  have e : (position K a).appLE ⊤ ⊤ le_rfl = (position K a).appTop :=
    (position K a).appLE_eq_app
  rw [e]
  exact hr.trans (congrArg C (Sp.global.symm_apply_apply k))

abbrev sec (i : I) : Γ(err K,⊤) := (hyperplane K).s i

theorem free (a : I) : FreeOn (sec K a) (U K a) :=
  Frames.on_open (coordinates K) a

theorem local_scale (a l : I) {V : (Space K).Opens} (i : V ⟶ U K a) :
    raw (sec K l) V = (Space K).presheaf.map i.op (localCoeff K a l) • raw (sec K a) V := by
  apply Subtype.ext
  funext x
  change atRatio K (chooseChart K x.val) l x.val (chosen K x.val) =
    (Space K).germOs V x.val x.property ((Space K).presheaf.map i.op (localCoeff K a l)) *
      atRatio K (chooseChart K x.val) a x.val (chosen K x.val)
  rw [show (Space K).germOs V x.val x.property ((Space K).presheaf.map i.op (localCoeff K a l)) =
      atRatio K a l x.val (i.le x.property) from
      (Space K).presheaf.germ_res_apply i x.val x.property (localCoeff K a l),mul_comm,ratio_trans]

abbrev basis (a : I) (n : ℕ) := power (Space K) (sec K a) n
theorem isBasis (a : I) (n : ℕ) : FreeOn (basis K a n) (U K a) := power_free _ (free K a) n
abbrev sections (n : ℕ) := Γ(tp (err K) n,⊤)
local instance sectMod (n : ℕ) : Module K (sections K n) := globals (π K) (tp (err K) n)

def poly (a : I) (n : ℕ) : sections K n →ₗ[K] R K a where
  toFun w := asPoly K a (Powers.coeff (isBasis K a n) w)
  map_add' w w' := by
    rw [← map_add]
    apply congrArg (asPoly K a)
    apply (isBasis K a n _ le_rfl).1
    dsimp only
    rw [add_smul,coeff_spec,coeff_spec,coeff_spec]
    exact map_add _ _ _
  map_smul' r w := by
    change asPoly K a (Powers.coeff (isBasis K a n) (basec K r • w)) =
      r • asPoly K a (Powers.coeff (isBasis K a n) w)
    rw [Algebra.smul_def]
    change _ = C r * _
    rw [← asPoly_constant K a r,← map_mul]
    apply congrArg (asPoly K a)
    apply (isBasis K a n _ le_rfl).1
    dsimp only
    rw [coeff_spec,← smul_smul,coeff_spec]
    exact Scheme.Modules.map_smul _ _ _ _

theorem faithful (a : I) (n : ℕ) : Function.Injective (poly K a n) := by
  have := integral K
  obtain ⟨y,hy⟩ := all_intersect K
  apply (asPoly_inj K a).comp
  apply Powers.coeff_inj (isBasis K a n) ⟨y,hy a⟩
  intro x
  obtain ⟨i,hi⟩ := covers (j K x)
  exact ⟨U K i,basis K i n,hi,isBasis K i n⟩

theorem transfer {T : Type} [CommRing T] (a : I) (x : Sp T ⟶ Space K)
    (hx : ⊤ ≤ x ⁻¹ᵁ U K a) :
    ∃ r : R K a →+* T, ∀ c : Γ(Space K,U K a), read x hx c = r (asPoly K a c) := by
  obtain ⟨g,hg⟩ := position_lift K a x (by rintro _ ⟨y,rfl⟩; exact hx (show y ∈ ⊤ from trivial))
  have h : Sp.map (Sp.pre g) ≫ position K a = x := by
    rw [show Sp.map (Sp.pre g) = g from Spec.map_preimage g,hg]
  refine ⟨Sp.pre g,?_⟩
  clear hg
  subst x
  intro s
  exact read_base (Sp.pre g) (position K a) (all K a) hx s

theorem overlap {T : Type} [Field T] (x : (Space K).pt T) (hx : x.support ∈ torus K)
    (n : ℕ) (w : sections K n) :
    ∃ (f : R K 0 →+* T) (g : R K 1 →+* T),
      (∀ i : I, f (vars K 0 i) = vector K x hx i) ∧
      (∀ k, f (C k) = read x.hom le_rfl (basec K k)) ∧
      (∀ k, f (C k) = g (C k)) ∧
      (∀ i : I, f (vars K 0 1) * g (vars K 1 i) = f (vars K 0 i)) ∧
      f (poly K 0 n w) = g (poly K 1 n w) * f (vars K 0 1)^n := by
  have h (a : I) : ⊤ ≤ x.hom ⁻¹ᵁ U K a := atChart K x hx a
  obtain ⟨f,hf⟩ := transfer K 0 x.hom (h 0)
  obtain ⟨g,hg⟩ := transfer K 1 x.hom (h 1)
  have e (i : I) : f (vars K 0 i) = vector K x hx i := by
    rw [← asPoly_ratio,← hf]
    exact read_comp x.hom (j K) (h 0) (ratio 0 i)
  refine ⟨f,g,e,?_,?_,?_,?_⟩
  · intro k
    rw [← asPoly_constant K 0,← hf,read_restrict x.hom (h 0) _ le_rfl]
  · intro k
    rw [← asPoly_constant K 0,← asPoly_constant K 1,← hf,← hg,
      read_restrict x.hom (h 0) _ le_rfl,read_restrict x.hom (h 1) _ le_rfl]
  · intro i
    have hi : g (vars K 1 i) = get (x.hom ≫ j K) (atChart K x hx 1) (ratio 1 i) := by
      rw [← asPoly_ratio,← hg]
      exact read_comp x.hom (j K) (h 1) (ratio 1 i)
    rw [e,hi,e]
    exact get_mul _ _ _ _ _ _
  · let W := U K 0 ⊓ U K 1
    let i := homOfLE (show W ≤ U K 0 from inf_le_left)
    let j' := homOfLE (show W ≤ U K 1 from inf_le_right)
    have hw : ⊤ ≤ x.hom ⁻¹ᵁ W := fun _ hy => ⟨h 0 hy,h 1 hy⟩
    have he := Powers.compare (isBasis K 0 n) (isBasis K 1 n) w i j' _
      (scale_power _ _ W _ (local_scale K 0 1 i) n)
    have eq := congrArg (read x.hom hw) he
    rw [map_mul,map_pow,read_restrict _ _ i (h 0),read_restrict _ _ j' (h 1),
      read_restrict _ _ i (h 0),hf,hg,hf,asPoly_ratio] at eq
    exact eq

abbrev u : J 0 := ⟨1,by decide⟩
abbrev v : J 0 := ⟨2,by decide⟩

theorem generic (n : ℕ) (w : sections K n) :
    ∃ (T : Type) (_ : Field T) (f : R K 0 →+* T) (g : R K 1 →+* T),
      Function.Injective f ∧
      (∀ k, f (C k) = g (C k)) ∧
      (∀ i : I, f (X u) * g (vars K 1 i) = f (vars K 0 i)) ∧
      f (poly K 0 n w) = g (poly K 1 n w) * f (X u)^n := by
  let T := FractionRing (R K 0)
  let r := algebraMap (R K 0) T
  let : Algebra K T := (r.comp C).toAlgebra
  have hr : Function.Injective r := IsFractionRing.injective _ _
  have hn (i : I) : r (vars K 0 i) ≠ 0 := by
    rw [map_ne_zero_iff r hr]
    unfold vars
    split
    · exact X_ne_zero _
    · exact one_ne_zero
  obtain ⟨x,hx,hy,he⟩ := lift_vector K (r ∘ vars K 0) (by simp [vars]) hn
  obtain ⟨f,g,hf,hk,hc,hv,hw⟩ := overlap K x hy n w
  have ef : f = r := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro k
      have e : x.hom ≫ π K = Sp.map (algebraMap K T) := congrArg Scheme.pt.hom hx
      have eh : (π K).appTop ≫ x.hom.appTop ≫ (Scheme.ΓSpecIso (.of T)).hom =
          (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K T) := by
        rw [← Category.assoc,← Scheme.Hom.comp_appTop,e]
        exact Scheme.ΓSpecIso_naturality _
      have hz := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eh) (Sp.global k)
      change f (C k) = algebraMap K T k
      rw [hk]
      unfold read
      have et : x.hom.appLE ⊤ ⊤ le_rfl = x.hom.appTop := x.hom.appLE_eq_app
      rw [et]
      exact hz.trans (congrArg (algebraMap K T) (Sp.global.symm_apply_apply k))
    · intro i
      have hh := hf i
      rw [he] at hh
      simpa [vars,i.property] using hh
  subst f
  exact ⟨T,_,r,g,hr,hc,hv,hw⟩

theorem clear_degree {T : Type} [Field T] (f : R K 0 →+* T) (g : R K 1 →+* T)
    (hc : ∀ k, f (C k) = g (C k))
    (hv : ∀ i : I, f (X u) * g (vars K 1 i) = f (vars K 0 i)) (q : R K 1) :
    ∃ (d : ℕ) (p : R K 0), p.totalDegree ≤ d ∧ f p = g q * f (X u)^d := by
  induction q using MvPolynomial.induction_on with
  | C k => exact ⟨0,C k,by simp,by simp [hc]⟩
  | add p q hp hq =>
    obtain ⟨a,A,ha,hA⟩ := hp
    obtain ⟨b,B,hb,hB⟩ := hq
    refine ⟨a+b,A * X u^b + B * X u^a,?_,?_⟩
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_X_pow]
        omega
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_X_pow]
        omega
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,hA,hB,map_add,pow_add]
      ring
  | mul_X p i hp =>
    obtain ⟨a,A,ha,hA⟩ := hp
    refine ⟨a+1,A * vars K 0 i,?_,?_⟩
    · apply (totalDegree_mul _ _).trans
      apply Nat.add_le_add ha
      unfold vars
      split <;> simp
    · have hi : vars K 1 i = X i := by simp [vars,i.property]
      rw [map_mul,hA,← hv i,hi,map_mul,pow_succ]
      ring

theorem bound (n : ℕ) (w : sections K n) : (poly K 0 n w).totalDegree ≤ n := by
  obtain ⟨T,_,f,g,hf,hc,hv,hw⟩ := generic K n w
  obtain ⟨d,p,hp,he⟩ := clear_degree K f g hc hv (poly K 1 n w)
  have h : poly K 0 n w * X u^d = p * X u^n := by
    apply hf
    rw [map_mul,map_mul,map_pow,map_pow,hw,he]
    ring
  by_cases hz : poly K 0 n w = 0
  · simp [hz]
  have hd : (p * X u^n).totalDegree ≤ p.totalDegree + (X u^n : R K 0).totalDegree := totalDegree_mul _ _
  rw [← h,totalDegree_mul_of_isDomain hz (pow_ne_zero _ (X_ne_zero _)),
    totalDegree_X_pow,totalDegree_X_pow] at hd
  omega

theorem finite (n : ℕ) : Module.Finite K (sections K n) := by
  let h := (poly K 0 n).codRestrict (restrictTotalDegree (J 0) K n)
    (fun w => (mem_restrictTotalDegree _ _ _).mpr (bound K n w))
  apply Module.Finite.of_injective h
  exact fun _ _ he => faithful K 0 n (congrArg Subtype.val he)
abbrev pairs (m : ℕ) := Fin (m+1) × Fin (m+1)

def powers {m : ℕ} (p : pairs m) : J 0 →₀ ℕ :=
  Finsupp.single u p.1.val + Finsupp.single v p.2.val

theorem powers_inj (m : ℕ) : Function.Injective (powers (m := m)) := by
  intro x y he
  have hu := DFunLike.congr_fun he u
  have hv := DFunLike.congr_fun he v
  have hne : u ≠ v := by decide
  apply Prod.ext <;> apply Fin.ext
  · simpa [powers,Finsupp.single_apply,hne,hne.symm] using hu
  · simpa [powers,Finsupp.single_apply,hne,hne.symm] using hv

theorem section_mono (m : ℕ) (p : pairs m) :
    ∃ w : sections K (2*m), poly K 0 (2*m) w = basisMonomials (J 0) K (powers p) := by
  have he (l : I) : raw (sec K l) (U K 0) = localCoeff K 0 l • raw (sec K 0) (U K 0) := by
    have t := local_scale K 0 l (𝟙 (U K 0))
    erw [(Space K).presheaf.map_id] at t
    exact t
  obtain ⟨w,hw⟩ := monomial_section _ _ _ _ _ _ (he 1) (he 2) p.1.val p.2.val (2*m) (by omega)
  refine ⟨w,?_⟩
  have h : Powers.coeff (isBasis K 0 (2*m)) w =
      localCoeff K 0 1 ^ p.1.val * localCoeff K 0 2 ^ p.2.val := by
    apply (isBasis K 0 (2*m) _ le_rfl).1
    exact (coeff_spec _ _).trans hw
  change asPoly K 0 (Powers.coeff _ w) = monomial (powers p) 1
  rw [h,map_mul,map_pow,map_pow,asPoly_ratio,asPoly_ratio,powers,monomial_add_single,
    ← X_pow_eq_monomial]
  rfl

theorem lower (m : ℕ) : (m+1)*(m+1) ≤ dimensionOfSections (π K) (tensorPow (err K) (2*m)) := by
  rw [tp_eq]
  have := finite K (2*m)
  choose w hw using section_mono K m
  have hi : LinearIndependent K w := by
    apply LinearIndependent.of_comp (poly K 0 (2*m))
    rw [show poly K 0 (2*m) ∘ w = basisMonomials (J 0) K ∘ powers from funext hw]
    exact (basisMonomials (J 0) K).linearIndependent.comp _ (powers_inj m)
  have e := hi.fintype_card_le_finrank
  rw [Fintype.card_prod,Fintype.card_fin] at e
  exact e

theorem big : Big (π K) (err K) := by
  refine ⟨2,by simpa using dimension K,4,Filter.frequently_atTop.mpr ?_⟩
  intro m
  refine ⟨2*m,by omega,?_⟩
  exact (show (2*m)^2 ≤ 4 * ((m+1)*(m+1)) by nlinarith).trans
    (Nat.mul_le_mul_left _ (lower K m))

end Degree


def materialize (w : Remaining K) : Problem where
  K := K
  X := Space K
  π := π K
  proper := proper K
  smooth := smooth K
  integral := integral K
  D := boundary K
  nc := normal_crossings K
  err := err K
  line := line K
  big := Degree.big K
  Y := Space K
  f := 𝟙 _
  integralY := integral K
  projective := projective K
  patches := [atlas K]
  iso_over := fun p _ => id_over K p.U
  nonempty := ⟨atlas K,List.mem_singleton_self _,populated K⟩
  hKD := logP K w.logIso
  hA := errP K
  contact := contact K
  b := 1
  ε := 1 / 960
  degree_pos := le_rfl
  eps_pos := by norm_num

theorem assemble (w : Remaining K) (a : K) (ha : Plane.query.1.1.Represents a) :
    (materialize K w).Encoded a Plane.query := by
  have hk := log_realizes K a w.logIso
  have he := ample_realizes K a
  exact ⟨ha,Plane.parameters.1,Plane.parameters.2.1,
    List.Forall₂.cons ⟨exact_chart K a,hk,he,exact_contact K a⟩ List.Forall₂.nil⟩

section Descent
abbrev ground := ↥(⊥ : IntermediateField K (AlgebraicClosure K))

omit [NumberField K] in
def basePoint {T : Type} [Field T] [Algebra K T] (x : (Space K).pt K)
    (h : (π K).pt x = Sp.pt (RingHom.id K)) : Pt (π K) T := by
  refine ⟨spMap (algebraMap K T) ≫ x.hom,?_⟩
  have e : x.hom ≫ π K = 𝟙 (Sp K) :=
    (congrArg Scheme.pt.hom h).trans (Spec.map_id _)
  rw [Category.assoc,e,Category.comp_id]

omit [NumberField K] in
theorem base_support {T : Type} [Field T] [Algebra K T] (x : (Space K).pt K)
    (h : (π K).pt x = Sp.pt (RingHom.id K)) :
    supp (basePoint K (T := T) x h).val = x.support := by
  exact congrArg x.hom.base (Subsingleton.elim _ _)

def definedOver (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)) :
    FieldOfDefinition (basePoint K x h) where
  F := ⊥
  num := NumberField.of_module_finite K (ground K)
  finite := inferInstance
  desc := basePoint K x h
  extends_eq := by
    change spMap _ ≫ spMap _ ≫ x.hom = spMap _ ≫ x.hom
    unfold spMap
    rw [← Category.assoc,← Spec.map_comp]
    rfl
  minimal := fun _ _ _ => bot_le

attribute [local instance] FieldOfDefinition.num

theorem definition_cost (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)) :
    let F₀ := definedOver K x h
    Module.finrank K F₀.F = 1 ∧ normalizedLogDiscriminant F₀.F = normalizedLogDiscriminant K := by
  refine ⟨IntermediateField.finrank_bot,?_⟩
  let e : (definedOver K x h).F ≃ₐ[ℚ] K :=
    (IntermediateField.botEquiv K (AlgebraicClosure K)).toRingEquiv.toRatAlgEquiv
  unfold normalizedLogDiscriminant
  rw [NumberField.discr_eq_discr_of_algEquiv _ e,e.toLinearEquiv.finrank_eq]

def cost (w : Remaining K) (C : ℤ) (x : (Space K).pt K)
    (h : (π K).pt x = Sp.pt (RingHom.id K)) : Prop :=
  let y : (Space K).pt (AlgebraicClosure K) := ⟨(basePoint K x h).val⟩
  let F₀ := definedOver K x h
  (logP K w.logIso).height y ≤ (contact K).count ⟨F₀.desc.val⟩ + normalizedLogDiscriminant K +
    (1 / 960 : ℝ) * (errP K).height y + C

theorem answer (w : Remaining K) (a : K) (e : Cut) (C : ℤ)
    (hs : (materialize K w).Solved a e C) :
    e.1 = 0 ∧ ((atlas K).outside a e.2 : Set (Space K)).Nonempty ∧
    ∀ (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)),
      x.support ∈ (atlas K).outside a e.2 → x.support ∉ (boundary K).support → cost K w C x h := by
  obtain ⟨p,hp,_,hne,hc⟩ := hs
  change [atlas K][e.1]? = some p at hp
  rw [List.getElem?_singleton] at hp
  split at hp
  · rename_i he
    obtain rfl := Option.some.inj hp
    refine ⟨he,Set.nonempty_iff_ne_empty.mpr ?_,?_⟩
    · intro hem
      apply hne
      change ((atlas K).outside a e.2 : Set (Space K))ᶜ = _
      rw [hem,Set.compl_empty]
      rfl
    intro x h hx hd
    let z' : AlgPt (π K) := basePoint K x h
    let F₀ := definedOver K x h
    obtain ⟨hF,hD⟩ := definition_cost K x h
    have ht : supp z'.val = x.support := base_support K x h
    have hx' : supp z'.val ∉ (materialize K w).exception a (atlas K) e.2 := by
      rw [ht]
      exact fun hh => hh hx
    have hd' : supp z'.val ∉ (boundary K).support := ht ▸ hd
    have hh := (hc z' hx' hd' F₀ hF.le).2 ⟨z'.val⟩ (Category.comp_id _)
    change (logP K w.logIso).height ⟨z'.val⟩ ≤ (contact K).count ⟨F₀.desc.val⟩ +
      normalizedLogDiscriminant F₀.F + ((1 / 960 : ℚ) : ℝ) * (errP K).height ⟨z'.val⟩ + C at hh
    rw [show normalizedLogDiscriminant F₀.F = _ from hD] at hh
    push_cast at hh
    exact hh
  · contradiction

end Descent

attribute [local instance] FieldOfDefinition.num

theorem consequence (w : Remaining K) (a : K) (v : FinPlace K)
    (hv : 1 < v.valuation K (a / (1-a))) (hd : Module.finrank ℚ K = 2)
    (hD : NumberField.discr K = -7) (e : Cut) (C : ℤ) (hp : 0 < C)
    (hs : (materialize K w).Solved a e C) :
    e.1 = 0 ∧ ∃ (d : ℕ) (H : Bi K) (b : ℕ), Clears K (e.2.val a 3) d H ∧ H ≠ 0 ∧
      (∀ j < H.leadingCoeff.natDegree, v.valuation K (H.leadingCoeff.coeff j /
        H.leadingCoeff.leadingCoeff) < v.valuation K (a / (1-a)) ^ b) ∧
      let N := H.natDegree + 2
      ∀ n > limitN b N C.toNat, ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧
        ∃ (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)),
          x.support ∈ (atlas K).outside a e.2 ∧ x.support ∉ (boundary K).support ∧
          (embedding K).HasCoordinates x ![1,-((a / (1-a))^n),(4:K)⁻¹ ^ n * i] ∧
          cost K w C x h ∧
          let y : (Space K).pt (AlgebraicClosure K) := ⟨(basePoint K x h).val⟩
          let F₀ := definedOver K x h
          ¬ ((contact K).count ⟨F₀.desc.val⟩ + (n:ℝ)/60 <
                (logP K w.logIso).height y + Real.log N ∧
            (errP K).height y ≤ 4 * (n:ℝ) + Real.log N) := by
  obtain ⟨he,ho,hc⟩ := answer K w a e C hs
  obtain ⟨d,H,b,hH,hne,hb,go⟩ := escape K a _ (v.valuation K) hv e.2 ho
  refine ⟨he,d,H,b,hH,hne,hb,?_⟩
  intro N n hn
  dsimp only [N] at hn ⊢
  obtain ⟨hn',_,_,hpay⟩ := paid (N := H.natDegree+2) (by omega) hn
  obtain ⟨i,hi,hi',x,h,hx,hg,hu⟩ := go n hn'
  have hcost := hc x h hx hg
  refine ⟨i,hi,hi',x,h,hx,hg,hu,hcost,?_⟩
  dsimp only [cost] at hcost ⊢
  rintro ⟨h₁,h₂⟩
  have hdisc : normalizedLogDiscriminant K ≤ 7 := by
    unfold normalizedLogDiscriminant
    rw [hd,hD]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 7 by norm_num)]
  have heq : (C.toNat:ℝ) = C := by exact_mod_cast Int.toNat_of_nonneg hp.le
  rw [heq] at hpay
  linarith only [h₁,h₂,hdisc,hpay,hcost]

section Target
open Row31
omit [NumberField K]

theorem unit_root_ratio (a : ℂ) (ha : a^2 - a + 2 = 0) : ‖a / (1-a)‖ = 1 := by
  have hr := congrArg Complex.re ha
  have hi := congrArg Complex.im ha
  norm_num [pow_two] at hr hi
  have him : a.im ≠ 0 := by
    intro h
    rw [h] at hr
    nlinarith [sq_nonneg (2*a.re-1)]
  have h : 2 * a.re - 1 = 0 :=
    (mul_eq_zero.mp (show (2*a.re-1)*a.im = 0 by linarith)).resolve_right him
  have hc : 1-a = (starRingEnd ℂ) a := by
    apply Complex.ext
    · simp; linarith
    · simp
  rw [norm_div,hc,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr ?_)]
  intro he
  rw [he] at him
  exact him rfl

theorem target (w : InfinitePlace K) (a : K) (ha : a^2 - a + 2 = 0)
    {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hn : 59 ≤ n) :
    let Z := -((a / (1-a))^n)
    let t := (4:K)⁻¹ ^ n * i
    w Z = 1 ∧ 1 + Z + t ≠ 0 ∧
    (w (1 + Z) * (5/4:ℝ)^n ≤ 1 →
      (n:ℝ)/60 < Real.log (w (Z / (1 + Z + t))) / 2) := by
  intro Z t
  have hz : w Z = 1 := by
    rw [← w.norm_embedding_eq]
    unfold Z
    rw [map_neg,map_pow,map_div₀,map_sub,map_one,norm_neg,norm_pow,
      unit_root_ratio (w.embedding a),one_pow]
    simpa [map_ofNat] using congrArg w.embedding ha
  have ht : w t = (4:ℝ)⁻¹ ^ n * i := by
    rw [← w.norm_embedding_eq]
    simp [t,map_ofNat]
  have hg : 1 + Z + t ≠ 0 := by
    intro he
    have h' : Z = -(1+t) := by linear_combination he
    have ha' : (1:ℝ) + (4:ℝ)⁻¹ ^ n * i = 1 := by
      rw [h',← w.norm_embedding_eq,map_neg,map_add,map_one,norm_neg] at hz
      have eq : w.embedding t = (((4:ℝ)⁻¹ ^ n * i : ℝ) : ℂ) := by simp [t,map_ofNat]
      rw [eq,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)] at hz
      exact hz
    have : (0:ℝ) < (4:ℝ)⁻¹ ^ n * i := by positivity
    linarith
  refine ⟨hz,hg,?_⟩
  intro hf
  have hs : 2 < (sep 28)^n := by
    have hm : tailPrice 0 (2,28) ≤ n := hn
    simpa using price_lt hm
  have hq : (sep 28 ^ n)^3 ≤ (5/4:ℝ)^n := by
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num [sep] : 0 ≤ sep 28 ^ 3) (by norm_num [sep]) _
  have hsmall : w t * (5/4:ℝ)^n ≤ 1 := by
    rw [ht]
    have hi' : (i:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hin.trans Nat.lt_two_pow_self.le
    calc
      _ ≤ (4:ℝ)⁻¹ ^ n * 2^n * (5/4)^n := by gcongr
      _ ≤ 1 := by
        rw [← mul_pow,← mul_pow]
        exact pow_le_one₀ (by norm_num) (by norm_num)
  have hgain : sep 28 ^ n < w (Z / (1 + Z + t)) :=
    gain w.1 hs ((mul_le_mul_of_nonneg_left hq (w.1.nonneg _)).trans hf)
      ((mul_le_mul_of_nonneg_left hq (w.1.nonneg _)).trans hsmall)
      (show 1 < w Z * sep 28 ^ n by rw [hz,one_mul]; linarith) hg
  have h := Real.log_lt_log (show 0 < sep 28 ^ n by linarith) hgain
  rw [Real.log_pow] at h
  have hl := mul_le_mul_of_nonneg_left (logRate 28) (Nat.cast_nonneg (α := ℝ) n)
  norm_num at hl
  linarith

end Target

theorem construction :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (a : E),
      Plane.query.1.1.Represents a ∧ a^2 - a + 2 = 0 ∧ Module.finrank ℚ E = 2 ∧
      NumberField.discr E = -7 ∧ IsProper (π E) ∧ Smooth (π E) ∧
      AlgebraicGeometry.IsIntegral (Space E) ∧ topologicalKrullDim (Space E) = 2 ∧
      Projective (𝟙 (Space E) ≫ π E) ∧ IsIso (𝟙 (Space E) ∣_ (atlas E).U) ∧
      ((atlas E).U : Set (Space E)).Nonempty ∧
      (∀ x, ∃ (T : Scheme.{0}) (p : T ⟶ Space E), Etale p ∧
        ∃ y, p y = x ∧ Crossing (idealAt ((boundary E).comap p) y)) ∧
      IsLine (err E) ∧ Big (π E) (err E) ∧
      (Code.equation 2).Encodes a (atlas E) ∧
      (contact E).Presented a (atlas E) contactCode ∧
      (errP E).Realizes (𝟙 (Space E)) (atlas E) a ample ∧
      Lists E (hyperplane E).four (fun u v => [1,u,v,1+u+v]) ∧
      Lists E (negative (Space E)) (fun _ _ => [1]) ∧
      (∀ h : FixedRank.logCanonicalBundle (π E) (boundary E) ≅ err E,
        (logP E h).Realizes (𝟙 (Space E)) (atlas E) a kd ∧
        (materialize E ⟨h⟩).Encoded a Plane.query) ∧
      ∃ (r : 𝓞 E) (u v : FinPlace E), (r:E) = a ∧ u ≠ v ∧
        u.asIdeal = Ideal.span {r} ∧ v.asIdeal = Ideal.span {1-r} ∧
        u.asIdeal.absNorm = 2 ∧ v.asIdeal.absNorm = 2 ∧
        (∀ w, w ∈ bad E ↔ w = u ∨ w = v) ∧ 1 < v.valuation E (a / (1-a)) := by
  obtain ⟨E,hf,hn,a,ha,hq,hd,hD,hp,hj,hi,hu,hc,hk,_,_,hplaces⟩ := Quadratic.geometric_packet
  exact ⟨E,hf,hn,a,ha,hq,hd,hD,hp,smooth E,integral E,dimension E,hj,hi,hu,
    normal_crossings E,line E,Degree.big E,hc,hk,ample_realizes E a,four_values E,neg_values E,
    fun h => ⟨log_realizes E a h,assemble E ⟨h⟩ a ha⟩,hplaces⟩


namespace Divisor
open scoped nonZeroDivisors
attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk
variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] {M N : Y.Modules}
variable {D : Y.IdealSheafData}
structure Tag (D : Y.IdealSheafData) (M : Y.Modules) where
  s : Γ(M,⊤)
  e : ∀ x : Y, stalk M x ≃ₗ[O x] O x
  eq : ∀ x : Y, idealAt D x = Ideal.span {e x (germ M s x trivial)}
  nz : ∀ x : Y, e x (germ M s x trivial) ∈ (O x)⁰

omit [AlgebraicGeometry.IsIntegral Y] in
theorem tags (h : LineOf D M) : Nonempty (Tag D M) := by
  obtain ⟨_,s,hs⟩ := h
  choose e he using hs
  exact ⟨s,e,fun x => (he x).1,fun x => (he x).2⟩

variable (a : Tag D M) (b : Tag D N)
abbrev val (x : Y) := a.e x (germ M a.s x trivial)
omit [AlgebraicGeometry.IsIntegral Y] in
theorem nz (x : Y) : val a x ≠ 0 := nonZeroDivisors.ne_zero (a.nz x)

def EqAt (x : Y) (m : stalk M x) (n : stalk N x) : Prop :=
  val a x * b.e x n = val b x * a.e x m

theorem unique (x : Y) {m : stalk M x} {n n' : stalk N x}
    (h : EqAt a b x m n) (h' : EqAt a b x m n') : n = n' :=
  (b.e x).injective (mul_left_cancel₀ (nz a x) (h.trans h'.symm))

omit [AlgebraicGeometry.IsIntegral Y] in
theorem exists_at (x : Y) (m : stalk M x) :
    ∃ (n : stalk N x) (r c : O x), r ≠ 0 ∧
      r • m = c • germ M a.s x trivial ∧ r • n = c • germ N b.s x trivial := by
  have h : val b x ∈ Ideal.span {val a x} := by
    rw [show Ideal.span {val a x} = idealAt D x from (a.eq x).symm,b.eq]
    exact Ideal.subset_span rfl
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp h
  refine ⟨(b.e x).symm (a.e x m * d),val a x,a.e x m,nz a x,?_,?_⟩
  · apply (a.e x).injective
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  · apply (b.e x).injective
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,LinearEquiv.apply_symm_apply]
    change _ = _ * val b x
    rw [hd,mul_left_comm]

theorem cross (x : Y) (m : stalk M x) (n : stalk N x) (r c : O x)
    (hr : r ≠ 0) (hm : r • m = c • germ M a.s x trivial)
    (hn : r • n = c • germ N b.s x trivial) : EqAt a b x m n := by
  have h := congrArg (a.e x) hm
  have k := congrArg (b.e x) hn
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h k
  apply mul_left_cancel₀ hr
  rw [mul_left_comm r,mul_left_comm r (val b x),k,h]
  unfold val
  ring

abbrev og (U : Y.Opens) (x : Y) (h : x ∈ U) (r : Γ(Y,U)) : O x :=
  Y.presheaf.germ U x h r

omit [AlgebraicGeometry.IsIntegral Y] in
theorem local_eq {U V W : Y.Opens} (x : Y) (hu : x ∈ U) (hv : x ∈ V) (hw : x ∈ W)
    (r c : Γ(Y,U)) (m : Γ(M,V)) (s : Γ(M,W))
    (h : og U x hu r • germ M m x hv = og U x hu c • germ M s x hw) :
    ∃ T : Y.Opens, x ∈ T ∧ T ≤ U ⊓ V ⊓ W ∧ ∀ y : Y, ∀ _hy : y ∈ T,
      ∀ (h₁ : y ∈ U) (h₂ : y ∈ V) (h₃ : y ∈ W),
      og U y h₁ r • germ M m y h₂ = og U y h₁ c • germ M s y h₃ := by
  let T := U ⊓ V ⊓ W
  have ht : x ∈ T := ⟨⟨hu,hv⟩,hw⟩
  let i := homOfLE (show T ≤ U from inf_le_left.trans inf_le_left)
  let j := homOfLE (show T ≤ V from inf_le_left.trans inf_le_right)
  let k := homOfLE (show T ≤ W from inf_le_right)
  let u := Y.presheaf.map i.op r • M.presheaf.map j.op m
  let v := Y.presheaf.map i.op c • M.presheaf.map k.op s
  have e (y : Y) (hy : y ∈ T) :
      germ M u y hy = og U y hy.1.1 r • germ M m y hy.1.2 := by
    refine (PresheafOfModules.germ_smul M.val y T hy _ _).trans ?_
    exact congrArg₂ (fun (r : O y) (m : stalk M y) => r • m) (Y.presheaf.germ_res_apply i y hy r)
      (M.presheaf.germ_res_apply j y hy m)
  have f (y : Y) (hy : y ∈ T) :
      germ M v y hy = og U y hy.1.1 c • germ M s y hy.2 := by
    refine (PresheafOfModules.germ_smul M.val y T hy _ _).trans ?_
    exact congrArg₂ (fun (r : O y) (m : stalk M y) => r • m) (Y.presheaf.germ_res_apply i y hy c)
      (M.presheaf.germ_res_apply k y hy s)
  obtain ⟨L,hl,i',j',he⟩ := M.presheaf.germ_eq x ht ht u v
    ((e x ht).trans (h.trans (f x ht).symm))
  refine ⟨L,hl,i'.le,?_⟩
  intro y hy _ _ _
  exact (e y (i'.le hy)).symm.trans ((M.presheaf.germ_res_apply i' y hy u).symm.trans
    ((congrArg (M.presheaf.germ L y hy) he).trans
      ((M.presheaf.germ_res_apply j' y hy v).trans (f y (j'.le hy)))))

omit [AlgebraicGeometry.IsIntegral Y] in
theorem common {x : Y} (r c : O x) :
    ∃ U : Y.Opens, ∃ h : x ∈ U, ∃ a b : Γ(Y,U), og U x h a = r ∧ og U x h b = c := by
  obtain ⟨U,hu,r',hr⟩ := Y.presheaf.exists_germ_eq (x := x) r
  obtain ⟨V,hv,c',hc⟩ := Y.presheaf.exists_germ_eq (x := x) c
  refine ⟨U ⊓ V,⟨hu,hv⟩,Y.presheaf.map (homOfLE inf_le_left).op r',
    Y.presheaf.map (homOfLE inf_le_right).op c',?_,?_⟩
  · exact (Y.presheaf.germ_res_apply (homOfLE inf_le_left) x ⟨hu,hv⟩ r').trans hr
  · exact (Y.presheaf.germ_res_apply (homOfLE inf_le_right) x ⟨hu,hv⟩ c').trans hc

theorem local_lift {V : Y.Opens} (m : Γ(M,V)) (x : ↥V) :
    ∃ T : Y.Opens, ∃ i : T ⟶ V, x.val ∈ T ∧ ∃ n : Γ(N,T),
      ∀ (y : Y) (hy : y ∈ T), EqAt a b y (germ M m y (i.le hy)) (germ N n y hy) := by
  obtain ⟨n,r,c,hr,hm,hn⟩ := exists_at a b x.val (germ M m x.val x.property)
  obtain ⟨U,hu,r',c',rfl,rfl⟩ := common r c
  obtain ⟨W,hw,n',hen⟩ := N.presheaf.exists_germ_eq (x := x.val) n
  subst n
  obtain ⟨T,ht,it,hT⟩ := local_eq (W := ⊤) x.val hu x.property trivial r' c' m a.s hm
  obtain ⟨L,hl,il,hL⟩ := local_eq (W := ⊤) x.val hu hw trivial r' c' n' b.s hn
  let i := homOfLE (show T ⊓ L ≤ V from inf_le_left.trans
    (it.trans (inf_le_left.trans inf_le_right)))
  let j := homOfLE (show T ⊓ L ≤ W from inf_le_right.trans
    (il.trans (inf_le_left.trans inf_le_right)))
  refine ⟨T ⊓ L,i,⟨ht,hl⟩,N.presheaf.map j.op n',?_⟩
  intro y hy
  have h₁ := (it hy.1).1.1
  have hy' : og U y h₁ r' ≠ 0 := by
    intro he
    have e : r' = 0 := germ_injective_of_isIntegral Y y h₁
      (he.trans (map_zero (Y.presheaf.germ U y h₁).hom).symm)
    exact hr (e ▸ map_zero (Y.presheaf.germ U x.val hu).hom)
  have h₂ := cross a b y _ _ _ _ hy' (hT y hy.1 h₁ (i.le hy) trivial)
    (hL y hy.2 h₁ (j.le hy) trivial)
  exact (show germ N (N.presheaf.map j.op n') y hy = germ N n' y (j.le hy)
    from N.presheaf.germ_res_apply j y hy n').symm ▸ h₂

abbrev sh (M : Y.Modules) : TopCat.Sheaf AddCommGrpCat Y := ⟨M.presheaf,M.isSheaf⟩

theorem lift {V : Y.Opens} (m : Γ(M,V)) :
    ∃ n : Γ(N,V), ∀ (y : Y) (hy : y ∈ V), EqAt a b y (germ M m y hy) (germ N n y hy) := by
  choose T i hx n hn using local_lift a b m
  have hl : V ≤ iSup T := fun y h =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y,h⟩,hx ⟨y,h⟩⟩
  have hcomp : TopCat.Presheaf.IsCompatible N.presheaf T n := by
    intro x z
    apply TopCat.Presheaf.section_ext (sh N)
    intro y hy
    exact (N.presheaf.germ_res_apply (homOfLE inf_le_left) y hy (n x)).trans
      ((unique a b y (hn x y hy.1) (hn z y hy.2)).trans
        (N.presheaf.germ_res_apply (homOfLE inf_le_right) y hy (n z)).symm)
  obtain ⟨w,hw,_⟩ := (sh N).existsUnique_gluing' T V i hl n hcomp
  refine ⟨w,?_⟩
  intro y hy
  let x : ↥V := ⟨y,hy⟩
  have e : germ N (n x) y (hx x) = germ N w y hy := by
    exact (congrArg (N.presheaf.germ (T x) y (hx x)) (hw x)).symm.trans
      (N.presheaf.germ_res_apply (i x) y (hx x) w)
  exact e ▸ hn x y (hx x)

def send {V : Y.Opens} (m : Γ(M,V)) : Γ(N,V) := (lift a b m).choose
theorem spec {V : Y.Opens} (m : Γ(M,V)) (y : Y) (hy : y ∈ V) :
    EqAt a b y (germ M m y hy) (germ N (send a b m) y hy) :=
  (lift a b m).choose_spec y hy

theorem send_add {V : Y.Opens} (m m' : Γ(M,V)) :
    send a b (m + m') = send a b m + send a b m' := by
  apply TopCat.Presheaf.section_ext (sh N)
  intro x hx
  apply unique a b x (spec a b _ x hx)
  change EqAt a b x _ (germ N (send a b m + send a b m') x hx)
  have ee (L : Y.Modules) (z z' : Γ(L,V)) :
      germ L (z+z') x hx = germ L z x hx + germ L z' x hx := map_add _ _ _
  unfold EqAt
  rw [ee,ee,map_add,map_add,mul_add,mul_add]
  exact congrArg₂ (· + ·) (spec a b m x hx) (spec a b m' x hx)

theorem send_smul {V : Y.Opens} (c : Γ(Y,V)) (m : Γ(M,V)) :
    send a b (c • m) = c • send a b m := by
  apply TopCat.Presheaf.section_ext (sh N)
  intro x hx
  apply unique a b x (spec a b _ x hx)
  change EqAt a b x _ (germ N (c • send a b m) x hx)
  have ee (L : Y.Modules) (z : Γ(L,V)) :
      germ L (c • z) x hx = og V x hx c • germ L z x hx :=
    PresheafOfModules.germ_smul L.val x V hx c z
  unfold EqAt
  rw [ee,ee,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,
    mul_left_comm (val b x)]
  exact congrArg (og V x hx c * ·) (spec a b m x hx)

def morphism : M ⟶ N where
  val := {
    app := fun U => ModuleCat.ofHom
      { toFun := fun m => send a b (V := U.unop) m
        map_add' := send_add a b
        map_smul' := send_smul a b }
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      change send a b (M.presheaf.map f m) = N.presheaf.map f (send a b m)
      apply TopCat.Presheaf.section_ext (sh N)
      intro y hy
      apply unique a b y (spec a b _ y hy)
      have he (L : Y.Modules) (t : Γ(L,U.unop)) :
          germ L (L.presheaf.map f t) y hy = germ L t y (f.unop.le hy) :=
        L.presheaf.germ_res_apply f.unop y hy t
      change EqAt a b y _ (germ N (N.presheaf.map f (send a b m)) y hy)
      erw [he M,he N]
      exact spec a b m y _
  }

theorem reverse : morphism a b ≫ morphism b a = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro m
  change send b a (send a b m) = m
  apply TopCat.Presheaf.section_ext (sh M)
  intro x hx
  apply unique b a x (spec b a _ x hx)
  exact (spec a b m x hx).symm

theorem unique_line (hm : LineOf D M) (hn : LineOf D N) : Nonempty (M ≅ N) := by
  obtain ⟨u⟩ := tags hm
  obtain ⟨v⟩ := tags hn
  exact ⟨morphism u v,morphism v u,reverse u v,reverse v u⟩
end Divisor
namespace Canon
variable {Y S : Scheme.{0}} (p : Y ⟶ S) {M N A B : Y.Modules}

theorem unique_kaehler (hm : IsKaehlerDifferentialSheaf p M)
    (hn : IsKaehlerDifferentialSheaf p N) : Nonempty (M ≅ N) := by
  obtain ⟨d,hd⟩ := hm
  obtain ⟨d',hd'⟩ := hn
  obtain ⟨f,hf⟩ := (hd N).2 d'
  obtain ⟨g,hg⟩ := (hd' M).2 d
  dsimp only at hf hg
  refine ⟨f,g,?_,?_⟩
  · apply (hd M).1
    change (d.postcomp f.val).postcomp g.val = d
    erw [hf,hg]
  · apply (hd' N).1
    change (d'.postcomp g.val).postcomp f.val = d'
    erw [hg,hf]
def pre {n : ℕ} (a : Alt M A n) (f : N ⟶ M) : Alt N A n where
  app U := (a.app U).compLinearMap (f.val.app (Opposite.op U)).hom
  natural {U V} i v := by
    change A.presheaf.map i.op (a.app U (fun j => f.app U (v j))) =
      a.app V (fun j => f.app V (N.presheaf.map i.op (v j)))
    rw [a.natural]
    apply congrArg
    funext j
    exact (ConcreteCategory.congr_hom (f.val.naturality i.op) (v j)).symm

theorem unique_ext {n : ℕ} (e : M ≅ N) (ha : IsExteriorPower M A n)
    (hb : IsExteriorPower N B n) : Nonempty (A ≅ B) := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,k⟩ := hb
  obtain ⟨f,hf,_⟩ := h B (pre b e.hom)
  obtain ⟨g,hg,_⟩ := k A (pre a e.inv)
  refine ⟨f,g,?_,?_⟩
  · apply (h A a).unique
    · intro U v
      rw [Scheme.Modules.Hom.comp_app]
      change g.app U (f.app U (a.app U v)) = _
      rw [hf]
      change g.app U (b.app U (fun i => e.hom.app U (v i))) = _
      rw [hg]
      apply congrArg (a.app U)
      funext i
      exact ConcreteCategory.congr_hom
        (show e.hom.app U ≫ e.inv.app U = 𝟙 _ by
          rw [← Scheme.Modules.Hom.comp_app,e.hom_inv_id,Scheme.Modules.Hom.id_app]) (v i)
    · intro U v
      rw [Scheme.Modules.Hom.id_app]
      rfl
  · apply (k B b).unique
    · intro U v
      rw [Scheme.Modules.Hom.comp_app]
      change f.app U (g.app U (b.app U v)) = _
      rw [hg]
      change f.app U (a.app U (fun i => e.inv.app U (v i))) = _
      rw [hf]
      apply congrArg (b.app U)
      funext i
      exact ConcreteCategory.congr_hom
        (show e.inv.app U ≫ e.hom.app U = 𝟙 _ by
          rw [← Scheme.Modules.Hom.comp_app,e.inv_hom_id,Scheme.Modules.Hom.id_app]) (v i)
    · intro U v
      rw [Scheme.Modules.Hom.id_app]
      rfl

theorem unique_canonical {k : Type} [Field k] {π : Y ⟶ OAI.NumberTheory.Vojta.sp k}
    (ha : FixedRank.Canonical π A) (hb : FixedRank.Canonical π B) : Nonempty (A ≅ B) := by
  obtain ⟨_,n,M,hn,hm,_,hA⟩ := ha
  obtain ⟨_,l,N,hl,hN,_,hB⟩ := hb
  have e : n = l := by exact_mod_cast hn.symm.trans hl
  subst l
  obtain ⟨e⟩ := unique_kaehler π hm hN
  exact unique_ext e hA hB
end Canon
namespace Differential
open PresheafOfModulesOfCommRing
variable {Y S : Scheme.{0}} (p : Y ⟶ S)
abbrev constants : (CategoryTheory.Functor.const (Y.Opensᵒᵖ)).obj Γ(S,⊤) ⟶ Y.presheaf where
  app U := p.appTop ≫ Y.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  naturality U V i := by
    dsimp
    rw [Category.id_comp,Category.assoc,← Y.presheaf.map_comp]
    rfl

abbrev rel (M : PresheafOfModulesOfCommRing.{0} Y.presheaf) :=
    PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map p.base) M p.c
abbrev absD (M : PresheafOfModulesOfCommRing.{0} Y.presheaf) :=
    PresheafOfModulesOfCommRing.Derivation (F := 𝟭 _) M (constants p)

variable {M : PresheafOfModulesOfCommRing.{0} Y.presheaf}

def toAbs (d : rel p M) : absD p M where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app := by
    intro U a
    change d.d (Y.presheaf.map _ (p.appTop a)) = 0
    rw [d.d_map]
    have e : d.d (p.appTop a) = 0 := d.d_app (X := Opposite.op ⊤) a
    rw [e]
    exact map_zero _

def onto (S : Scheme.{0}) : Prop :=
  ∀ (U : S.Opens) (s : Γ(S,U)), ∃ a : Γ(S,⊤),
    S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op a = s

theorem field_onto (k : Type) [Field k] : onto (sp k) := by
  intro U s
  by_cases h : (U : Set (sp k)).Nonempty
  · obtain ⟨x,hx⟩ := h
    have e : U = ⊤ := top_unique fun y _ => (Subsingleton.elim x y) ▸ hx
    subst U
    refine ⟨s,?_⟩
    exact ConcreteCategory.congr_hom ((sp k).presheaf.map_id (Opposite.op ⊤)) s
  · refine ⟨0,?_⟩
    apply TopCat.Presheaf.section_ext (sp k).sheaf U
    exact fun x hx => (h ⟨x,hx⟩).elim

def toRel (ho : onto S) (d : absD p M) : rel p M where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app := by
    intro U s
    obtain ⟨a,ha⟩ := ho U.unop s
    let i := (homOfLE (show U.unop ≤ ⊤ from le_top)).op
    have he := ConcreteCategory.congr_hom (p.c.naturality i) a
    change p.c.app U (S.presheaf.map i a) =
      Y.presheaf.map _ (p.appTop a) at he
    rw [show S.presheaf.map i a = s from ha] at he
    rw [he]
    exact d.d_app (X := Opposite.op (p ⁻¹ᵁ U.unop)) a

theorem exists_universal (ho : onto S) :
    ∃ Q : Y.Modules, IsKaehlerDifferentialSheaf p Q := by
  obtain ⟨P,d,⟨u⟩⟩ := HasDifferentials.exists_universal_derivation
    (F := 𝟭 _) (φ := constants p)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let Q : Y.Modules := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P
  let j : P ⟶ Q.val := adj.unit.app P
  refine ⟨Q,(toRel p ho d).postcomp j,?_⟩
  intro N
  let e := adj.homEquiv P N
  have hh (f : Q ⟶ N) : e f = j ≫ f.val := adj.homEquiv_unit P N f
  constructor
  · intro f g he
    apply e.injective
    apply u.postcomp_injective
    rw [hh,hh]
    exact congrArg (toAbs p) he
  · intro d'
    obtain ⟨f,hf⟩ := e.surjective (u.desc (toAbs p d'))
    refine ⟨f,?_⟩
    have h : d.postcomp (j ≫ f.val) = toAbs p d' := by
      exact (congrArg (fun a : P ⟶ N.val => d.postcomp a) ((hh f).symm.trans hf)).trans
        (u.fac _)
    exact congrArg (toRel p ho) h

theorem over_field {k : Type} [Field k] (π : Y ⟶ sp k) :
    ∃ Q : Y.Modules, IsKaehlerDifferentialSheaf π Q := exists_universal π (field_onto k)
end Differential
namespace Canon
open CategoryTheory.MonoidalCategory
variable {Y : Scheme.{0}} {A B M N : Y.Modules}

def tensorIso (e : A ≅ B) (f : M ≅ N) : tensor A M ≅ tensor B N :=
  let F := SheafOfModules.forget.{0} Y.ringCatSheaf
  let g : presheaf A ≅ presheaf B := F.mapIso e
  let h : presheaf M ≅ presheaf N := F.mapIso f
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso (g ⊗ᵢ h)

theorem selected {k : Type} [Field k] {π : Y ⟶ sp k} {D : Y.IdealSheafData}
    (ha : FixedRank.Canonical π A) (hb : LineOf D B)
    [AlgebraicGeometry.IsIntegral Y]
    (he : Nonempty (tensor A B ≅ M)) :
    Nonempty (FixedRank.logCanonicalBundle π D ≅ M) := by
  have h : ∃ L, FixedRank.IsLogCanonicalBundle π D L :=
    ⟨tensor A B,A,B,ha,hb,⟨Iso.refl _⟩⟩
  let : Nonempty Y.Modules := ⟨.unit Y.ringCatSheaf⟩
  have ht : FixedRank.IsLogCanonicalBundle π D (FixedRank.logCanonicalBundle π D) :=
    Classical.epsilon_spec h
  obtain ⟨A',B',ha',hb',⟨e⟩⟩ := ht
  obtain ⟨f⟩ := unique_canonical ha' ha
  obtain ⟨g⟩ := Divisor.unique_line hb' hb
  exact ⟨e ≪≫ tensorIso f g ≪≫ he.some⟩
end Canon

namespace Divisor
open Scheme.IdealSheafData
variable {Y : Scheme.{0}} {A : Type} [CommRing A]
theorem transport (D : Y.IdealSheafData) (p : Sp A ⟶ Y) [IsOpenImmersion p]
    (U : Y.Opens) (hu : IsAffineOpen U) (he : Set.range ⇑p = (U : Set Y))
    (hp : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(Y,U)) (q : A)
    (hs : Degree.read p hp s = q)
    (hq : (D.comap p).ideal ⟨⊤,isAffineOpen_top _⟩ = Ideal.span {Sp.global q}) :
    D.ideal ⟨U,hu⟩ = Ideal.span {s} := by
  have e : p ''ᵁ ⊤ = U := by
    apply SetLike.coe_injective
    change p '' Set.univ = _
    rw [Set.image_univ,he]
  subst U
  have h : p.appLE (p ''ᵁ ⊤) ⊤ hp = (p.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom,Scheme.Hom.appLE]
    rfl
  have eq : (p.appIso ⊤).hom s = Sp.global q := by
    apply Sp.global.symm.injective
    rw [Sp.global.symm_apply_apply,← h]
    exact hs
  rw [ideal_comap_of_isOpenImmersion] at hq
  let f := (p.appIso ⊤).inv.hom
  have hf : Function.Surjective f := (p.appIso ⊤).symm.commRingCatIsoToRingEquiv.surjective
  rw [← Ideal.map_comap_of_surjective f hf (D.ideal ⟨_,hu⟩),hq,Ideal.map_span,Set.image_singleton,
    ← eq]
  exact congrArg (fun a => Ideal.span ({a} : Set Γ(Y,p ''ᵁ ⊤)))
    (ConcreteCategory.congr_hom (p.appIso ⊤).hom_inv_id s)

theorem stalk_map (D : Y.IdealSheafData) (x : Y) (U V : Y.affineOpens)
    (h : U ≤ V) (hx : x ∈ U.val) :
    (D.ideal U).map (Y.presheaf.germ U.val x hx).hom =
    (D.ideal V).map (Y.presheaf.germ V.val x (h hx)).hom := by
  rw [← D.map_ideal h,Ideal.map_map]
  exact congrArg (fun f => Ideal.map (CommRingCat.Hom.hom f) (D.ideal V))
    (Y.presheaf.germ_res (homOfLE h) x hx)

theorem around (D : Y.IdealSheafData) (x : Y) (U : Y.affineOpens) (hx : x ∈ U.val) :
    idealAt D x = (D.ideal U).map (Y.presheaf.germ U.val x hx).hom := by
  unfold idealAt
  refine le_antisymm (iSup_le fun V => iSup_le fun hv => ?_)
    (le_iSup₂_of_le U hx le_rfl)
  obtain ⟨W,hw,hx',he⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show x ∈ U.val ⊓ V.val from ⟨hx,hv⟩)
  exact ((stalk_map D x ⟨W,hw⟩ V (he.trans inf_le_right) hx').symm.trans
    (stalk_map D x ⟨W,hw⟩ U (he.trans inf_le_left) hx')).le

omit [NumberField K] [NumberField F]
theorem on_plane (i : I) (x : Space K) (hx : x ∈ U K i) :
    let r := og (U K i) x hx (form (localCoeff K i))
    idealAt (boundary K) x = Ideal.span {r} ∧ r ≠ 0 := by
  have := open_position K i
  have := integral K
  obtain ⟨l,j,hne,he⟩ := affine_formula K i
  have h : Degree.asPoly K i (form (localCoeff K i)) = triform K l j := by
    rw [map_form,← he]
    exact congrArg form (funext (Degree.asPoly_ratio K i))
  have hi := transport (boundary K) (position K i) _ (affine_U K i)
    (image_position K i) (Degree.all K i) _ _ h
    (affine_pull (locus K) (position K i) _ (reduced_triangle K hne)
      ((preimage_position K i).trans (by rw [he])))
  refine ⟨?_,?_⟩
  · rw [around (boundary K) x ⟨_,affine_U K i⟩ hx,hi,Ideal.map_span,Set.image_singleton]
  · intro hz
    have h0 : form (localCoeff K i) = 0 := germ_injective_of_isIntegral (Space K) x hx
      (hz.trans (map_zero ((Space K).presheaf.germ (U K i) x hx).hom).symm)
    rw [h0,map_zero] at h
    have h1 : (1 + X l + X j : R K i) ≠ 0 := by
      intro ez
      have hh := congrArg (constantCoeff (σ := J i) (R := K)) ez
      simp at hh
    exact (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) h1) h.symm

def fourth : Frames.Data (Space K) where
  U := U K
  cover := (coordinates K).cover
  s i x := (coordinates K).s i x ^ 4
  t i x := (coordinates K).t i x ^ 4
  unit i x hx := by rw [← mul_pow,(coordinates K).unit i x hx,one_pow]
  reg i l x hx := by
    obtain ⟨V,hv,s,hs⟩ := (coordinates K).reg i l x hx
    refine ⟨V,hv,s^4,?_⟩
    intro z hz
    rw [Pi.mul_apply,← mul_pow,← Pi.mul_apply,hs z hz,map_pow]

open scoped Classical
def cut : Γ(Frames.bundle (fourth K),⊤) := by
  refine ⟨fun x => form (fun i => (coordinates K).s i x.val),?_⟩
  intro i y _ hi
  refine ⟨U K i,hi,form (localCoeff K i),?_⟩
  intro z hz _
  change (coordinates K).t i z ^ 4 * form (fun j => (coordinates K).s j z) = _
  rw [← scale_form,map_form]
  apply congrArg form
  funext j
  change (if h : z ∈ U K i then atRatio K i (chooseChart K z) z h else 0) *
    atRatio K (chooseChart K z) j z (chosen K z) = _
  rw [dite_eq_left hz,ratio_trans]
  rfl

attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk
theorem identify (D : Frames.Data Y) (x : Y) (i : I) (hx : x ∈ D.U i) :
    ∃ e : stalk (Frames.bundle D) x ≃ₗ[O x] O x,
      e (germ (Frames.bundle D) (Frames.sec D i) x trivial) = 1 := by
  let L := Frames.bundle D
  let s := Frames.sec D i
  let m := germ L s x trivial
  let f : O x →ₗ[O x] stalk L x := (LinearMap.id : O x →ₗ[O x] O x).smulRight m
  have hs : Function.Surjective f := by
    intro z
    apply (Submodule.mem_span_singleton (R := O x) (y := m)).mp
    rw [show Submodule.span (O x) {m} = ⊤ from Frames.generator D x i hx]
    trivial
  have hi : Function.Injective f := by
    intro a b hab
    obtain ⟨U,hu,r,c,rfl,rfl⟩ := common a b
    have he := local_eq (M := L) (V := ⊤) (W := ⊤) x hu trivial trivial r c s s hab
    obtain ⟨W,hw,hW,hg⟩ := he
    let V := W ⊓ D.U i
    have hv : x ∈ V := ⟨hw,hx⟩
    let k := homOfLE (show V ≤ U from inf_le_left.trans (hW.trans
      (inf_le_left.trans inf_le_left)))
    let j := homOfLE (show V ≤ ⊤ from le_top)
    have hh : Y.presheaf.map k.op r = Y.presheaf.map k.op c := by
      apply (Frames.on_open D i V inf_le_right).1
      change Y.presheaf.map k.op r • L.presheaf.map j.op s =
        Y.presheaf.map k.op c • L.presheaf.map j.op s
      apply TopCat.Presheaf.section_ext (sh L)
      intro y hy
      have eq (d : Γ(Y,U)) :
          germ L (Y.presheaf.map k.op d • L.presheaf.map j.op s) y hy =
          og U y (k.le hy) d • germ L s y trivial := by
        refine (PresheafOfModules.germ_smul L.val y V hy _ _).trans ?_
        exact congrArg₂ (fun (a : O y) (b : stalk L y) => a • b)
          (Y.presheaf.germ_res_apply k y hy d) (L.presheaf.germ_res_apply j y hy s)
      exact (eq r).trans ((hg y hy.1 (k.le hy) trivial trivial).trans (eq c).symm)
    exact (Y.presheaf.germ_res_apply k x hv r).symm.trans
      ((congrArg (Y.presheaf.germ V x hv) hh).trans (Y.presheaf.germ_res_apply k x hv c))
  let e := LinearEquiv.ofBijective f ⟨hi,hs⟩
  refine ⟨e.symm,?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (one_smul (O x) m).symm

theorem line_of : LineOf (boundary K) (Frames.bundle (fourth K)) := by
  have := integral K
  refine ⟨Frames.line _,cut K,?_⟩
  intro x
  obtain ⟨i,hi⟩ := (fourth K).cover x
  let L := Frames.bundle (fourth K)
  let s := Frames.sec (fourth K) i
  obtain ⟨e,he⟩ := identify (fourth K) x i hi
  let V := U K i
  let q := form (localCoeff K i)
  let j := homOfLE (show V ≤ ⊤ from le_top)
  have eq : L.presheaf.map j.op (cut K) = q • L.presheaf.map j.op s := by
    apply Subtype.ext
    funext z
    change form (fun l => (coordinates K).s l z.val) =
      (Space K).germOs V z.val z.property q * (coordinates K).s i z.val ^ 4
    unfold q
    rw [map_form,mul_comm,← scale_form]
    apply congrArg form
    funext l
    exact (ratio_trans K (chooseChart K z.val) i l z.val (chosen K z.val) z.property).symm
  have hg : germ L (cut K) x trivial = og V x hi q • germ L s x trivial := by
    refine (L.presheaf.germ_res_apply j x hi (cut K)).symm.trans ?_
    rw [eq]
    refine (PresheafOfModules.germ_smul L.val x V hi q _).trans ?_
    exact congrArg (fun t : stalk L x => og V x hi q • t)
      (L.presheaf.germ_res_apply j x hi s)
  have ho : e (germ L (cut K) x trivial) = og V x hi q := by
    rw [hg,map_smul,he,smul_eq_mul,mul_one]
  refine ⟨e,?_⟩
  dsimp only
  rw [ho]
  exact ⟨(on_plane K i x hi).1,mem_nonZeroDivisors_of_ne_zero (on_plane K i x hi).2⟩
end Divisor

omit [NumberField K] in
theorem chosen_log {A : (Space K).Modules} (ha : FixedRank.Canonical (π K) A)
    (he : Nonempty (tensor A (Frames.bundle (Divisor.fourth K)) ≅ err K)) :
    Nonempty (FixedRank.logCanonicalBundle (π K) (boundary K) ≅ err K) := by
  have := integral K
  exact Canon.selected ha (Divisor.line_of K) he



namespace InverseCube
open scoped Classical
variable {Y : Scheme.{0}} (D : Frames.Data Y)
abbrev Sections (V : Y.Opens) := (x : ↥V) → Y.Os x.val
def germMap (V : Y.Opens) : Γ(Y,V) →+* Sections V :=
  RingHom.pi fun x : ↥V => Y.germOs V x.val x.property
local instance modSec (V : Y.Opens) : Module Γ(Y,V) (Sections V) :=
  Module.compHom _ (germMap V)

def Nice (V : Y.Opens) (m : Sections V) : Prop :=
  ∀ i : Fin 3, ∀ y : Y, y ∈ V → y ∈ D.U i →
    ∃ W : Y.Opens, y ∈ W ∧ ∃ r : Γ(Y,W), ∀ (z : Y) (hz : z ∈ W) (h : z ∈ V),
      D.s i z ^ 3 * m ⟨z,h⟩ = Y.germOs W z hz r

def sub (V : Y.Opens) : Submodule Γ(Y,V) (Sections V) where
  carrier := {m | Nice D V m}
  zero_mem' := by
    intro i y hy _
    refine ⟨V,hy,0,?_⟩
    intro z hz _
    change _ * 0 = _
    rw [mul_zero,map_zero]
  add_mem' := by
    intro m n hm hn i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    obtain ⟨U,hu,s,hs⟩ := hn i y hy hi
    refine ⟨W ⊓ U,⟨hw,hu⟩,Y.presheaf.map (homOfLE inf_le_left).op r +
      Y.presheaf.map (homOfLE inf_le_right).op s,?_⟩
    intro z hz h
    rw [Pi.add_apply,mul_add,map_add,hr z hz.1 h,hs z hz.2 h]
    exact congrArg₂ (· + ·) (Y.presheaf.germ_res_apply _ z hz r).symm
      (Y.presheaf.germ_res_apply _ z hz s).symm
  smul_mem' := by
    intro c m hm i y hy hi
    obtain ⟨W,hw,r,hr⟩ := hm i y hy hi
    refine ⟨V ⊓ W,⟨hy,hw⟩,Y.presheaf.map (homOfLE inf_le_left).op c *
      Y.presheaf.map (homOfLE inf_le_right).op r,?_⟩
    intro z hz h
    change D.s i z ^ 3 * (Y.germOs V z h c * m ⟨z,h⟩) = _
    rw [mul_left_comm,hr z hz.2 h,map_mul]
    exact congrArg₂ (· * ·) (Y.presheaf.germ_res_apply _ z hz c).symm
      (Y.presheaf.germ_res_apply _ z hz r).symm

def res {U V : Y.Opens} (f : V ⟶ U) (s : sub D U) : sub D V := by
  refine ⟨fun x => s.val ⟨x.val,f.le x.property⟩,?_⟩
  intro i y hy hi
  obtain ⟨W,hw,r,hr⟩ := s.property i y (f.le hy) hi
  exact ⟨W,hw,r,fun z hz h => hr z hz (f.le h)⟩

def pres : Y.Opensᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ↥(sub D U.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := res D f.unop
      map_zero' := rfl
      map_add' := by intros; rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def pre : PresheafOfModules.{0} Y.ringCatSheaf.obj := by
  let _ : ∀ U, Module (Y.ringCatSheaf.obj.obj U) ((pres D).obj U) :=
    fun U => inferInstanceAs (Module Γ(Y,U.unop) ↥(sub D U.unop))
  refine PresheafOfModules.ofPresheaf (pres D) ?_
  intro U V f r m
  let a : sub D U.unop := m
  refine Subtype.ext (funext fun z => ?_)
  exact congrArg (fun c => c * a.val ⟨z.val,f.unop.le z.property⟩)
    (Y.presheaf.germ_res_apply f.unop z.val z.property r).symm

theorem sheaf : TopCat.Presheaf.IsSheaf (X := Y) (pre D).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  let s (i : ι) : sub D (U i) := sf i
  have hl (x : ↥(iSup U)) : ∃ i, x.val ∈ U i :=
    TopologicalSpace.Opens.mem_iSup.mp x.property
  choose k hk using hl
  let m : Sections (iSup U) := fun x => (s (k x)).val ⟨x.val,hk x⟩
  have hm (i : ι) (x : Y) (hx : x ∈ U i) (h : x ∈ iSup U) : m ⟨x,h⟩ = (s i).val ⟨x,hx⟩ := by
    let t := k ⟨x,h⟩
    exact congrArg (fun v : sub D (U t ⊓ U i) => v.val ⟨x,hk ⟨x,h⟩,hx⟩) (hc t i)
  have hv : Nice D (iSup U) m := by
    intro i y hy hi
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    obtain ⟨W,hw,r,hr⟩ := (s j).property i y hj hi
    refine ⟨W ⊓ U j,⟨hw,hj⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
    intro z hz h
    rw [hm j z hz.2 h,hr z hz.1 hz.2]
    exact (Y.presheaf.germ_res_apply _ z hz r).symm
  let g : sub D (iSup U) := ⟨m,hv⟩
  refine ⟨g,?_,?_⟩
  · intro i
    exact Subtype.ext (funext fun x => hm i x.val x.property (le_iSup U i x.property))
  · intro b hb
    apply Subtype.ext
    funext x
    exact congrArg (fun v : sub D (U (k x)) => v.val ⟨x.val,hk x⟩) (hb (k x))

def bundle : Y.Modules := ⟨pre D,sheaf D⟩



def basic (i : Fin 3) (V : Y.Opens) (hv : V ≤ D.U i) : sub D V := by
  refine ⟨fun x => D.t i x.val ^ 3,?_⟩
  intro j y hy _
  obtain ⟨W,hw,r,hr⟩ := D.reg i j y (hv hy)
  refine ⟨W,hw,r^3,?_⟩
  intro z hz _
  rw [mul_comm,← mul_pow,← Pi.mul_apply,hr z hz,map_pow]

def mult (i : Fin 3) (V : Y.Opens) (hv : V ≤ D.U i) : Γ(Y,V) →ₗ[Γ(Y,V)] ↥(sub D V) :=
  (LinearMap.id : Γ(Y,V) →ₗ[Γ(Y,V)] Γ(Y,V)).smulRight (basic D i V hv)

theorem on_open (i : Fin 3) (V : Y.Opens) (hv : V ≤ D.U i) :
    Function.Bijective (mult D i V hv) := by
  constructor
  · intro c d he
    apply TopCat.Presheaf.section_ext Y.sheaf V
    intro x hx
    have eq : Y.germOs V x hx c * D.t i x ^ 3 = Y.germOs V x hx d * D.t i x ^ 3 :=
      congrArg (fun s : sub D V => s.val ⟨x,hx⟩) he
    have h := congrArg (· * D.s i x ^ 3) eq
    rw [mul_assoc,mul_assoc,← mul_pow,D.unit i x (hv hx),one_pow,mul_one,mul_one] at h
    exact h
  · intro m
    let s : Y.Raw := fun x => if h : x ∈ V then D.s i x ^ 3 * m.val ⟨x,h⟩ else 0
    have h : Y.RegOn V s := by
      intro x hx
      obtain ⟨W,hw,r,hr⟩ := m.property i x hx (hv hx)
      refine ⟨W ⊓ V,⟨hw,hx⟩,Y.presheaf.map (homOfLE inf_le_left).op r,?_⟩
      intro z hz
      rw [show s z = _ from dite_eq_left hz.2,hr z hz.1 hz.2]
      exact (Y.presheaf.germ_res_apply _ z hz r).symm
    obtain ⟨c,hc⟩ := glue V s h
    refine ⟨c,Subtype.ext (funext fun x => ?_)⟩
    change Y.germOs V x.val x.property c * D.t i x.val ^ 3 = m.val x
    rw [hc x.val x.property,show s x.val = _ from dite_eq_left x.property,mul_right_comm,
      ← mul_pow,mul_comm (D.s i x.val),D.unit i x.val (hv x.property),one_pow,one_mul]

def localMap (i : Fin 3) : SheafOfModules.unit (Y.ringCatSheaf.over (D.U i)) ⟶
    SheafOfModules.over (bundle D) (D.U i) := by
  refine ⟨⟨fun U => ModuleCat.ofHom (R := Γ(Y,U.unop.left)) (X := ↥Γ(Y,U.unop.left))
    (Y := ↥(sub D U.unop.left)) (mult D i U.unop.left U.unop.hom.le),?_⟩⟩
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine Subtype.ext (funext fun x => ?_)
  exact congrArg (fun r => r * D.t i x.val ^ 3)
    (Y.presheaf.germ_res_apply f.unop.left x.val x.property c)
theorem line : IsLine (bundle D) := by
  intro x
  obtain ⟨i,hx⟩ := D.cover x
  let R := Y.ringCatSheaf.over (D.U i)
  let f := localMap D i
  have : IsIso f := by
    let H := SheafOfModules.forget.{0} R ⋙ PresheafOfModules.toPresheaf R.obj
    have : ∀ V, IsIso ((H.map f).app V) := by
      intro V
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact on_open D i V.unop.left V.unop.hom.le
    have := NatIso.isIso_of_isIso_app (H.map f)
    exact isIso_of_reflects_iso f H
  exact ⟨D.U i,hx,⟨(asIso f).symm⟩⟩


end InverseCube

namespace InverseCube
variable {Y : Scheme.{0}} {P : PresheafOfModules.{0} Y.ringCatSheaf.obj} {M : Y.Modules}

theorem raw_iso (f : P ⟶ M.val)
    (hf : ∀ V : Y.Opens, ∀ x : Y, x ∈ V → ∃ W : Y.Opens, x ∈ W ∧ W ≤ V ∧
      Function.Bijective ⇑(f.app (Opposite.op W)).hom) :
    Nonempty ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P ≅ M) := by
  let J := Opens.grothendieckTopology Y
  let t := (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map f
  have h : J.W t := by
    apply (J.W_iff_isLocallyBijective _).mpr
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro V a b he x hx
      obtain ⟨W,hw,i,hi⟩ := hf V.unop x hx
      let k := homOfLE i
      refine ⟨W,k,?_,hw⟩
      apply hi.1
      exact (ConcreteCategory.congr_hom (t.naturality k.op) a).trans
        ((congrArg (M.presheaf.map k.op) he).trans
          (ConcreteCategory.congr_hom (t.naturality k.op) b).symm)
    · intro V m x hx
      obtain ⟨W,hw,i,hi⟩ := hf V x hx
      obtain ⟨u,hu⟩ := hi.2 (M.presheaf.map (homOfLE i).op m)
      exact ⟨W,homOfLE i,⟨u,hu⟩,hw⟩
  let H := PresheafOfModules.sheafification.{0} (𝟙 Y.ringCatSheaf.obj)
  have : IsIso (H.map f) := by
    have hi : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map (H.map f)) := (J.W_iff _).mp h
    exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf Y.ringCatSheaf)
  let a := PresheafOfModules.sheafificationAdjunction.{0} (𝟙 Y.ringCatSheaf.obj)
  let F := SheafOfModules.forget.{0} Y.ringCatSheaf
  let R := F ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  have hr : R.Full := by
    refine ⟨fun {M N} g => ?_⟩
    exact ⟨⟨g⟩,rfl⟩
  have hg : R.Faithful := by
    refine ⟨fun {M N f g} hh => ?_⟩
    exact F.map_injective hh
  have h' : IsIso a.counit := by infer_instance
  exact ⟨asIso (H.map f) ≪≫ (asIso a.counit).app M⟩
end InverseCube
namespace InverseCube
omit [NumberField K] [NumberField F]
abbrev negativeThree := bundle (coordinates K)
abbrev positiveFour := Frames.bundle (Divisor.fourth K)
abbrev left (V : (Space K).Opens) := sub (coordinates K) V
abbrev right (V : (Space K).Opens) := Frames.sub (Divisor.fourth K) V
abbrev out (V : (Space K).Opens) := Frames.sub (coordinates K) V

def product (V : (Space K).Opens) (a : left K V) (b : right K V) : out K V := by
  refine ⟨fun x => a.val x * b.val x,?_⟩
  intro i y hy hi
  obtain ⟨W,hw,r,hr⟩ := a.property i y hy hi
  obtain ⟨T,ht,c,hc⟩ := b.property i y hy hi
  let O := W ⊓ T ⊓ U K i
  let j := homOfLE (show O ≤ W from inf_le_left.trans inf_le_left)
  let k := homOfLE (show O ≤ T from inf_le_left.trans inf_le_right)
  refine ⟨O,⟨⟨hw,ht⟩,hi⟩,(Space K).presheaf.map j.op r * (Space K).presheaf.map k.op c,?_⟩
  intro z hz h
  rw [map_mul]
  refine Eq.trans ?_ (congrArg₂ (· * ·) ((Space K).presheaf.germ_res_apply j z hz r).symm
    ((Space K).presheaf.germ_res_apply k z hz c).symm)
  refine Eq.trans ?_ (congrArg₂ (· * ·) (hr z hz.1.1 h) (hc z hz.1.2 h))
  let t := (coordinates K).t i z
  let s := (coordinates K).s i z
  have e : t*s = 1 := (coordinates K).unit i z hz.2
  change t * (a.val ⟨z,h⟩ * b.val ⟨z,h⟩) = s^3 * _ * (t^4 * _)
  calc
    _ = (t*s)^3 * (t * (a.val ⟨z,h⟩ * b.val ⟨z,h⟩)) := by rw [e,one_pow,one_mul]
    _ = _ := by ring

def bilinear (V : (Space K).Opens) :
    ↥(left K V) →ₗ[Γ(Space K,V)] ↥(right K V) →ₗ[Γ(Space K,V)] ↥(out K V) where
  toFun a :=
    { toFun := product K V a
      map_add' := fun b c => Subtype.ext (funext fun x => mul_add _ _ _)
      map_smul' := fun r b => Subtype.ext (funext fun x =>
        mul_left_comm (a.val x) ((Space K).germOs V x.val x.property r) (b.val x)) }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    exact Subtype.ext (funext fun x => add_mul _ _ _)
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    exact Subtype.ext (funext fun x => mul_assoc ((Space K).germOs V x.val x.property r)
      (a.val x) (b.val x))

abbrev source := Powers.rawTensor (negativeThree K) (positiveFour K)
def pairing : source K ⟶ (err K).val where
  app V := ModuleCat.ofHom (R := Γ(Space K,V.unop))
    (X := TensorProduct Γ(Space K,V.unop) ↥(left K V.unop) ↥(right K V.unop))
    (Y := ↥(out K V.unop)) (TensorProduct.lift (bilinear K V.unop))
  naturality := by
    intro V W i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    revert m
    change ∀ m : TensorProduct Γ(Space K,V.unop) ↥(left K V.unop) ↥(right K V.unop), _
    intro m
    induction m using TensorProduct.inductionOn with
    | add a b ha hb => erw [map_add,map_add,ha,hb]
    | tmul a b => rfl

theorem local_pairing (i : I) (V : (Space K).Opens) (hv : V ≤ U K i) :
    Function.Bijective ⇑((pairing K).app (Opposite.op V)).hom := by
  let a := basic (coordinates K) i V hv
  let b := Frames.basic (Divisor.fourth K) i V
  let c := Frames.basic (coordinates K) i V
  have eq : product K V a b = c := by
    refine Subtype.ext (funext fun x => ?_)
    change (coordinates K).t i x.val ^ 3 * (coordinates K).s i x.val ^ 4 =
      (coordinates K).s i x.val
    rw [pow_succ _ 3,← mul_assoc,← mul_pow,(coordinates K).unit i x.val (hv x.property),
      one_pow,one_mul]
  let f := TensorProduct.lift (bilinear K V)
  let g := fun r : Γ(Space K,V) => r • TensorProduct.tmul Γ(Space K,V) a b
  have hg : Function.Bijective g := Powers.bijective_pure a b
    (on_open _ _ _ hv) (Frames.on_open _ _ _ hv)
  have he : f ∘ g = (fun r : Γ(Space K,V) => r • c) := by
    funext r
    change f (r • _) = _
    rw [map_smul]
    exact congrArg (r • ·) eq
  have h : Function.Bijective (f ∘ g) := by
    rw [he]
    exact Frames.on_open _ _ _ hv
  exact (Function.Bijective.of_comp_iff f hg).mp h

theorem cancellation :
    Nonempty (tensor (negativeThree K) (positiveFour K) ≅ err K) := by
  apply raw_iso (M := err K) (pairing K)
  intro V x hx
  obtain ⟨i,hi⟩ := covers (j K x)
  exact ⟨V ⊓ U K i,⟨hx,hi⟩,inf_le_left,local_pairing K i _ inf_le_right⟩

theorem reduce (hc : FixedRank.Canonical (π K) (negativeThree K)) :
    Nonempty (FixedRank.logCanonicalBundle (π K) (boundary K) ≅ err K) :=
  chosen_log K hc (cancellation K)
end InverseCube

namespace Canon
theorem jacobian {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (a : M [⋀^Fin 2]→ₗ[R] N) (x u v : R)
    (dx dy du dv : M) (h : v*x = 1)
    (hu : x • du + u • dx = dy) (hv : v • dx + x • dv = 0) :
    a ![du,dv] = v^3 • a ![dx,dy] := by
  have swap (r s : M) : a ![s,r] = -a ![r,s] := by
    have he : ![s,r] = ![r,s] ∘ Equiv.swap 0 1 := by
      funext i
      fin_cases i <;> simp
    exact (congrArg a he).trans (a.map_swap _ (by decide : (0:Fin 2) ≠ 1))
  have ez : a ![(0:M),du] = 0 := by
    simpa using a.map_vecCons_smul ![du] (0:R) du
  have eq : a ![dx,dx] = 0 :=
    a.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have e : x • a ![du,dv] = v • a ![dx,du] := by
    have he := congrArg (fun m => a ![m,du]) hv
    rw [a.map_vecCons_add,a.map_vecCons_smul,a.map_vecCons_smul,ez,swap du dv,smul_neg] at he
    exact (sub_eq_zero.mp (show v • a ![dx,du] - x • a ![du,dv] = 0 by rw [sub_eq_add_neg]; exact he)).symm
  have f : a ![dx,dy] = x • a ![dx,du] := by
    rw [swap dy dx,← hu,a.map_vecCons_add,a.map_vecCons_smul,a.map_vecCons_smul,
      eq,smul_zero,add_zero,swap dx du,smul_neg,neg_neg]
  rw [f,← mul_smul,show v^3*x = v*v from by rw [pow_succ,mul_assoc,h,mul_one,pow_two],
    mul_smul,← e,← mul_smul,h,one_smul]

omit [NumberField K] [NumberField F]
def ratioOn {V : (Space K).Opens} {i : I} (hi : V ≤ U K i) (j : I) : Γ(Space K,V) :=
  (Space K).presheaf.map (homOfLE hi).op (localCoeff K i j)

theorem overlap_mul {V : (Space K).Opens} {i j : I} (hi : V ≤ U K i)
    (hj : V ≤ U K j) (l : I) :
    ratioOn K hi j * ratioOn K hj l = ratioOn K hi l := by
  apply TopCat.Presheaf.section_ext (Space K).sheaf V
  intro x hx
  have e (a b : I) (ha : V ≤ U K a) :
      (Space K).presheaf.germ V x hx (ratioOn K ha b) = atRatio K a b x (ha hx) :=
    (Space K).presheaf.germ_res_apply (homOfLE ha) x hx _
  refine (map_mul ((Space K).presheaf.germ V x hx).hom _ _).trans ?_
  exact (congrArg₂ (· * ·) (e _ _ hi) (e _ _ hj)).trans
    ((ratio_trans K i j l x (hi hx) (hj hx)).trans (e _ _ hi).symm)

theorem overlap_inv {V : (Space K).Opens} {i j : I} (hi : V ≤ U K i)
    (hj : V ≤ U K j) : ratioOn K hj i * ratioOn K hi j = 1 := by
  rw [overlap_mul]
  apply TopCat.Presheaf.section_ext (Space K).sheaf V
  intro x hx
  exact ((Space K).presheaf.germ_res_apply (homOfLE hj) x hx (localCoeff K j j)).trans
    ((diagonal K j x (hj hx)).trans (map_one ((Space K).presheaf.germ V x hx).hom).symm)

theorem overlap_top {V : (Space K).Opens} {i j : I} (hi : V ≤ U K i)
    (hj : V ≤ U K j) (l : I) {M N : (Space K).Modules}
    (d : Differential.rel (π K) M.val) (a : Alt M N 2) :
    let D : Γ(Space K,V) →+ Γ(M,V) := d.d (X := Opposite.op V)
    a.app V ![D (ratioOn K hj l),D (ratioOn K hj i)] =
      ratioOn K hj i ^ 3 • a.app V ![D (ratioOn K hi j),D (ratioOn K hi l)] := by
  intro D
  apply jacobian _ (ratioOn K hi j) (ratioOn K hj l) _ _ _ _ _ (overlap_inv K hi hj)
  · exact (d.d_mul (X := Opposite.op V) (ratioOn K hi j) (ratioOn K hj l)).symm.trans
      (congrArg D (overlap_mul K hi hj l))
  · exact (d.d_mul (X := Opposite.op V) (ratioOn K hj i) (ratioOn K hi j)).symm.trans
      ((congrArg D (overlap_inv K hi hj)).trans (d.d_one _))

open scoped Classical
theorem overlap_frame {V : (Space K).Opens} {i j : I} (hi : V ≤ U K i)
    (hj : V ≤ U K j) :
    InverseCube.basic (coordinates K) j V hj =
      ratioOn K hj i ^ 3 • InverseCube.basic (coordinates K) i V hi := by
  apply Subtype.ext
  funext x
  change (coordinates K).t j x.val ^ 3 = (Space K).germOs V x.val x.property
    (ratioOn K hj i ^ 3) * (coordinates K).t i x.val ^ 3
  rw [map_pow,← mul_pow]
  apply congrArg (fun z : (Space K).Os x.val => z ^ 3)
  have e : (Space K).germOs V x.val x.property (ratioOn K hj i) =
      atRatio K j i x.val (hj x.property) :=
    (Space K).presheaf.germ_res_apply (homOfLE hj) x.val x.property _
  rw [e]
  change (if h : x.val ∈ U K j then atRatio K j (chooseChart K x.val) x.val h else 0) =
    _ * (if h : x.val ∈ U K i then atRatio K i (chooseChart K x.val) x.val h else 0)
  rw [dite_eq_left (hj x.property),dite_eq_left (hi x.property),ratio_trans]
end Canon

end R31Plane56

open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
namespace R31Plane56
namespace Differential
open PresheafOfModulesOfCommRing.DifferentialsConstruction
variable (K : Type) [Field K]

def base : (CategoryTheory.Functor.const (Space K).Opensᵒᵖ).obj (.of K) ⟶ (Space K).presheaf where
  app V := (Scheme.ΓSpecIso (.of K)).inv ≫ (constants (π K)).app V
  naturality U V i := by
    have h := (constants (π K)).naturality i
    dsimp at h ⊢
    rw [Category.id_comp] at h
    rw [Category.id_comp,Category.assoc,← h]

abbrev forms := relativeDifferentials' (base K)
abbrev der := derivation' (base K)
abbrev Ω (V : (Space K).Opens) := ↑((forms K).obj (Opposite.op V))
abbrev δ (V : (Space K).Opens) : Γ(Space K,V) →+ Ω K V := (der K).d (X := Opposite.op V)

theorem onto_poly (i : I) : Function.Surjective (Degree.asPoly K i) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨_,Degree.asPoly_constant K i a⟩
  | add p q hp hq =>
    obtain ⟨s,rfl⟩ := hp
    obtain ⟨t,rfl⟩ := hq
    exact ⟨s+t,map_add _ _ _⟩
  | mul_X p j hp =>
    obtain ⟨s,rfl⟩ := hp
    refine ⟨s * localCoeff K i j,?_⟩
    rw [map_mul,Degree.asPoly_ratio]
    simp [vars,j.property]

def chartRing (i : I) := RingEquiv.ofBijective (Degree.asPoly K i)
  ⟨Degree.asPoly_inj K i,onto_poly K i⟩

theorem loc_basis {σ A B : Type} [CommRing A] [CommRing B] [Algebra K B]
    [Algebra A B] (e : A ≃+* MvPolynomial σ K) (s : A) [IsLocalization.Away s B]
    (h : ∀ k, algebraMap K B k = algebraMap A B (e.symm (C k))) :
    ∃ b : Module.Basis σ B (KaehlerDifferential K B),
      ∀ i, b i = KaehlerDifferential.D K B (algebraMap A B (e.symm (X i))) := by
  let R := MvPolynomial σ K
  let S := (Submonoid.powers s).map e
  let _ : Algebra R B := ((algebraMap A B).comp e.symm.toRingHom).toAlgebra
  have : IsLocalization S B := IsLocalization.isLocalization_of_base_ringEquiv
    (Submonoid.powers s) B e
  have : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq' (RingHom.ext h)
  let f := KaehlerDifferential.map K K R B
  have : IsLocalizedModule S f := KaehlerDifferential.isLocalizedModule_map K R B S
  refine ⟨Module.Basis.ofIsLocalizedModule B S f (KaehlerDifferential.mvPolynomialBasis K σ),?_⟩
  intro i
  rw [Module.Basis.ofIsLocalizedModule_apply,KaehlerDifferential.mvPolynomialBasis_apply]
  exact KaehlerDifferential.map_D K K R B _

theorem raw_basis (i : I) (s : Γ(Space K,U K i)) :
    let V := (Space K).basicOpen s
    let h : V ≤ U K i := (Space K).basicOpen_le s
    ∃ b : Module.Basis (J i) Γ(Space K,V) (Ω K V),
      ∀ j, b j = δ K V (Canon.ratioOn K h j) := by
  intro V h
  let A := Γ(Space K,U K i)
  let B := Γ(Space K,V)
  let f := ((Space K).presheaf.map (homOfLE h).op).hom
  let _ : Algebra K B := ((base K).app (Opposite.op V)).hom.toAlgebra
  let _ : Algebra A B := f.toAlgebra
  have : IsLocalization.Away s B := (affine_U K i).isLocalization_basicOpen s
  have hK (k : K) : algebraMap K B k = algebraMap A B ((chartRing K i).symm (C k)) := by
    have e : (chartRing K i).symm (C k) =
        (base K).app (Opposite.op (U K i)) k := by
      apply (chartRing K i).injective
      rw [RingEquiv.apply_symm_apply]
      exact (Degree.asPoly_constant K i k).symm
    rw [e]
    exact ConcreteCategory.congr_hom ((base K).naturality (homOfLE h).op) k
  obtain ⟨b,hb⟩ := loc_basis K (chartRing K i) s hK
  refine ⟨b,?_⟩
  intro j
  have e : (chartRing K i).symm (X j) = localCoeff K i j := by
    apply (chartRing K i).injective
    rw [RingEquiv.apply_symm_apply]
    exact ((Degree.asPoly_ratio K i j).trans (by simp [vars,j.property])).symm
  exact (hb j).trans (congrArg (fun x => KaehlerDifferential.D K B (algebraMap A B x)) e)

abbrev ΩY : (Space K).Modules :=
  (PresheafOfModules.sheafification (𝟙 (Space K).ringCatSheaf.obj)).obj (forms K)
abbrev eta : forms K ⟶ (ΩY K).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (Space K).ringCatSheaf.obj)).unit.app (forms K)

variable {K} {M : PresheafOfModulesOfCommRing (Space K).presheaf}
abbrev absolute (M : PresheafOfModulesOfCommRing (Space K).presheaf) :=
  PresheafOfModulesOfCommRing.Derivation (F := 𝟭 _) M (base K)

def fromBase (d : absolute M) : rel (π K) M := toRel _ (field_onto K)
  { d := d.d
    d_mul := d.d_mul
    d_map := d.d_map
    d_app := by
      intro V r
      obtain ⟨k,rfl⟩ := Sp.global.surjective r
      exact d.d_app (X := V) k }

def toBase (d : rel (π K) M) : absolute M where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app := by
    intro V k
    exact (toAbs _ d).d_app (X := V) (Sp.global k)

variable (K)
abbrev deriv : rel (π K) (ΩY K).val := (fromBase (der K)).postcomp (eta K)

theorem universal : IsKaehlerDifferentialSheaf (π K) (ΩY K) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (Space K).ringCatSheaf.obj)
  let u := isUniversal' (base K)
  refine ⟨deriv K,?_⟩
  intro N
  let e := adj.homEquiv (forms K) N
  have hh (f : ΩY K ⟶ N) : e f = eta K ≫ f.val := adj.homEquiv_unit _ _ f
  constructor
  · intro f g he
    apply e.injective
    apply u.postcomp_injective
    rw [hh,hh]
    exact congrArg toBase he
  · intro d'
    obtain ⟨f,hf⟩ := e.surjective (u.desc (toBase d'))
    refine ⟨f,?_⟩
    have h : (der K).postcomp (eta K ≫ f.val) = toBase d' :=
      (congrArg (fun a : forms K ⟶ N.val => (der K).postcomp a)
        ((hh f).symm.trans hf)).trans (u.fac _)
    exact congrArg fromBase h

def D (V : (Space K).Opens) : Γ(Space K,V) →+ Γ(ΩY K,V) := (deriv K).d (X := Opposite.op V)
abbrev OX (V : (Space K).Opens) := ↑Γ(Space K,V)
abbrev DX (V : (Space K).Opens) := ↑Γ(ΩY K,V)

variable {K}
def lin {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a b : M) : R × R →ₗ[R] M :=
  (LinearMap.fst R R R).smulRight a + (LinearMap.snd R R R).smulRight b

theorem twice {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) : Function.Bijective (lin (R := R) (b 0) (b 1)) := by
  let f : R × R → (Fin 2 → R) := fun p => ![p.1,p.2]
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y h => Prod.ext (congrFun h 0) (congrFun h 1)
    · exact fun g => ⟨(g 0,g 1),by funext i; fin_cases i <;> rfl⟩
  have h : (fun x => b.equivFun.symm (f x)) = ⇑(lin (R := R) (b 0) (b 1)) := by
    funext x
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_two]
    rfl
  rw [← h]
  exact b.equivFun.symm.bijective.comp hf

variable (K)
def cyclic (i : I) : Fin 2 ≃ J i := by
  have h : ∀ n : Fin 2, (if n = 0 then i+1 else i+2) ≠ i := by
    intro n
    fin_cases i <;> fin_cases n <;> decide
  let f : Fin 2 → J i := fun n => ⟨_,h n⟩
  refine Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨?_,?_⟩)
  · intro m n he
    have e := congrArg Subtype.val he
    change (if m = 0 then i+1 else i+2) = (if n = 0 then i+1 else i+2) at e
    fin_cases i <;> fin_cases m <;> fin_cases n <;> first | rfl | contradiction
  · fin_cases i <;> decide

abbrev xform {V : (Space K).Opens} {i : I} (h : V ≤ U K i) (m : Fin 2) :=
  D K V (Canon.ratioOn K h (cyclic i m))
def expand {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    OX K V × OX K V →ₗ[OX K V] DX K V := lin (xform K h 0) (xform K h 1)
def rawlin {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    OX K V × OX K V →ₗ[OX K V] Ω K V :=
  lin (δ K V (Canon.ratioOn K h (cyclic i 0))) (δ K V (Canon.ratioOn K h (cyclic i 1)))

theorem rawfree (i : I) (s : Γ(Space K,U K i)) :
    Function.Bijective (rawlin K ((Space K).basicOpen_le s)) := by
  obtain ⟨b,hb⟩ := raw_basis K i s
  have he := twice (b.reindex (cyclic i).symm)
  rw [Module.Basis.reindex_apply,Module.Basis.reindex_apply,hb,hb] at he
  exact he

def res {V W : (Space K).Opens} (j : W ⟶ V) (p : OX K V × OX K V) :
    OX K W × OX K W :=
  ((Space K).presheaf.map j.op p.1,(Space K).presheaf.map j.op p.2)

theorem ratioRes {V W : (Space K).Opens} {i : I} (h : V ≤ U K i) (j : W ⟶ V) (l : I) :
    (Space K).presheaf.map j.op (Canon.ratioOn K h l) = Canon.ratioOn K (j.le.trans h) l :=
  (ConcreteCategory.congr_hom ((Space K).presheaf.map_comp (homOfLE h).op j.op)
    (localCoeff K i l)).symm

theorem xres {V W : (Space K).Opens} {i : I} (h : V ≤ U K i) (j : W ⟶ V) (l : Fin 2) :
    (ΩY K).presheaf.map j.op (xform K h l) = xform K (j.le.trans h) l :=
  ((deriv K).d_map j.op (Canon.ratioOn K h (cyclic i l))).symm.trans
    (congrArg (D K W) (ratioRes K h j _))

theorem expand_res {V W : (Space K).Opens} {i : I} (h : V ≤ U K i)
    (j : W ⟶ V) (p : OX K V × OX K V) :
    (ΩY K).presheaf.map j.op (expand K h p) = expand K (j.le.trans h) (res K j p) := by
  change (ΩY K).presheaf.map j.op (p.1 • xform K h 0 + p.2 • xform K h 1) = _
  rw [map_add,Scheme.Modules.map_smul,Scheme.Modules.map_smul,xres,xres]
  rfl

abbrev η := (PresheafOfModules.toPresheaf (Space K).ringCatSheaf.obj).map (eta K)
theorem factor {V : (Space K).Opens} {i : I} (h : V ≤ U K i) (p : OX K V × OX K V) :
    (η K).app (Opposite.op V) (rawlin K h p) = expand K h p := by
  let f : Ω K V →ₗ[OX K V] DX K V := ((eta K).app (Opposite.op V)).hom
  change f (p.1 • _ + p.2 • _) = _
  rw [map_add,map_smul,map_smul]
  rfl

theorem raw_res {V W : (Space K).Opens} {i : I} (h : V ≤ U K i)
    (j : W ⟶ V) (p : OX K V × OX K V) :
    (forms K).presheaf.map j.op (rawlin K h p) = rawlin K (j.le.trans h) (res K j p) := by
  have eq (l : I) : (forms K).presheaf.map j.op (δ K V (Canon.ratioOn K h l)) =
      δ K W (Canon.ratioOn K (j.le.trans h) l) :=
    ((der K).d_map j.op (Canon.ratioOn K h l)).symm.trans
      (congrArg (δ K W) (ratioRes K h j _))
  have he (c : OX K V) (m : Ω K V) :
      (forms K).presheaf.map j.op (c • m) =
        (Space K).presheaf.map j.op c • (show Ω K W from (forms K).presheaf.map j.op m) :=
    (forms K).map_smul j.op c m
  change (forms K).presheaf.map j.op
    (p.1 • δ K V (Canon.ratioOn K h (cyclic i 0)) + p.2 • δ K V (Canon.ratioOn K h (cyclic i 1))) = _
  erw [map_add,he,he,eq,eq]
  rfl

theorem independent {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    Function.Injective (expand K h) := by
  intro a b he
  rw [← factor,← factor K h b] at he
  have hin : Presheaf.IsLocallyInjective (Powers.site (Space K)) (η K) :=
    ((Powers.site (Space K)).W_toSheafify (forms K).presheaf).isLocallyInjective
  have e (x : Space K) (hx : x ∈ V) : ∃ W : (Space K).Opens, ∃ j : W ⟶ V,
      x ∈ W ∧ res K j a = res K j b := by
    obtain ⟨T,k,hk,ht⟩ := hin.equalizerSieve_mem (X := Opposite.op V) _ _ he x hx
    obtain ⟨s,hs,hx'⟩ := (affine_U K i).exists_basicOpen_le (⟨x,ht⟩ : ↥T) (h hx)
    let l := homOfLE hs
    refine ⟨_,l ≫ k,hx',?_⟩
    apply (rawfree K i s).1
    have he' : (forms K).presheaf.map (l ≫ k).op (rawlin K h a) =
        (forms K).presheaf.map (l ≫ k).op (rawlin K h b) := by
      exact (ConcreteCategory.congr_hom ((forms K).presheaf.map_comp k.op l.op) _).trans
        ((congrArg ((forms K).presheaf.map l.op) hk).trans
          (ConcreteCategory.congr_hom ((forms K).presheaf.map_comp k.op l.op) _).symm)
    exact (raw_res K h (l ≫ k) a).symm.trans (he'.trans (raw_res K h _ b))
  apply Prod.ext
  · apply TopCat.Presheaf.section_ext (Space K).sheaf V
    intro x hx
    obtain ⟨W,j,hy,hj⟩ := e x hx
    exact ((Space K).presheaf.germ_res_apply j x hy a.1).symm.trans
      ((congrArg ((Space K).presheaf.germ W x hy) (congrArg Prod.fst hj)).trans
        ((Space K).presheaf.germ_res_apply j x hy b.1))
  · apply TopCat.Presheaf.section_ext (Space K).sheaf V
    intro x hx
    obtain ⟨W,j,hy,hj⟩ := e x hx
    exact ((Space K).presheaf.germ_res_apply j x hy a.2).symm.trans
      ((congrArg ((Space K).presheaf.germ W x hy) (congrArg Prod.snd hj)).trans
        ((Space K).presheaf.germ_res_apply j x hy b.2))

theorem local_pair {V : (Space K).Opens} {i : I} (h : V ≤ U K i) (z : DX K V) (x : ↥V) :
    ∃ W : (Space K).Opens, ∃ j : W ⟶ V, x.val ∈ W ∧ ∃ c : OX K W × OX K W,
      expand K (j.le.trans h) c = (ΩY K).presheaf.map j.op z := by
  have hs : Presheaf.IsLocallySurjective (Powers.site (Space K)) (η K) :=
    ((Powers.site (Space K)).W_toSheafify (forms K).presheaf).isLocallySurjective
  obtain ⟨T,k,⟨u,hu⟩,ht⟩ := hs.imageSieve_mem (U := V) z x.val x.property
  obtain ⟨s,hs',hx'⟩ := (affine_U K i).exists_basicOpen_le (⟨x.val,ht⟩ : ↥T) (h x.property)
  let l := homOfLE hs'
  obtain ⟨p,hp⟩ := (rawfree K i s).2 ((forms K).presheaf.map l.op u)
  refine ⟨_,l ≫ k,hx',p,?_⟩
  rw [← factor]
  exact (congrArg ((η K).app _) hp).trans
    ((ConcreteCategory.congr_hom ((η K).naturality l.op) u).trans
      ((congrArg ((ΩY K).presheaf.map l.op) hu).trans
        (ConcreteCategory.congr_hom ((ΩY K).presheaf.map_comp k.op l.op) z).symm))

theorem span {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    Function.Surjective (expand K h) := by
  intro z
  choose W j hx c hc using local_pair K h z
  have hl : V ≤ iSup W := fun x hv =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hv⟩,hx ⟨x,hv⟩⟩
  have he (x : ↥V) {O : (Space K).Opens} (k : O ⟶ W x) :
      expand K (k.le.trans ((j x).le.trans h)) (res K k (c x)) =
      (ΩY K).presheaf.map (k ≫ j x).op z := by
    rw [← expand_res K ((j x).le.trans h) k,hc]
    exact (ConcreteCategory.congr_hom ((ΩY K).presheaf.map_comp (j x).op k.op) z).symm
  have hcomp (x y : ↥V) :
      res K (homOfLE (show W x ⊓ W y ≤ W x from inf_le_left)) (c x) =
      res K (homOfLE (show W x ⊓ W y ≤ W y from inf_le_right)) (c y) := by
    apply independent K (inf_le_left.trans ((j x).le.trans h))
    exact (he x (homOfLE inf_le_left)).trans (he y (homOfLE inf_le_right)).symm
  obtain ⟨a,ha,_⟩ := (Space K).sheaf.existsUnique_gluing' W V j hl (fun x => (c x).1)
    (fun x y => congrArg Prod.fst (hcomp x y))
  obtain ⟨b,hb,_⟩ := (Space K).sheaf.existsUnique_gluing' W V j hl (fun x => (c x).2)
    (fun x y => congrArg Prod.snd (hcomp x y))
  refine ⟨(a,b),?_⟩
  apply TopCat.Presheaf.section_ext (Divisor.sh (ΩY K)) V
  intro x xh
  let p : ↥V := ⟨x,xh⟩
  have eq : (ΩY K).presheaf.map (j p).op (expand K h (a,b)) =
      (ΩY K).presheaf.map (j p).op z := by
    rw [expand_res,show res K (j p) (a,b) = c p from Prod.ext (ha p) (hb p),hc]
  exact ((ΩY K).presheaf.germ_res_apply (j p) x (hx p) _).symm.trans
    ((congrArg ((ΩY K).presheaf.germ (W p) x (hx p)) eq).trans
      ((ΩY K).presheaf.germ_res_apply (j p) x (hx p) _))

def basis {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    (OX K V × OX K V) ≃ₗ[OX K V] DX K V :=
  LinearEquiv.ofBijective _ ⟨independent K h,span K h⟩

theorem basis_apply {V : (Space K).Opens} {i : I} (h : V ≤ U K i) (p : OX K V × OX K V) :
    basis K h p = p.1 • xform K h 0 + p.2 • xform K h 1 := rfl

attribute [local instance] OAI.NumberTheory.Vojta.instModuleOStalk

abbrev st (i : I) (x : Space K) (hx : x ∈ U K i) (l : Fin 2) :=
  germ (ΩY K) (xform K (i := i) le_rfl l) x hx

theorem germ_expand {V : (Space K).Opens} {i : I} (h : V ≤ U K i)
    (x : Space K) (hx : x ∈ V) (p : OX K V × OX K V) :
    germ (ΩY K) (expand K h p) x hx =
      lin (R := O x) (st K i x (h hx) 0) (st K i x (h hx) 1)
        (Divisor.og V x hx p.1,Divisor.og V x hx p.2) := by
  have e (l : Fin 2) : germ (ΩY K) (xform K h l) x hx = st K i x (h hx) l := by
    rw [← xres K (i := i) le_rfl (homOfLE h)]
    exact (ΩY K).presheaf.germ_res_apply _ x hx _
  have eh (r : OX K V) (l : Fin 2) :
      germ (ΩY K) (r • xform K h l) x hx = Divisor.og V x hx r • st K i x (h hx) l :=
    (PresheafOfModules.germ_smul (ΩY K).val x V hx r (xform K h l)).trans
      (congrArg (fun t : stalk (ΩY K) x => Divisor.og V x hx r • t) (e l))
  exact (map_add ((ΩY K).presheaf.germ V x hx).hom (p.1 • xform K h 0)
    (p.2 • xform K h 1)).trans (congrArg₂ (· + ·) (eh p.1 0) (eh p.2 1))

theorem rank : IsLocallyFreeOfRank (ΩY K) 2 := by
  intro x
  obtain ⟨i,hi⟩ := covers (j K x)
  refine ⟨U K i,hi,xform K le_rfl,?_⟩
  intro y hy
  let f := lin (R := O y) (st K i y hy 0) (st K i y hy 1)
  have hin : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨r,s⟩ hrs
    obtain ⟨W,hw,a,b,rfl,rfl⟩ := Divisor.common r s
    let V := W ⊓ U K i
    have hv : y ∈ V := ⟨hw,hy⟩
    let l := homOfLE (show V ≤ W from inf_le_left)
    let p := res K l (a,b)
    have hp : (Divisor.og V y hv p.1,Divisor.og V y hv p.2) =
        (Divisor.og W y hw a,Divisor.og W y hw b) :=
      Prod.ext ((Space K).presheaf.germ_res_apply l y hv a) ((Space K).presheaf.germ_res_apply l y hv b)
    let h : V ≤ U K i := inf_le_right
    have he : germ (ΩY K) (expand K h p) y hv = germ (ΩY K) 0 y hv :=
      (germ_expand K h y hv p).trans ((congrArg f hp).trans
        (hrs.trans (map_zero ((ΩY K).presheaf.germ V y hv).hom).symm))
    obtain ⟨T,ht,k,k',hk⟩ := (ΩY K).presheaf.germ_eq y hv hv _ _ he
    have hz : res K k p = 0 := by
      apply independent K (k.le.trans h)
      rw [← expand_res K h k,map_zero]
      exact hk.trans (map_zero _)
    have z (c : OX K V) (hc : (Space K).presheaf.map k.op c = 0) : Divisor.og V y hv c = 0 :=
      ((Space K).presheaf.germ_res_apply k y ht c).symm.trans
        ((congrArg ((Space K).presheaf.germ T y ht) hc).trans (map_zero _))
    exact hp.symm.trans (Prod.ext (z p.1 (congrArg Prod.fst hz)) (z p.2 (congrArg Prod.snd hz)))
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨W,hw,t,ht⟩ := (ΩY K).presheaf.exists_germ_eq (x := y) z
    let V := W ⊓ U K i
    have hv : y ∈ V := ⟨hw,hy⟩
    let j := homOfLE (show V ≤ W from inf_le_left)
    have h : V ≤ U K i := inf_le_right
    obtain ⟨p,hp⟩ := span K h ((ΩY K).presheaf.map j.op t)
    exact ⟨_,(germ_expand K h y hv p).symm.trans
      ((congrArg ((ΩY K).presheaf.germ V y hv) hp).trans
        (((ΩY K).presheaf.germ_res_apply j y hv t).trans ht))⟩
  let e := LinearEquiv.ofBijective f ⟨hin,hsurj⟩
  refine ⟨(Module.Basis.finTwoProd (O y)).map e,?_⟩
  intro l
  rw [Module.Basis.map_apply]
  change _ = st K i y hy l
  fin_cases l
  · change e ((Module.Basis.finTwoProd (O y)) 0) = _
    rw [Module.Basis.finTwoProd_zero]
    change (1 : O y) • st K i y hy 0 + (0 : O y) • st K i y hy 1 = _
    rw [one_smul,zero_smul,add_zero]
    rfl
  · change e ((Module.Basis.finTwoProd (O y)) 1) = _
    rw [Module.Basis.finTwoProd_one]
    change (0 : O y) • st K i y hy 0 + (1 : O y) • st K i y hy 1 = _
    rw [one_smul,zero_smul,zero_add]
    rfl

theorem determinant {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (a : M [⋀^Fin 2]→ₗ[R] N) (x y : M) (p q : R × R) :
    a ![p.1 • x + p.2 • y,q.1 • x + q.2 • y] =
      (p.1*q.2 - p.2*q.1) • a ![x,y] := by
  have swap (r s : M) : a ![s,r] = -a ![r,s] := by
    have he : ![s,r] = ![r,s] ∘ Equiv.swap 0 1 := by funext i; fin_cases i <;> simp
    exact (congrArg a he).trans (a.map_swap _ (by decide : (0:Fin 2) ≠ 1))
  have ez (r : M) : a ![r,r] = 0 := a.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [a.map_vecCons_add,a.map_vecCons_smul,a.map_vecCons_smul,
    swap _ x,swap _ y,a.map_vecCons_add,a.map_vecCons_add,a.map_vecCons_smul,
    a.map_vecCons_smul,a.map_vecCons_smul,a.map_vecCons_smul,ez,ez,swap x y,
    smul_zero,smul_zero,zero_add,add_zero]
  rw [sub_smul,mul_smul,mul_smul,sub_eq_add_neg]
  simp only [smul_neg,neg_neg]

def det {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    DX K V [⋀^Fin 2]→ₗ[OX K V] OX K V :=
  ((Module.Basis.finTwoProd (OX K V)).map (basis K h)).det

theorem xvec {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    xform K h = ![xform K h 0,xform K h 1] := by funext l; fin_cases l <;> rfl

theorem det_self {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    det K h (xform K h) = 1 := by
  let b := (Module.Basis.finTwoProd (OX K V)).map (basis K h)
  have hb : ⇑b = xform K h := by
    funext j
    rw [show b = _ from rfl,Module.Basis.map_apply,basis_apply]
    fin_cases j
    · change (Module.Basis.finTwoProd (OX K V) 0).1 • _ +
        (Module.Basis.finTwoProd (OX K V) 0).2 • _ = xform K h 0
      rw [Module.Basis.finTwoProd_zero]
      simp
    · change (Module.Basis.finTwoProd (OX K V) 1).1 • _ +
        (Module.Basis.finTwoProd (OX K V) 1).2 • _ = xform K h 1
      rw [Module.Basis.finTwoProd_one]
      simp
  exact (congrArg (det K h) hb).symm.trans b.det_self

theorem det_rule {V : (Space K).Opens} {i : I} (h : V ≤ U K i)
    {N : Type} [AddCommGroup N] [Module (OX K V) N]
    (a : DX K V [⋀^Fin 2]→ₗ[OX K V] N) (v : Fin 2 → DX K V) :
    a v = let p := (basis K h).symm (v 0)
          let q := (basis K h).symm (v 1)
          (p.1*q.2-p.2*q.1) • a (xform K h) := by
  let p := (basis K h).symm (v 0)
  let q := (basis K h).symm (v 1)
  have e : ![basis K h p,basis K h q] = v := by
    funext l
    fin_cases l
    · exact (basis K h).apply_symm_apply _
    · exact (basis K h).apply_symm_apply _
  have hh := determinant a (xform K h 0) (xform K h 1) p q
  exact (congrArg a e).symm.trans (hh.trans
    (congrArg ((p.1*q.2-p.2*q.1) • ·) (congrArg a (xvec K h).symm)))

theorem coeff_formula {V : (Space K).Opens} {i : I} (h : V ≤ U K i)
    (v : Fin 2 → DX K V) :
    det K h v = let p := (basis K h).symm (v 0)
                let q := (basis K h).symm (v 1)
                p.1*q.2-p.2*q.1 := by
  rw [det_rule K h (det K h),det_self,smul_eq_mul,mul_one]

theorem top_rule {V : (Space K).Opens} {i : I} (h : V ≤ U K i)
    {N : Type} [AddCommGroup N] [Module (OX K V) N]
    (a : DX K V [⋀^Fin 2]→ₗ[OX K V] N) (v : Fin 2 → DX K V) :
    a v = det K h v • a (xform K h) := by
  rw [coeff_formula]
  exact det_rule K h a v

theorem step {V : (Space K).Opens} {i j : I} (hi : V ≤ U K i) (hj : V ≤ U K j)
    (he : j = i+1) {N : Type} [AddCommGroup N] [Module (OX K V) N]
    (a : DX K V [⋀^Fin 2]→ₗ[OX K V] N) :
    a (xform K hj) = Canon.ratioOn K hj i ^ 3 • a (xform K hi) := by
  subst j
  have h₁ : ((cyclic i 0).val : I) = i+1 := rfl
  have h₂ : ((cyclic i 1).val : I) = i+2 := rfl
  have h₃ : ((cyclic (i+1) 0).val : I) = i+2 := by fin_cases i <;> rfl
  have h₄ : ((cyclic (i+1) 1).val : I) = i := by fin_cases i <;> rfl
  rw [xvec K hj,xvec K hi]
  unfold xform
  rw [h₁,h₂,h₃,h₄]
  apply Canon.jacobian _ (Canon.ratioOn K hi (i+1)) (Canon.ratioOn K hj (i+2)) _ _ _ _ _
    (Canon.overlap_inv K hi hj)
  · exact ((deriv K).d_mul (X := Opposite.op V) (Canon.ratioOn K hi (i+1))
      (Canon.ratioOn K hj (i+2))).symm.trans (congrArg (D K V) (Canon.overlap_mul K hi hj _))
  · exact ((deriv K).d_mul (X := Opposite.op V) (Canon.ratioOn K hj i)
      (Canon.ratioOn K hi (i+1))).symm.trans
      ((congrArg (D K V) (Canon.overlap_inv K hi hj)).trans ((deriv K).d_one _))

theorem transition {V : (Space K).Opens} {i j : I} (hi : V ≤ U K i) (hj : V ≤ U K j)
    {N : Type} [AddCommGroup N] [Module (OX K V) N]
    (a : DX K V [⋀^Fin 2]→ₗ[OX K V] N) :
    a (xform K hj) = Canon.ratioOn K hj i ^ 3 • a (xform K hi) := by
  have h : ∀ i j : I, j = i ∨ j = i+1 ∨ i = j+1 := by decide
  rcases h i j with he|he|he
  · subst j
    have e : Canon.ratioOn K hi i = 1 := by
      unfold Canon.ratioOn localCoeff
      rw [ratio_self]
      exact (congrArg ((Space K).presheaf.map (homOfLE hi).op)
        (map_one ((R31Plane56.j K).app (chart i)).hom)).trans (map_one _)
    rw [e,one_pow,one_smul]
  · exact step K hi hj he a
  · rw [step K hj hi he a,← mul_smul,← mul_pow,Canon.overlap_inv,one_pow,one_smul]

abbrev rst {M : (Space K).Modules} {V W : (Space K).Opens} (k : W ⟶ V)
    (v : Fin 2 → Γ(M,V)) := fun j => M.presheaf.map k.op (v j)

theorem coord_res {V W : (Space K).Opens} {i : I} (h : V ≤ U K i) (k : W ⟶ V)
    (z : DX K V) : (basis K (k.le.trans h)).symm ((ΩY K).presheaf.map k.op z) =
      res K k ((basis K h).symm z) := by
  apply (basis K (k.le.trans h)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (congrArg ((ΩY K).presheaf.map k.op) ((basis K h).apply_symm_apply z)).symm.trans
    (expand_res K h k _)

theorem det_res {V W : (Space K).Opens} {i : I} (h : V ≤ U K i) (k : W ⟶ V)
    (v : Fin 2 → DX K V) :
    (Space K).presheaf.map k.op (det K h v) = det K (k.le.trans h) (rst K (M := ΩY K) k v) := by
  rw [coeff_formula,coeff_formula]
  dsimp only [rst]
  rw [coord_res,coord_res,map_sub,map_mul,map_mul]
  rfl

abbrev L := InverseCube.negativeThree K
abbrev frame {V : (Space K).Opens} {i : I} (h : V ≤ U K i) : Γ(L K,V) :=
  InverseCube.basic (coordinates K) i V h
theorem frame_res {V W : (Space K).Opens} {i : I} (h : V ≤ U K i) (k : W ⟶ V) :
    (L K).presheaf.map k.op (frame K h) = frame K (k.le.trans h) := rfl

theorem agree {V : (Space K).Opens} {i j : I} (hi : V ≤ U K i) (hj : V ≤ U K j)
    (v : Fin 2 → DX K V) :
    det K hi v • frame K hi = det K hj v • frame K hj := by
  have eq : frame K hj = Canon.ratioOn K hj i ^ 3 • frame K hi := Canon.overlap_frame K hi hj
  have ht := top_rule K hj (det K hi) v
  rw [transition K hi hj,det_self,smul_eq_mul,smul_eq_mul,mul_one] at ht
  rw [eq,← mul_smul,← ht]

variable {K} {M : (Space K).Modules} {V W : (Space K).Opens}

theorem by_chart (s t : Γ(M,V))
    (e : ∀ (i : I) (T : (Space K).Opens) (k : T ⟶ V), T ≤ U K i →
      M.presheaf.map k.op s = M.presheaf.map k.op t) : s = t := by
  apply TopCat.Presheaf.section_ext (Divisor.sh M) V
  intro x hx
  obtain ⟨i,hi⟩ := covers (j K x)
  let T := V ⊓ U K i
  let k := homOfLE (show T ≤ V from inf_le_left)
  have h : x ∈ T := ⟨hx,hi⟩
  exact (M.presheaf.germ_res_apply k x h s).symm.trans
    ((congrArg (M.presheaf.germ T x h) (e i T k inf_le_right)).trans
      (M.presheaf.germ_res_apply k x h t))

theorem paste (f : ∀ (i : I) (W : (Space K).Opens) (_ : W ⟶ V), W ≤ U K i → Γ(M,W))
    (hc : ∀ (i : I) (W : (Space K).Opens) (k : W ⟶ V) (hi : W ≤ U K i)
      (j : I) (T : (Space K).Opens) (l : T ⟶ W) (hj : T ≤ U K j),
      M.presheaf.map l.op (f i W k hi) = f j T (l ≫ k) hj) :
    ∃ s : Γ(M,V), ∀ (i : I) (W : (Space K).Opens) (k : W ⟶ V) (hi : W ≤ U K i),
      M.presheaf.map k.op s = f i W k hi := by
  let O (i : I) := V ⊓ U K i
  let k (i : I) := homOfLE (show O i ≤ V from inf_le_left)
  let t (i : I) := f i (O i) (k i) inf_le_right
  have hl : V ≤ iSup O := by
    intro x hx
    obtain ⟨i,hi⟩ := covers (j K x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  have hcomp : TopCat.Presheaf.IsCompatible M.presheaf O t := by
    intro i j
    exact (hc i _ (k i) inf_le_right i (O i ⊓ O j) (homOfLE inf_le_left)
      (inf_le_left.trans inf_le_right)).trans
        (hc j _ (k j) inf_le_right i _ (homOfLE inf_le_right) _).symm
  obtain ⟨s,hs,_⟩ := (Divisor.sh M).existsUnique_gluing' O V k hl t hcomp
  refine ⟨s,?_⟩
  intro i W u hi
  let l := homOfLE (show W ≤ O i from le_inf u.le hi)
  exact (ConcreteCategory.congr_hom (M.presheaf.map_comp (k i).op l.op) s).trans
    ((congrArg (M.presheaf.map l.op) (hs i)).trans (hc i _ (k i) inf_le_right i W l hi))

variable (K)

theorem restr {M : (Space K).Modules} {T V W : (Space K).Opens} (k : W ⟶ V) (l : T ⟶ W)
    (v : Fin 2 → Γ(M,V)) : rst K l (rst K k v) = rst K (l ≫ k) v :=
  funext fun i => (ConcreteCategory.congr_hom (M.presheaf.map_comp k.op l.op) (v i)).symm

theorem top_exists {V : (Space K).Opens} (v : Fin 2 → DX K V) :
    ∃ s : Γ(L K,V), ∀ (i : I) (W : (Space K).Opens) (k : W ⟶ V) (hi : W ≤ U K i),
      (L K).presheaf.map k.op s = det K hi (rst K k v) • frame K hi := by
  apply paste (M := L K) (V := V) (fun _ _ k hi => det K hi (rst K k v) • frame K hi)
  intro i W k hi j T l hj
  rw [Scheme.Modules.map_smul,det_res,frame_res,restr]
  exact agree K _ _ _

def top {V : (Space K).Opens} (v : Fin 2 → DX K V) := (top_exists K v).choose
theorem top_res {V : (Space K).Opens} (v : Fin 2 → DX K V)
    (i : I) (W : (Space K).Opens) (k : W ⟶ V) (hi : W ≤ U K i) :
    (L K).presheaf.map k.op (top K v) = det K hi (rst K k v) • frame K hi :=
  (top_exists K v).choose_spec _ _ _ _

theorem top_nat {V W : (Space K).Opens} (k : W ⟶ V) (v : Fin 2 → DX K V) :
    (L K).presheaf.map k.op (top K v) = top K (rst K k v) := by
  apply by_chart
  intro i T l hi
  exact (ConcreteCategory.congr_hom ((L K).presheaf.map_comp k.op l.op) (top K v)).symm.trans
    ((top_res K v i T (l ≫ k) hi).trans (by rw [top_res _ _ i T l hi,restr]))

theorem top_local {V : (Space K).Opens} {i : I} (h : V ≤ U K i) (v : Fin 2 → DX K V) :
    top K v = det K h v • frame K h := by
  have e := top_res K v i V (𝟙 _) h
  have er : rst K (𝟙 V) v = v := by
    funext j
    exact ConcreteCategory.congr_hom ((ΩY K).presheaf.map_id _) (v j)
  rw [er] at e
  exact (ConcreteCategory.congr_hom ((L K).presheaf.map_id _) (top K v)).symm.trans e

theorem update [DecidableEq (Fin 2)] {V W : (Space K).Opens} (k : W ⟶ V) (v : Fin 2 → DX K V)
    (m : Fin 2) (z : DX K V) : rst K k (Function.update v m z) =
    Function.update (rst K k v) m ((ΩY K).presheaf.map k.op z) := by
  funext i
  by_cases h : i = m <;> simp [rst,Function.update,h]

def wedge : Alt (ΩY K) (L K) 2 where
  app V := {
    toFun := top K
    map_update_add' := by
      intro inst v m z z'
      apply by_chart
      intro i W k hi
      rw [map_add,top_res K _ _ _ _ hi,top_res K _ _ _ _ hi,top_res K _ _ _ _ hi,
        update,update,update,map_add,AlternatingMap.map_update_add,add_smul]
    map_update_smul' := by
      intro inst v m r z
      apply by_chart
      intro i W k hi
      rw [Scheme.Modules.map_smul,top_res K _ _ _ _ hi,top_res K _ _ _ _ hi,
        update,update,Scheme.Modules.map_smul,AlternatingMap.map_update_smul,
        smul_eq_mul,mul_smul]
    map_eq_zero_of_eq' := by
      intro v l m he hn
      apply by_chart
      intro i W k hi
      rw [map_zero,top_res K _ _ _ _ hi,(det K hi).map_eq_zero_of_eq (rst K k v) (i := l) (j := m)
        (congrArg ((ΩY K).presheaf.map k.op) he) hn,zero_smul]
  }
  natural k v := top_nat K k v

theorem wedge_frame {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    (wedge K).app V (xform K h) = frame K h := by
  change top K _ = _
  rw [top_local K h,det_self,one_smul]

theorem isFrame {V : (Space K).Opens} {i : I} (h : V ≤ U K i) :
    Function.Bijective (fun r : OX K V => r • frame K h) :=
  InverseCube.on_open (coordinates K) i V h

def scalar {V : (Space K).Opens} {i : I} (h : V ≤ U K i) (s : Γ(L K,V)) :=
  ((isFrame K h).2 s).choose

theorem scalar_eq {V : (Space K).Opens} {i : I} (h : V ≤ U K i) (s : Γ(L K,V)) :
    scalar K h s • frame K h = s := ((isFrame K h).2 s).choose_spec

theorem scalar_res {V W : (Space K).Opens} {i : I} (h : V ≤ U K i) (k : W ⟶ V) (s : Γ(L K,V)) :
    (Space K).presheaf.map k.op (scalar K h s) =
    scalar K (k.le.trans h) ((L K).presheaf.map k.op s) := by
  apply (isFrame K (k.le.trans h)).1
  dsimp only
  rw [scalar_eq,← frame_res K h k,← Scheme.Modules.map_smul,scalar_eq]

theorem scalar_transition {V : (Space K).Opens} {i j : I} (h : V ≤ U K i) (g : V ≤ U K j)
    (s : Γ(L K,V)) : scalar K h s = scalar K g s * Canon.ratioOn K g i ^ 3 := by
  apply (isFrame K h).1
  dsimp only
  rw [scalar_eq,← smul_smul,← show frame K g = Canon.ratioOn K g i ^ 3 • frame K h
    from Canon.overlap_frame K h g,scalar_eq]

variable {N : (Space K).Modules} (a : Alt (ΩY K) N 2)

theorem ext_exists {V : (Space K).Opens} (s : Γ(L K,V)) :
    ∃ t : Γ(N,V), ∀ (i : I) (W : (Space K).Opens) (k : W ⟶ V) (hi : W ≤ U K i),
      N.presheaf.map k.op t =
        scalar K hi ((L K).presheaf.map k.op s) • a.app W (xform K hi) := by
  apply paste (M := N) (V := V) (fun _ W k hi =>
    scalar K hi ((L K).presheaf.map k.op s) • a.app W (xform K hi))
  intro i W k hi j T l hj
  have he : (L K).presheaf.map l.op ((L K).presheaf.map k.op s) =
      (L K).presheaf.map (l ≫ k).op s :=
    (ConcreteCategory.congr_hom ((L K).presheaf.map_comp k.op l.op) s).symm
  rw [Scheme.Modules.map_smul,scalar_res,he,a.natural,
    show (fun n => (ΩY K).presheaf.map l.op (xform K hi n)) = xform K (l.le.trans hi)
      from funext (xres K hi l),
    scalar_transition K (l.le.trans hi) hj,transition K (l.le.trans hi) hj,mul_smul]

def lift {V : (Space K).Opens} (s : Γ(L K,V)) : Γ(N,V) := (ext_exists K a s).choose

theorem lift_res {V : (Space K).Opens} (s : Γ(L K,V))
    (i : I) (W : (Space K).Opens) (k : W ⟶ V) (hi : W ≤ U K i) :
    N.presheaf.map k.op (lift K a s) =
      scalar K hi ((L K).presheaf.map k.op s) • a.app W (xform K hi) :=
  (ext_exists K a s).choose_spec _ _ _ _

theorem lift_add {V : (Space K).Opens} (s t : Γ(L K,V)) :
    lift K a (s+t) = lift K a s + lift K a t := by
  apply by_chart
  intro i W k hi
  rw [map_add,lift_res K _ _ i W k hi,lift_res K _ _ i W k hi,lift_res K _ _ i W k hi,
    map_add,← add_smul]
  apply congrArg (· • _)
  apply (isFrame K hi).1
  dsimp only
  rw [scalar_eq,add_smul,scalar_eq,scalar_eq]

theorem lift_smul {V : (Space K).Opens} (c : OX K V) (s : Γ(L K,V)) :
    lift K a (c • s) = c • lift K a s := by
  apply by_chart
  intro i W k hi
  rw [Scheme.Modules.map_smul,lift_res K _ _ i W k hi,lift_res K _ _ i W k hi,
    Scheme.Modules.map_smul,← mul_smul]
  apply congrArg (· • _)
  apply (isFrame K hi).1
  dsimp only
  rw [scalar_eq,← smul_smul,scalar_eq]

theorem lift_nat {V W : (Space K).Opens} (k : W ⟶ V) (s : Γ(L K,V)) :
    lift K a ((L K).presheaf.map k.op s) = N.presheaf.map k.op (lift K a s) := by
  apply by_chart
  intro i T l hi
  refine (lift_res K a _ i T l hi).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (N.presheaf.map_comp k.op l.op) (lift K a s))
  have he : (L K).presheaf.map l.op ((L K).presheaf.map k.op s) =
      (L K).presheaf.map (l ≫ k).op s :=
    (ConcreteCategory.congr_hom ((L K).presheaf.map_comp k.op l.op) s).symm
  rw [he]
  exact (lift_res K a s i T (l ≫ k) hi).symm

def morphism (a : Alt (ΩY K) N 2) : L K ⟶ N where
  val := {
    app := fun U => ModuleCat.ofHom (R := OX K U.unop)
      (X := ↥Γ(L K,U.unop)) (Y := ↥Γ(N,U.unop))
      { toFun := fun s => lift K a (V := U.unop) s
        map_add' := lift_add K a
        map_smul' := lift_smul K a }
    naturality := by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact lift_nat K a f.unop s
  }

theorem fac (V : (Space K).Opens) (v : Fin 2 → DX K V) :
    (morphism K a).app V ((wedge K).app V v) = a.app V v := by
  change lift K a (top K v) = _
  apply by_chart
  intro i W k hi
  rw [lift_res K a _ i W k hi,top_res K v i W k hi,a.natural,
    top_rule K hi (a.app W) (rst K k v)]
  apply congrArg (· • _)
  apply (isFrame K hi).1
  exact scalar_eq K hi _

theorem unique_lift (f g : L K ⟶ N)
    (hf : ∀ V v, f.app V ((wedge K).app V v) = a.app V v)
    (hg : ∀ V v, g.app V ((wedge K).app V v) = a.app V v) : f = g := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  apply by_chart
  intro i W k hi
  have h (u : L K ⟶ N)
      (hu : ∀ V v, u.app V ((wedge K).app V v) = a.app V v) :
      N.presheaf.map k.op (u.app V s) =
        scalar K hi ((L K).presheaf.map k.op s) • a.app W (xform K hi) := by
    have e : u.app W (frame K hi) = a.app W (xform K hi) := by
      rw [← wedge_frame K hi,hu]
    refine (ConcreteCategory.congr_hom (u.val.naturality k.op) s).symm.trans ?_
    let t := (L K).presheaf.map k.op s
    let r := scalar K hi t
    change u.app W t = r • _
    have eq : u.app W (r • frame K hi) = r • u.app W (frame K hi) :=
      (u.val.app (Opposite.op W)).hom.map_smul r _
    exact (congrArg (u.app W) (scalar_eq K hi t)).symm.trans
      (eq.trans (congrArg (r • ·) e))
  exact (h f hf).trans (h g hg).symm

theorem exterior : IsExteriorPower (ΩY K) (L K) 2 :=
  ⟨wedge K,fun _ b => ⟨morphism K b,fac K b,fun f hf => unique_lift K b f _ hf (fac K b)⟩⟩

theorem canonical : FixedRank.Canonical (π K) (L K) :=
  ⟨InverseCube.line _,2,ΩY K,by simpa using dimension K,universal K,rank K,exterior K⟩

def logIso : FixedRank.logCanonicalBundle (π K) (boundary K) ≅ err K :=
  (InverseCube.reduce K (canonical K)).some

def problem [NumberField K] : Solvers.Problem := materialize K ⟨logIso K⟩

theorem encoded [NumberField K] (a : K) (h : R31Effective.Plane.query.1.1.Represents a) :
    (problem K).Encoded a R31Effective.Plane.query :=
  assemble K ⟨logIso K⟩ a h

theorem realized : ∃ (P : Solvers.Problem) (a : P.K),
    P.Encoded a R31Effective.Plane.query := by
  obtain ⟨E,_,_,a,ha,_⟩ := Quadratic.realization
  exact ⟨problem E,a,encoded E a ha⟩

section AnswerValues
variable {Y : Scheme.{0}} {F : Type} [Field F] [CharZero F]

theorem up_to_scale (G : Generator Y) (y : Y.pt F) (u : List F)
    (h : u ∈ G.valueLists y) :
    ∃ c : F, c ≠ 0 ∧ G.height y = coordHeight (u.map (c * ·)) := by
  let v := Classical.epsilon (· ∈ G.valueLists y)
  have h' : v ∈ G.valueLists y := Classical.epsilon_spec (show ∃ w, w ∈ G.valueLists y from ⟨u,h⟩)
  obtain ⟨e,rfl⟩ := h
  obtain ⟨e',he⟩ := h'
  let t := e.symm.trans e'
  have ht (z : FixedRank.Fibre G.L y.hom) : t 1 * e z = e' z := by
    have heq : t (e z • (1:F)) = e z • t 1 := t.map_smul _ _
    rw [smul_eq_mul,mul_one,smul_eq_mul,mul_comm (e z)] at heq
    exact heq.symm.trans (congrArg e' (e.symm_apply_apply z))
  refine ⟨t 1,by simp,?_⟩
  change coordHeight v = _
  rw [he,List.map_ofFn]
  apply congrArg coordHeight
  exact congrArg List.ofFn (funext fun i => (ht _).symm)

theorem singleton_zero (c : F) : coordHeight [c] = 0 := by
  unfold coordHeight OAI.NumberTheory.Transcendence.Arith.projectiveHeight
  dsimp only
  split
  · rename_i ht
    have := ht.2
    have : Subsingleton (Fin [c].length) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Height.logHeight_eq_zero_of_subsingleton,zero_div]
  · rfl

theorem negative_zero (y : Y.pt F) : (negative Y).height y = 0 := by
  obtain ⟨c,_,hc⟩ := up_to_scale _ y _ (negative_value y)
  rw [hc]
  exact singleton_zero _

theorem heights (y : (Space K).pt F) [Algebra K F]
    (he : (π K).pt y = Sp.pt (algebraMap K F)) (hy : y.support ∈ torus K) :
    let Z := vector K y hy 1
    let t := vector K y hy 2
    ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧
      (logP K (logIso K)).height y = coordHeight [c,c*Z,c*t,c*(1+Z+t)] ∧
      (errP K).height y = coordHeight [d,d*Z,d*t] := by
  obtain ⟨c,hc,h⟩ := up_to_scale _ y _ (four_values K y he hy)
  obtain ⟨d,hd,g⟩ := up_to_scale _ y _ (three_values K y he hy)
  refine ⟨c,d,hc,hd,?_,?_⟩
  · change (hyperplane K).four.height y - (negative _).height y = _
    rw [h,negative_zero,sub_zero]
    simp
  · change (hyperplane K).three.height y - (negative _).height y = _
    rw [g,negative_zero,sub_zero]
    simp

omit [CharZero F] in
theorem base_vector [Algebra K F] (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K))
    (hx : x.support ∈ torus K) (i : I) :
    let y : (Space K).pt F := ⟨(basePoint K x h).val⟩
    ∀ hy : y.support ∈ torus K,
      vector K y hy i = algebraMap K F (vector K x hx i) := by
  intro y hy
  have e : y.hom ≫ j K = Sp.map (algebraMap K F) ≫ x.hom ≫ j K := Category.assoc _ _ _
  unfold vector
  generalize_proofs h₁ h₂
  revert h₁
  rw [e]
  intro ht
  exact get_base _ _ h₂ ht _
end AnswerValues
attribute [local instance] FieldOfDefinition.num
open NumberField

theorem with_answers :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (a : E),
      (problem E).Encoded a R31Effective.Plane.query ∧
      a^2 - a + 2 = 0 ∧ Module.finrank ℚ E = 2 ∧ NumberField.discr E = -7 ∧
      ∃ (r : 𝓞 E) (v₁ v : FinPlace E), (r:E) = a ∧ v₁ ≠ v ∧
        v₁.asIdeal = Ideal.span {r} ∧ v.asIdeal = Ideal.span {1-r} ∧
        v₁.asIdeal.absNorm = 2 ∧ v.asIdeal.absNorm = 2 ∧
        (∀ w, w ∈ bad E ↔ w = v₁ ∨ w = v) ∧
        let l := a / (1-a)
        1 < v.valuation E l ∧
        ∀ (e : Cut) (C : ℤ), 0 < C → (problem E).Solved a e C →
          e.1 = 0 ∧ ∃ (d : ℕ) (H : Bi E) (b : ℕ), Clears E (e.2.val a 3) d H ∧ H ≠ 0 ∧
            (∀ j < H.leadingCoeff.natDegree, v.valuation E
              (H.leadingCoeff.coeff j / H.leadingCoeff.leadingCoeff) < v.valuation E l ^ b) ∧
            let N := H.natDegree + 2
            ∀ n > limitN b N C.toNat, ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧
              ∃ (x : (Space E).pt E) (h : (π E).pt x = Sp.pt (RingHom.id E)),
                x.support ∈ (atlas E).outside a e.2 ∧ x.support ∉ (boundary E).support ∧
                (embedding E).HasCoordinates x ![1,-(l^n),(4:E)⁻¹ ^ n * i] ∧
                cost E ⟨logIso E⟩ C x h ∧
                let y : (Space E).pt (AlgebraicClosure E) := ⟨(basePoint E x h).val⟩
                let F₀ := definedOver E x h
                ¬ ((contact E).count ⟨F₀.desc.val⟩ + (n:ℝ)/60 <
                      (logP E (logIso E)).height y + Real.log N ∧
                  (errP E).height y ≤ 4 * (n:ℝ) + Real.log N) := by
  obtain ⟨E,hf,hn,a,ha,hq,hd,hD,_,_,_,_,_,_,_,_,r,u,v,hr,hne,hu,hv,nu,nv,hw,hg⟩ :=
    Quadratic.geometric_packet
  exact ⟨E,hf,hn,a,encoded E a ha,hq,hd,hD,r,u,v,hr,hne,hu,hv,nu,nv,hw,hg,
    fun e C hp hs => consequence E ⟨logIso E⟩ a v hg hd hD e C hp hs⟩

end Differential
end R31Plane56
