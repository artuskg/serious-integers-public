import Mathlib.FieldTheory.Differential.Basic
import LangSilvermanConjecture
import BogomolovMiyaokaYau
import Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78

/-! # Module 95 · Valuation differentials, moving Weierstrass frames, tensor powers and split nodes

The differential lattices live inside the field's genuine Kähler module. All powers
of measured sections use the algebraic tensor product. On a good Weierstrass chart
the value convention is multiplicative, so a pole has value greater than one.
-/

set_option autoImplicit false

/-! ## Ordinary and logarithmic differentials -/

noncomputable section
namespace Wave17.M95
open KaehlerDifferential
open scoped TensorProduct
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
include W

def dlog (u : Fˣ) : Ω[F⁄K] := (u : F)⁻¹ • D K F (u : F)

def ordinary := Submodule.span W (Set.range fun x : W => D K F (x : F))
def logarithmic := Submodule.span W (Set.range (dlog (K := K) (F := F)))

theorem ordinary_eq_range (A : Type) [CommRing A] [Algebra A K] [Algebra A W]
    [Algebra A F] [IsScalarTower A K F] [IsScalarTower A W F] :
    ordinary (K := K) W = LinearMap.range (KaehlerDifferential.map A K W F) := by
  rw [← Submodule.map_top, ← KaehlerDifferential.span_range_derivation,
      Submodule.map_span, ← Set.range_comp]
  unfold ordinary
  congr 2
  funext x
  exact (KaehlerDifferential.map_D A K W F x).symm

omit W in
theorem dlog_mul (u v : Fˣ) :
    dlog (K := K) (u * v) = dlog u + dlog v := by
  simp only [dlog, Units.val_mul, Derivation.leibniz, smul_add, smul_smul, mul_inv_rev]
  field_simp
  exact add_comm _ _

omit W in
theorem ordinary_from_nonzero (x : F) (hx : x ≠ 0) :
    D K F x = x • dlog (K := K) (Units.mk0 x hx) := by
  simp [dlog, smul_smul, hx]

omit W in
theorem ordinary_from_one_add (x : F) (hx : 1 + x ≠ 0) :
    D K F x = (1 + x) • dlog (K := K) (Units.mk0 (1 + x) hx) := by
  simpa using (ordinary_from_nonzero (K := K) _ hx)

theorem ordinary_le_logarithmic : ordinary (K := K) W ≤ logarithmic W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  by_cases h : (x : F) = 0
  · simp [h]
  change D K F (x : F) ∈ logarithmic W
  rw [ordinary_from_nonzero (K := K) _ h]
  exact (logarithmic W).smul_mem x (Submodule.subset_span ⟨_, rfl⟩)

abbrev LogQuot := logarithmic (K := K) W ⧸
  (ordinary (K := K) W).comap (logarithmic (K := K) W).subtype

def logClass (u : Fˣ) : LogQuot (K := K) W :=
  Submodule.Quotient.mk ⟨dlog u, Submodule.subset_span ⟨u, rfl⟩⟩

theorem logClass_eq_zero (u : Fˣ) :
    logClass (K := K) W u = 0 ↔ dlog (K := K) u ∈ ordinary W :=
  Submodule.Quotient.mk_eq_zero _

theorem logClass_unit (u : Fˣ) (h : u ∈ W.unitGroup) :
    logClass (K := K) W u = 0 := by
  apply (logClass_eq_zero W u).2
  let a := W.unitGroupMulEquiv ⟨u, h⟩
  have hi : (((a⁻¹ : Wˣ) : W) : F) = (u : F)⁻¹ := by
    change (↑(u⁻¹) : F) = _; simp
  rw [dlog, ← hi]
  exact (ordinary (K := K) W).smul_mem (↑(a⁻¹) : W) (Submodule.subset_span ⟨(a : W), rfl⟩)

theorem logClass_constant (u : Kˣ) :
    logClass (K := K) W (Units.map (algebraMap K F : K →* F) u) = 0 := by
  apply (logClass_eq_zero W _).2
  simp [dlog, Units.coe_map, Derivation.map_algebraMap]

def classHom : Additive Fˣ →+ LogQuot (K := K) W where
  toFun u := logClass W u.toMul
  map_zero' := by apply (logClass_eq_zero W _).2; simp [dlog]
  map_add' u v := by
    apply congrArg (Submodule.Quotient.mk (p := (ordinary W).comap (logarithmic W).subtype))
    apply Subtype.ext
    exact dlog_mul _ _

abbrev Gamma : Type := Additive Fˣ ⧸ W.unitGroup.toAddSubgroup

def constants : Additive Kˣ →+ Additive Fˣ := (Units.map (algebraMap K F : K →* F)).toAdditive

/-- Quotient by the two subgroups of field units, equivalently the relative value group. -/
abbrev RelativeGamma : Type := Additive Fˣ ⧸ (W.unitGroup.toAddSubgroup ⊔ (constants (K := K) (F := F)).range)

def gammaClass : Gamma W →+ LogQuot (K := K) W :=
  QuotientAddGroup.lift _ (classHom W) (fun u hu => logClass_unit W u.toMul hu)


def relativeClass : RelativeGamma (K := K) W →+ LogQuot (K := K) W :=
  QuotientAddGroup.lift _ (classHom W) (sup_le (fun u h => logClass_unit W u.toMul h)
    (by rintro _ ⟨u, rfl⟩; exact logClass_constant W u.toMul))

def valueSurjection : W ⊗[ℤ] RelativeGamma (K := K) W →ₗ[W] LogQuot (K := K) W :=
  (relativeClass W).toIntLinearMap.liftBaseChange W

theorem valueSurjection_surjective : Function.Surjective (valueSurjection (K := K) W) := by
  have gen (u : Fˣ) : logClass (K := K) W u ∈ LinearMap.range (valueSurjection W) := by
    let g : RelativeGamma (K := K) W := QuotientAddGroup.mk (Additive.ofMul u)
    refine ⟨1 ⊗ₜ[ℤ] g, ?_⟩
    simp only [valueSurjection, LinearMap.liftBaseChange_one_tmul]
    rfl
  intro c
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨u,rfl⟩ := hx; exact gen u
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih; obtain ⟨b,hb⟩ := jh
    exact ⟨a+b, (map_add _ _ _).trans (congrArg₂ (·+·) ha hb)⟩
  | smul a x _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨a • b, (map_smul _ _ _).trans (congrArg (a • ·) hb)⟩

theorem unit_torsion_class (g : RelativeGamma (K := K) W) (n : ℕ)
    (ht : n • g = 0) (hu : IsUnit (n : W)) : relativeClass W g = 0 := by
  have h := congrArg (relativeClass W) ht
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul W] at h
  exact (hu.smul_eq_zero).mp h

theorem tame_equality
    (tame : ∀ g : RelativeGamma (K := K) W, ∃ n : ℕ, n • g = 0 ∧ IsUnit (n : W)) :
    logarithmic (K := K) W = ordinary W := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (ordinary_le_logarithmic W)
  rintro _ ⟨u, rfl⟩
  let g : RelativeGamma (K := K) W := QuotientAddGroup.mk (Additive.ofMul u)
  obtain ⟨n, ht, hu⟩ := tame g
  exact (logClass_eq_zero W u).mp (unit_torsion_class W g n ht hu)

end Wave17.M95
end

/-! ## The quotient by the embedded base value group -/

noncomputable section
namespace Wave17.M95
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

theorem unit_and_inverse (u : Fˣ) :
    u ∈ W.unitGroup ↔ (u : F) ∈ W ∧ ((u⁻¹ : Fˣ) : F) ∈ W := by
  constructor
  · intro h
    exact ⟨(↑(W.unitGroupMulEquiv ⟨u,h⟩) : W).property,
      (↑(W.unitGroupMulEquiv ⟨u⁻¹,W.unitGroup.inv_mem h⟩) : W).property⟩
  · rintro ⟨h,i⟩
    let a : Wˣ := ⟨⟨u,h⟩,⟨(u⁻¹:Fˣ),i⟩,Subtype.ext u.val_inv,Subtype.ext u.inv_val⟩
    exact (W.unitGroupMulEquiv.symm a).property

theorem constant_unit_iff (u : Additive Kˣ) :
    constants (F := F) u ∈ W.unitGroup.toAddSubgroup ↔
      u ∈ (W.comap (algebraMap K F)).unitGroup.toAddSubgroup := by
  change (Units.map (algebraMap K F : K →* F) u.toMul) ∈ W.unitGroup ↔ u.toMul ∈ (W.comap (algebraMap K F)).unitGroup
  rw [unit_and_inverse,unit_and_inverse]
  rfl

def baseValueHom : Gamma (W.comap (algebraMap K F)) →+ Gamma W :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (constants (K := K) (F := F))) (by
    intro u hu
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((constant_unit_iff W u).mpr hu))

theorem baseValueHom_injective : Function.Injective (baseValueHom (K := K) W) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  rintro z hz
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective z
  change QuotientAddGroup.mk (constants (K := K) (F := F) u) = (0 : Gamma W) at hz
  exact (QuotientAddGroup.eq_zero_iff _).mpr ((constant_unit_iff W u).mp ((QuotientAddGroup.eq_zero_iff _).mp hz))

abbrev relativeDenominator : AddSubgroup (Additive Fˣ) :=
  W.unitGroup.toAddSubgroup ⊔ (constants (K := K) (F := F)).range

theorem base_range : (baseValueHom (K := K) W).range =
    (relativeDenominator (K := K) W).map (QuotientAddGroup.mk' W.unitGroup.toAddSubgroup) := by
  ext g
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨constants u,(show (constants (K := K) (F := F)).range ≤ relativeDenominator W from le_sup_right) (show constants u ∈ (constants (K := K) (F := F)).range from ⟨u,rfl⟩),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,hs,t,⟨u,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hx
    refine ⟨QuotientAddGroup.mk u, ?_⟩
    rw [map_add,show (QuotientAddGroup.mk' W.unitGroup.toAddSubgroup) s = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr hs]
    exact (zero_add ((QuotientAddGroup.mk' W.unitGroup.toAddSubgroup) (constants u))).symm

/-- Literal third-isomorphism presentation. Naming the intermediate group keeps the quotient
instances independent of the chosen representative of the base image. -/
def quotientByBase (G : Type*) [AddCommGroup G] (I : AddSubgroup G) := G ⧸ I
deriving AddCommGroup

def relativeEquiv : quotientByBase (Gamma W) (baseValueHom (K := K) W).range ≃+ RelativeGamma (K := K) W := by
  rw [base_range]
  exact QuotientAddGroup.quotientQuotientEquivQuotient _ _ le_sup_left

open scoped TensorProduct

def canonicalValueMap :
    W ⊗[ℤ] quotientByBase (Gamma W) (baseValueHom (K := K) W).range →ₗ[W] LogQuot (K := K) W :=
  (valueSurjection W).comp (((relativeEquiv W).toIntLinearEquiv.baseChange ℤ W _ _).toLinearMap)

theorem canonicalValueMap_surjective : Function.Surjective (canonicalValueMap (K := K) W) :=
  (valueSurjection_surjective W).comp (((relativeEquiv W).toIntLinearEquiv.baseChange ℤ W _ _).surjective)

theorem value_on_field_unit (u : Fˣ) (a : W) :
    valueSurjection (K := K) W (a ⊗ₜ[ℤ] (QuotientAddGroup.mk (Additive.ofMul u) : RelativeGamma (K := K) W)) =
      a • logClass W u := by
  rw [valueSurjection, LinearMap.liftBaseChange_tmul]; rfl

end Wave17.M95
end

/-! ## A uniformizer and the residue quotient -/

noncomputable section
namespace Wave17.M95
open KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

def dlogHom : Additive Fˣ →+ Ω[F⁄K] where
  toFun u := dlog u.toMul
  map_zero' := by simp [dlog]
  map_add' _ _ := dlog_mul _ _

def uniformizerUnit (π : W) (hπ : Irreducible π) : Fˣ :=
  Units.mk0 π (by exact_mod_cast hπ.ne_zero)

theorem uniformizer_kills (π : W) (hπ : Irreducible π) :
    π • dlog (K := K) (uniformizerUnit W π hπ) = D K F (π : F) := by
  exact (ordinary_from_nonzero (K := K) (π : F) (uniformizerUnit W π hπ).ne_zero).symm

theorem dvr_generators [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    logarithmic (K := K) W = ordinary W ⊔
      Submodule.span W {dlog (K := K) (uniformizerUnit W π hπ)} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (ordinary_le_logarithmic W)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨_,rfl⟩)))
  rintro _ ⟨u,rfl⟩
  obtain ⟨n,a,he⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ u.ne_zero
  let v := Units.map W.subtype.toMonoidHom a
  let b := uniformizerUnit W π hπ
  have eqU : u = v * b ^ n := by
    apply Units.ext
    simpa [v,b,uniformizerUnit, Units.smul_def,Algebra.smul_def] using he
  have hz : dlog (K := K) (b^n) = n • dlog b := (dlogHom (K := K) (F := F)).map_zsmul n (Additive.ofMul b)
  rw [eqU, dlog_mul,hz]
  apply Submodule.add_mem_sup
  · apply (logClass_eq_zero W v).mp
    exact logClass_unit W v (W.unitGroupMulEquiv.symm a).property
  · rw [← Int.cast_smul_eq_zsmul W]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem uniformizer_sandwich [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    ordinary (K := K) W ≤ logarithmic W ∧ ∀ x ∈ logarithmic (K := K) W, π • x ∈ ordinary W := by
  refine ⟨ordinary_le_logarithmic W, ?_⟩
  rw [dvr_generators W π hπ]
  rintro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [smul_add, smul_comm π r, uniformizer_kills]
  exact (ordinary W).add_mem ((ordinary W).smul_mem _ hy)
    ((ordinary W).smul_mem _ (Submodule.subset_span ⟨π,rfl⟩))

theorem log_residue_surjection [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    ∃ f : IsLocalRing.ResidueField W →ₗ[W] LogQuot (K := K) W, Function.Surjective f ∧
      f 1 = logClass W (uniformizerUnit W π hπ) := by
  let b := uniformizerUnit W π hπ
  let v := logClass (K := K) W b
  let g : W →ₗ[W] LogQuot (K := K) W := LinearMap.toSpanSingleton W _ v
  have hkill : g π = 0 := by
    change Submodule.Quotient.mk (p := (ordinary W).comap (logarithmic W).subtype)
      (π • (⟨dlog b,Submodule.subset_span ⟨b,rfl⟩⟩ : logarithmic (K := K) W)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change π • dlog b ∈ ordinary W
    rw [uniformizer_kills]; exact Submodule.subset_span ⟨π,rfl⟩
  have hk : IsLocalRing.maximalIdeal W ≤ LinearMap.ker g := by
    rw [hπ.maximalIdeal_eq]; exact (Submodule.span_singleton_le_iff_mem _ _).2 hkill
  let f := (IsLocalRing.maximalIdeal W).liftQ g hk
  refine ⟨f, ?_, ?_⟩
  · intro z
    obtain ⟨⟨x,hx⟩,rfl⟩ := Submodule.mkQ_surjective _ z
    rw [dvr_generators W π hπ] at hx
    obtain ⟨y,hy,t,ht,e⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ht
    refine ⟨IsLocalRing.residue W r, ?_⟩
    change Submodule.Quotient.mk (r • (⟨dlog b,Submodule.subset_span ⟨b,rfl⟩⟩ : logarithmic (K := K) W)) =
      Submodule.Quotient.mk _
    apply (Submodule.Quotient.eq _).mpr
    change r • dlog b - x ∈ ordinary W
    rw [hr, ← e]; convert (ordinary (K := K) W).neg_mem hy using 1; abel
  · change (1 : W) • v = v; exact one_smul _ _

theorem log_residue_dimension [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    ∃ m : Module (IsLocalRing.ResidueField W) (LogQuot (K := K) W),
      letI := m
      IsScalarTower W (IsLocalRing.ResidueField W) (LogQuot (K := K) W) ∧
      Module.Finite (IsLocalRing.ResidueField W) (LogQuot (K := K) W) ∧
      Module.finrank (IsLocalRing.ResidueField W) (LogQuot (K := K) W) ≤ 1 := by
  obtain ⟨f,hf,_⟩ := log_residue_surjection (K := K) W π hπ
  have ht : Module.IsTorsionBySet W (LogQuot (K := K) W) (IsLocalRing.maximalIdeal W) := by
    intro z a
    obtain ⟨c,rfl⟩ := hf z
    rw [← map_smul]
    have ha : IsLocalRing.residue W a.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr a.property
    change f (IsLocalRing.residue W a.val * c) = 0
    rw [ha, zero_mul, map_zero]
  let kModule : Module (IsLocalRing.ResidueField W) (LogQuot (K := K) W) := ht.module
  let kTower : IsScalarTower W (IsLocalRing.ResidueField W) (LogQuot (K := K) W) := ht.isScalarTower (S := W)
  let g : IsLocalRing.ResidueField W →ₗ[IsLocalRing.ResidueField W] LogQuot (K := K) W :=
    { f.toAddHom with
      map_smul' := by
        intro r x
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
        exact f.map_smul a x }
  have hg : Function.Surjective g := hf
  exact ⟨kModule, kTower, Module.Finite.of_surjective g hg,
    (LinearMap.finrank_le_finrank_of_surjective hg).trans_eq (Module.finrank_self _)⟩

/-- In the ambient module ω, the two submodules are M and Λ. -/
theorem four_lattice_exact {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (M L : Submodule R E) (h : M ≤ L) :
    ∃ j : (L ⧸ M.comap L.subtype) →ₗ[R] E ⧸ M,
      Function.Injective j ∧ Function.Exact j (Submodule.factor h) ∧ Function.Surjective (Submodule.factor h) := by
  let j := (M.comap L.subtype).mapQ M L.subtype le_rfl
  refine ⟨j, (LinearMap.ker_eq_bot.mp ?_), ?_, Submodule.factor_surjective h⟩
  · apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ z
    change M.mkQ (x : E) = 0 at hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero M).mp hz)
  · intro z
    obtain ⟨x,rfl⟩ := M.mkQ_surjective z
    constructor
    · intro hx
      have hx' : x ∈ L := (Submodule.Quotient.mk_eq_zero _).mp hx
      exact ⟨Submodule.Quotient.mk ⟨x,hx'⟩,rfl⟩
    · rintro ⟨w,hw⟩
      obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ w
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero _).mpr y.property

end Wave17.M95
end

/-! ## Alternation and the literal archive lattice -/

noncomputable section
namespace Wave17.M95
namespace Wedge
open Function
variable {R E H : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup H] [Module R H] {d : ℕ}
variable (A : E [⋀^Fin d]→ₗ[R] H)

def image (M : Submodule R E) : Submodule R H :=
  Submodule.span R (Set.range fun v : Fin d → M => A fun i => v i)

/-- Inserting the distinguished form in any slot gives the signed copies of ℓ ∧ N_{d-1}. -/
def inserted (M : Submodule R E) (l : E) : Submodule R H :=
  Submodule.span R {z | ∃ (i : Fin d) (v : Fin d → M), A (update (fun j => (v j : E)) i l) = z}

theorem image_mono {M L : Submodule R E} (h : M ≤ L) : image A M ≤ image A L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  exact Submodule.subset_span ⟨fun i => ⟨v i,h (v i).property⟩,rfl⟩

theorem expansion (M : Submodule R E) (l : E) :
    image A (M ⊔ Submodule.span R {l}) = image A M ⊔ inserted A M l := by
  classical
  let L := M ⊔ Submodule.span R {l}
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (image_mono A le_sup_left) ?_)
  · rintro _ ⟨v,rfl⟩
    have h (i : Fin d) : ∃ (m : M) (c : R), (v i : E) = c • l + m := by
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (v i).property
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      exact ⟨⟨a,ha⟩,c,e.symm.trans (add_comm _ _)⟩
    choose m c hc using h
    have hv : (fun i => (v i : E)) = (fun i => c i • l) + (fun i => (m i : E)) := funext hc
    change A (fun i => (v i : E)) ∈ image A M ⊔ inserted A M l
    rw [hv, A.map_add_univ]
    apply Submodule.sum_mem
    intro s _
    let z := s.piecewise (fun _ => l) (fun i => (m i : E))
    have e : s.piecewise (fun i => c i • l) (fun i => (m i : E)) =
        fun i => (if i ∈ s then c i else 1) • z i := by
      funext i; by_cases h : i ∈ s <;> simp [h,z]
    rw [e, A.map_smul_univ]
    apply Submodule.smul_mem
    by_cases empty : s = ∅
    · subst s; apply Submodule.mem_sup_left
      exact Submodule.subset_span ⟨m,by simp [z]⟩
    by_cases single : s.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp single
      apply Submodule.mem_sup_right
      refine Submodule.subset_span ⟨i,m,congrArg A ?_⟩
      funext j; by_cases h : j = i <;> simp [z,h,Function.update_of_ne]
    · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp (show 1 < s.card by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty); omega)
      rw [A.map_eq_zero_of_eq _ (i := i) (j := j) (by simp [z,hi,hj]) ne]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,v,rfl⟩
    have hl : l ∈ L := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    let u : Fin d → L := update (fun j => ⟨v j, Submodule.mem_sup_left (v j).property⟩) i ⟨l,hl⟩
    refine Submodule.subset_span ⟨u,congrArg A ?_⟩
    funext j; by_cases h : j = i <;> simp [u,h,Function.update_of_ne]

theorem annihilate (M : Submodule R E) {l : E} (π : R) (hπ : π • l ∈ M)
    {z : H} (hz : z ∈ image A (M ⊔ Submodule.span R {l})) : π • z ∈ image A M := by
  rw [expansion] at hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  rw [smul_add]
  apply Submodule.add_mem _ ((image A M).smul_mem π ha)
  clear hz
  induction hb using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,v,rfl⟩ := h
    rw [← A.map_update_smul]
    let u : Fin d → M := update v i ⟨π • l,hπ⟩
    refine Submodule.subset_span ⟨u,congrArg A ?_⟩
    funext j; by_cases h : j = i <;> simp [u,h,Function.update_of_ne]
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_comm π c]; exact Submodule.smul_mem _ _ hx

theorem image_span {ι : Type*} (g : ι → E) :
    image A (Submodule.span R (Set.range g)) =
      Submodule.span R (Set.range fun v : Fin d → ι => A (g ∘ v)) := by
  let L := Submodule.span R (Set.range g)
  let P := Submodule.span R (Set.range fun v : Fin d → ι => A (g ∘ v))
  let gen (i : ι) : L := ⟨g i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hg : Submodule.span R (Set.range gen) = ⊤ := by
    apply (Submodule.map_injective_of_injective L.subtype_injective)
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    rfl
  let f := P.mkQ.compMultilinearMap (A.toMultilinearMap.compLinearMap (fun _ => L.subtype))
  have hf : f = 0 := MultilinearMap.ext_of_span_eq_top (g := fun _ => gen) (fun _ => hg)
    (fun v => (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span ⟨v,rfl⟩))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero P).mp (DFunLike.congr_fun hf v)
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact Submodule.subset_span ⟨gen ∘ v,rfl⟩

end Wedge
open Wedge KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

/-- Restrict the scalars of the archive's exterior-power constructor to W. -/
def wedgeMap (d : ℕ) : Ω[F⁄K] [⋀^Fin d]→ₗ[W] ⋀[F]^d Ω[F⁄K] :=
  { (exteriorPower.ιMulti F d (M := Ω[F⁄K])).toMultilinearMap.restrictScalars W with
    map_eq_zero_of_eq' := fun v _ _ h hij => (exteriorPower.ιMulti F d).map_eq_zero_of_eq v h hij }

theorem archive_wedge (d : ℕ) (z : ⋀[F]^d Ω[F⁄K]) :
    InLogLattice W 1 z ↔ z ∈ image (wedgeMap W d) (logarithmic (K := K) W) := by
  rw [logarithmic, image_span, Submodule.mem_span_set']
  constructor
  · rintro ⟨n,a,u,ha,he⟩
    exact ⟨n,fun i => ⟨a i,ha i⟩,fun i => ⟨_,⟨u i,rfl⟩⟩,by rw [one_smul] at he; exact he.symm⟩
  · rintro ⟨n,a,g,he⟩
    choose u hu using fun i => (g i).property
    refine ⟨n,fun i => a i,u,fun i => (a i).property,?_⟩
    rw [one_smul, ← he]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((a i) • ·) (hu i).symm

theorem dvr_wedge_expansion [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) (d : ℕ) :
    image (wedgeMap W d) (logarithmic (K := K) W) = image (wedgeMap W d) (ordinary W) ⊔
      inserted (wedgeMap W d) (ordinary W) (dlog (uniformizerUnit W π hπ)) := by
  rw [dvr_generators W π hπ, expansion]

theorem dvr_wedge_killed [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) (d : ℕ)
    {z : ⋀[F]^d Ω[F⁄K]} (hz : InLogLattice W 1 z) :
    π • z ∈ image (wedgeMap W d) (ordinary W) := by
  rw [archive_wedge, dvr_generators W π hπ] at hz
  exact annihilate _ _ π (by rw [uniformizer_kills]; exact Submodule.subset_span ⟨π,rfl⟩) hz

end Wave17.M95
end

/-! ## Length in a field line -/

noncomputable section
namespace Wave17.M95
open Wedge
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

theorem comparable_in_line {E : Type*} [AddCommGroup E] [Module F E] [Module W E]
    [IsScalarTower W F E] (line : Module.finrank F E = 1) (x y : E) :
    (∃ a : W, a • x = y) ∨ (∃ a : W, a • y = x) := by
  obtain ⟨e,_,gen⟩ := finrank_eq_one_iff'.mp line
  obtain ⟨a,rfl⟩ := gen x
  obtain ⟨b,rfl⟩ := gen y
  rcases le_total (W.valuation a) (W.valuation b) with h | h
  · obtain ⟨c,hc⟩ := (W.valuation_le_iff _ _).mp h
    exact Or.inr ⟨c, by rw [← smul_assoc]; exact congrArg (· • e) hc⟩
  · obtain ⟨c,hc⟩ := (W.valuation_le_iff _ _).mp h
    exact Or.inl ⟨c, by rw [← smul_assoc]; exact congrArg (· • e) hc⟩

/-- No finite generation of either W-submodule is needed, even for unbounded submodules. -/
theorem line_quotient_length [IsDiscreteValuationRing W] {E : Type*}
    [AddCommGroup E] [Module F E] [Module W E] [IsScalarTower W F E]
    (line : Module.finrank F E = 1) (L N : Submodule W E)
    (π : W) (hπ : Irreducible π) (hk : ∀ x ∈ L, π • x ∈ N) :
    Module.length W (L ⧸ N.comap L.subtype) ≤ 1 := by
  let Q := L ⧸ N.comap L.subtype
  let q := (N.comap L.subtype).mkQ
  have qs : Function.Surjective q := Submodule.mkQ_surjective _
  have kill (a : W) (ha : ¬ IsUnit a) (x : Q) : a • x = 0 := by
    have hm : a ∈ IsLocalRing.maximalIdeal W := ha
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨b,rfl⟩ := hm
    obtain ⟨v,rfl⟩ := qs x
    rw [mul_comm, mul_smul]
    suffices h : π • q v = 0 by rw [h, smul_zero]
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hk v v.property)
  by_cases h : Subsingleton Q
  · let _ := h; exact (Module.length_eq_zero (R := W) (M := Q)).le.trans zero_le_one
  · have _ : Nontrivial Q := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨z,hz⟩ := exists_ne (0:Q)
    have sur : ∀ y : Q, ∃ a : W, a • z = y := by
      intro y
      obtain ⟨x,hx⟩ := qs z
      obtain ⟨t,ht⟩ := qs y
      rcases comparable_in_line W line (x:E) (t:E) with ⟨a,ha⟩ | ⟨a,ha⟩
      · exact ⟨a, by rw [← hx, ← ht, ← map_smul]; exact congrArg q (Subtype.ext ha)⟩
      · have az : a • y = z := by rw [← hx, ← ht, ← map_smul]; exact congrArg q (Subtype.ext ha)
        have hu : IsUnit a := by by_contra hn; exact hz (az.symm.trans (kill a hn y))
        obtain ⟨u,rfl⟩ := hu
        exact ⟨(↑(u⁻¹) : W),by rw [← az,smul_smul]; simp⟩
    let g := LinearMap.toSpanSingleton W Q z
    have k : IsLocalRing.maximalIdeal W ≤ g.ker := fun a ha => kill a ha z
    let f := (IsLocalRing.maximalIdeal W).liftQ g k
    have hf : Function.Surjective f := by
      intro y; obtain ⟨a,ha⟩ := sur y; exact ⟨Submodule.Quotient.mk a,ha⟩
    have len : Module.length W (W ⧸ IsLocalRing.maximalIdeal W) = 1 := by
      have h := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal W 1
      rw [pow_one] at h; exact h
    exact (Module.length_le_of_surjective f hf).trans_eq len

abbrev latticeQuotient {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (L N : Submodule R E) := L ⧸ N.comap L.subtype

theorem top_wedge_one_bit [IsDiscreteValuationRing W] [FiniteDimensional F Ω[F⁄K]]
    (d : ℕ) (topDegree : Module.finrank F Ω[F⁄K] = d) (π : W) (hπ : Irreducible π) :
    Module.length W (latticeQuotient (image (wedgeMap (K := K) W d) (logarithmic W))
      (image (wedgeMap (K := K) W d) (ordinary W))) ≤ 1 := by
  apply line_quotient_length W (E := ⋀[F]^d Ω[F⁄K]) _ _ _ π hπ
  · exact fun z hz => dvr_wedge_killed W π hπ d ((archive_wedge W d z).mpr hz)
  · rw [exteriorPower.finrank_eq, topDegree, Nat.choose_self]

end Wave17.M95
end

/-! ## Tame classes and the two existing elliptic anchors -/

noncomputable section
namespace Wave17.M95
open Wedge KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

theorem inLogLattice_single [FiniteDimensional F Ω[F⁄K]] (d : ℕ) (topDegree : Module.finrank F Ω[F⁄K] = d)
    (z : ⋀[F]^d Ω[F⁄K]) :
    InLogLattice W 1 z ↔ ∃ (u : Fin d → Fˣ) (a : W), z = a • wedgeMap (K := K) W d (dlog ∘ u) := by
  rw [archive_wedge,logarithmic,image_span]
  let g (u : Fin d → Fˣ) := wedgeMap (K := K) W d (dlog ∘ u)
  have dim : Module.finrank F (⋀[F]^d Ω[F⁄K]) = 1 := by rw [exteriorPower.finrank_eq,topDegree,Nat.choose_self]
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨u,rfl⟩ := h; exact ⟨u,1,(one_smul _ _).symm⟩
    | zero => exact ⟨fun _ => 1,0,(zero_smul _ _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,a,rfl⟩ := hx
      obtain ⟨v,b,rfl⟩ := hy
      rcases comparable_in_line W dim (g u) (g v) with ⟨r,hr⟩ | ⟨r,hr⟩
      · refine ⟨u,a+b*r,?_⟩
        change a • g u + b • g v = _
        rw [← hr]; exact ((add_smul a (b*r) (g u)).trans (congrArg (a • g u + ·) (mul_smul b r (g u)))).symm
      · refine ⟨v,a*r+b,?_⟩
        change a • g u + b • g v = _
        rw [← hr]; exact ((add_smul (a*r) b (g v)).trans (congrArg (· + b • g v) (mul_smul a r (g v)))).symm
    | smul c x _ hx =>
      obtain ⟨u,a,rfl⟩ := hx
      exact ⟨u,c*a,(mul_smul _ _ _).symm⟩
  · rintro ⟨u,a,rfl⟩
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨u,rfl⟩)

theorem prime_to_residue_equality (p : ℕ) [CharP (IsLocalRing.ResidueField W) p] (hp : p.Prime)
    (ht : ∀ g : RelativeGamma (K := K) W, ∃ n : ℕ, ¬ p ∣ n ∧ n • g = 0) :
    logarithmic (K := K) W = ordinary W := by
  apply tame_equality
  intro g
  obtain ⟨n,hn,hg⟩ := ht g
  refine ⟨n,hg,(isUnit_map_iff (IsLocalRing.residue W) (n:W)).mp ?_⟩
  rw [map_natCast]
  exact (CharP.isUnit_natCast_iff hp).mpr hn

theorem base_uniformizer_equality [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (c : K) (hc : (π : F) = algebraMap K F c) :
    logarithmic (K := K) W = ordinary W := by
  rw [dvr_generators W π hπ]
  refine sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  change (π:F)⁻¹ • D K F (π:F) ∈ ordinary W
  simp [hc,Derivation.map_algebraMap]

theorem maximal_ideal_witness (x : W) (hx : x ∈ IsLocalRing.maximalIdeal W) :
    ∃ u : Wˣ, (u : W) = 1+x ∧ D K F (x:F) =
      (u : W) • dlog (K := K) (Units.map W.subtype.toMonoidHom u) := by
  have h := (IsLocalRing.residue_ne_zero_iff_isUnit (R := W) (1+x)).mp
    (by rw [map_add,map_one,show IsLocalRing.residue W x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,add_zero]; exact one_ne_zero)
  obtain ⟨u,hu⟩ := h
  refine ⟨u,hu,?_⟩
  have eq : D K F (x:F) = D K F (↑(u:W) : F) := by rw [hu]; simp
  rw [eq]
  exact ordinary_from_nonzero _ (Units.map W.subtype.toMonoidHom u).ne_zero

namespace E1
open Wave17.M94.Surface
abbrev Q₂ := ℚ_[2]

/-- The actual square anchor, now in the W-exterior-image formulation. -/
theorem square_anchor {L : Type} [Field L] [CharZero L] [Algebra Q₂ L] (P : Square L) (a : Q₂) :
    (∀ W : ValuationSubring L, (∀ b : Q₂, algebraMap Q₂ L b ∈ W ↔ ‖b‖ ≤ 1) →
      algebraMap Q₂ L a • topForm P ∈ image (wedgeMap (K := Q₂) W 2) (logarithmic (K := Q₂) W)) ↔
      ‖a‖^4 ≤ ‖(2:Q₂)‖^5 := by
  simp_rw [← archive_wedge]
  exact native_square P a

theorem curve_anchor (m k : ℕ) :
    Wave16.M93.Native.logTest Wave17.M94.Isogeny.x Wave17.M94.Isogeny.y m (2^k)
      (NormedField.toAbsoluteValue Q₂) ↔ 7*m ≤ 8*k := (Wave17.M94.Isogeny.source_threshold m k).2

/-- In original coordinates h = y₁ and m is the secant slope. This identity applies to
every new point, before any choice of valuation or Gauss parameter. -/
theorem secant_prolongation {A : Type*} [CommRing A] (x h m r R Z : A)
    (P₁ : h^2 = x^3-x) (P₂ : (h+m*r)^2 = (x+r)^3-(x+r))
    (P₃ : (h+m*R+Z)^2 = (x+R)^3-(x+R)) :
    r * (Z^2 + 2*(h+m*R)*Z) = R*(R-r)*(r*(R+r+3*x-m^2)) := by
  linear_combination r*P₃ - R*P₂ + (R-r)*P₁

theorem secant_partial {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra B A]
    (D : Derivation B A A) (x h m R Z : A)
    (hx : D x = 0) (hh : D h = 0) (hm : D m = 0)
    (dX : D (x+R) = 2*(h+m*R+Z)) (dY : D (h+m*R+Z) = 3*(x+R)^2-1) :
    D Z = 3*R^2 + (6*x-2*m^2)*R + 3*x^2-1-2*m*h-2*m*Z := by
  simp [hx] at dX
  simp [hh,hm,Derivation.leibniz,smul_eq_mul,dX] at dY
  linear_combination dY

end E1
end Wave17.M95
end

/-! ## The moving Weierstrass equation and the depth ramp -/

noncomputable section
namespace Wave17.M95.Frame
variable {A : Type*} [CommRing A]

def jacobian (a₁ a₂ a₃ a₄ : A) : Matrix (Fin 3) (Fin 3) A :=
  !![3, -a₁, 0; 2*a₂, -a₃, -a₁; a₄, 0, -a₃]

theorem determinant (a₁ a₂ a₃ a₄ : A) :
    (jacobian a₁ a₂ a₃ a₄).det = 3*a₃^2 - 2*a₁*a₂*a₃ + a₁^2*a₄ := by
  simp [jacobian, Matrix.det_fin_three]
  ring

theorem residue_determinant {k : Type*} [Field k] [CharP k 2] (φ : A →+* k)
    {a₁ a₂ a₃ a₄ : A} (h₁ : φ a₁ = 0) (h₃ : φ a₃ ≠ 0) :
    φ (jacobian a₁ a₂ a₃ a₄).det = (φ a₃)^2 ∧ φ (jacobian a₁ a₂ a₃ a₄).det ≠ 0 := by
  have ht : (3 : k) = 1 := by linear_combination CharP.cast_eq_zero k 2
  have hφ : φ 3 = 1 := by simpa only [map_ofNat] using ht
  simp [determinant, h₁, hφ, h₃]

/-- In the local ring the determinant differs from the negative square by
an element of the maximal ideal, and reduction detects its invertibility. -/
theorem determinant_mod_maximal [IsLocalRing A] [CharP (IsLocalRing.ResidueField A) 2]
    (a₁ a₂ a₃ a₄ : A) (h₁ : a₁∈IsLocalRing.maximalIdeal A) (h₃ : IsUnit a₃) :
    (jacobian a₁ a₂ a₃ a₄).det+a₃^2∈IsLocalRing.maximalIdeal A ∧ IsUnit (jacobian a₁ a₂ a₃ a₄).det := by
  let r := IsLocalRing.residue A
  have h := residue_determinant (a₂:=a₂) (a₄:=a₄) r ((IsLocalRing.residue_eq_zero_iff a₁).2 h₁)
    ((IsLocalRing.residue_ne_zero_iff_isUnit a₃).2 h₃)
  refine ⟨(IsLocalRing.residue_eq_zero_iff _).1 ?_,(IsLocalRing.residue_ne_zero_iff_isUnit _).1 h.2⟩
  change r (_+_) = 0
  have two : (2:IsLocalRing.ResidueField A)=0 := CharP.cast_eq_zero _ 2
  rw [map_add,h.1,map_pow,←two_mul,two,zero_mul]

def b₁ (a₁ m : A) := a₁ + 2*m
def b₂ (a₁ a₂ r m : A) := a₂ + 3*r - a₁*m - m^2
def b₃ (a₁ a₃ r h : A) := a₃ + a₁*r + 2*h
def b₄ (a₁ a₂ a₃ a₄ r h m : A) := a₄ + 2*r*a₂ + 3*r^2 - m*a₃ - (h+r*m)*a₁ - 2*m*h
def b₆ (a₁ a₂ a₃ a₄ a₆ r h : A) := a₆+r*a₄+r^2*a₂+r^3-h*a₃-r*h*a₁-h^2

/-- Directional equations in any coefficient module, including the universal differential. -/
theorem moving_differentials {B E : Type*} [CommRing B] [Algebra B A]
    [AddCommGroup E] [Module A E] [Module B E] [IsScalarTower B A E]
    (D : Derivation B A E) (a₁ a₂ a₃ a₄ a₆ r h m : A)
    (h₁ : D a₁ = 0) (h₂ : D a₂ = 0) (h₃ : D a₃ = 0) (h₄ : D a₄ = 0) (h₆ : D a₆ = 0)
    (point : b₆ a₁ a₂ a₃ a₄ a₆ r h = 0) :
    let d₁ := D (b₁ a₁ m)
    let d₂ := D (b₂ a₁ a₂ r m)
    let d₃ := D (b₃ a₁ a₃ r h)
    let d₄ := D (b₄ a₁ a₂ a₃ a₄ r h m)
    let e := D h - r • D m
    d₂ + m • d₁ = (3:A) • D r - a₁ • D m ∧
    d₄ - (2*r) • d₂ + m • d₃ + (h-2*r*m) • d₁ =
      (2*a₂) • D r - a₃ • D m - a₁ • e ∧
    (-r) • d₄ + r^2 • d₂ + (h-r*m) • d₃ + (-r*h+r^2*m) • d₁ =
      a₄ • D r - a₃ • e := by
  have hz := congrArg D point
  simp [b₆, Derivation.leibniz, Derivation.leibniz_pow, h₁, h₂, h₃, h₄, h₆] at hz
  dsimp only
  have c₂ : D 2 = 0 := D.map_natCast 2
  have c₃ : D 3 = 0 := D.map_natCast 3
  simp [b₁, b₂, b₃, b₄, Derivation.leibniz, Derivation.leibniz_pow, h₁, h₂, h₃, h₄, c₂, c₃]
  simp only [← Nat.cast_smul_eq_nsmul A] at *
  constructor
  · module
  constructor
  · module
  · linear_combination (norm := module) -hz

/-- The tail has n = d - 2 terms. This works in every ordered value group. -/
theorem loss_accounting {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {σ t : G} (hs : σ ≤ t) {n : ℕ} (τ : Fin n → G) (hτ : ∀ i, t ≤ τ i) :
    2 • σ + 2 • t - ∑ i, τ i ≤ 4 • t - n • t := by
  have ht : n • t ≤ ∑ i, τ i := by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hτ i)
  calc
    _ ≤ 2 • t + 2 • t - n • t := sub_le_sub (add_le_add (nsmul_le_nsmul_right hs 2) le_rfl) ht
    _ = _ := by rw [← add_nsmul]

theorem stabilization_loss {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {σ t : G} (ht : 0 ≤ t) (hs : σ ≤ t) {n : ℕ} (hn : 4 ≤ n)
    (τ : Fin n → G) (hτ : ∀ i, t ≤ τ i) :
    2 • σ + 2 • t - ∑ i, τ i ≤ 4 • t - n • t ∧ 4 • t - n • t ≤ 0 :=
  ⟨loss_accounting hs τ hτ, sub_nonpos.mpr (nsmul_le_nsmul_left ht hn)⟩

/-- Maximizing the two independent bounds removes the common depth t. -/
theorem ramp (d : ℕ) (hd : 2 ≤ d) (h6 : d ≤ 6) (t D : ℝ) :
    min (4*t) D - (d-2:ℝ)*t ≤ (6-d:ℝ)/4*D := by
  have h2' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h6' : (d:ℝ) ≤ 6 := by exact_mod_cast h6
  rcases le_total (4*t) D with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h6') (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2') (sub_nonneg.mpr h)]

theorem defect_ramp (d : ℕ) (hd : 2 ≤ d) (h6 : d ≤ 6) (δ₂ δd : ℝ)
    (cover : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, δd ≤ min (4*t) (δ₂+ε) - (d-2:ℝ)*t) :
    δd ≤ (6-d:ℝ)/4*δ₂ := by
  have h := fun (n : ℕ) => cover (1/(n+1:ℝ)) (by positivity)
  apply ge_of_tendsto (x := Filter.atTop) (f := fun n : ℕ => (6-d:ℝ)/4*(δ₂ + 1/(n+1:ℝ))) _ (Filter.Eventually.of_forall ?_)
  · simpa using (tendsto_const_nhds (x := (6-(d:ℝ))/4)).mul
      ((tendsto_const_nhds (x := δ₂)).add tendsto_one_div_add_atTop_nhds_zero_nat)
  · intro n
    obtain ⟨t, ht⟩ := h n
    exact ht.trans (ramp d hd h6 _ _)

/-- The divisor cost and the moving-frame upper bound coincide at each of these dimensions. -/
theorem sharp_values (α : ℕ → ℝ) (h₁ : α 1 = 7/8) (h₂ : α 2 = 5/4)
    (lower : ∀ d : ℕ, 3 ≤ d → d ≤ 6 → 2*(5/8:ℝ)+((d:ℝ)-2)*7/16 ≤ α d)
    (upper : ∀ d : ℕ, 3 ≤ d → d ≤ 6 → α d - (d:ℝ)/2 ≤ (6-(d:ℝ))/4*(α 2-1)) :
    (α 1-1/2=3/8 ∧ α 2-1=1/4 ∧ α 3-3/2=3/16 ∧ α 4-2=1/8 ∧
      α 5-5/2=1/16 ∧ α 6-3=0) ∧ α 5=41/16 ∧ 5/2<α 5 ∧ α 6=3 := by
  have eqn (d : ℕ) (h : 3 ≤ d) (h' : d ≤ 6) : α d = (7*(d:ℝ)+6)/16 := by
    have l := lower d h h'
    have u := upper d h h'
    rw [h₂] at u
    linarith
  have := eqn 3 (by decide) (by decide)
  have := eqn 4 (by decide) (by decide)
  have := eqn 5 (by decide) (by decide)
  have := eqn 6 (by decide) (by decide)
  norm_num at *
  grind

end Wave17.M95.Frame
end

/-! ## Secant partials and the diagonal complement -/

noncomputable section
namespace Wave17.M95.Frame

/-- The denominator-free ramp in an arbitrary ordered group (d = n+2). -/
theorem ordered_ramp {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (n : ℕ) (hn : n ≤ 4) (t D : G) :
    4 • (min (4 • t) D - n • t) ≤ (4-n) • D := by
  rcases le_total (4 • t) D with h | h
  · rw [min_eq_left h, sub_eq_add_neg, ← sub_nsmul t hn, smul_comm]
    exact nsmul_le_nsmul_right h _
  · rw [min_eq_right h, nsmul_sub, sub_nsmul D hn, smul_comm (4:ℕ) n]
    simpa only [← sub_eq_add_neg] using sub_le_sub_left (nsmul_le_nsmul_right h n) (4 • D)

/-- dY₁ ∧ dY₂ after the secant-coordinate change, in every alternating pairing. -/
theorem two_point_wedge {A E H : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    [AddCommGroup H] [Module A H] (ω : E [⋀^Fin 2]→ₗ[A] H) (e dm dR : E) (r m R : A) :
    ω ![e+r • dm, e+r • dm+R • dm+m • dR] =
      R • ω ![e,dm] + m • ω ![e,dR] + (r*m) • ω ![dm,dR] := by
  have diag (a : E) : ω ![a,a] = 0 := ω.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)
  have split (a b c : E) : ω ![a,b+c] = ω ![a,b] + ω ![a,c] := by
    change (ω.curryLeft a) ![b+c] = _; simp [AlternatingMap.map_vecCons_add]
  have scale (a b : E) (v : A) : ω ![a,v • b] = v • ω ![a,b] := by
    change (ω.curryLeft a) ![v • b] = _; simp [AlternatingMap.map_vecCons_smul]
  rw [split,split,diag,zero_add,scale,scale,AlternatingMap.map_vecCons_add,AlternatingMap.map_vecCons_add,
    AlternatingMap.map_vecCons_smul,AlternatingMap.map_vecCons_smul,diag,smul_zero,add_zero,smul_add,smul_smul]
  rw [mul_comm r m,add_assoc]

variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

/-- The residual of a fresh point retains exactly its own diagonal partial. -/
theorem residual_partial (D : Derivation K F F) (X Y r h m : F)
    (hr : D r = 0) (hh : D h = 0) (hm : D m = 0) :
    D (Y-h-m*(X-r)) = D Y - m*D X := by simp [Derivation.leibniz,smul_eq_mul,hr,hh,hm]

theorem residual_gain (w : Valuation F Γ) (D : Derivation K F F) (X Y r h m : F)
    (hr : D r = 0) (hh : D h = 0) (hm : D m = 0)
    (dominates : w (m * D X) < w (D Y)) (t : Γ) (tpos : 0 < t)
    (depthY : w (D Y) = t^4) (residual_bound : w (Y-h-m*(X-r)) ≤ t^3) :
    t ≤ w (D (Y-h-m*(X-r)) / (Y-h-m*(X-r))) := by
  let z := Y-h-m*(X-r)
  have hD : w (D z) = t^4 := (congrArg w (residual_partial D _ _ _ _ _ hr hh hm)).trans
    ((w.map_sub_eq_of_lt_left dominates).trans depthY)
  have nz : z ≠ 0 := by
    intro h; rw [h,map_zero,map_zero] at hD; exact (pow_ne_zero 4 tpos.ne') hD.symm
  change t ≤ w (D z/z)
  rw [map_div₀,hD,le_div_iff₀ (w.pos_iff.mpr nz)]
  exact (mul_le_mul_right residual_bound t).trans_eq (pow_succ' t 3).symm

/-- The two anchor functions have no tail derivatives and the fresh partials are diagonal.
The lower left block can be arbitrary. -/
theorem tail_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Fin 2 ⊕ ι → Derivation K F F) (f : Fin 2 → F) (z : ι → F)
    (old : ∀ i j, D (.inr j) (f i) = 0) (off : ∀ i j, i ≠ j → D (.inr j) (z i) = 0) :
    (Matrix.of (fun i j : Fin 2 ⊕ ι => D j (Sum.elim f z i) / Sum.elim f z i)).det =
      (Matrix.of (fun i j : Fin 2 => D (.inl j) (f i) / f i)).det *
      ∏ i, D (.inr i) (z i) / z i := by
  let A := Matrix.of fun i j : Fin 2 => D (.inl j) (f i) / f i
  let C := Matrix.of fun (i : ι) (j : Fin 2) => D (.inl j) (z i) / z i
  let t := fun i => D (.inr i) (z i) / z i
  have e : Matrix.of (fun i j : Fin 2 ⊕ ι => D j (Sum.elim f z i) / Sum.elim f z i) =
      Matrix.fromBlocks A 0 C (Matrix.diagonal t) := by
    ext (i | i) (j | j)
    · rfl
    · simp [old]
    · rfl
    · by_cases h : i = j
      · subst j; simp [t]
      · simp [h,off i j h]
  rw [e,Matrix.det_fromBlocks_zero₁₂,Matrix.det_diagonal]

theorem tail_valuation_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Valuation F Γ)
    (D : Fin 2 ⊕ ι → Derivation K F F) (f : Fin 2 → F) (z : ι → F)
    (old : ∀ i j, D (.inr j) (f i) = 0) (off : ∀ i j, i ≠ j → D (.inr j) (z i) = 0)
    (a : Γ) (b : ι → Γ) (anchor : a ≤ w (Matrix.of (fun i j : Fin 2 => D (.inl j) (f i)/f i)).det)
    (tail : ∀ i, b i ≤ w (D (.inr i) (z i)/z i)) :
    a * ∏ i, b i ≤ w (Matrix.of (fun i j : Fin 2 ⊕ ι => D j (Sum.elim f z i)/Sum.elim f z i)).det := by
  rw [tail_determinant D f z old off,map_mul,map_prod]
  exact mul_le_mul' anchor (Finset.prod_le_prod (fun i _ => tail i))

end Wave17.M95.Frame
end

/-! ## A determinant coordinate for every logarithmic witness -/

noncomputable section
namespace Wave17.M95
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) {d : ℕ}

def determinantCoordinate (D : Fin d → Derivation K F F) : (⋀[F]^d Ω[F⁄K]) →ₗ[F] F :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi (fun i => (D i).liftKaehlerDifferential)))

def logJacobian (D : Fin d → Derivation K F F) (u : Fin d → Fˣ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun j i => (D i (u j) / (u j : F))

theorem determinant_log (D : Fin d → Derivation K F F) (u : Fin d → Fˣ) :
    determinantCoordinate D (wedgeMap (K := K) W d (dlog ∘ u)) = (logJacobian D u).det := by
  change exteriorPower.alternatingMapLinearEquiv _ (exteriorPower.ιMulti F d _) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change (Matrix.of (fun j i => (D i).liftKaehlerDifferential (dlog (K := K) (u j)))).det = _
  congr 1
  ext j i
  simp [logJacobian,dlog,Derivation.liftKaehlerDifferential_comp_D,div_eq_inv_mul]

theorem archive_determinant_test [FiniteDimensional F Ω[F⁄K]]
    (dim : Module.finrank F Ω[F⁄K] = d) (D : Fin d → Derivation K F F)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate D ω = 1) (a : F) :
    InLogLattice W 1 (a • ω) ↔ ∃ u : Fin d → Fˣ, W.valuation a ≤ W.valuation (logJacobian D u).det := by
  have topdim : Module.finrank F (⋀[F]^d Ω[F⁄K]) = 1 := by rw [exteriorPower.finrank_eq,dim,Nat.choose_self]
  have inj : Function.Injective (determinantCoordinate D) := by
    obtain ⟨e,_,gen⟩ := finrank_eq_one_iff'.mp topdim
    have he : determinantCoordinate D e ≠ 0 := by
      obtain ⟨r,hr⟩ := gen ω
      intro hz
      rw [← hr,map_smul,hz,smul_zero] at frame; exact zero_ne_one frame
    intro x y eq
    obtain ⟨r,rfl⟩ := gen x
    obtain ⟨s,rfl⟩ := gen y
    simp only [map_smul,smul_eq_mul] at eq
    rw [mul_right_cancel₀ he eq]
  rw [inLogLattice_single W d dim]
  constructor
  · rintro ⟨u,c,eq⟩
    have h := congrArg (determinantCoordinate D) eq
    change determinantCoordinate D (a • ω) = determinantCoordinate D ((c:F) • _) at h
    rw [map_smul,map_smul,frame,determinant_log,smul_eq_mul,mul_one] at h
    exact ⟨u,(W.valuation_le_iff _ _).mpr ⟨c,h.symm⟩⟩
  · rintro ⟨u,hu⟩
    obtain ⟨c,hc⟩ := (W.valuation_le_iff _ _).mp hu
    refine ⟨u,c,inj ?_⟩
    change determinantCoordinate D (a • ω) = determinantCoordinate D ((c:F) • _)
    rw [map_smul,map_smul,determinant_log,frame,smul_eq_mul,mul_one]; exact hc.symm

theorem row_gains (D : Fin d → Derivation K F F) (b : Fin d → F)
    (gain : ∀ i (u : Fˣ), ∃ r : W, (D i u)/(u:F) = b i * r) (u : Fin d → Fˣ) :
    ∃ r : W, (logJacobian D u).det = (∏ i, b i) * r := by
  choose c hc using fun j i => gain i (u j)
  let A : Matrix (Fin d) (Fin d) W := Matrix.of c
  have h : logJacobian D u = Matrix.of (fun j i => b i * (W.subtype.mapMatrix A) j i) := by
    ext j i; exact hc j i
  rw [h,Matrix.det_mul_row,← W.subtype.map_det]; exact ⟨A.det,rfl⟩

/-- Divisorial lower test for every function in the field, with no choice of generators
for an archive witness. The d integral row estimates are the geometric input. -/
theorem all_witness_obstruction [FiniteDimensional F Ω[F⁄K]]
    (dim : Module.finrank F Ω[F⁄K] = d) (D : Fin d → Derivation K F F)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate D ω = 1) (b : Fin d → F)
    (gain : ∀ i (u : Fˣ), ∃ r : W, (D i u)/(u:F) = b i * r)
    (a : F) (bad : W.valuation (∏ i, b i) < W.valuation a) : ¬ InLogLattice W 1 (a • ω) := by
  rw [archive_determinant_test W dim D ω frame a]
  rintro ⟨u,hu⟩
  obtain ⟨c,hc⟩ := row_gains W D b gain u
  exact (not_le_of_gt bad) (hu.trans ((W.valuation_le_iff _ _).mpr ⟨c,(mul_comm _ _).trans hc.symm⟩))

namespace E1
/-- The sum of the two anchor weights and the d−2 fresh diagonal row weights. -/
theorem gain_sum (n : ℕ) :
    (5/8:ℚ) + 5/8 + ∑ _ : Fin n, (7/16:ℚ) = (20 + 7*(n:ℚ))/16 := by simp; ring

theorem optimized_excess (d : ℕ) (h₂ : 2 ≤ d) (h₆ : d ≤ 6) :
    IsGreatest {z : ℝ | ∃ t : ℝ, 0 ≤ t ∧ z = min (4*t) (1/4) - ((d:ℝ)-2)*t}
      ((6-(d:ℝ))/16) := by
  constructor
  · refine ⟨1/16,by norm_num,?_⟩; norm_num; ring
  · rintro _ ⟨t,_,rfl⟩
    exact (Frame.ramp d h₂ h₆ t (1/4)).trans_eq (by ring)

theorem integral_fivefold_resolution :
    (∀ k : ℤ, 41 ≤ 16*k ↔ 5 ≤ 2*k) ∧
    (¬ (2*41 ≤ 16*(5:ℤ))) ∧ (2*5 ≤ 2*(5:ℤ)) := by
  constructor
  · intro k; omega
  · norm_num

end E1
end Wave17.M95
end

/-! ## Measurable sections and mixed tensor powers -/

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal NNReal TensorProduct
universe u v

/-- A complex vector space of measurable sections, with a distinguished scalar evaluation. -/
structure System where
  X : Type u
  V : Type v
  [meas : MeasurableSpace X]
  [add : AddCommGroup V]
  [modC : Module ℂ V]
  μ : Measure X
  sectionAt : X → V →ₗ[ℂ] ℂ
  measurable_section : ∀ v, Measurable fun x => sectionAt x v
  ev : V →ₗ[ℂ] ℂ

attribute [instance] System.meas System.add System.modC
variable (S T : System.{u,v})

def mass (q : ℝ) (v : S.V) : ℝ≥0∞ := ∫⁻ x, ‖S.sectionAt x v‖ₑ ^ q ∂S.μ

def J (q : ℝ) : ℝ≥0∞ := ⨅ v : {v : S.V // S.ev v = 1}, mass S q v

theorem J_eq_sInf (q : ℝ) : J S q = sInf {a | ∃ v : S.V, S.ev v = 1 ∧ mass S q v = a} := by
  unfold J iInf
  congr 1
  ext a
  constructor
  · rintro ⟨⟨v,h⟩,rfl⟩; exact ⟨v,h,rfl⟩
  · rintro ⟨v,h,rfl⟩; exact ⟨⟨v,h⟩,rfl⟩

theorem mass_smul (q : ℝ) (hq : 0 ≤ q) (a : ℂ) (v : S.V) :
    mass S q (a • v) = ‖a‖ₑ ^ q * mass S q v := by
  simp only [mass, map_smul, smul_eq_mul, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq]
  apply lintegral_const_mul
  exact (S.measurable_section v).enorm.pow_const q

theorem one_factor (q : ℝ) (hq : 0 < q) (v : S.V) :
    J S q * ‖S.ev v‖ₑ ^ q ≤ mass S q v := by
  by_cases h : S.ev v = 0
  · simp [h, ENNReal.zero_rpow_of_pos hq]
  let a := S.ev v
  have hnorm : S.ev (a⁻¹ • v) = 1 := by simp [a,h]
  have hj := iInf_le (fun w : {w : S.V // S.ev w = 1} => mass S q w) ⟨_, hnorm⟩
  calc
    J S q * ‖a‖ₑ ^ q ≤ mass S q (a⁻¹ • v) * ‖a‖ₑ ^ q := mul_le_mul_left hj _
    _ = mass S q (a • a⁻¹ • v) := by rw [mass_smul S q hq.le a, mul_comm]
    _ = _ := by simp [smul_smul, a, h]

def slice {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (f : U →ₗ[ℂ] ℂ) : U ⊗[ℂ] V →ₗ[ℂ] V := (TensorProduct.lid ℂ V).toLinearMap ∘ₗ f.rTensor V

def contract {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (g : V →ₗ[ℂ] ℂ) : U ⊗[ℂ] V →ₗ[ℂ] U := (TensorProduct.rid ℂ U).toLinearMap ∘ₗ g.lTensor U

theorem slice_commute {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (f : U →ₗ[ℂ] ℂ) (g : V →ₗ[ℂ] ℂ) (v : U ⊗[ℂ] V) :
    g (slice f v) = f (contract g v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp [slice, contract, mul_comm]
  | add x y hx hy => simp [hx, hy]

abbrev prod : System.{u,v} where
  X := S.X × T.X
  V := S.V ⊗[ℂ] T.V
  μ := S.μ.prod T.μ
  ev := T.ev ∘ₗ slice S.ev
  sectionAt p := T.sectionAt p.2 ∘ₗ slice (S.sectionAt p.1)
  measurable_section v := by
    induction v using TensorProduct.inductionOn with
    | tmul x y =>
      simp [slice]
      exact ((S.measurable_section x).comp measurable_fst).mul
        ((T.measurable_section y).comp measurable_snd)
    | add x y hx hy => simp only [map_add]; exact hx.add hy

theorem pure_mass (q : ℝ) (hq : 0 ≤ q) [SFinite T.μ] (x : S.V) (y : T.V) :
    mass (prod S T) q (x ⊗ₜ[ℂ] y) = mass S q x * mass T q y := by
  change (∫⁻ p, ‖T.sectionAt p.2 (slice (S.sectionAt p.1) (x ⊗ₜ[ℂ] y))‖ₑ ^ q ∂S.μ.prod T.μ) = _
  simpa [slice, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq, mass] using
    (lintegral_prod_mul (μ := S.μ) (ν := T.μ)
      ((S.measurable_section x).enorm.pow_const q).aemeasurable
      ((T.measurable_section y).enorm.pow_const q).aemeasurable)

theorem mixed_step (q : ℝ) (hq : 0 < q) [SFinite T.μ] (c : ℝ≥0∞)
    (left : ∀ w, c * ‖S.ev w‖ₑ ^ q ≤ mass S q w) (v : (prod S T).V) :
    (c * J T q) * ‖(prod S T).ev v‖ₑ ^ q ≤ mass (prod S T) q v := by
  let w := contract T.ev v
  have h := left w
  have he : (prod S T).ev v = S.ev w := slice_commute _ _ _
  rw [he, mul_right_comm c (J T q)]
  calc
    _ ≤ mass S q w * J T q := mul_le_mul_left h _
    _ = ∫⁻ x, J T q * ‖S.sectionAt x w‖ₑ ^ q ∂S.μ := by
      rw [lintegral_const_mul _ ((S.measurable_section w).enorm.pow_const q), mul_comm]; rfl
    _ ≤ ∫⁻ x, mass T q (slice (S.sectionAt x) v) ∂S.μ := by
      apply lintegral_mono
      intro x
      change J T q * ‖S.sectionAt x (contract T.ev v)‖ₑ ^ q ≤ _
      rw [← slice_commute (S.sectionAt x) T.ev v]
      exact one_factor T q hq _
    _ = _ := by
      exact (lintegral_prod _ (((prod S T).measurable_section v).enorm.pow_const q).aemeasurable).symm

/-- Index n denotes n+1 factors. This avoids adding an artificial zero-factor measure. -/
abbrev power : ℕ → System.{u,v}
  | 0 => S
  | n+1 => prod (power n) S

def purePower (x : S.V) : (n : ℕ) → (power S n).V
  | 0 => x
  | n+1 => purePower x n ⊗ₜ[ℂ] x

theorem pure_eval (x : S.V) (n : ℕ) : (power S n).ev (purePower S x n) = (S.ev x)^(n+1) := by
  induction n with
  | zero => change S.ev x = S.ev x ^ 1; rw [pow_one]
  | succ n ih =>
    change S.ev (slice ((power S n).ev) (purePower S x n ⊗ₜ[ℂ] x)) = _
    simp [slice, ih, pow_succ]

theorem pure_power_mass (q : ℝ) (hq : 0 ≤ q) [SFinite S.μ] (x : S.V) (n : ℕ) :
    mass (power S n) q (purePower S x n) = (mass S q x)^(n+1) := by
  induction n with
  | zero => simp [power,purePower]
  | succ n ih =>
    change mass (prod (power S n) S) q (purePower S x n ⊗ₜ[ℂ] x) = _
    rw [pure_mass _ _ q hq, ih, pow_succ _ (n+1)]

theorem mixed_power (q : ℝ) (hq : 0 < q) [SFinite S.μ] (n : ℕ) (v : (power S n).V) :
    (J S q)^(n+1) * ‖(power S n).ev v‖ₑ ^ q ≤ mass (power S n) q v := by
  induction n with
  | zero => rw [pow_one]; exact one_factor S q hq v
  | succ n ih =>
    rw [pow_succ _ (n+1)]
    exact mixed_step (power S n) S q hq _ ih v

theorem tensorization (q : ℝ) (hq : 0 < q) [SFinite S.μ] (n : ℕ) :
    J (power S n) q = (J S q)^(n+1) := by
  apply le_antisymm
  · have hp : Monotone (fun a : ℝ≥0∞ => a^(n+1)) := fun _ _ h => pow_le_pow_left' h _
    change _ ≤ (⨅ x : {v : S.V // S.ev v = 1}, mass S q x)^(n+1)
    rw [hp.map_iInf_of_continuousAt (ENNReal.continuous_pow _).continuousAt (by simp)]
    apply le_iInf
    intro x
    have he : (power S n).ev (purePower S x n) = 1 := by simp [pure_eval,x.property]
    change J (power S n) q ≤ mass S q x ^ (n+1)
    exact (iInf_le (fun w : {w : (power S n).V // (power S n).ev w = 1} => mass (power S n) q w)
      ⟨_,he⟩).trans_eq (pure_power_mass S q hq.le x n)
  · apply le_iInf
    intro v
    simpa [v.property] using mixed_power S q hq n v

end Wave17.M95.Arch
end

/-! ## A measure-preserving real form -/

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal ComplexConjugate TensorProduct
universe u v
variable {S T : System.{u,v}}

/-- A real form includes the action on the measured base and its effect on sections. -/
structure RealForm (S : System.{u,v}) where
  conjV : S.V →ₛₗ[starRingEnd ℂ] S.V
  invol : Function.Involutive conjV
  base : S.X → S.X
  preserving : MeasurePreserving base S.μ S.μ
  eval_conj : ∀ v, S.ev (conjV v) = conj (S.ev v)
  section_conj : ∀ x v, S.sectionAt x (conjV v) = conj (S.sectionAt (base x) v)

variable (C : RealForm S)

theorem mass_conjugate (q : ℝ) (v : S.V) : mass S q (C.conjV v) = mass S q v := by
  simpa [mass, C.section_conj] using C.preserving.lintegral_comp ((S.measurable_section v).enorm.pow_const q)

instance power_sfinite [SFinite S.μ] (n : ℕ) : SFinite (power S n).μ := by
  induction n with
  | zero => exact inferInstanceAs (SFinite S.μ)
  | succ n ih => exact inferInstanceAs (SFinite ((power S n).μ.prod S.μ))

def RealForm.prod (D : RealForm T) [SFinite S.μ] [SFinite T.μ] : RealForm (prod S T) where
  conjV := TensorProduct.map C.conjV D.conjV
  invol v := by
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp [C.invol a,D.invol b]
    | add a b ha hb => simp [ha,hb]
  base := Prod.map C.base D.base
  preserving := C.preserving.prod D.preserving
  eval_conj v := by
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp [Arch.prod,slice,C.eval_conj,D.eval_conj]
    | add a b ha hb => simp only [map_add, ha,hb]
  section_conj x v := by
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp [Arch.prod,slice,C.section_conj,D.section_conj]
    | add a b ha hb => simp only [map_add,ha,hb]

def RealForm.power [SFinite S.μ] : (n : ℕ) → RealForm (power S n)
  | 0 => C
  | n+1 => (RealForm.power n).prod C

def realJ (q : ℝ) : ℝ≥0∞ := ⨅ v : {v : S.V // S.ev v = 1 ∧ C.conjV v = v}, mass S q v

theorem add_mass (q : ℝ) (hq : 0 < q) (v w : S.V) :
    mass S q (v+w) ≤ (2:ℝ≥0∞)^(max (q-1) 0) * (mass S q v + mass S q w) := by
  rw [mass, mass, mass, ← lintegral_add_left ((S.measurable_section v).enorm.pow_const q),
    ← lintegral_const_mul _ (f := fun x => ‖S.sectionAt x v‖ₑ^q + ‖S.sectionAt x w‖ₑ^q)
      (((S.measurable_section v).enorm.pow_const q).add ((S.measurable_section w).enorm.pow_const q))]
  apply lintegral_mono
  intro x
  simp only [map_add]
  apply (ENNReal.rpow_le_rpow (enorm_add_le _ _) hq.le).trans
  rcases le_total q 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), ENNReal.rpow_zero, one_mul]
    exact ENNReal.rpow_add_le_add_rpow _ _ hq.le h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ h

theorem symmetrized_mass (q : ℝ) (hq : 0 < q) (v : S.V) :
    mass S q ((2:ℂ)⁻¹ • (v + C.conjV v)) ≤ (2:ℝ≥0∞)^(max (1-q) 0) * mass S q v := by
  rw [mass_smul S q hq.le]
  have h := mul_le_mul_right (add_mass q hq v (C.conjV v)) (‖(2:ℂ)⁻¹‖ₑ^q)
  apply h.trans_eq
  rw [mass_conjugate, ← two_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  have e : ‖(2:ℂ)⁻¹‖ₑ = (2:ℝ≥0∞)⁻¹ := by rw [enorm_inv (by norm_num)]; norm_num [enorm]
  rw [e, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  conv_lhs => rhs; rw [← ENNReal.rpow_one (2:ℝ≥0∞)]
  rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  congr 1
  rcases le_total q 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring

theorem real_bounds (q : ℝ) (hq : 0 < q) :
    J S q ≤ realJ C q ∧ realJ C q ≤ (2:ℝ≥0∞)^(max (1-q) 0) * J S q := by
  constructor
  · apply le_iInf
    intro v
    exact iInf_le (fun w : {w : S.V // S.ev w = 1} => mass S q w) ⟨_,v.property.1⟩
  · let c : ℝ≥0∞ := 2^(max (1-q) 0)
    have cn : c ≠ 0 := by dsimp [c]; positivity
    have ct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (le_max_right _ _) (by norm_num)
    have cont : Continuous fun x : ℝ≥0∞ => c*x := ENNReal.continuous_const_mul ct
    change _ ≤ c * (⨅ w : {w : S.V // S.ev w = 1}, mass S q w)
    rw [(show Monotone (fun x : ℝ≥0∞ => c*x) from fun _ _ h => mul_le_mul_right h _).map_iInf_of_continuousAt
      cont.continuousAt (by simp [cn])]
    apply le_iInf
    intro ⟨v,hv⟩
    let w := (2:ℂ)⁻¹ • (v + C.conjV v)
    have evw : S.ev w = 1 := by simp [w,C.eval_conj,hv]; norm_num
    have realw : C.conjV w = w := by simp [w,C.invol v,add_comm,map_ofNat]
    exact (iInf_le (fun z : {z : S.V // S.ev z=1 ∧ C.conjV z=z} => mass S q z)
      ⟨w,evw,realw⟩).trans (symmetrized_mass C q hq v)

theorem real_power_bounds [SFinite S.μ] (q : ℝ) (hq : 0 < q) (n : ℕ) :
    (J S q)^(n+1) ≤ realJ (C.power n) q ∧
    realJ (C.power n) q ≤ (2:ℝ≥0∞)^(max (1-q) 0) * (J S q)^(n+1) := by
  rw [← tensorization S q hq n]
  exact real_bounds _ q hq

theorem real_power_eq [SFinite S.μ] (q : ℝ) (hq : 1 ≤ q) (n : ℕ) :
    realJ (C.power n) q = (J S q)^(n+1) := by
  obtain ⟨l,h⟩ := real_power_bounds C q (lt_of_lt_of_le zero_lt_one hq) n
  exact le_antisymm (by simpa [max_eq_right (sub_nonpos.mpr hq)] using h) l

end Wave17.M95.Arch
end

/-! ## The pluriform exponent and an asymmetric measure -/

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal ComplexConjugate
universe u v
variable {S : System.{u,v}} (C : RealForm S)

theorem pluriform_real_bound [SFinite S.μ] (m n : ℕ) (hm : 3 ≤ m) :
    (J S (2/(m:ℝ)))^(n+1) ≤ realJ (C.power n) (2/(m:ℝ)) ∧
    realJ (C.power n) (2/(m:ℝ)) ≤ (2:ℝ≥0∞)^(1-2/(m:ℝ))*(J S (2/(m:ℝ)))^(n+1) := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h : 2/(m:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  simpa only [max_eq_left (sub_nonneg.mpr h)] using real_power_bounds C (2/(m:ℝ)) (by positivity) n

/-- Non-invariant measure counterexample. Only the first coordinate carries mass. -/
abbrev asymmetric : System where
  X := Unit
  V := ℂ × ℂ
  μ := Measure.dirac ()
  sectionAt _ := LinearMap.fst ℂ ℂ ℂ
  measurable_section _ := measurable_const
  ev := (2:ℂ)⁻¹ • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)

theorem asymmetric_mass (q : ℝ) (x : ℂ × ℂ) : mass asymmetric q x = ‖x.1‖ₑ^q := by
  change (∫⁻ _ : Unit, ‖x.1‖ₑ^q ∂Measure.dirac ()) = _
  simp

theorem asymmetric_complex (q : ℝ) (hq : 0 < q) : J asymmetric q = 0 := by
  refine le_antisymm ?_ zero_le
  have he : asymmetric.ev ((0,2) : ℂ × ℂ) = 1 := by change (2:ℂ)⁻¹*(0+2)=1; norm_num
  have h := iInf_le (fun v : {v : asymmetric.V // asymmetric.ev v = 1} => mass asymmetric q v) ⟨_,he⟩
  exact h.trans_eq (by rw [asymmetric_mass]; simp [ENNReal.zero_rpow_of_pos hq])

/-- The involution (z,w) ↦ (conj w,conj z) respects the evaluation. Its real form
has positive minimum even though the unrestricted minimum on the same measured space is zero. -/
theorem asymmetric_real_two :
    (⨅ v : {v : ℂ × ℂ // asymmetric.ev v = 1 ∧ v.2 = conj v.1}, mass asymmetric (2:ℝ) v.val) = 1 := by
  apply le_antisymm
  · have he : asymmetric.ev ((1,1) : ℂ × ℂ) = 1 := by change (2:ℂ)⁻¹*(1+1)=1; norm_num
    have h := iInf_le (fun v : {v : ℂ × ℂ // asymmetric.ev v = 1 ∧ v.2 = conj v.1} =>
      mass asymmetric (2:ℝ) v.val) ⟨(1,1),he,by simp⟩
    exact h.trans_eq (by rw [asymmetric_mass]; simp)
  · apply le_iInf
    rintro ⟨⟨z,w⟩,he,hw⟩
    change w = conj z at hw
    subst w
    have ez : (2:ℂ)⁻¹ * (z+conj z) = 1 := he
    have e' : z+conj z = (2:ℂ) := by linear_combination 2*ez
    have er := congrArg Complex.re e'
    simp at er
    have hn : 1 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
    have heng : (1:ℝ≥0∞) ≤ ‖z‖ₑ := by simpa using ENNReal.ofReal_le_ofReal hn
    rw [asymmetric_mass]; simpa using ENNReal.rpow_le_rpow heng (show (0:ℝ) ≤ 2 by norm_num)

end Wave17.M95.Arch
end

/-! ## The Jacobian derivation and its affine cokernel -/

noncomputable section
namespace Wave17.M95.Node
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve (PlaneRing IsDualising jacobianWith)
open MvPolynomial
variable {A : Type} [CommRing A]
abbrev Poly (A : Type) [CommRing A] := MvPolynomial (Fin 2) A
def relation (a : A) : Poly A := X 0 * X 1 - C a
abbrev Ring (a : A) := PlaneRing (relation a)
abbrev coord (a : A) (i : Fin 2) : Ring a := Ideal.Quotient.mk _ (X i)
def jacIdeal (a : A) : Ideal (Ring a) := Ideal.span (Set.range (coord a))
def hamiltonian (P : Poly A) : Derivation A (Poly A) (Poly A) :=
  pderiv 1 P • pderiv 0 - pderiv 0 P • pderiv 1

/-- The row order is the archive's order: test polynomial first. -/
theorem plane_dualising (P : Poly A) :
    ∃ δ : Derivation A (PlaneRing P) (PlaneRing P), IsDualising δ ∧
      ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (hamiltonian P p) := by
  classical
  let rel := fun _ : Fin 1 => P
  unfold PlaneRing
  rw [show ({P} : Set (Poly A)) = Set.range rel by simp [rel]]
  let I := Ideal.span (Set.range rel)
  let q := Ideal.Quotient.mkₐ A I
  have hP : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨0, rfl⟩)
  have hdP : hamiltonian P P = 0 := by simp [hamiltonian, smul_eq_mul, mul_comm]
  have desc (p : Poly A) (hp : q p = 0) : q (hamiltonian P p) = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp
      (show p ∈ Ideal.span {P} by simpa [I, rel] using Ideal.Quotient.eq_zero_iff_mem.1 hp)
    simp [Derivation.leibniz, hdP, smul_eq_mul, hP]
  let δ := Derivation.liftOfSurjective (f := q) Ideal.Quotient.mk_surjective desc
  have acts (p : Poly A) : δ (q p) = q (hamiltonian P p) := Derivation.liftOfSurjective_apply _ _ _
  refine ⟨δ, ?_, acts⟩
  let pres := Algebra.Presentation.naive (v := rel)
  have hq : aeval pres.val = q := by apply MvPolynomial.algHom_ext; intro j; rw [aeval_X]; rfl
  refine ⟨1, pres, fun p => ?_⟩
  rw [hq, acts]
  apply congrArg q
  change hamiltonian P p = jacobianWith rel p
  simp [hamiltonian, jacobianWith, Matrix.det_fin_two, rel, smul_eq_mul, mul_comm]

theorem split_derivation (a : A) :
    ∃ δ : Derivation A (Ring a) (Ring a), IsDualising δ ∧
    δ (coord a 0) = coord a 0 ∧ δ (coord a 1) = -coord a 1 ∧
    LinearMap.range δ.liftKaehlerDifferential = jacIdeal a := by
  obtain ⟨δ, hd, acts⟩ := plane_dualising (relation a)
  have formula (p : Poly A) : δ (Ideal.Quotient.mk _ p) =
      coord a 0 * Ideal.Quotient.mk _ (pderiv 0 p) - coord a 1 * Ideal.Quotient.mk _ (pderiv 1 p) := by
    have poly : hamiltonian (relation a) p = X 0 * pderiv 0 p - X 1 * pderiv 1 p := by
      simp [relation, hamiltonian, Derivation.leibniz, pderiv_X, smul_eq_mul]
    rw [acts, poly, map_sub, map_mul, map_mul]
  have h₀ : δ (coord a 0) = coord a 0 := by simpa [pderiv_X, Pi.single_apply] using formula (X 0)
  have h₁ : δ (coord a 1) = -coord a 1 := by simpa [pderiv_X, Pi.single_apply] using formula (X 1)
  refine ⟨δ, hd, h₀, h₁, ?_⟩
  rw [← Submodule.map_top, ← KaehlerDifferential.span_range_derivation,
    Submodule.map_span, ← Set.range_comp]
  change Ideal.span (Set.range (δ.liftKaehlerDifferential ∘ KaehlerDifferential.D A (Ring a))) = _
  have act : δ.liftKaehlerDifferential ∘ KaehlerDifferential.D A (Ring a) = δ := by
    funext z; exact Derivation.liftKaehlerDifferential_comp_D _ _
  rw [act]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [formula]
    exact sub_mem ((jacIdeal a).mul_mem_right _ (Ideal.subset_span ⟨0,rfl⟩))
      ((jacIdeal a).mul_mem_right _ (Ideal.subset_span ⟨1,rfl⟩))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Ideal.subset_span ⟨_, h₀⟩
    · exact Ideal.subset_span ⟨-coord a 1, by simp [h₁]⟩

abbrev Coker (a : A) := Ring a ⧸ jacIdeal a

def baseMap (a : A) : A →+* Coker a := (Ideal.Quotient.mk (jacIdeal a)).comp (algebraMap A (Ring a))

theorem coord_zero (a : A) (i : Fin 2) : Ideal.Quotient.mk (jacIdeal a) (coord a i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

theorem coord_product (a : A) : coord a 0 * coord a 1 = algebraMap A (Ring a) a := by
  apply sub_eq_zero.mp
  have h : Ideal.Quotient.mk _ (relation a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change Ideal.Quotient.mk _ (X 0) * Ideal.Quotient.mk _ (X 1) - Ideal.Quotient.mk _ (C a) = 0
  rw [← map_mul, ← map_sub]; exact h

theorem coker_constant (a : A) : baseMap a a = 0 := by
  change Ideal.Quotient.mk _ (algebraMap A (Ring a) a) = 0
  rw [← coord_product, map_mul]
  rw [coord_zero]; exact zero_mul (Ideal.Quotient.mk (jacIdeal a) (coord a 1))

def fromBase (a : A) : (A ⧸ Ideal.span {a}) →ₐ[A] Coker a :=
  Ideal.Quotient.liftₐ _ (Algebra.ofId _ _) (fun _ hx => ((Ideal.span_singleton_le_iff_mem _).mpr (coker_constant a) :
    Ideal.span {a} ≤ RingHom.ker (baseMap a)) hx)

def zeroEval (a : A) : Ring a →ₐ[A] A ⧸ Ideal.span {a} :=
  let f := aeval (R := A) (fun _ : Fin 2 => (0 : A ⧸ Ideal.span {a}))
  Ideal.Quotient.liftₐ _ f (fun _ hp => ((Ideal.span_singleton_le_iff_mem _).mpr
    (show f (relation a) = 0 by simp [f, relation, Ideal.Quotient.algebraMap_eq]) : Ideal.span {relation a} ≤ RingHom.ker f) hp)

def toBase (a : A) : Coker a →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (zeroEval a) (fun _ hx => (Ideal.span_le.mpr
    (by rintro _ ⟨i,rfl⟩; change aeval _ (X i : Poly A) = _; rw [aeval_X]) :
      jacIdeal a ≤ RingHom.ker (zeroEval a)) hx)

theorem base_surjective (a : A) : Function.Surjective (baseMap a) := by
  let q := (Ideal.Quotient.mkₐ A (jacIdeal a)).comp (Ideal.Quotient.mkₐ A (Ideal.span {relation a}))
  have h : q = (Algebra.ofId A (Coker a)).comp (aeval (R := A) (fun _ : Fin 2 => (0:A))) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact (coord_zero a i).trans (by simp)
  intro z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨_, (DFunLike.congr_fun h p).symm⟩

def cokerEquiv (a : A) : Coker a ≃ₐ[A] A ⧸ Ideal.span {a} :=
  AlgEquiv.ofAlgHom (toBase a) (fromBase a)
    (by apply AlgHom.ext; intro z; obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ((toBase a).comp (fromBase a)).commutes c)
    (by apply AlgHom.ext; intro z; obtain ⟨c,rfl⟩ := base_surjective a z
        exact ((fromBase a).comp (toBase a)).commutes c)

theorem split_length (π : A) [IsDomain A] [IsDiscreteValuationRing A] (hu : Irreducible π) (m : ℕ) :
    Module.length (Ring (π^m)) (Coker (π^m)) = m ∧ Module.length A (Coker (π^m)) = m := by
  let a := π^m
  have l : Module.length A (Coker a) = m := by
    rw [(cokerEquiv a).toLinearEquiv.length_eq]
    change Module.length A (A ⧸ Ideal.span {π ^ m}) = _
    rw [← Ideal.span_singleton_pow, ← hu.maximalIdeal_eq]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal A m
  refine ⟨?_, l⟩
  rw [Module.length_eq_of_surjective (R := Coker a) (M := Coker a) Ideal.Quotient.mk_surjective,
      ← Module.length_eq_of_surjective (R := Coker a) (M := Coker a) (base_surjective a)]
  exact l

end Wave17.M95.Node
end

/-! ## The archive geometric node and its summand -/

noncomputable section
namespace Wave17.M95.Node
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting (NodeRing IsNode IsThick Node nodeSum)
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve (IsDualising)
variable {A : Type} [CommRing A]

/-- Over the affine split node, the scheme in the archive definition is the chart itself. -/
theorem isNode_at_origin (a : A) (y : Spec (.of (NodeRing a)))
    (hy : ∀ i, coord a i ∈ y.asIdeal) :
    IsNode (Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing a)))) y a := by
  refine ⟨_,𝟙 _,𝟙 _,y,inferInstance,inferInstance,by simp,by simp,?_⟩
  exact hy

def originHom (P : Ideal A) [P.IsPrime] (a : A) (ha : a ∈ P) :
    NodeRing a →ₐ[A] AlgebraicClosure P.ResidueField :=
  let f := aeval (R := A) (fun _ : Fin 2 => (0 : AlgebraicClosure P.ResidueField))
  Ideal.Quotient.liftₐ _ f (fun _ hx => ((Ideal.span_singleton_le_iff_mem _).mpr
    (show f (relation a) = 0 by
      have h : algebraMap A (AlgebraicClosure P.ResidueField) a = 0 := by
        rw [IsScalarTower.algebraMap_apply A P.ResidueField (AlgebraicClosure P.ResidueField),
          Ideal.algebraMap_residueField_eq_zero.mpr ha,map_zero]
      simp [f,relation,h]) : Ideal.span {relation a} ≤ RingHom.ker f) hx)

/-- A literal geometric point and positive thickness in the archive's dependent Node type. -/
theorem geometric_node (P : Ideal A) [P.IsPrime] (π : A) (hπ : π ∈ P) (prim : π ∉ P^2)
    (m : ℕ) (hm : 0 < m) :
    ∃ q : Node (Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing (π^m))))) P,
      q.1.2 = m := by
  let a := π^m
  have ha : a ∈ P := Ideal.pow_mem_of_mem P hπ m hm
  let e := originHom P a ha
  let f := Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing a)))
  let g := Spec.map (CommRingCat.ofHom e.toRingHom)
  let z := IsLocalRing.closedPoint (AlgebraicClosure P.ResidueField)
  refine ⟨⟨(g,m),?_,π,hπ,prim,isNode_at_origin a (g z) ?_⟩,rfl⟩
  · change g ≫ f = _
    rw [show g ≫ f = Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap A (NodeRing a)))) from
      (Spec.map_comp _ _).symm]
    congr 2
    exact e.comp_algebraMap
  · intro i
    change e (coord a i) ∈ z.asIdeal
    have h : e (coord a i) = 0 := by
      change aeval _ (X i : Poly A) = _
      rw [aeval_X]
    rw [h]; exact z.asIdeal.zero_mem

theorem dvr_geometric_node [IsDomain A] [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)
    (m : ℕ) (hm : 0 < m) :
    ∃ q : Node (Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing (π^m))))) (IsLocalRing.maximalIdeal A),
      q.1.2 = m := by
  apply geometric_node _ π (show π ∈ IsLocalRing.maximalIdeal A from hπ.not_isUnit) _ m hm
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨r,hr⟩
  have h : (1:A) = π*r := mul_left_cancel₀ hπ.ne_zero (by simpa [pow_two,mul_assoc] using hr)
  exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r,h.symm⟩)

/-- A single ideal is the actual image of ordinary Kähler differentials under the archive derivation. -/
theorem dualising_cokernel_length [IsDomain A] [IsDiscreteValuationRing A]
    (π : A) (hπ : Irreducible π) (m : ℕ) :
    ∃ δ : Derivation A (NodeRing (π^m)) (NodeRing (π^m)), IsDualising δ ∧
      δ (coord (π^m) 0) = coord (π^m) 0 ∧ δ (coord (π^m) 1) = -coord (π^m) 1 ∧
      Module.length (NodeRing (π^m)) ((NodeRing (π^m)) ⧸ LinearMap.range δ.liftKaehlerDifferential) = m := by
  obtain ⟨δ,hd,h₀,h₁,he⟩ := split_derivation (π^m)
  refine ⟨δ,hd,h₀,h₁,?_⟩
  exact (congrArg (fun I : Ideal (Ring (π^m)) => Module.length (Ring (π^m)) (Ring (π^m) ⧸ I)) he).trans (split_length π hπ m).1

/-- The weight read by the inner sum defining the archive's nodeSum. -/
theorem nodeSum_summand {E : Type} [Field E] [NumberField E]
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (π : 𝓞 E) (hπ : π ∈ P.asIdeal)
    (prim : π ∉ P.asIdeal ^ 2) (m : ℕ) (hm : 0 < m) :
    ∃ q : Node (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 E) (NodeRing (π^m))))) P.asIdeal,
      q.1.2 = m ∧ (q.1.2:ℝ) * Real.log (Ideal.absNorm P.asIdeal) = m * Real.log (Ideal.absNorm P.asIdeal) := by
  obtain ⟨q,hq⟩ := geometric_node P.asIdeal π hπ prim m hm
  exact ⟨q,hq,by rw [hq]⟩

end Wave17.M95.Node
end

/-! ## Counterexample for an unrestricted product measure -/

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory Set Cardinal
open scoped ENNReal Classical

private theorem nonBorel : ∃ s : Set ℝ, ¬ MeasurableSet s := by
  classical
  by_contra! h
  have : Countable (MeasurableSpace.countableGeneratingSet ℝ) := (MeasurableSpace.countable_countableGeneratingSet (α := ℝ)).to_subtype
  have c := MeasurableSpace.cardinal_measurableSet_le_continuum
    ((Cardinal.mk_le_aleph0 (α := MeasurableSpace.countableGeneratingSet ℝ)).trans Cardinal.aleph0_le_continuum)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at c
  have all : {s : Set ℝ | MeasurableSet s} = Set.univ := Set.eq_univ_of_forall h
  rw [all,Cardinal.mk_univ,Cardinal.mk_set,Cardinal.mk_real] at c
  exact (Cardinal.cantor _).not_ge c

/-- Counting weights one and two encode an arbitrary subset in singleton masses. -/
def weightedCounting (s : Set ℝ) : Measure ℝ := Measure.count + Measure.count.restrict s

private theorem singleton_weight (s : Set ℝ) (x : ℝ) :
    weightedCounting s {x} = if x ∈ s then 2 else 1 := by
  classical
  by_cases hs : x ∈ s <;> simp [weightedCounting,Measure.restrict_apply,hs] 
  norm_num

private theorem bad_kernel (s : Set ℝ) (hs : ¬MeasurableSet s) (μ : Measure ℝ)
    (dom : Measure.count ≤ μ) (a b : ℝ≥0∞) (ab : a ≠ b)
    (weights : ∀ x, μ {x} = if x ∈ s then a else b) :
    ¬ AEMeasurable (fun x : ℝ => μ.map (Prod.mk x)) μ := by
  classical
  intro h
  have agree := Measure.ae_count_iff.mp (ae_mono dom h.ae_eq_mk)
  have full : Measurable (fun x : ℝ => μ.map (Prod.mk x)) := (funext agree) ▸ h.measurable_mk
  let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hd : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have f := (Measure.measurable_coe hd).comp full
  have pre : (fun x : ℝ => μ.map (Prod.mk x) diag) ⁻¹' {a} = s := by
    ext x
    rw [Set.mem_preimage,Set.mem_singleton_iff,Measure.map_apply measurable_prodMk_left hd]
    have eq : Prod.mk x ⁻¹' diag = {x} := by ext y; change x=y ↔ y=x; exact eq_comm
    rw [eq,weights]
    by_cases h : x ∈ s <;> simp [h,ab.symm]
  exact hs (pre ▸ f (measurableSet_singleton a))

private theorem prod_fallback (μ : Measure ℝ) (nz : μ ≠ 0)
    (h : ¬ AEMeasurable (fun x : ℝ => μ.map (Prod.mk x)) μ) :
    μ.prod μ = (Classical.ofNonempty : Measure (ℝ × ℝ)) := by
  rw [Measure.prod,Measure.bind,Measure.map_of_not_aemeasurable_of_ne_zero h nz,Measure.join_dirac]

/-- A measurable one-dimensional space with evaluation one and support at the origin. -/
abbrev atomSystem (μ : Measure ℝ) : System where
  X := ℝ
  V := ℂ
  μ := μ
  ev := LinearMap.id
  sectionAt x := if x = 0 then LinearMap.id else 0
  measurable_section z := by
    change Measurable (fun x : ℝ => ((if x=0 then LinearMap.id else 0) : ℂ →ₗ[ℂ] ℂ) z)
    have eq : (fun x : ℝ => ((if x=0 then LinearMap.id else 0) : ℂ →ₗ[ℂ] ℂ) z) = (fun x => if x ∈ ({0}:Set ℝ) then z else 0) := by
      funext x; by_cases h : x=0 <;> simp [h]
    rw [eq]
    exact
      (Measurable.ite (measurableSet_singleton (0:ℝ)) (measurable_const (a:=z)) (measurable_const (a:=0)))

private theorem atom_J (μ : Measure ℝ) : J (atomSystem μ) 1 = μ {0} := by
  have eq (v : {z : ℂ // (atomSystem μ).ev z = 1}) : mass (atomSystem μ) 1 v = μ {0} := by
    have hv : (v:ℂ) = 1 := v.property
    have hi : (fun x => ‖(atomSystem μ).sectionAt x (v:ℂ)‖ₑ ^ (1:ℝ)) =
        ({0} : Set ℝ).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext x
      by_cases h : x=0 <;> simp [atomSystem,h,hv]
    rw [mass,hi,lintegral_indicator (measurableSet_singleton _),lintegral_const,
      Measure.restrict_apply_univ,one_mul]
  let _ : Nonempty {z : ℂ // (atomSystem μ).ev z = 1} := ⟨⟨1,rfl⟩⟩
  simp only [J,eq,ciInf_const]

/-- Mathlib's total Measure.prod cannot give the power law on all measures.
A singleton-supported section already forces a contradiction between two weighted counts. -/
theorem arbitrary_measure_counterexample :
    ∃ μ : Measure ℝ, J (power (atomSystem μ) 1) 1 ≠ (J (atomSystem μ) 1)^2 := by
  classical
  obtain ⟨s,hs⟩ := nonBorel
  let μ := weightedCounting s
  let ν := μ+μ
  have dom : Measure.count ≤ μ := fun t => (le_self_add : Measure.count t ≤ Measure.count t + (Measure.count.restrict s) t)
  have dom' : Measure.count ≤ ν := dom.trans (fun t => (le_self_add : μ t ≤ μ t + μ t))
  have nz {ξ : Measure ℝ} (h : Measure.count ≤ ξ) : ξ ≠ 0 := by
    intro e; have b := h {0}; simp [e] at b
  have v1 := prod_fallback μ (nz dom) (bad_kernel s hs μ dom 2 1 (by norm_num) (singleton_weight s))
  have v2 := prod_fallback ν (nz dom') (bad_kernel s hs ν dom' 4 2 (by norm_num) (by
    intro x; change (μ+μ) {x} = _; rw [Measure.add_apply,singleton_weight]; split <;> norm_num))
  have same : J (power (atomSystem μ) 1) 1 = J (power (atomSystem ν) 1) 1 := by
    unfold J mass
    change (⨅ v : {z : (prod (atomSystem μ) (atomSystem μ)).V // (prod (atomSystem μ) (atomSystem μ)).ev z = 1},
      ∫⁻ x, ‖(prod (atomSystem μ) (atomSystem μ)).sectionAt x v‖ₑ ^ (1:ℝ) ∂μ.prod μ) = _
    rw [v1.trans v2.symm]
  by_contra! yes
  rw [yes μ,yes ν,atom_J,atom_J] at same
  change μ {0} ^ 2 = (μ {0}+μ {0})^2 at same
  rw [singleton_weight] at same
  split at same <;> norm_num at same

end Wave17.M95.Arch
end

/-! ## Alternating minors and a unit coordinate change -/

noncomputable section
namespace Wave17.M95.Frame
open scoped BigOperators
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def bracket (u v : Fin 2 → F) : F := u 0*v 1-u 1*v 0

private theorem bracket_sum (a : ι → F) (b : κ → F) (u : ι → Fin 2 → F) (v : κ → Fin 2 → F) :
    bracket (∑ i, a i • u i) (∑ j, b j • v j) = ∑ i, ∑ j, a i*b j*bracket (u i) (v j) := by
  simp only [bracket,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype ι] in
private theorem value_sum (w : Valuation F Γ) {s : Finset ι} (f : ι → F) (b : Γ)
    (h : ∀ i ∈ s, w (f i) ≤ b) : w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.map_add ..).trans (max_le (h i (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

/-- A finite coefficient expansion with an explicit multiplicative valuation bound. -/
def expansionBound (w : Valuation F Γ) (g : ι → Fin 2 → F) (v : Fin 2 → F) (b : Γ) : Prop :=
  ∃ a : ι → F, v = ∑ i, a i • g i ∧ ∀ i, w (a i) ≤ b

theorem minor_bound (w : Valuation F Γ) (g : ι → Fin 2 → F) (h : κ → Fin 2 → F)
    {u v : Fin 2 → F} {a b t : Γ} (hu : expansionBound w g u a) (hv : expansionBound w h v b)
    (bound : ∀ i j, w (bracket (g i) (h j)) ≤ t) : w (bracket u v) ≤ a*b*t := by
  obtain ⟨c,rfl,hc⟩ := hu
  obtain ⟨e,rfl,he⟩ := hv
  rw [bracket_sum]
  apply value_sum; intro i _
  apply value_sum; intro j _
  rw [map_mul,map_mul]
  exact mul_le_mul' (mul_le_mul' (hc i) (he j)) (bound i j)

theorem inverse_coordinates (W : ValuationSubring F) (J : Matrix (Fin 3) (Fin 3) W)
    (unit : IsUnit J.det) (β z : Fin 3 → Fin 2 → F)
    (jac : ∀ i, β i = ∑ j, (J i j : F) • z j) :
    ∀ i, expansionBound W.valuation β (z i) 1 := by
  intro i
  refine ⟨fun j => (J⁻¹ i j : W),?_,fun j => (W.valuation_le_one_iff _).mpr (J⁻¹ i j).property⟩
  simp_rw [jac,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have eq (k : Fin 3) : ∑ j, (J⁻¹ i j : F) * (J j k : F) = ((1 : Matrix (Fin 3) (Fin 3) W) i k : W) := by
    change (∑ j, W.subtype (J⁻¹ i j) * W.subtype (J j k)) = W.subtype ((1 : Matrix (Fin 3) (Fin 3) W) i k)
    exact congrArg W.subtype (congrFun (congrFun (J.nonsing_inv_mul unit) i) k)
      |> fun h => by simpa only [Matrix.mul_apply,map_sum,map_mul] using h
  simp_rw [eq,Matrix.one_apply]
  simp [ite_smul, apply_ite Subtype.val]

/-- When solving a unit minor, alternation discards its two equal worst rows. -/
theorem distinct_minor_bound (w : Valuation F Γ) (g : ι → Fin 2 → F) (β : Fin 3 → Fin 2 → F)
    (b₀ b₁ b₂ m : Γ) (h₀ : b₀ ≤ b₁) (h₁ : b₁ ≤ b₂)
    (bounds : ∀ i, expansionBound w g (β i) (![b₀,b₁,b₂] i))
    (minor : ∀ i j, w (bracket (g i) (g j)) ≤ m)
    {u v : Fin 2 → F} (hu : expansionBound w β u 1) (hv : expansionBound w β v 1) :
    w (bracket u v) ≤ b₁*b₂*m := by
  have bh (i j : Fin 3) : w (bracket (β i) (β j)) ≤ b₁*b₂*m := by
    by_cases eq : i=j
    · subst j; simp [bracket,mul_comm]
    have h := minor_bound w g g (bounds i) (bounds j) minor
    apply h.trans
    apply mul_le_mul_left
    have e : (![b₀,b₁,b₂] i) * (![b₀,b₁,b₂] j) ≤ b₁*b₂ := by
      fin_cases i <;> fin_cases j <;> first
        | exact (eq rfl).elim
        | exact mul_le_mul' h₀ h₁
        | exact mul_le_mul' h₀ le_rfl
        | exact mul_le_mul' le_rfl (h₀.trans h₁)
        | exact le_rfl
        | exact (mul_comm b₂ b₀).le.trans (mul_le_mul' h₀ le_rfl)
        | exact (mul_comm b₂ b₁).le
    exact e
  simpa only [one_mul] using minor_bound w β β hu hv bh

end Wave17.M95.Frame
end

/-! ## Coefficient and differential pole bounds -/

noncomputable section
namespace Wave17.M95.Frame
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {ι : Type*} [Fintype ι] {g : ι → Fin 2 → F}
variable {w : Valuation F Γ} {s t : Γ}

private def weight (s t : Γ) (i j : ℕ) := s^i*t^j

private theorem weight_le (hs : 1 ≤ s) (hst : s ≤ t) {i j k l : ℕ}
    (ht : j ≤ l) (total : i+j ≤ k+l) : weight s t i j ≤ weight s t k l := by
  have ht' := hs.trans hst
  by_cases h : i ≤ k
  · exact mul_le_mul' (pow_le_pow_right' hs h) (pow_le_pow_right' ht' ht)
  let n := i-k
  have hi : i = k+n := by dsimp [n]; omega
  have hl : n+j ≤ l := by omega
  unfold weight
  rw [hi,pow_add,mul_assoc]
  apply mul_le_mul_right
  exact (mul_le_mul_left (pow_le_pow_left' hst n) (t^j)).trans
    ((pow_add t n j).symm.le.trans (pow_le_pow_right' ht' hl))

private theorem weight_mul (s t : Γ) (i j k l : ℕ) :
    weight s t i j * weight s t k l = weight s t (i+k) (j+l) := by
  simp only [weight,pow_add]; ac_rfl

private abbrev VB (w : Valuation F Γ) (s t : Γ) (i j : ℕ) (x : F) := w x ≤ weight s t i j
private abbrev CB (w : Valuation F Γ) (s t : Γ) (g : ι → Fin 2 → F) (i j : ℕ) (v : Fin 2 → F) :=
  expansionBound w g v (weight s t i j)

private theorem VB.mul {a b : F} {i j k l : ℕ} (ha : VB w s t i j a) (hb : VB w s t k l b) :
    VB w s t (i+k) (j+l) (a*b) := by
  rw [VB,map_mul,← weight_mul]; exact mul_le_mul' ha hb

private theorem VB.grow {a : F} {i j k l : ℕ} (h : VB w s t i j a) (hs : 1 ≤ s) (hst : s ≤ t)
    (hj : j ≤ l) (hij : i+j ≤ k+l) : VB w s t k l a := h.trans (weight_le hs hst hj hij)

private theorem VB.sub {a b : F} {i j : ℕ} (ha : VB w s t i j a) (hb : VB w s t i j b) :
    VB w s t i j (a-b) := (w.map_sub ..).trans (max_le ha hb)

private theorem CB.add {u v : Fin 2 → F} {i j : ℕ} (hu : CB w s t g i j u) (hv : CB w s t g i j v) :
    CB w s t g i j (u+v) := by
  obtain ⟨a,rfl,ha⟩ := hu
  obtain ⟨b,rfl,hb⟩ := hv
  refine ⟨fun i => a i+b i,by simp [add_smul,Finset.sum_add_distrib],fun i => (w.map_add ..).trans (max_le (ha i) (hb i))⟩

private theorem CB.grow {u : Fin 2 → F} {i j k l : ℕ} (h : CB w s t g i j u) (hs : 1 ≤ s) (hst : s ≤ t)
    (hj : j ≤ l) (hij : i+j ≤ k+l) : CB w s t g k l u := by
  obtain ⟨a,ha,b⟩ := h
  exact ⟨a,ha,fun i => (b i).trans (weight_le hs hst hj hij)⟩

private theorem CB.scale {x : F} {v : Fin 2 → F} {i j k l : ℕ}
    (hx : VB w s t i j x) (hv : CB w s t g k l v) : CB w s t g (i+k) (j+l) (x • v) := by
  obtain ⟨a,rfl,ha⟩ := hv
  refine ⟨fun i => x*a i,by simp [Finset.smul_sum,smul_smul],fun k => ?_⟩
  exact VB.mul hx (ha k)

private theorem CB.neg {v : Fin 2 → F} {i j : ℕ} (h : CB w s t g i j v) : CB w s t g i j (-v) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨fun i => -a i,by simp [Finset.sum_neg_distrib],by simpa using ha⟩

private theorem CB.sub {u v : Fin 2 → F} {i j : ℕ} (hu : CB w s t g i j u) (hv : CB w s t g i j v) :
    CB w s t g i j (u-v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

private theorem basis_bound (w : Valuation F Γ) (g : ι → Fin 2 → F) (i : ι) :
    expansionBound w g (g i) 1 := by
  classical
  refine ⟨fun j => if i=j then 1 else 0,by simp [ite_smul],?_⟩
  intro j; by_cases h : i=j <;> simp [h]

private theorem vpow2 {i j : ℕ} {x : F} (h : VB w s t i j x) :
    VB w s t (i+i) (j+j) (x^2) := by simpa [pow_two] using h.mul h

private theorem VB.add {a b : F} {i j : ℕ} (ha : VB w s t i j a) (hb : VB w s t i j b) :
    VB w s t i j (a+b) := (w.map_add ..).trans (max_le ha hb)

/-- The four b-coefficient bounds are consequences of the pole sizes of r,h,m
and the integrality of the original good Weierstrass coefficients. -/
theorem moving_coefficient_weights (W : ValuationSubring F) (a₁ a₂ a₃ a₄ : W) (r h m : F)
    (s t : W.ValueGroup) (hs : 1 ≤ s) (hst : s ≤ t)
    (wr : W.valuation r ≤ s^2) (wh : W.valuation h ≤ s^3) (wm : W.valuation m ≤ t) :
    W.valuation (b₁ (a₁:F) m) ≤ t ∧ W.valuation (b₂ (a₁:F) a₂ r m) ≤ t^2 ∧
    W.valuation (b₃ (a₁:F) a₃ r h) ≤ s^3 ∧ W.valuation (b₄ (a₁:F) a₂ a₃ a₄ r h m) ≤ s^3*t := by
  let w := W.valuation
  have cons (a : W) : VB w s t 0 0 (a:F) := by
    simpa only [VB,weight,pow_zero,mul_one] using (W.valuation_le_one_iff _).mpr a.property
  have two : VB w s t 0 0 2 := cons 2
  have three : VB w s t 0 0 3 := cons 3
  have R : VB w s t 2 0 r := by simpa [VB,weight] using wr
  have H : VB w s t 3 0 h := by simpa [VB,weight] using wh
  have M : VB w s t 0 1 m := by simpa [VB,weight] using wm
  have u₁ : VB w s t 0 1 (b₁ (a₁:F) m) :=
    ((cons a₁).grow hs hst (by decide) (by decide)).add (two.mul M)
  have u₂ : VB w s t 0 2 (b₂ (a₁:F) a₂ r m) :=
    ((((cons a₂).grow hs hst (by decide) (by decide)).add
      ((three.mul R).grow hs hst (by decide) (by decide))).sub
      (((cons a₁).mul M).grow hs hst (by decide) (by decide))).sub (vpow2 M)
  have u₃ : VB w s t 3 0 (b₃ (a₁:F) a₃ r h) :=
    (((cons a₃).grow hs hst (by decide) (by decide)).add
      (((cons a₁).mul R).grow hs hst (by decide) (by decide))).add (two.mul H)
  have hm : VB w s t 3 1 (h+r*m) :=
    (H.grow hs hst (by decide) (by decide)).add ((R.mul M).grow hs hst (by decide) (by decide))
  have u₄ : VB w s t 3 1 (b₄ (a₁:F) a₂ a₃ a₄ r h m) :=
    ((((((cons a₄).grow hs hst (by decide) (by decide)).add
      (((two.mul R).mul (cons a₂)).grow hs hst (by decide) (by decide))).add
      ((three.mul (vpow2 R)).grow hs hst (by decide) (by decide))).sub
      ((M.mul (cons a₃)).grow hs hst (by decide) (by decide))).sub (hm.mul (cons a₁))).sub ((two.mul M).mul H)
  exact ⟨by simpa [VB,weight,w] using u₁,by simpa [VB,weight,w] using u₂,
    by simpa [VB,weight,w] using u₃,by simpa [VB,weight,w] using u₄⟩

/-- The three inverse-coordinate differentials have the valuation losses of equation (1).
The bounds on the four input columns are the ordinary coefficient weights times their dlogs. -/
theorem beta_coefficients (w : Valuation F Γ) (s t : Γ) (hs : 1 ≤ s) (hst : s ≤ t)
    (g : ι → Fin 2 → F) (r h m : F) (dr₁ dr₂ dr₃ dr₄ : Fin 2 → F)
    (wr : w r ≤ s^2) (wh : w h ≤ s^3) (wm : w m ≤ t)
    (b1 : expansionBound w g dr₁ t) (b2 : expansionBound w g dr₂ (t^2))
    (b3 : expansionBound w g dr₃ (s^3)) (b4 : expansionBound w g dr₄ (s^3*t)) :
    expansionBound w g (dr₂ + m • dr₁) (t^2) ∧
    expansionBound w g (dr₄ - (2*r) • dr₂ + m • dr₃ + (h-2*r*m) • dr₁) (s^2*t^2) ∧
    expansionBound w g ((-r) • dr₄ + r^2 • dr₂ + (h-r*m) • dr₃ + (-r*h+r^2*m) • dr₁) (s^4*t^2) := by
  have R : VB w s t 2 0 r := by simpa [VB,weight] using wr
  have H : VB w s t 3 0 h := by simpa [VB,weight] using wh
  have M : VB w s t 0 1 m := by simpa [VB,weight] using wm
  have two : VB w s t 0 0 2 := by simpa [VB,weight,← one_add_one_eq_two] using w.map_add (1:F) 1
  have nR : VB w s t 2 0 (-r) := by simpa [VB] using R
  have A : CB w s t g 0 1 dr₁ := by simpa [CB,weight] using b1
  have B : CB w s t g 0 2 dr₂ := by simpa [CB,weight] using b2
  have C : CB w s t g 3 0 dr₃ := by simpa [CB,weight] using b3
  have D : CB w s t g 3 1 dr₄ := by simpa [CB,weight] using b4
  have mov : VB w s t 2 1 (h-2*r*m) :=
    (H.grow hs hst (by decide) (by decide)).sub ((two.mul R).mul M)
  have mov' : VB w s t 2 1 (h-r*m) := (H.grow hs hst (by decide) (by decide)).sub (R.mul M)
  have last : VB w s t 4 1 (-r*h+r^2*m) := by
    have h' : VB w s t 4 1 (-r*h) := (nR.mul H).grow hs hst (by decide) (by decide)
    exact (w.map_add ..).trans (max_le h' ((vpow2 R).mul M))
  have v2 : CB w s t g 0 2 _ := B.add (CB.scale M A)
  have v4 : CB w s t g 2 2 _ :=
    (((D.grow hs hst (by decide) (by decide)).sub (CB.scale (two.mul R) B)).add
      ((CB.scale M C).grow hs hst (by decide) (by decide))).add (CB.scale (i:=2) (j:=1) (k:=0) (l:=1) mov A)
  have v6 : CB w s t g 4 2 _ :=
    ((((CB.scale nR D).grow hs hst (by decide) (by decide)).add (CB.scale (vpow2 R) B)).add
      ((CB.scale mov' C).grow hs hst (by decide) (by decide))).add (CB.scale (i:=4) (j:=1) (k:=0) (l:=1) last A)
  exact ⟨by simpa [CB,weight] using v2, v4,v6⟩

end Wave17.M95.Frame
end

/-! ## Scalar thresholds for arbitrary tensor degrees -/

noncomputable section
namespace Wave17.M95
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) {d : ℕ}

/-- Coefficients of all finite W-linear combinations of products of m logarithmic wedges
in determinant coordinates. Each factor may use a different tuple of functions. -/
def tensorLattice (D : Fin d → Derivation K F F) (m : ℕ) : Submodule W F :=
  Submodule.span W (Set.range fun u : Fin m → Fin d → Fˣ => ∏ j, (logJacobian D (u j)).det)

theorem tensor_determinant_test (D : Fin d → Derivation K F F) (m : ℕ) (a : F) :
    a ∈ tensorLattice W D m ↔ ∃ u : Fin d → Fˣ, W.valuation a ≤ W.valuation (logJacobian D u).det ^ m := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      by_cases zero : m=0
      · subst m; exact ⟨fun _ => 1,by simp⟩
      have : Nonempty (Fin m) := ⟨⟨0,Nat.pos_of_ne_zero zero⟩⟩
      obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ
        (fun i => W.valuation (logJacobian D (u i)).det) Finset.univ_nonempty
      refine ⟨u j,?_⟩
      rw [map_prod]
      exact (Finset.prod_le_prod (fun i hi => best i hi)).trans_eq (by simp)
    | zero => exact ⟨fun _ => 1,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨f,hf⟩ := hx; obtain ⟨g,hg⟩ := hy
      rcases le_total (W.valuation x) (W.valuation y) with h|h
      · exact ⟨g,(W.valuation.map_add ..).trans ((max_eq_right h).le.trans hg)⟩
      · exact ⟨f,(W.valuation.map_add ..).trans ((max_eq_left h).le.trans hf)⟩
    | smul c x _ hx =>
      obtain ⟨u,hu⟩ := hx; refine ⟨u,?_⟩
      change W.valuation ((c:F)*x) ≤ _
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).mpr c.property)).trans hu
  · rintro ⟨u,h⟩
    rw [← map_pow] at h
    obtain ⟨c,hc⟩ := (W.valuation_le_iff ..).mp h
    rw [← hc]
    apply Submodule.smul_mem _ c
    exact Submodule.subset_span ⟨fun _ => u,by simp⟩

theorem tensor_one_archive [FiniteDimensional F Ω[F⁄K]] (dimension : Module.finrank F Ω[F⁄K] = d)
    (D : Fin d → Derivation K F F) (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate D ω=1) (a : F) :
    a ∈ tensorLattice W D 1 ↔ InLogLattice W 1 (a • ω) := by
  rw [tensor_determinant_test,archive_determinant_test W dimension D ω frame]; simp

/-- An all-place cover and a single all-function lower divisor, expressed at a
common integral power, resolve every scalar tensor degree (including rounded thresholds). -/
theorem dyadic_tensor_threshold {L : Type} [Field L] [Algebra E1.Q₂ L]
    (d n e : ℕ) (en : e ≠ 0) (D : Fin d → Derivation E1.Q₂ L L)
    (places : Set (ValuationSubring L)) (small : ∀ W ∈ places, W.valuation 2 < 1)
    (cover : ∀ W ∈ places, ∃ u, W.valuation 2 ^ n ≤ W.valuation (logJacobian D u).det ^ e)
    (divisor : ∃ W ∈ places, ∀ u, W.valuation (logJacobian D u).det ^ e ≤ W.valuation 2 ^ n)
    (m k : ℕ) : (∀ W ∈ places, (2:L)^k ∈ tensorLattice W D m) ↔ n*m ≤ e*k := by
  constructor
  · intro h
    obtain ⟨W,hW,hi⟩ := divisor
    obtain ⟨u,hu⟩ := (tensor_determinant_test W D _ _).mp (h W hW)
    rw [map_pow] at hu
    have bound : (W.valuation 2 ^ k)^e ≤ (W.valuation 2 ^ n)^m := (pow_le_pow_left' hu e).trans (by
      rw [← pow_mul,mul_comm m e,pow_mul]; exact pow_le_pow_left' (hi u) m)
    have nz : (2:L) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap E1.Q₂ L)).mpr (show (2:E1.Q₂) ≠ 0 by norm_num)
    rw [← pow_mul,← pow_mul] at bound
    have := (pow_right_strictAnti₀ (W.valuation.pos_iff.mpr nz) (small W hW)).le_iff_ge.mp bound
    simpa only [Nat.mul_comm k e] using this
  · intro h W hw
    obtain ⟨u,hu⟩ := cover W hw
    apply (tensor_determinant_test W D _ _).mpr
    refine ⟨u,(pow_le_pow_iff_left₀ zero_le zero_le en).mp ?_⟩
    rw [map_pow]
    calc
      (W.valuation 2 ^ k)^e = W.valuation 2 ^ (e*k) := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ W.valuation 2 ^ (n*m) := pow_le_pow_of_le_one zero_le (small W hw).le h
      _ = (W.valuation 2 ^ n)^m := pow_mul .. 
      _ ≤ (W.valuation (logJacobian D u).det ^ e)^m := pow_le_pow_left' hu m
      _ = (W.valuation (logJacobian D u).det ^ m)^e := by rw [← pow_mul,← pow_mul,Nat.mul_comm]


end Wave17.M95
end

/-! ## The successful minor on a prepared chart -/

noncomputable section
namespace Wave17.M95.Frame
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (D : Fin 2 → Derivation K F F)

def column (x : F) : Fin 2 → F := fun i => D i x
def logColumn (x : F) : Fin 2 → F := fun i => D i x / x

private theorem column_log (x : F) : column D x = x • logColumn D x := by
  funext i
  by_cases h : x=0
  · simp [column,logColumn,h]
  · change D i x = x * (D i x / x); field_simp

private theorem input_bound {ι : Type} [Fintype ι] [DecidableEq ι] (W : ValuationSubring F)
    (f : ι → F) (i : ι) (b : W.ValueGroup) (h : W.valuation (f i) ≤ b) :
    expansionBound W.valuation (logColumn D ∘ f) (column D (f i)) b := by
  rw [column_log]
  refine ⟨fun j => if j=i then f i else 0,?_,?_⟩
  · simp [ite_smul]
  · intro j; by_cases e : j=i <;> simp [e,h]

private theorem bracket_line (a b c : Fin 2 → F) (r m R : F) :
    bracket (a+r • b) (a+r • b+R • b+m • c) =
    R*bracket a b + m*bracket a c + (r*m)*bracket b c := by
  simp [bracket,smul_eq_mul];ring

private theorem simple_rows (β z : Fin 3 → Fin 2 → F) (W : ValuationSubring F)
    (f : Fin 5 → F) (b : W.ValueGroup) (C : ∀ i, expansionBound W.valuation β (z i) 1)
    (B : ∀ i, expansionBound W.valuation (logColumn D ∘ f) (β i) b) (M u : W.ValueGroup)
    (minor : ∀ i j, W.valuation (bracket (logColumn D (f i)) (logColumn D (f j))) ≤ M)
    (R : Fin 2 → F) (hR : expansionBound W.valuation (logColumn D ∘ f) R u) (i : Fin 3) :
    W.valuation (bracket (z i) R) ≤ b*u*M := by
  obtain ⟨r,eq,hr⟩ := C i
  let v : Unit → Fin 2 → F := fun _ => R
  have hrv : expansionBound W.valuation v R 1 := ⟨fun _ => 1, by simp [v],by simp⟩
  apply (minor_bound W.valuation β v ⟨r,eq,hr⟩ hrv (fun j _ => minor_bound W.valuation _ _ (B j) hR minor)).trans
  simp

/-- The two retained points have an actual successful pair among b₁,b₂,b₃,b₄,R.
Inputs are the basic pole sizes, the dyadic special fibre and the two diagonal
ordinate derivatives. The theorem computes the three inverse differential losses. -/
theorem anchor_minor (W : ValuationSubring F) [CharP (IsLocalRing.ResidueField W) 2]
    (a₁ a₂ a₃ a₄ a₆ : W) (r h m R : F)
    (constant : ∀ i, D i a₁=0 ∧ D i a₂=0 ∧ D i a₃=0 ∧ D i a₄=0 ∧ D i a₆=0)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃ ≠ 0)
    (point : b₆ (a₁:F) a₂ a₃ a₄ a₆ r h = 0)
    (s t : W.ValueGroup) (hs : 1 ≤ s) (hst : s ≤ t)
    (wr : W.valuation r ≤ s^2) (wh : W.valuation h ≤ s^3) (wm : W.valuation m ≤ t)
    (wR : W.valuation R ≤ t^2)
    (v₁ : W.valuation (b₁ (a₁:F) m) ≤ t)
    (v₂ : W.valuation (b₂ (a₁:F) a₂ r m) ≤ t^2)
    (v₃ : W.valuation (b₃ (a₁:F) a₃ r h) ≤ s^3)
    (v₄ : W.valuation (b₄ (a₁:F) a₂ a₃ a₄ r h m) ≤ s^3*t)
    (diagonal : W.valuation (bracket (column D h) (column D (h+m*R))) = s^4*t^4) :
    let f : Fin 5 → F := ![b₁ (a₁:F) m, b₂ (a₁:F) a₂ r m, b₃ (a₁:F) a₃ r h,
      b₄ (a₁:F) a₂ a₃ a₄ r h m,R]
    ∃ i j, 1 ≤ (s^2*t^2)*W.valuation (bracket (logColumn D (f i)) (logColumn D (f j))) := by
  let f : Fin 5 → F := ![b₁ (a₁:F) m, b₂ (a₁:F) a₂ r m, b₃ (a₁:F) a₃ r h,b₄ (a₁:F) a₂ a₃ a₄ r h m,R]
  let g := logColumn D ∘ f
  let v := fun i => column D (f i)
  let β : Fin 3 → Fin 2 → F := ![v 1 + m • v 0,
    v 3 - (2*r) • v 1 + m • v 2 + (h-2*r*m) • v 0,
    (-r) • v 3 + r^2 • v 1 + (h-r*m) • v 2 + (-r*h+r^2*m) • v 0]
  let e := column D h - r • column D m
  let z : Fin 3 → Fin 2 → F := ![column D r,column D m,e]
  let J := jacobian a₁ a₂ a₃ a₄
  have unit : IsUnit J.det := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (residue_determinant (IsLocalRing.residue W) red₁ red₃ (a₂:=a₂) (a₄:=a₄)).2
  have jac (j : Fin 3) : β j = ∑ k, (J j k:F) • z k := by
    funext i
    obtain ⟨c₁,c₂,c₃,c₄,c₆⟩ := constant i
    obtain ⟨b₂',b₄',b₆'⟩ := moving_differentials (D i) _ _ _ _ _ r h m c₁ c₂ c₃ c₄ c₆ point
    have n₂ : ((2:W):F) = 2 := rfl
    have n₃ : ((3:W):F) = 3 := rfl
    fin_cases j <;> simp [n₂,n₃,J,jacobian,z,Fin.sum_univ_succ,smul_eq_mul,β,v,f,e,column]
    · linear_combination b₂'
    · linear_combination b₄'
    · linear_combination b₆'
  have C := inverse_coordinates W J unit β z jac
  have B := beta_coefficients W.valuation s t hs hst g r h m (v 0) (v 1) (v 2) (v 3) wr wh wm
    (input_bound D W f 0 t v₁) (input_bound D W f 1 _ v₂)
    (input_bound D W f 2 _ v₃) (input_bound D W f 3 _ v₄)
  let l₀ := t^2
  let l₁ := s^2*t^2
  let l₂ := s^4*t^2
  have h₀ : l₀ ≤ l₁ := le_mul_of_one_le_left zero_le (one_le_pow₀ hs)
  have h₁ : l₁ ≤ l₂ := mul_le_mul_left (pow_le_pow_right' hs (by decide : 2 ≤ 4)) _
  have allB (i : Fin 3) : expansionBound W.valuation g (β i) (![l₀,l₁,l₂] i) := by
    fin_cases i
    · exact B.1
    · exact B.2.1
    · exact B.2.2
  have loose (i : Fin 3) : expansionBound W.valuation g (β i) l₂ := by
    obtain ⟨c,eq,hc⟩ := allB i
    exact ⟨c,eq,fun k => (hc k).trans (by fin_cases i; exact h₀.trans h₁; exact h₁; exact le_rfl)⟩
  let values := fun ij : Fin 5 × Fin 5 => W.valuation (bracket (g ij.1) (g ij.2))
  obtain ⟨⟨i,j⟩,_,best⟩ := Finset.exists_max_image Finset.univ values Finset.univ_nonempty
  let M := values (i,j)
  have ok (a b : Fin 5) : W.valuation (bracket (g a) (g b)) ≤ M := best (a,b) (Finset.mem_univ _)
  have ed : W.valuation (bracket e (column D m)) ≤ l₁*l₂*M :=
    distinct_minor_bound W.valuation g β l₀ l₁ l₂ M h₀ h₁ allB ok (C 2) (C 1)
  have rbound : expansionBound W.valuation g (column D R) (t^2) := input_bound D W f 4 _ wR
  have er := simple_rows D β z W f l₂ C loose M _ ok _ rbound 2
  have mr := simple_rows D β z W f l₂ C loose M _ ok _ rbound 1
  change W.valuation (bracket e (column D R)) ≤ _ at er
  change W.valuation (bracket (column D m) (column D R)) ≤ _ at mr
  have hcol : column D h = e+r • column D m := (sub_add_cancel _ _).symm
  have col2 : column D (h+m*R) = e+r • column D m+R • column D m+m • column D R := by
    funext i
    simp [column,e,Derivation.leibniz,smul_eq_mul]
    ring
  rw [hcol,col2,bracket_line] at diagonal
  have hT := hs.trans hst
  have htpos : 0<t := zero_lt_one.trans_le hT
  have hsp : 0<s := zero_lt_one.trans_le hs
  have budget : s^4*t^4 ≤ (s^4*t^4)*(s^2*t^2*M) := by
    conv_lhs => rw [← diagonal]
    apply (W.valuation.map_add ..).trans
    apply max_le
    · apply (W.valuation.map_add ..).trans
      apply max_le
      · rw [map_mul]
        exact (mul_le_mul' wR ed).trans_eq (by dsimp [l₁,l₂]; simp only [pow_succ,pow_zero]; ac_rfl)
      · rw [map_mul]
        apply (mul_le_mul' wm er).trans
        have h : 1 ≤ s^2*t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) hT
        exact (le_mul_of_one_le_left zero_le h).trans_eq (by dsimp [l₂]; simp only [pow_succ,pow_zero]; ac_rfl)
    · rw [map_mul,map_mul]
      apply (mul_le_mul' (mul_le_mul' wr wm) mr).trans
      exact (le_mul_of_one_le_left zero_le hT).trans_eq (by dsimp [l₂]; simp only [pow_succ,pow_zero]; ac_rfl)
  refine ⟨i,j,?_⟩
  exact (le_mul_iff_one_le_right (mul_pos (pow_pos hsp _) (pow_pos htpos _))).mp budget

end Wave17.M95.Frame
end

/-! ## Completing the chart in every dimension at least six -/

noncomputable section
namespace Wave17.M95.Frame
variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

/-- Multiplication by any nonzero base constant leaves each actual logarithmic partial unchanged. -/
theorem raw_coordinates (D : Derivation K F F) (v : Kˣ) (f : F) :
    D (algebraMap K F (v:K)*f) / (algebraMap K F (v:K)*f) = D f/f := by
  rw [D.leibniz,D.map_algebraMap,smul_zero,add_zero,smul_eq_mul]
  exact mul_div_mul_left _ _ ((map_ne_zero _).mpr v.ne_zero)

/-- Given the successful moving-frame pair and the secant tail, its full logarithmic
Jacobian has no loss in the good frame in every dimension n+2 at least six. -/
theorem full_good_minor {n : ℕ} (hn : 4 ≤ n) (w : Valuation F Γ)
    (D : Fin 2 ⊕ Fin n → Derivation K F F) (f : Fin 2 → F) (z : Fin n → F)
    (old : ∀ i j, D (.inr j) (f i)=0)
    (off : ∀ i j, i ≠ j → D (.inr j) (z i)=0)
    (s t : Γ) (hs : 1 ≤ s) (hst : s ≤ t)
    (anchor : 1 ≤ s^2*t^2*w (Matrix.of (fun i j : Fin 2 => D (.inl j) (f i)/f i)).det)
    (tail : ∀ i, t ≤ w (D (.inr i) (z i)/z i)) :
    1 ≤ w (Matrix.of (fun i j : Fin 2 ⊕ Fin n => D j (Sum.elim f z i)/Sum.elim f z i)).det := by
  rw [tail_determinant D f z old off,map_mul,map_prod]
  have prod : t^n ≤ ∏ i, w (D (.inr i) (z i)/z i) := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin n => t) (fun i _ => tail i)
  have cmp : s^2*t^2 ≤ t^n := calc
    _ ≤ t^2*t^2 := mul_le_mul_left (pow_le_pow_left' hst 2) _
    _ = t^4 := (pow_add t 2 2).symm
    _ ≤ t^n := pow_le_pow_right' (hs.trans hst) hn
  exact anchor.trans ((mul_le_mul_left (cmp.trans prod) _).trans_eq (mul_comm ..))

/-- Recover the potentially good scale in every row of an arbitrary mixed Jacobian.
The finiteness here is the exterior degree, with no restriction on valuation rank. -/
theorem scale_full_minor {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Valuation F Γ)
    (D : ι → Derivation K F F) (a : F) (f : ι → F) :
    w (Matrix.of (fun i j => ((a • D j) (f i))/f i)).det =
      w a ^ Fintype.card ι * w (Matrix.of (fun i j => D j (f i)/f i)).det := by
  have h : Matrix.of (fun i j => ((a • D j) (f i))/f i) =
      a • Matrix.of (fun i j => D j (f i)/f i) := by ext i j; simp [smul_eq_mul,mul_div_assoc]
  rw [h,Matrix.det_smul,map_mul,map_pow]

end Wave17.M95.Frame
end

/-! ## The closed local ring and the vertical components -/

noncomputable section
namespace Wave17.M95.Node
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve (IsDualising)

def stalkLength {R : Type*} [CommRing R] (I P : Ideal R) [P.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime P) (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))

theorem length_at_support {R : Type*} [CommRing R] (I P : Ideal R) [P.IsPrime]
    (units : ∀ x ∉ P, IsUnit (Ideal.Quotient.mk I x)) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) =
      Module.length R (R ⧸ I) := by
  let S := Localization.AtPrime P
  let Q := R ⧸ I
  let T := S ⧸ I.map (algebraMap R S)
  let M := Algebra.algebraMapSubmonoid Q P.primeCompl
  have h : M ≤ IsUnit.submonoid Q := by
    rintro _ ⟨x,hx,rfl⟩
    exact units x hx
  let e : Q ≃ₐ[Q] T := IsLocalization.atUnits Q M h
  have sur : Function.Surjective (algebraMap Q T) := by
    intro x; obtain ⟨a,rfl⟩ := e.surjective x
    exact ⟨a,e.commutes a |>.symm⟩
  calc
    Module.length S T = Module.length T T := Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
    _ = Module.length Q T := (Module.length_eq_of_surjective sur).symm
    _ = Module.length Q Q := e.toLinearEquiv.length_eq.symm
    _ = Module.length R Q := (Module.length_eq_of_surjective Ideal.Quotient.mk_surjective).symm

/-- Length at the actual closed origin after localizing the Kähler image. -/
theorem closed_stalk_length {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (π : A) (hπ : Irreducible π) (m : ℕ) (hm : 0 < m) :
    ∃ (δ : Derivation A (Ring (π^m)) (Ring (π^m))) (P : Ideal (Ring (π^m))) (hP : P.IsMaximal),
      letI : P.IsPrime := hP.isPrime
      IsDualising δ ∧ (∀ i, coord (π^m) i ∈ P) ∧ algebraMap A (Ring (π^m)) π ∈ P ∧
      stalkLength (LinearMap.range δ.liftKaehlerDifferential) P = m := by
  let a := π^m
  let I := jacIdeal a
  let Q := Coker a
  have leq : Module.length (Ring a) Q = m := (split_length π hπ m).1
  have _ : Nontrivial Q := (Module.length_pos_iff (R := Ring a)).mp (by rw [leq]; exact_mod_cast hm)
  have _ : IsLocalRing Q := IsLocalRing.of_surjective' (baseMap a) (base_surjective a)
  let P := (IsLocalRing.maximalIdeal Q).comap (Ideal.Quotient.mk I)
  have maxP : P.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨δ,hd,_,_,hδ⟩ := split_derivation a
  refine ⟨δ,P,maxP,hd,?_,?_,?_⟩
  · intro i
    change Ideal.Quotient.mk I _ ∈ IsLocalRing.maximalIdeal Q
    rw [coord_zero]; exact Ideal.zero_mem _
  · change baseMap a π ∈ IsLocalRing.maximalIdeal Q
    apply (inferInstance : (IsLocalRing.maximalIdeal Q).IsPrime).mem_of_pow_mem m
    rw [← map_pow,coker_constant]; exact Ideal.zero_mem _
  · rw [hδ]
    exact (length_at_support I P (fun x hx => by
      change ¬ ¬ IsUnit (Ideal.Quotient.mk I x) at hx; exact not_not.mp hx)).trans leq

/-- The two relative branch generators differ by sign in the function field. At a
base-uniformizer component the ordinary/logarithmic quotient vanishes. -/
theorem component_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (W : ValuationSubring F) [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (p : K) (hp : (π:F)=algebraMap K F p) (u v : Fˣ) (m : ℕ)
    (chart : (u:F)*(v:F)=(π:F)^m) :
    logarithmic (K:=K) W = ordinary W ∧
    dlog (K:=K) u + dlog (K:=K) v = 0 ∧
    Module.length W (LogQuot (K:=K) W) = 0 := by
  have eqn := base_uniformizer_equality W π hπ p hp
  refine ⟨eqn,?_,?_⟩
  · rw [← dlog_mul]; change ((u:F)*(v:F))⁻¹ • KaehlerDifferential.D K F ((u:F)*(v:F)) = 0
    rw [chart,hp,← map_pow,Derivation.map_algebraMap,smul_zero]
  · have : Subsingleton (LogQuot (K:=K) W) := by
      apply (subsingleton_iff_forall_eq 0).mpr
      intro x; obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (eqn.le v.property)
    exact Module.length_eq_zero

end Wave17.M95.Node
end

/-! ## Orthogonal quadratic prolongation and row gains -/

noncomputable section
namespace Wave17.M95.E1
open Polynomial Wave16.M93.ValuedChart Wave17.M94.Surface
open scoped Polynomial IntermediateField
variable {K F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

/-- A leading derivative of full norm prevents every square approximation in residue
characteristic two. No value-group parity condition is needed in later prolongations. -/
theorem no_square_approximation (w : Valuation F Γ) (T : Derivation K F F) (S : Subfield F) (P : F)
    (base : ∀ x ∈ S, w (T x) ≤ w x) (mem : P ∈ S) (unit : 0 < w P)
    (deriv : w (T P) = w P) (two : w 2 < 1) (a : F) (ha : a ∈ S) :
    ¬ w (P-a^2) < w P := by
  intro close
  have square : w (a^2)=w P := by
    have h : w (-(P-a^2)) < w P := by rw [w.map_neg]; exact close
    have v := w.map_add_eq_of_lt_left h
    rwa [show P+ -(P-a^2)=a^2 by ring] at v
  have da : w (T (a^2)) < w P := by
    rw [T.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    simp only [Nat.reduceSub,pow_one,map_mul]
    calc
      _ ≤ w 2 * (w a*w a) := mul_le_mul_right (mul_le_mul_right (base a ha) _) _
      _ = w 2 * w P := by rw [← pow_two,← map_pow,square]
      _ < _ := (mul_lt_of_lt_one_left unit two)
  have full := w.map_sub_eq_of_lt_left (da.trans_eq deriv.symm)
  have b := base (P-a^2) (S.sub_mem mem (S.pow_mem ha _))
  rw [map_sub,full,deriv] at b
  exact close.not_ge b

/-- Orthogonality of a quadratic secant generator above a Gauss parameter.
It also works after the new value is already present in the base. -/
theorem secant_orthogonal (w : Valuation F Γ) (T : Derivation K F F) (S : Subfield F)
    (P c z : F) (base : ∀ x ∈ S, w (T x) ≤ w x) (mem : P ∈ S)
    (rhs : z^2+c*z=P) (weight : w (z^2)=w P) (small : w (c*z)<w P)
    (deriv : w (T P)=w P) (two : w 2<1) (a b : S) :
    w ((a:F)+b*z) = max (w a) (w (b:F)*w z) := by
  rw [← map_mul]
  apply le_antisymm (w.map_add ..)
  by_contra! less
  have eq : w (a:F)=w ((b:F)*z) := by
    rcases lt_trichotomy (w (a:F)) (w ((b:F)*z)) with h|h|h
    · rw [max_eq_right h.le,w.map_add_eq_of_lt_right h] at less; exact (lt_irrefl _ less).elim
    · exact h
    · rw [max_eq_left h.le,w.map_add_eq_of_lt_left h] at less; exact (lt_irrefl _ less).elim
  rw [max_eq_right eq.le] at less
  have bn : (b:F) ≠ 0 := by intro h; simp [h] at less
  have bp := w.pos_iff.mpr bn
  let x := -(a/b)
  have approx : w (z-(x:F)) < w z := by
    have e : (a:F)+b*z = b*(z-(x:F)) := by dsimp [x];field_simp;ring
    rwa [e,map_mul,map_mul,mul_lt_mul_iff_right₀ bp] at less
  have vx : w (x:F) = w z := by
    dsimp [x]; rw [w.map_neg,map_div₀,eq,map_mul,mul_div_cancel_left₀ _ bp.ne']
  have diff : w (z^2-(x:F)^2) < w P := by
    rw [sq_sub_sq,map_mul,← weight,map_pow,pow_two]
    have h : w (z+(x:F)) ≤ w z := (w.map_add ..).trans (by rw [vx,max_self])
    have zp : 0 < w z := zero_le.trans_lt approx
    rw [mul_comm (w (z+(x:F)))]
    exact (mul_le_mul_right h _).trans_lt ((mul_lt_mul_iff_left₀ zp).mpr approx)
  have diff' : w (P-(x:F)^2) < w P := by
    conv_lhs => rw [← rhs,show z^2+c*z-(x:F)^2=(z^2-(x:F)^2)+c*z by ring]
    exact (w.map_add ..).trans_lt (max_lt diff small)
  exact no_square_approximation w T S P base mem (zero_le.trans_lt small) deriv two x x.property diff'

/-- Estimates for the corrected two anchor rows and a fresh row extend from a
quadratic basis to every rational function in the enlarged divisor field. -/
theorem quadratic_row_gain (w : Valuation F Γ) (D : Derivation K F F) (S : Subfield F)
    (A B : S) (z : F) (rel : z^2+(A:F)*z+(B:F)=0) (rate : Γ)
    (base : ∀ x ∈ S, bounded w D rate x) (new : bounded w D rate z)
    (orthogonal : ∀ a b : S, w ((a:F)+b*z) = max (w a) (w (b:F)*w z)) :
    ∀ f ∈ (S⟮z⟯).toSubfield, bounded w D rate f := by
  let p : S[X] := X^2+C A*X+C B
  have mon : p.Monic := by dsimp [p]; monicity!
  have deg : p.natDegree=2 := by dsimp [p]; compute_degree!
  have eq : aeval z p=0 := by
    simp only [p,map_add,map_mul,map_pow,aeval_X,aeval_C]; exact rel
  intro f hf
  obtain ⟨a,b,rfl⟩ := linear_pair S z p mon deg eq f hf
  have hb := bounded_mul w D rate (base b b.property) new
  unfold bounded at *
  rw [map_add,orthogonal]
  apply (w.map_add ..).trans
  exact max_le ((base a a.property).trans (mul_le_mul_right (le_max_left ..) _))
    (hb.trans (by rw [map_mul]; exact mul_le_mul_right (le_max_right ..) _))

end Wave17.M95.E1
end

/-! ## The independent cubic Gauss residue -/

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.ValuedChart Wave17.M94.Surface Polynomial
open scoped IntermediateField Polynomial
variable {K F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

private theorem coefficient_le (w : Valuation F Γ) (v : AbsoluteValue K ℝ) (t : F) (H : gaussAt w v t)
    (p : K[X]) (n : ℕ) : w (algebraMap K F (p.coeff n)) ≤ w (aeval t p) := by
  rw [← aeval_C t]
  apply (H _ _).2
  rw [gaussNorm_C]
  simpa only [one_pow,mul_one] using p.le_gaussNorm v (c:=1) zero_le_one n

private theorem gauss_difference (w : Valuation F Γ) (v : AbsoluteValue K ℝ) (t : F) (H : gaussAt w v t)
    (b : K) (hb : w (algebraMap K F b) ≤ 1) : w (t-algebraMap K F b) = 1 := by
  have h := coefficient_le w v t H (X-C b) 1
  have ch : (X-C b : K[X]).coeff 1 = 1 := by simp
  rw [ch,map_one,map_one,map_sub,aeval_X,aeval_C] at h
  exact le_antisymm ((w.map_sub ..).trans (max_le (gauss_unit w H).le hb)) h

private theorem quadratic_values (w : Valuation F Γ) {z c P : F} (rel : z^2+c*z=P) (small : w c^2 < w P) :
    w (z^2)=w P ∧ w (c*z)<w P := by
  have h : w c < w z := by
    by_contra! le
    have h := w.map_add (z^2) (c*z)
    rw [rel,map_pow,map_mul] at h
    exact small.not_ge (h.trans (max_le (pow_le_pow_left' le 2) (by rw [pow_two]; exact mul_le_mul_right le _)))
  have d : w (c*z) < w (z^2) := by rw [map_mul,map_pow,pow_two]; exact (mul_lt_mul_iff_left₀ (zero_le.trans_lt h)).mpr h
  have e := w.map_add_eq_of_lt_left d
  rw [rel] at e; exact ⟨e.symm,d.trans_eq e.symm⟩

/-- In the independent Gauss variable U the right side is r³ U(U−1)(U−b).
Its normalized derivative has the same norm, even at ties of the constant coefficient. -/
theorem gauss_secant_cubic (w : Valuation F Γ) (v : AbsoluteValue K ℝ) (U : F) (H : gaussAt w v U)
    (r b : K) (hb : w (algebraMap K F b) ≤ 1) (two : w 2 < 1)
    (T : Derivation K F F) (dU : T U=1) :
    let P := (algebraMap K F r)^3 * (U*(U-1)*(U-algebraMap K F b))
    w P = w (algebraMap K F r)^3 ∧ w (T P) = w P := by
  have u := gauss_unit w H
  have d1 := gauss_difference w v U H 1 (by simp)
  rw [map_one] at d1
  have d2 := gauss_difference w v U H b hb
  let B := algebraMap K F b
  have d : T (U*(U-1)*(U-B)) = 3*U^2-2*(1+B)*U+B := by
    simp [B,Derivation.leibniz,smul_eq_mul,dU,Derivation.map_algebraMap];ring
  have three : w 3 = 1 := by
    rw [show (3:F)=1+2 by norm_num,w.map_add_eq_of_lt_left (by simpa using two),map_one]
  let q : K[X] := C 3*X^2 - C (2*(1+b))*X + C b
  have qc : q.coeff 2 = 3 := by simp [q,coeff_C_mul,coeff_X_pow,coeff_one]
  have lo := coefficient_le w v U H q 2
  rw [qc,map_ofNat,three] at lo
  have eq : aeval U q = 3*U^2-2*(1+B)*U+B := by simp [q,B,map_ofNat]
  rw [eq] at lo
  have hi : w (3*U^2-2*(1+B)*U+B) ≤ 1 := by
    apply (w.map_add ..).trans; apply max_le _ hb
    apply (w.map_sub ..).trans; apply max_le
    · simp [map_mul,map_pow,u,three]
    · rw [map_mul,map_mul,u,mul_one]
      exact mul_le_one' two.le ((w.map_add ..).trans (max_le (map_one w).le hb))
  dsimp only
  have val : w (U*(U-1)*(U-B)) = 1 := by simp only [map_mul,u,d1,d2,B,one_mul]
  have const : T ((algebraMap K F r)^3) = 0 := by rw [← map_pow,T.map_algebraMap]
  change w ((algebraMap K F r)^3*(U*(U-1)*(U-B))) = _ ∧ _ = _
  constructor
  · rw [map_mul,map_pow,val,mul_one]
  · rw [T.leibniz,const,smul_zero,add_zero,smul_eq_mul,d]
    rw [map_mul,le_antisymm hi lo,map_mul,val]

/-- Existence of a Gauss prolongation with an orthogonal secant basis on the whole
linear basis of the quadratic field. The smallness condition is uniform over
prolongations; the new residue variable can be introduced in each fresh factor. -/
theorem prolong_secant (v : AbsoluteValue K ℝ) (na : IsNonarchimedean v) (U z c : F)
    (tr : Transcendental K U) (T : Derivation K F F) (dU : T U=1)
    (r b : K) (vb : v b ≤ 1) (two : v 2 < 1)
    (rel : z^2+c*z=(algebraMap K F r)^3*(U*(U-1)*(U-algebraMap K F b)))
    (small : ∀ W : ValuationSubring F, gaussAt W.valuation v U → W.valuation c^2 < W.valuation (algebraMap K F r)^3) :
    ∃ W : ValuationSubring F, gaussAt W.valuation v U ∧
      W.valuation z^2 = W.valuation (algebraMap K F r)^3 ∧
      ∀ a b : K⟮U⟯, W.valuation ((a:F)+b*z) = max (W.valuation a) (W.valuation (b:F)*W.valuation z) := by
  obtain ⟨W,H⟩ := gauss_exists v na U tr
  let w := W.valuation
  have hb : w (algebraMap K F b) ≤ 1 := by simpa only [map_one] using (gauss_constants w H b 1).2 (by simpa using vb)
  have wt : w 2 < 1 := by
    apply lt_of_not_ge; intro h
    have e := (gauss_constants w H 1 2).1 (by simpa only [map_one,map_ofNat] using h)
    exact two.not_ge (by simpa only [map_one] using e)
  let P := (algebraMap K F r)^3*(U*(U-1)*(U-algebraMap K F b))
  have vP := gauss_secant_cubic w v U H r b hb wt T dU
  have sz : w c^2 < w P := (small W H).trans_eq vP.1.symm
  obtain ⟨zv,lin⟩ := quadratic_values w rel sz
  have tm : U ∈ K⟮U⟯ := IntermediateField.mem_adjoin_simple_self K U
  have mem : P ∈ K⟮U⟯ := by
    dsimp [P]
    exact mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
      (mul_mem (mul_mem tm (sub_mem tm (one_mem _))) (sub_mem tm (IntermediateField.algebraMap_mem _ _)))
  have bound := gauss_bounds w T 1 v U H (fun a => by simp [bounded,T.map_algebraMap])
    (by simp [bounded,dU,gauss_unit w H])
  refine ⟨W,H,(map_pow w z 2).symm.trans (zv.trans vP.1),?_⟩
  exact secant_orthogonal w T (K⟮U⟯).toSubfield P c z (by simpa only [bounded,one_mul] using bound)
    mem rel zv lin vP.2 wt

end Wave17.M95.E1
end

/-! ## Pole depths in arbitrary valuation rank -/

noncomputable section
namespace Wave17.M95.Frame
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (w : Valuation F Γ)

private theorem finite_sum_le {x y : F} {b : Γ} (hx : w x ≤ b) (hy : w y ≤ b) :
    w (x+y) ≤ b := (w.map_add ..).trans (max_le hx hy)

private theorem cubic_leading {x y : F} (a₁ a₂ a₃ a₄ a₆ : F)
    (a1 : w a₁ ≤ 1) (a2 : w a₂ ≤ 1) (a3 : w a₃ ≤ 1) (a4 : w a₄ ≤ 1) (a6 : w a₆ ≤ 1)
    (curve : y^2+(a₁*x+a₃)*y=x^3+(a₂*x^2+a₄*x+a₆)) (atInfinity : 1 < w x) :
    w y^2 = w x^3 := by
  have xp := zero_lt_one.trans atInfinity
  have x2 : w x < w x^2 := by simpa [pow_two] using mul_lt_mul_of_pos_left atInfinity xp
  have x3 : w x^2 < w x^3 := by simpa [pow_succ] using mul_lt_mul_of_pos_left atInfinity (pow_pos xp 2)
  have lead : w (a₂*x^2+a₄*x+a₆) ≤ w x^2 := by
    apply finite_sum_le
    · apply finite_sum_le
      · rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le a2
      · rw [map_mul]; exact (mul_le_of_le_one_left zero_le a4).trans x2.le
    · exact a6.trans (atInfinity.trans x2).le
  have lin : w (a₁*x+a₃) ≤ w x := finite_sum_le _ (by rw [map_mul]; exact mul_le_of_le_one_left zero_le a1) (a3.trans atInfinity.le)
  have e := congrArg w curve
  rw [w.map_add_eq_of_lt_left (show w (a₂*x^2+a₄*x+a₆)<w (x^3) by rw [map_pow]; exact lead.trans_lt x3),map_pow] at e
  have xy : w x < w y := by
    by_contra! bad
    have got := finite_sum_le w (show w (y^2) ≤ w x^2 by rw [map_pow]; exact pow_le_pow_left' bad _)
      (show w ((a₁*x+a₃)*y) ≤ w x^2 by rw [map_mul,pow_two]; exact mul_le_mul' lin bad)
    exact x3.not_ge (e.ge.trans got)
  rw [w.map_add_eq_of_lt_left (by rw [map_mul,map_pow,pow_two]; exact (mul_lt_mul_iff_left₀ (xp.trans xy)).mpr (lin.trans_lt xy)),map_pow] at e
  exact e

/-- The local parameter −x/y gives the two exact pole orders over an arbitrary value group. -/
theorem infinity_depth (a₁ a₂ a₃ a₄ a₆ x y : F)
    (a1 : w a₁ ≤ 1) (a2 : w a₂ ≤ 1) (a3 : w a₃ ≤ 1) (a4 : w a₄ ≤ 1) (a6 : w a₆ ≤ 1)
    (curve : y^2+(a₁*x+a₃)*y=x^3+(a₂*x^2+a₄*x+a₆)) (infty : 1 < w x) :
    let t := w y / w x
    1 < t ∧ w x = t^2 ∧ w y = t^3 := by
  have e := cubic_leading w _ _ _ _ _ a1 a2 a3 a4 a6 curve infty
  have xp := zero_lt_one.trans infty
  have h2 : w x = (w y/w x)^2 := by
    rw [div_pow,e,pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ xp.ne')]
  have tpos : 1 < w y/w x := by
    by_contra! bad
    exact infty.not_ge (h2.le.trans (pow_le_one₀ zero_le bad))
  dsimp only
  refine ⟨tpos,h2,?_⟩
  rw [pow_succ,← h2,mul_div_cancel₀ _ xp.ne']

/-- At an infinite dyadic point the dominant term of V is 3x², and U is strictly
smaller than the cubic pole. This gives the fresh residual's strict dominant partial. -/
theorem infinity_partials (a₁ a₂ a₃ a₄ x y : F) (t : Γ) (ht : 1 < t)
    (a1 : w a₁ ≤ 1) (a2 : w a₂ ≤ 1) (a3 : w a₃ ≤ 1) (a4 : w a₄ ≤ 1)
    (two : w 2 < 1) (vx : w x=t^2) (vy : w y=t^3) :
    w (2*y+a₁*x+a₃) < t^3 ∧ w (3*x^2+2*a₂*x+a₄-a₁*y) = t^4 := by
  have tp := zero_lt_one.trans ht
  have p23 : t^2<t^3 := pow_lt_pow_right₀ ht (by decide)
  have p34 : t^3<t^4 := pow_lt_pow_right₀ ht (by decide)
  have h2 : w (2*y)<t^3 := by rw [map_mul,vy]; exact mul_lt_of_lt_one_left (pow_pos tp _) two
  have ax : w (a₁*x)≤t^2 := by rw [map_mul,vx];exact mul_le_of_le_one_left zero_le a1
  have smallU : w (2*y+a₁*x+a₃)<t^3 := (w.map_add ..).trans_lt (max_lt
    ((w.map_add ..).trans_lt (max_lt h2 (ax.trans_lt p23))) (a3.trans_lt (one_lt_pow₀ ht (by decide))))
  have v3 : w 3=1 := by rw [show (3:F)=1+2 by norm_num,w.map_add_eq_of_lt_left (by simpa using two),map_one]
  have e : w (3*x^2)=t^4 := by rw [map_mul,map_pow,v3,one_mul,vx,← pow_mul]
  have b : w (2*a₂*x) ≤ t^2 := by
    rw [map_mul,map_mul,vx]; exact mul_le_of_le_one_left zero_le (mul_le_one' two.le a2)
  have e1 : w (3*x^2+2*a₂*x) = t^4 := (w.map_add_eq_of_lt_left (b.trans_lt ((p23.trans p34).trans_eq e.symm))).trans e
  have e2 : w (3*x^2+2*a₂*x+a₄) = t^4 := (w.map_add_eq_of_lt_left
    (a4.trans_lt ((one_lt_pow₀ ht (by decide : 4≠0)).trans_eq e1.symm))).trans e1
  have e3 : w (a₁*y) ≤ t^3 := by rw [map_mul,vy]; exact mul_le_of_le_one_left zero_le a1
  exact ⟨smallU,(w.map_sub_eq_of_lt_left (e3.trans_lt (p34.trans_eq e2.symm))).trans e2⟩

end Wave17.M95.Frame
end

/-! ## An explicit tame ramification relation -/

noncomputable section
namespace Wave17.M95
open scoped TensorProduct
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

/-- If a base uniformizer is a unit times π^e, the relative ramification index
annihilates the logarithmic class. This formulation permits a ramified ground field. -/
theorem relative_index_kills (π : W) (hπ : Irreducible π) (e : ℕ) (c : Kˣ) (u : Wˣ)
    (ram : algebraMap K F (c:K) = (u:W)*(π:F)^e) :
    e • logClass (K:=K) W (uniformizerUnit W π hπ) = 0 := by
  let U := Units.map W.subtype.toMonoidHom u
  let P := uniformizerUnit W π hπ
  let C := Units.map (algebraMap K F : K →* F) c
  have eq : C = U * P^e := Units.ext ram
  have hu : U ∈ W.unitGroup := (W.unitGroupMulEquiv.symm u).property
  have he := congrArg (fun x : Fˣ => classHom (K:=K) W (Additive.ofMul x)) eq
  change _ = classHom (K:=K) W (Additive.ofMul U + e • Additive.ofMul P) at he
  rw [map_add,map_nsmul] at he
  change logClass W C = logClass W U + e • logClass W P at he
  rw [logClass_constant W c,logClass_unit W U hu,zero_add] at he
  exact he.symm

theorem tame_vertical_dvr [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (e : ℕ) (tame : IsUnit (e:W)) (c : Kˣ) (u : Wˣ)
    (ram : algebraMap K F (c:K) = (u:W)*(π:F)^e) :
    logarithmic (K:=K) W = ordinary W := by
  have h := relative_index_kills W π hπ e c u ram
  rw [← Nat.cast_smul_eq_nsmul W] at h
  rw [dvr_generators W π hπ]
  exact sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ((logClass_eq_zero W _).mp (tame.smul_eq_zero.mp h)))

theorem unit_torsion_tensor_image (g : RelativeGamma (K:=K) W)
    (n : ℕ) (a : W) (hn : n • g = 0) (unit : IsUnit (n:W)) :
    valueSurjection (K:=K) W (a ⊗ₜ[ℤ] g) = 0 := by
  rw [valueSurjection,LinearMap.liftBaseChange_tmul]
  change a • relativeClass W g = 0
  rw [unit_torsion_class W g n hn unit,smul_zero]

end Wave17.M95
end

/-! ## Iterated integrals for arbitrary measures -/

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal TensorProduct
universe u v
variable (S : System.{u,v})

/-- Repeated one-coordinate integrals, defined even when a product kernel is nonmeasurable. -/
def iteratedMass (q : ℝ) : (n : ℕ) → (power S n).V → ℝ≥0∞
  | 0, v => mass S q v
  | n+1, v => ∫⁻ y, iteratedMass q n (contract (S.sectionAt y) v) ∂S.μ

theorem iterated_mixed (q : ℝ) (hq : 0 < q) (n : ℕ) (v : (power S n).V) :
    J S q ^ (n+1) * ‖(power S n).ev v‖ₑ^q ≤ iteratedMass S q n v := by
  induction n with
  | zero => rw [pow_one]; exact one_factor S q hq v
  | succ n ih =>
    let T := power S n
    let z := slice T.ev v
    have h := one_factor S q hq z
    change J S q ^ (n+1+1) * ‖S.ev z‖ₑ ^ q ≤ _
    rw [pow_succ,mul_assoc]
    apply (mul_le_mul_right h _).trans
    rw [mass,← lintegral_const_mul _ ((S.measurable_section z).enorm.pow_const q)]
    apply lintegral_mono
    intro y
    change J S q ^ (n+1) * ‖S.sectionAt y (slice T.ev v)‖ₑ ^ q ≤ _
    rw [slice_commute]
    exact ih _

theorem iterated_mass_smul (q : ℝ) (hq : 0 ≤ q) (a : ℂ) (n : ℕ) (v : (power S n).V) :
    iteratedMass S q n (a • v) = ‖a‖ₑ^q * iteratedMass S q n v := by
  induction n with
  | zero => exact mass_smul S q hq a v
  | succ n ih =>
    change (∫⁻ y, iteratedMass S q n (contract (S.sectionAt y) (a • v)) ∂S.μ) = _
    simp_rw [map_smul,ih]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq (by simp))

theorem iterated_pure (q : ℝ) (hq : 0 ≤ q) (n : ℕ) (v : S.V) :
    iteratedMass S q n (purePower S v n) = (mass S q v)^(n+1) := by
  induction n with
  | zero => simp [iteratedMass,purePower]
  | succ n ih =>
    change (∫⁻ y, iteratedMass S q n (contract (S.sectionAt y) (purePower S v n ⊗ₜ[ℂ] v)) ∂S.μ) = _
    simp only [contract,LinearMap.coe_comp,Function.comp_apply,
      LinearMap.lTensor_tmul,LinearEquiv.coe_coe,TensorProduct.rid_tmul,iterated_mass_smul S q hq,ih]
    rw [lintegral_mul_const _ ((S.measurable_section v).enorm.pow_const q),pow_succ _ (n+1),mul_comm]
    rfl

/-- The unrestricted power law in its iterated-integral formulation, for every measure. -/
theorem iterated_tensorization (q : ℝ) (hq : 0 < q) (n : ℕ) :
    (⨅ v : {v : (power S n).V // (power S n).ev v=1}, iteratedMass S q n v) = (J S q)^(n+1) := by
  apply le_antisymm
  · have hp : Monotone (fun a : ℝ≥0∞ => a^(n+1)) := fun _ _ h => pow_le_pow_left' h _
    change _ ≤ (⨅ x : {v : S.V // S.ev v=1}, mass S q x)^(n+1)
    rw [hp.map_iInf_of_continuousAt (ENNReal.continuous_pow _).continuousAt (by simp)]
    apply le_iInf
    intro x
    have he : (power S n).ev (purePower S x n) = 1 := by simp [pure_eval,x.property]
    exact (iInf_le (fun v : {v : (power S n).V // (power S n).ev v=1} => iteratedMass S q n v)
      ⟨_,he⟩).trans_eq (iterated_pure S q hq.le n x)
  · apply le_iInf; intro v
    simpa [v.property] using iterated_mixed S q hq n v

theorem iterated_eq_product [SFinite S.μ] (q : ℝ) (n : ℕ) (v : (power S n).V) :
    iteratedMass S q n v = mass (power S n) q v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let T := power S n
    change (∫⁻ y, iteratedMass S q n (contract (S.sectionAt y) v) ∂S.μ) = _
    simp_rw [ih]
    change (∫⁻ y, ∫⁻ x, ‖T.sectionAt x (contract (S.sectionAt y) v)‖ₑ^q ∂T.μ ∂S.μ) =
      ∫⁻ z, ‖(prod T S).sectionAt z v‖ₑ^q ∂T.μ.prod S.μ
    rw [lintegral_prod_symm _ (((prod T S).measurable_section v).enorm.pow_const q).aemeasurable]
    apply lintegral_congr
    intro y
    apply lintegral_congr
    intro x
    rw [← slice_commute]; rfl

end Wave17.M95.Arch
end

/-! ## A finite cover on an ordered pole chart -/

noncomputable section
namespace Wave17.M95.Frame
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Coordinates on a product with its invariant partial derivatives. The coefficients
live in the ground field, so every partial annihilates them. -/
structure ProductChart (K F : Type) [Field K] [Field F] [Algebra K F] (ι : Type) [DecidableEq ι] where
  curve : WeierstrassCurve K
  x : ι → F
  y : ι → F
  D : ι → Derivation K F F
  equation (i : ι) :
    (y i)^2 + (algebraMap K F curve.a₁ * x i + algebraMap K F curve.a₃) * y i =
      (x i)^3 + (algebraMap K F curve.a₂ * (x i)^2 + algebraMap K F curve.a₄ * x i + algebraMap K F curve.a₆)
  dx (i j : ι) : D j (x i) = if i=j then 2*y i + algebraMap K F curve.a₁*x i + algebraMap K F curve.a₃ else 0
  dy (i j : ι) : D j (y i) = if i=j then 3*(x i)^2 + 2*algebraMap K F curve.a₂*x i +
    algebraMap K F curve.a₄ - algebraMap K F curve.a₁*y i else 0

variable (P : ProductChart K F (Fin 2 ⊕ Fin n)) (W : ValuationSubring F)

abbrev depth (i : (Fin 2 ⊕ Fin n)) := W.valuation (P.y i) / W.valuation (P.x i)
abbrev secant := (P.y (.inl 1)-P.y (.inl 0))/(P.x (.inl 1)-P.x (.inl 0))

/-- The finite pool uses two of the five moving-frame entries. All further
functions are the signed secant residuals of the additional points. -/
def poleWitness (i j : Fin 5) : (Fin 2 ⊕ Fin n) → F :=
  let r := P.x (.inl 0)
  let h := P.y (.inl 0)
  let m := secant P
  let R := P.x (.inl 1)-r
  let a := algebraMap K F
  let g : Fin 5 → F := ![b₁ (a P.curve.a₁) m, b₂ (a P.curve.a₁) (a P.curve.a₂) r m,
    b₃ (a P.curve.a₁) (a P.curve.a₃) r h,
    b₄ (a P.curve.a₁) (a P.curve.a₂) (a P.curve.a₃) (a P.curve.a₄) r h m,R]
  Sum.elim ![g i,g j] (fun k => P.y (.inr k)-h-m*(P.x (.inr k)-r))

/-- On an ordered pole chart the two moving-frame functions and all secant residuals
are constructed from the coordinates. The conclusion quantifies over actual nonzero
rational functions. No size estimate on a derivative or a Jacobian is an input. -/
theorem pole_chart_estimates [CharP (IsLocalRing.ResidueField W) 2]
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:F)=algebraMap K F P.curve.a₁ ∧ (a₂:F)=algebraMap K F P.curve.a₂ ∧
      (a₃:F)=algebraMap K F P.curve.a₃ ∧ (a₄:F)=algebraMap K F P.curve.a₄ ∧
      (a₆:F)=algebraMap K F P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    (poles : ∀ i, 1 < W.valuation (P.x i))
    (order₁ : depth P W (.inl 0) ≤ depth P W (.inl 1))
    (order₂ : ∀ i : Fin n, depth P W (.inl 1) ≤ depth P W (.inr i))
    (distinct : P.x (.inl 1) ≠ P.x (.inl 0))
    (slope : W.valuation (secant P) ≤ depth P W (.inl 1)) :
    ∃ (i j : Fin 5) (f : (Fin 2 ⊕ Fin n) → Fˣ), (∀ k, (f k:F)=poleWitness P i j k) ∧
      (∏ k : Fin n, depth P W (.inr k)) ≤
        (depth P W (.inl 0))^2 * (depth P W (.inl 1))^2 * W.valuation (Matrix.of (fun i j : (Fin 2 ⊕ Fin n) => P.D j (f i) / (f i:F))).det ∧
      ∀ k : Fin n, depth P W (.inr k) ≤ W.valuation (P.D (.inr k) (f (.inr k)) / (f (.inr k):F)) := by
  let w := W.valuation
  let s := depth P W (.inl 0)
  let t := depth P W (.inl 1)
  let r := P.x (.inl 0)
  let h := P.y (.inl 0)
  let R := P.x (.inl 1)-r
  let m := secant P
  let D : Fin 2 → Derivation K F F := fun i => P.D (.inl i)
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := coeff
  have int (a : W) : w (a:F) ≤ 1 := (W.valuation_le_one_iff _).mpr a.property
  have two : w 2 < 1 := by
    change W.valuation ((2:W):F) < 1
    rw [← ValuationSubring.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff]
    exact (map_ofNat (IsLocalRing.residue W) 2).trans (CharP.cast_eq_zero _ 2)
  have curve (i : (Fin 2 ⊕ Fin n)) : (P.y i)^2 + ((a₁:F)*P.x i + a₃)*P.y i =
      (P.x i)^3 + ((a₂:F)*(P.x i)^2 + a₄*P.x i + a₆) := by
    simpa only [e₁,e₂,e₃,e₄,e₆] using P.equation i
  have poles' (i : (Fin 2 ⊕ Fin n)) := infinity_depth w _ _ _ _ _ _ _ (int a₁) (int a₂) (int a₃) (int a₄) (int a₆)
    (curve i) (poles i)
  have part (i : (Fin 2 ⊕ Fin n)) := infinity_partials w (a₁:F) a₂ a₃ a₄ (P.x i) (P.y i) (depth P W i)
    (poles' i).1 (int a₁) (int a₂) (int a₃) (int a₄) two (poles' i).2.1 (poles' i).2.2
  have dx (i : (Fin 2 ⊕ Fin n)) : w (P.D i (P.x i)) < (depth P W i)^3 := by
    simpa [P.dx,e₁,e₃] using (part i).1
  have dy (i : (Fin 2 ⊕ Fin n)) : w (P.D i (P.y i)) = (depth P W i)^4 := by
    simpa [P.dy,e₁,e₂,e₄] using (part i).2
  have hs : 1 ≤ s := (poles' (.inl 0)).1.le
  have hr : w r = s^2 := (poles' (.inl 0)).2.1
  have hh : w h = s^3 := (poles' (.inl 0)).2.2
  have hR : w R ≤ t^2 := (w.map_sub ..).trans (max_le (poles' (.inl 1)).2.1.le
    (hr.le.trans (pow_le_pow_left' order₁ 2)))
  have line : h+m*R=P.y (.inl 1) := by
    dsimp [h,m,R,r,secant]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr distinct)]
    abel
  have point : b₆ (a₁:F) a₂ a₃ a₄ a₆ r h=0 := by
    unfold b₆
    linear_combination -(curve (.inl 0))
  have diagonal : w (bracket (column D h) (column D (h+m*R))) = s^4*t^4 := by
    rw [line]
    have cross₁ : D 1 h=0 := by simp [D,h,P.dy]
    have cross₂ : D 0 (P.y (.inl 1))=0 := by simp [D,P.dy]
    change w (D 0 h*D 1 (P.y (.inl 1))-D 1 h*D 0 (P.y (.inl 1)))=_
    rw [cross₁,cross₂,zero_mul,sub_zero,map_mul]
    exact congrArg₂ (· * ·) (dy (.inl 0)) (dy (.inl 1))
  obtain ⟨v₁,v₂,v₃,v₄⟩ := moving_coefficient_weights W a₁ a₂ a₃ a₄ r h m s t hs order₁ hr.le hh.le slope
  let g : Fin 5 → F := ![b₁ (a₁:F) m, b₂ (a₁:F) a₂ r m, b₃ (a₁:F) a₃ r h,
    b₄ (a₁:F) a₂ a₃ a₄ r h m,R]
  have constant (j : (Fin 2 ⊕ Fin n)) : P.D j (a₁:F)=0 ∧ P.D j (a₂:F)=0 ∧ P.D j (a₃:F)=0 ∧
      P.D j (a₄:F)=0 ∧ P.D j (a₆:F)=0 := by simp [e₁,e₂,e₃,e₄,e₆,Derivation.map_algebraMap]
  obtain ⟨i,j,anchor⟩ := anchor_minor D W a₁ a₂ a₃ a₄ a₆ r h m R (fun k => constant (.inl k))
    red₁ red₃ point s t hs order₁ hr.le hh.le slope hR v₁ v₂ v₃ v₄ diagonal
  let f : Fin 2 → F := ![g i,g j]
  let z (k : Fin n) := P.y (.inr k)-h-m*(P.x (.inr k)-r)
  have dr (k : Fin n) : P.D (.inr k) r=0 := by simp [r,P.dx]
  have dh (k : Fin n) : P.D (.inr k) h=0 := by simp [h,P.dy]
  have dm (k : Fin n) : P.D (.inr k) m=0 := by
    simp [m,secant,Derivation.leibniz_div,P.dx,P.dy]
  have dR (k : Fin n) : P.D (.inr k) R=0 := by simp [R,r,P.dx]
  have old (a : Fin 2) (k : Fin n) : P.D (.inr k) (f a)=0 := by
    have dg (l : Fin 5) : P.D (.inr k) (g l)=0 := by
      obtain ⟨c₁,c₂,c₃,c₄,_⟩ := constant (.inr k)
      have d₂ : P.D (.inr k) 2=0 := (P.D (.inr k)).map_natCast 2
      have d₃ : P.D (.inr k) 3=0 := (P.D (.inr k)).map_natCast 3
      fin_cases l <;> simp [g,b₁,b₂,b₃,b₄,Derivation.leibniz,Derivation.leibniz_pow,
        dr,dh,dm,dR,c₁,c₂,c₃,c₄,d₂,d₃]
    fin_cases a <;> simp [f,dg]
  have off (a b : Fin n) (ab : a≠b) : P.D (.inr b) (z a)=0 := by
    simp [z,Derivation.leibniz,P.dy,P.dx,ab,dh,dr,dm]
  have gain (k : Fin n) : depth P W (.inr k) ≤ w (P.D (.inr k) (z k)/z k) := by
    let τ := depth P W (.inr k)
    have tτ := order₂ k
    have sτ := order₁.trans tτ
    have τp : 0<τ := zero_lt_one.trans (poles' (.inr k)).1
    have xr : w (P.x (.inr k)-r) ≤ τ^2 := (w.map_sub ..).trans
      (max_le (poles' (.inr k)).2.1.le (hr.le.trans (pow_le_pow_left' sτ 2)))
    have yh : w (P.y (.inr k)-h) ≤ τ^3 := (w.map_sub ..).trans
      (max_le (poles' (.inr k)).2.2.le (hh.le.trans (pow_le_pow_left' sτ 3)))
    have denom : w (z k) ≤ τ^3 := (w.map_sub ..).trans (max_le yh (by
      rw [map_mul]; exact (mul_le_mul' (slope.trans tτ) xr).trans_eq (pow_succ' τ 2).symm))
    have dom : w (m*P.D (.inr k) (P.x (.inr k))) < w (P.D (.inr k) (P.y (.inr k))) := by
      rw [map_mul,dy]
      exact calc
        w m * w ((P.D (.inr k)) (P.x (.inr k))) ≤ τ * w ((P.D (.inr k)) (P.x (.inr k))) :=
          mul_le_mul_left (slope.trans tτ) _
        _ < τ * τ^3 := mul_lt_mul_of_pos_left (dx (.inr k)) τp
        _ = τ^4 := (pow_succ' τ 3).symm
    exact residual_gain w (P.D (.inr k)) _ _ _ _ _ (dr k) (dh k) (dm k) dom τ τp (dy _) denom
  have twoBy : 1 ≤ s^2*t^2*w (Matrix.of (fun i j : Fin 2 => D j (f i)/f i)).det := by
    simpa only [f,g,D,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,bracket,logColumn] using anchor
  let v := Sum.elim f z
  have bound : (∏ k : Fin n, depth P W (.inr k)) ≤
      s^2*t^2*w (Matrix.of (fun i j : Fin 2 ⊕ Fin n => P.D j (v i)/v i)).det := by
    rw [show v=Sum.elim f z from rfl,tail_determinant P.D f z old off,map_mul,map_prod]
    calc
      _ ≤ ∏ k, w (P.D (.inr k) (z k)/z k) := Finset.prod_le_prod (fun k _ => gain k)
      _ ≤ (s^2*t^2*w (Matrix.of (fun i j : Fin 2 => D j (f i)/f i)).det) * _ :=
        le_mul_of_one_le_left zero_le twoBy
      _ = _ := by ac_rfl
  have positive : 0 < ∏ k : Fin n, depth P W (.inr k) :=
    Finset.prod_pos (fun k _ => zero_lt_one.trans (poles' (.inr k)).1)
  have nz (i : (Fin 2 ⊕ Fin n)) : v i≠0 := by
    intro eq
    have zero : (Matrix.of (fun i j : (Fin 2 ⊕ Fin n) => P.D j (v i)/v i)).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i (by intro j; simp [eq])
    rw [zero,map_zero,mul_zero] at bound
    exact positive.not_ge bound
  refine ⟨i,j,fun k => Units.mk0 (v k) (nz k),?_,bound,gain⟩
  intro k
  change v k=poleWitness P i j k
  simp only [poleWitness,v,f,g,z,r,h,m,R,e₁,e₂,e₃,e₄]

/-- The full moving-frame cost, with the same rational tuple in every slot. -/
theorem pole_chart_budget [CharP (IsLocalRing.ResidueField W) 2]
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:F)=algebraMap K F P.curve.a₁ ∧ (a₂:F)=algebraMap K F P.curve.a₂ ∧
      (a₃:F)=algebraMap K F P.curve.a₃ ∧ (a₄:F)=algebraMap K F P.curve.a₄ ∧
      (a₆:F)=algebraMap K F P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    (poles : ∀ i, 1 < W.valuation (P.x i))
    (order₁ : depth P W (.inl 0) ≤ depth P W (.inl 1))
    (order₂ : ∀ i : Fin n, depth P W (.inl 1) ≤ depth P W (.inr i))
    (distinct : P.x (.inl 1) ≠ P.x (.inl 0))
    (slope : W.valuation (secant P) ≤ depth P W (.inl 1)) :
    ∃ (i j : Fin 5) (f : (Fin 2 ⊕ Fin n) → Fˣ), (∀ k, (f k:F)=poleWitness P i j k) ∧
      (∏ k : Fin n, depth P W (.inr k)) ≤
        (depth P W (.inl 0))^2 * (depth P W (.inl 1))^2 * W.valuation (Matrix.of (fun i j : (Fin 2 ⊕ Fin n) => P.D j (f i) / (f i:F))).det := by
  obtain ⟨i,j,f,entries,total,_⟩ := pole_chart_estimates P W a₁ a₂ a₃ a₄ a₆ coeff red₁ red₃ poles order₁ order₂ distinct slope
  exact ⟨i,j,f,entries,total⟩

/-- Four fresh rows cancel the two-anchor loss on this chart. -/
theorem pole_chart_cover (hn : 4 ≤ n) [CharP (IsLocalRing.ResidueField W) 2]
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:F)=algebraMap K F P.curve.a₁ ∧ (a₂:F)=algebraMap K F P.curve.a₂ ∧
      (a₃:F)=algebraMap K F P.curve.a₃ ∧ (a₄:F)=algebraMap K F P.curve.a₄ ∧
      (a₆:F)=algebraMap K F P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    (poles : ∀ i, 1 < W.valuation (P.x i))
    (order₁ : depth P W (.inl 0) ≤ depth P W (.inl 1))
    (order₂ : ∀ i : Fin n, depth P W (.inl 1) ≤ depth P W (.inr i))
    (distinct : P.x (.inl 1) ≠ P.x (.inl 0))
    (slope : W.valuation (secant P) ≤ depth P W (.inl 1)) :
    ∃ (i j : Fin 5) (f : (Fin 2 ⊕ Fin n) → Fˣ), (∀ k, (f k:F)=poleWitness P i j k) ∧
      1 ≤ W.valuation (Matrix.of (fun i j : (Fin 2 ⊕ Fin n) => P.D j (f i) / (f i:F))).det := by
  obtain ⟨i,j,f,form,bound⟩ := pole_chart_budget P W a₁ a₂ a₃ a₄ a₆ coeff red₁ red₃ poles order₁ order₂ distinct slope
  let s := depth P W (.inl 0)
  let t := depth P W (.inl 1)
  have hs : 1 < s := by
    obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := coeff
    have int (a : W) := (W.valuation_le_one_iff (a:F)).mpr a.property
    exact (infinity_depth W.valuation (a₁:F) a₂ a₃ a₄ a₆ _ _ (int a₁) (int a₂) (int a₃) (int a₄) (int a₆)
      (by simpa only [e₁,e₂,e₃,e₄,e₆] using P.equation (.inl 0)) (poles (.inl 0))).1
  have comparable : s^2*t^2 ≤ ∏ k : Fin n, depth P W (.inr k) := calc
    _ ≤ t^2*t^2 := mul_le_mul_left (pow_le_pow_left' order₁ 2) _
    _ = t^4 := (pow_add t 2 2).symm
    _ ≤ t^n := pow_le_pow_right' (hs.le.trans order₁) hn
    _ ≤ _ := by simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Finset.prod_le_prod (s:=Finset.univ) (fun k _ => order₂ k)
  exact ⟨i,j,f,form,(le_mul_iff_one_le_right (mul_pos (pow_pos (zero_lt_one.trans hs) _)
    (pow_pos (zero_lt_one.trans_le (hs.le.trans order₁)) _))).mp (comparable.trans bound)⟩

end Wave17.M95.Frame
end

/-! ## Descent of the witnesses and the affine division polynomial -/

noncomputable section
namespace Wave17.M95.Frame
variable {A : Type*} [CommRing A]

/-- Polynomial covariance of the five anchor witnesses and each fresh secant
residual, including arbitrary translations and shears of the original equation. -/
theorem moving_covariance (a₁ a₂ a₃ a₄ u q l c r h m R X Y : A) :
    let A₁ := u*a₁-2*l
    let A₂ := u^2*a₂-3*q+A₁*l+l^2
    let A₃ := u^3*a₃-A₁*q-2*c
    let A₄ := u^4*a₄-2*q*A₂-3*q^2+l*A₃+(c+q*l)*A₁+2*l*c
    let r₀ := u^2*r+q
    let h₀ := u^3*h+u^2*l*r+c
    let m₀ := u*m+l
    b₁ A₁ m₀=u*b₁ a₁ m ∧ b₂ A₁ A₂ r₀ m₀=u^2*b₂ a₁ a₂ r m ∧
    b₃ A₁ A₃ r₀ h₀=u^3*b₃ a₁ a₃ r h ∧
    b₄ A₁ A₂ A₃ A₄ r₀ h₀ m₀=u^4*b₄ a₁ a₂ a₃ a₄ r h m ∧
    (u^2*(r+R)+q)-r₀=u^2*R ∧
    (u^3*Y+u^2*l*X+c)-h₀-m₀*((u^2*X+q)-r₀)=u^3*(Y-h-m*(X-r)) := by
  dsimp [b₁,b₂,b₃,b₄]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

/-- The abscissa 3-division polynomial in a general Weierstrass equation. -/
def psiThree (a₁ a₂ a₃ a₄ a₆ x : A) :=
  3*x^4+(a₁^2+4*a₂)*x^3+3*(2*a₄+a₁*a₃)*x^2+3*(a₃^2+4*a₆)*x+
    ((a₁^2+4*a₂)*a₆-a₁*a₃*a₄+a₂*a₃^2-a₄^2)

theorem psiThree_derivative {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a₁ a₂ a₃ a₄ a₆ x y : F)
    (constant : D a₁=0 ∧ D a₂=0 ∧ D a₃=0 ∧ D a₄=0 ∧ D a₆=0)
    (eq : y^2+(a₁*x+a₃)*y=x^3+(a₂*x^2+a₄*x+a₆)) (dx : D x=2*y+a₁*x+a₃) :
    D (psiThree a₁ a₂ a₃ a₄ a₆ x)=3*(2*y+a₁*x+a₃)^3 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := constant
  have d₂ : D 2=0 := D.map_natCast 2
  have d₃ : D 3=0 := D.map_natCast 3
  have d₄ : D 4=0 := D.map_natCast 4
  simp [psiThree,Derivation.leibniz,Derivation.leibniz_pow,h₁,h₂,h₃,h₄,h₆,d₂,d₃,d₄,dx,smul_eq_mul]
  linear_combination -12*(2*y+a₁*x+a₃)*eq

theorem psiThree_covariance (a₁ a₂ a₃ a₄ a₆ u q l c x : A) :
    let A₁ := u*a₁-2*l
    let A₂ := u^2*a₂-3*q+A₁*l+l^2
    let A₃ := u^3*a₃-A₁*q-2*c
    let A₄ := u^4*a₄-2*q*A₂-3*q^2+l*A₃+(c+q*l)*A₁+2*l*c
    let A₆ := u^6*a₆-q*A₄-q^2*A₂-q^3+c*A₃+q*c*A₁+c^2
    psiThree A₁ A₂ A₃ A₄ A₆ (u^2*x+q)=u^8*psiThree a₁ a₂ a₃ a₄ a₆ x := by
  dsimp [psiThree]
  ring

/-- A dyadic affine point with supersingular special fibre has a concrete
logarithmic witness whose cost in its invariant frame is at most zero. -/
theorem affine_witness {K F : Type} [Field K] [Field F] [Algebra K F]
    (W : ValuationSubring F) [CharP (IsLocalRing.ResidueField W) 2] (D : Derivation K F F)
    (a₁ a₂ a₃ a₄ a₆ x y : W) (red₁ : IsLocalRing.residue W a₁=0)
    (red₃ : IsLocalRing.residue W a₃≠0)
    (constant : D (a₁:F)=0 ∧ D (a₂:F)=0 ∧ D (a₃:F)=0 ∧ D (a₄:F)=0 ∧ D (a₆:F)=0)
    (eq : (y:F)^2+(a₁*x+a₃)*(y:F)=(x:F)^3+((a₂:F)*(x:F)^2+a₄*x+a₆))
    (dx : D (x:F)=2*(y:F)+a₁*x+a₃) :
    let f : F := psiThree (a₁:F) a₂ a₃ a₄ a₆ x
    f ≠ 0 ∧ 1 ≤ W.valuation (D f / f) := by
  let U : W := 2*y+a₁*x+a₃
  have r₂ : IsLocalRing.residue W (2:W)=0 := (map_ofNat _ 2).trans (CharP.cast_eq_zero _ 2)
  have r₃ : IsLocalRing.residue W (3:W)=1 := by rw [show (3:W)=1+2 by ring,map_add,map_one,r₂,add_zero]
  have unit (a : W) (ne : IsLocalRing.residue W a≠0) : W.valuation (a:F)=1 :=
    (W.valuation_eq_one_iff a).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp ne)
  have valU : W.valuation (U:F)=1 := unit U (by simpa [U,r₂,red₁] using red₃)
  have val3 : W.valuation (3:F)=1 := unit 3 (by rw [r₃]; exact one_ne_zero)
  let f := psiThree (a₁:F) a₂ a₃ a₄ a₆ x
  have df : D f=3*(U:F)^3 := psiThree_derivative D _ _ _ _ _ _ _ constant eq dx
  have one : W.valuation (D f)=1 := by rw [df,map_mul,map_pow,valU,val3]; simp
  have nz : f≠0 := by intro h; simp [h] at one
  have mem : f ∈ W := (psiThree a₁ a₂ a₃ a₄ a₆ x).property
  exact ⟨nz,by rw [map_div₀,one,le_div_iff₀ (W.valuation.pos_iff.mpr nz),one_mul]
               exact (W.valuation_le_one_iff _).mpr mem⟩

end Wave17.M95.Frame

namespace Wave17.M95
open LangSilvermanConjecture.Arithmetic.AbelianHeights
open KaehlerDifferential Wedge
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

/-- Keep the archive scalar outside the sum. This includes the zero scalar. -/
theorem archive_scaled (d : ℕ) (c : F) (ω : ⋀[F]^d Ω[F⁄K]) :
    InLogLattice W c ω ↔ ∃ v ∈ image (wedgeMap (K:=K) W d) (logarithmic W), ω=c • v := by
  constructor
  · rintro ⟨n,a,u,h,eq⟩
    exact ⟨_,(archive_wedge W d _).mp ⟨n,a,u,h,(one_smul F _).symm⟩,eq⟩
  · rintro ⟨v,h,rfl⟩
    obtain ⟨n,a,u,ha,eq⟩ := (archive_wedge W d v).mpr h
    rw [one_smul] at eq
    exact ⟨n,a,u,ha,congrArg (c • ·) eq⟩

/-- A base-uniformizer component preserved by the invariant partials bounds
every logarithmic Jacobian simultaneously, in arbitrary finite dimension. -/
theorem component_determinants [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (p : K) (base : (π:F)=algebraMap K F p) {d : ℕ} (D : Fin d → Derivation K F F)
    (regular : ∀ i (v : W), D i v ∈ W) (u : Fin d → Fˣ) : (logJacobian D u).det ∈ W := by
  have all (i : Fin d) (v : Fˣ) : (D i v)/(v:F) ∈ W := by
    let T := (D i).liftKaehlerDifferential
    have h : dlog (K:=K) v ∈ ordinary W := by
      rw [← base_uniformizer_equality W π hπ p base]
      exact Submodule.subset_span ⟨v,rfl⟩
    have integral : ∀ ξ ∈ ordinary (K:=K) W, T ξ ∈ W := by
      intro ξ mem
      induction mem using Submodule.span_induction with
      | mem z hz => obtain ⟨a,rfl⟩ := hz; exact (show T (KaehlerDifferential.D K F a) ∈ W from by simpa [T] using regular i a)
      | zero => simp
      | add x y _ _ hx hy => simpa using W.toSubring.add_mem hx hy
      | smul a z _ ih => change T ((a:F) • z) ∈ W; simpa [smul_eq_mul] using W.toSubring.mul_mem a.property ih
    simpa [T,dlog,div_eq_inv_mul,smul_eq_mul] using integral _ h
  obtain ⟨r,hr⟩ := row_gains W D (fun _ => 1) (fun i f => ⟨⟨_,all i f⟩,by simp⟩) u
  simp [hr]

end Wave17.M95
end

/-! ## Reindexing the archive determinant and replacing a large secant -/

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- A frame indexed by two anchors and their complement tests the archive exterior
line. Simultaneously permuting the rows and columns preserves the determinant. -/
theorem indexed_archive {ι : Type} [Fintype ι] [DecidableEq ι] (W : ValuationSubring F)
    [FiniteDimensional F Ω[F⁄K]] {d : ℕ} (e : Fin d ≃ ι)
    (hd : Module.finrank F Ω[F⁄K]=d) (D : ι → Derivation K F F)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate (D ∘ e) ω=1) (a : F) :
    InLogLattice W 1 (a • ω) ↔ ∃ u : ι → Fˣ, W.valuation a ≤
      W.valuation (Matrix.of (fun i j => D j (u i)/(u i:F))).det := by
  rw [archive_determinant_test W hd (D ∘ e) ω frame a]
  have reindex (u : ι → Fˣ) : (logJacobian (D ∘ e) (u ∘ e)).det =
      (Matrix.of fun i j => D j (u i)/(u i:F)).det :=
    Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => D j (u i)/(u i:F))
  constructor
  · rintro ⟨u,hu⟩; refine ⟨u ∘ e.symm,?_⟩
    rw [← reindex]; simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hu
  · rintro ⟨u,hu⟩
    exact ⟨u ∘ e,by rwa [reindex]⟩

/-- A secant larger than the depth bound gives an explicit better abscissa
through the Weierstrass addition formula. At that abscissa the new secant
to the first anchor is bounded without a completeness hypothesis. -/
theorem replace_large_secant {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation F Γ) (a₁ a₂ a₃ a₄ a₆ x y X m Y' : F) (t : Γ)
    (ht : 1 ≤ t) (a1 : w a₁≤1) (a2 : w a₂≤1) (a3 : w a₃≤1) (a4 : w a₄≤1) (a6 : w a₆≤1)
    (x1 : w x ≤ t^2) (y1 : w y ≤ t^3) (x2 : w X ≤ t^2) (large : t < w m)
    (curve : let x' := m^2+a₁*m-a₂-x-X
      Y'^2+(a₁*x'+a₃)*Y'=x'^3+(a₂*x'^2+a₄*x'+a₆)) :
    let x' := m^2+a₁*m-a₂-x-X
    w x'=(w m)^2 ∧ w Y'=(w m)^3 ∧ w ((Y'-y)/(x'-x))=w m := by
  let x' := m^2+a₁*m-a₂-x-X
  have big : 1<w m := ht.trans_lt large
  have pos := zero_lt_one.trans big
  have sq : t^2<(w m)^2 := pow_lt_pow_left₀ large zero_le (by decide)
  have cub : t^3<(w m)^3 := pow_lt_pow_left₀ large zero_le (by decide)
  have am : w (a₁*m)<(w m)^2 := by
    rw [map_mul,pow_two]
    exact (mul_lt_mul_iff_left₀ pos).mpr (a1.trans_lt big)
  have e : w (m^2+a₁*m)=(w m)^2 :=
    (w.map_add_eq_of_lt_left (am.trans_eq (map_pow ..).symm)).trans (map_pow ..)
  have e' := (w.map_sub_eq_of_lt_left (a2.trans_lt ((one_lt_pow₀ big (by decide : 2≠0)).trans_eq e.symm))).trans e
  have e'' := (w.map_sub_eq_of_lt_left (x1.trans_lt (sq.trans_eq e'.symm))).trans e'
  have abscissa : w x'=(w m)^2 := (w.map_sub_eq_of_lt_left (x2.trans_lt (sq.trans_eq e''.symm))).trans e''
  have dep := infinity_depth w _ _ _ _ _ x' Y' a1 a2 a3 a4 a6 curve
    ((one_lt_pow₀ big (by decide : 2≠0)).trans_eq abscissa.symm)
  have eq : w Y'/w x'=w m := (pow_left_inj₀ zero_le zero_le (by decide : 2≠0)).mp (dep.2.1.symm.trans abscissa)
  have ordinate := dep.2.2.trans (congrArg (·^3) eq)
  refine ⟨abscissa,ordinate,?_⟩
  rw [map_div₀,w.map_sub_eq_of_lt_left (y1.trans_lt (cub.trans_eq ordinate.symm)),
    w.map_sub_eq_of_lt_left (x1.trans_lt (sq.trans_eq abscissa.symm)),ordinate,abscissa,
    div_eq_iff (pow_ne_zero _ pos.ne'),← pow_succ']

end Wave17.M95.Frame
end

/-! ## The actual dyadic critical pair for higher powers -/

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart Polynomial
open scoped IntermediateField Polynomial
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]

private def fixParameter (D : Derivation Q₂ F F) (T : F) (hz : D T=0) :
    Derivation Q₂⟮T⟯ F F where
  toFun := D
  map_add' := D.map_add
  map_smul' v x := by
    have poly (p : Q₂[X]) : D (aeval T p)=0 := by rw [D.map_aeval,hz,smul_zero]
    obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_simple_iff Q₂ (v:F)).mp v.property
    have hv : D (v:F)=0 := by rw [h,D.leibniz_div,poly,poly,smul_zero,smul_zero,sub_self,smul_zero]
    change D ((v:F)*x)=(v:F)*D x
    rw [D.leibniz,hv,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

set_option maxHeartbeats 450000 in
/-- At the critical pair for the higher powers the two independent residue parameters
are h₁⁴/128 and (x₂−x₁)z₁/4. The genuine coordinate pair (z₁,x₂−x₁) attains two
5/8 gains. The last inequality bounds the displacement of the third secant root. -/
theorem critical_pair_chart (D₁ D₂ : Derivation Q₂ F F) (x₁ y₁ x₂ y₂ : F)
    (tr₁ : Transcendental Q₂ x₁) (tr₂ : Transcendental Q₂ x₂)
    (curve₁ : y₁^2=x₁^3-x₁) (curve₂ : y₂^2=x₂^3-x₂)
    (dx₁ : D₁ x₁=2*y₁) (dy₁ : D₁ y₁=3*x₁^2-1)
    (dx₂ : D₂ x₂=2*y₂) (cx₁ : D₂ x₁=0) (cy₁ : D₂ y₁=0) :
    let r := x₂-x₁
    let k := (z x₂ y₂-z x₁ y₁)/r
    let b := (j x₁ y₁-2*y₁*k)/r
    ∃ (O : ValuationSubring (AlgebraicClosure F)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap F (AlgebraicClosure F))
      0 < g ∧ g < 1 ∧ w 2=g^16 ∧ (∀ c : Q₂, w (algebraMap Q₂ F c)≤1 ↔ ‖c‖≤1) ∧
      w (h x₁)=g^28 ∧ w (d x₁)=g^8 ∧ w (z x₁ y₁)=g^18 ∧
      w y₁=g^8 ∧ w y₂=g^8 ∧ w r=g^14 ∧ w k=g^4 ∧
      w b ≤ g^14 ∧ w (jac D₁ D₂ (z x₁ y₁) r / (z x₁ y₁*r))=g^20 ∧
      ∃ vB : AbsoluteValue (Q₂⟮r*z x₁ y₁/4⟯) ℝ, IsNonarchimedean vB ∧
        gaussAt w (NormedField.toAbsoluteValue Q₂) (r*z x₁ y₁/4) ∧ gaussAt w vB ((h x₁)^4/128) ∧
          ∃ tDeriv : Derivation (Q₂⟮r*z x₁ y₁/4⟯) F F, tDeriv ((h x₁)^4/128)=1 := by
  let x := x₁
  let y := y₁
  let X := x₂
  let Y := y₂
  let H := h x
  let Z := z x y
  let r := X-x
  let S := z X Y-Z
  let k := S/r
  let T := H^4/128
  let B := r*Z/4
  let v := NormedField.toAbsoluteValue Q₂
  obtain ⟨nd,nZ,nH,ny,_,nl⟩ := facts x y tr₁ curve₁
  obtain ⟨_,_,_,nY,_,_⟩ := facts X Y tr₂ curve₂
  obtain ⟨_,dz,dh⟩ := differentials D₁ x y dx₁ dy₁
  have nDT : D₁ T ≠ 0 := by
    dsimp only [T,H]
    rw [D₁.leibniz_div_const _ _ (show D₁ 128=0 from D₁.map_natCast 128),Derivation.leibniz_pow,dh]
    simp [smul_eq_mul,nsmul_eq_mul,nl,ny,nH]
  have hzT : D₂ T = 0 := by
    have c₂ : D₂ 2=0 := D₂.map_natCast 2
    have c₃ : D₂ 3=0 := D₂.map_natCast 3
    have c₈ : D₂ 8=0 := D₂.map_natCast 8
    have c₁₂₈ : D₂ 128=0 := D₂.map_natCast 128
    simp [T,H,h,d,x,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,cx₁,c₂,c₃,c₈,c₁₂₈]
  have nDB : D₂ B ≠ 0 := by
    dsimp only [B]
    rw [D₂.leibniz_div_const _ _ (show D₂ 4=0 from D₂.map_natCast 4),D₂.leibniz]
    have dz₂ : D₂ Z=0 := by simp [Z,z,d,x,y,cx₁,cy₁]
    have dr : D₂ r=2*Y := by simp [r,x,X,Y,dx₂,cx₁]
    simp [dz₂,dr,smul_eq_mul,nY,nZ,Z]
  have trB := Wave16.M93.Native.transcendental_of_deriv D₂ (u:=B) nDB
  let A := D₁-(D₁ B/D₂ B) • D₂
  have ab : A B=0 := by change D₁ B-D₁ B/D₂ B*D₂ B=0; rw [div_mul_cancel₀ _ nDB,sub_self]
  have aT : A T ≠ 0 := by change D₁ T-D₁ B/D₂ B*D₂ T≠0; rw [hzT,mul_zero,sub_zero]; exact nDT
  have trTB := Wave16.M93.Native.transcendental_of_deriv (fixParameter A B ab) (u:=T) aT
  have small : v 2 < 1 := by change ‖(2:Q₂)‖ < 1; rw [show ‖(2:Q₂)‖=(2:ℝ)⁻¹ from Padic.norm_p]; norm_num
  obtain ⟨O,_,av,_,_,_,HB,HT,nav⟩ := two_gauss v Padic.nonarchimedean B T trB trTB small (by norm_num)
  let w := O.valuation.comap (algebraMap F (AlgebraicClosure F))
  obtain ⟨ρ,hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure F) (by decide : 0<16)
  let g := O.valuation ρ
  have v2 : w 2=g^16 := by
    change O.valuation (algebraMap F (AlgebraicClosure F) 2)=_
    rw [map_ofNat,← hρ,map_pow]
  have gp : 0<g := O.valuation.pos_iff.mpr (by rintro rfl; norm_num at hρ)
  have gl : g<1 := by
    by_contra! bad
    have eq := (gauss_constants w HB 1 2).mp (by rw [map_one,map_one,map_ofNat,v2]; exact one_le_pow_of_one_le' bad 16)
    exact small.not_ge (by simpa using eq)
  have lt {i j : ℕ} (e : i<j) := pow_lt_pow_right_of_lt_one₀ gp gl e
  have natpow (i : ℕ) : w ((2:F)^i)=g^(16*i) := by rw [map_pow,v2,← pow_mul]
  have v3 : w 3=1 := by
    rw [show (3:F)=1+2 by norm_num,w.map_add_eq_of_lt_left (by rw [v2,map_one]; exact pow_lt_one₀ gp.le gl (by decide)),map_one]
  have v4 : w 4=g^32 := by rw [show (4:F)=2^2 by norm_num]; exact natpow 2
  have v8 : w 8=g^48 := by rw [show (8:F)=2^3 by norm_num]; exact natpow 3
  have v128 : w 128=g^112 := by rw [show (128:F)=2^7 by norm_num]; exact natpow 7
  have vH : w H=g^28 := by
    have e := gauss_unit w HT
    change w (H^4/128)=1 at e
    rw [map_div₀,map_pow,v128,div_eq_one_iff_eq (pow_ne_zero _ gp.ne')] at e
    exact (pow_left_inj₀ zero_le zero_le (by decide : 4≠0)).mp (e.trans (pow_mul g 28 4))
  have vd : w (d x)=g^8 := by
    have eq : (d x)^2+(-8/3)*d x=(H-2)/3 := by dsimp [H,h]; ring
    apply quadratic_weight w _ _ _ _ (pow_pos gp 8) eq
    · rw [map_div₀,w.map_neg,v8,v3,div_one]; exact lt (by decide)
    · rw [map_div₀,sub_eq_add_neg,w.map_add_eq_of_lt_right (by rw [w.map_neg,vH,v2]; exact lt (by decide)),
        w.map_neg,v2,v3,div_one,← pow_mul]
  have vZ : w Z=g^18 := by
    have eq : Z^2+2*d x*Z=d x*(H-4*d x+4)/3 := by
      dsimp [H,h,Z,z,d,x,y]; linear_combination curve₁
    apply quadratic_weight w _ _ _ _ (pow_pos gp 18) eq
    · rw [map_mul,v2,vd,← pow_add]; exact lt (by decide)
    · have e : w (H-4*d x)=g^28 := (w.map_sub_eq_of_lt_left (by rw [map_mul,v4,vd,vH,← pow_add]; exact lt (by decide))).trans vH
      rw [map_div₀,map_mul,vd,w.map_add_eq_of_lt_left (by rw [v4,e]; exact lt (by decide)),e,v3,div_one,← pow_add,← pow_mul]
  have vy : w y=g^8 := by
    rw [show y=d x+Z by simp [Z,z],w.map_add_eq_of_lt_left (by rw [vZ,vd]; exact lt (by decide)),vd]
  have vr : w r=g^14 := by
    have e := gauss_unit w HB
    change w (r*Z/4)=1 at e
    rw [map_div₀,map_mul,v4,vZ,div_eq_one_iff_eq (pow_ne_zero _ gp.ne')] at e
    exact mul_right_cancel₀ (pow_ne_zero _ gp.ne') (e.trans (pow_add g 14 18))
  have vj : w (j x y)=g^28 := by
    change w (H-2*Z)=_
    rw [w.map_sub_eq_of_lt_left (by rw [map_mul,v2,vZ,vH,← pow_add]; exact lt (by decide)),vH]
  have vl : w (l x)=g^8 := by
    unfold l
    rw [w.map_sub_eq_of_lt_left (by rw [map_mul,v3,one_mul,vd,v4]; exact lt (by decide)),map_mul,v3,one_mul,vd]
  have vyr : w (y+r)=g^8 := by rw [w.map_add_eq_of_lt_left (by rw [vr,vy]; exact lt (by decide)),vy]
  have vS : w S=g^18 := by
    have eq : S^2+2*(y+r)*S=j x y*r+l x*r^2+r^3 := by
      dsimp [S,Z,r,z,j,h,l,d,x,y,X,Y]; linear_combination curve₂-curve₁
    apply quadratic_weight w _ _ _ _ (pow_pos gp 18) eq
    · rw [map_mul,v2,vyr,← pow_add]; exact lt (by decide)
    · have jv : w (j x y*r)=g^42 := by rw [map_mul,vj,vr,← pow_add]
      have lv : w (l x*r^2)=g^36 := by rw [map_mul,map_pow,vl,vr,← pow_mul,← pow_add]
      have e : w (j x y*r+l x*r^2)=g^36 := (w.map_add_eq_of_lt_right (jv.trans_lt ((lt (by decide)).trans_eq lv.symm))).trans lv
      rw [w.map_add_eq_of_lt_left (by rw [map_pow,vr,← pow_mul,e]; exact lt (by decide)),e,← pow_mul]
  have vY : w Y=g^8 := by
    have eq : Y=y+r+S := by dsimp [r,S,Z,z,d]; ring
    rw [eq,w.map_add_eq_of_lt_left (by rw [vS,vyr]; exact lt (by decide)),vyr]
  have vk : w k=g^4 := by
    change w (S/r)=_; rw [map_div₀,vS,vr,div_eq_iff (pow_ne_zero _ gp.ne'),← pow_add]
  have vb : w ((j x y-2*y*k)/r) ≤ g^14 := by
    rw [map_div₀,vr,div_le_iff₀ (pow_pos gp _),← pow_add]
    apply (w.map_sub ..).trans
    rw [vj,map_mul,map_mul,v2,vy,vk,← pow_add,← pow_add]; exact max_le le_rfl le_rfl
  have base (c : Q₂) : w (algebraMap Q₂ F c) ≤ 1 ↔ v c ≤ 1 := by
    simpa only [map_one] using gauss_constants w HB c 1
  refine ⟨O,g,gp,gl,v2,base,vH,vd,vZ,vy,vY,vr,vk,vb,?_,av,nav,HB,HT,(A T)⁻¹ • fixParameter A B ab,inv_mul_cancel₀ aT⟩
  have dz₂ : D₂ Z=0 := by simp [Z,z,d,x,y,cx₁,cy₁]
  have dr : D₂ r=2*Y := by simp [r,x,X,Y,dx₂,cx₁]
  change w (jac D₁ D₂ Z r/(Z*r))=_
  rw [jac,dz₂,zero_mul,sub_zero,dz,dr,map_div₀,map_mul,map_mul,map_mul,vj,v2,vY,vZ,vr,
    ← pow_add,← pow_add,← pow_add,div_eq_iff (pow_ne_zero _ gp.ne'),← pow_add]

theorem critical_pair_field (D₁ D₂ : Derivation Q₂ F F) (x₁ y₁ x₂ y₂ : F)
    (tr₁ : Transcendental Q₂ x₁) (tr₂ : Transcendental Q₂ x₂)
    (curve₁ : y₁^2=x₁^3-x₁) (curve₂ : y₂^2=x₂^3-x₂)
    (dx₁ : D₁ x₁=2*y₁) (dy₁ : D₁ y₁=3*x₁^2-1)
    (dx₂ : D₂ x₂=2*y₂) (cx₁ : D₂ x₁=0) (cy₁ : D₂ y₁=0) :
    let r := x₂-x₁
    let k := (z x₂ y₂-z x₁ y₁)/r
    let b := (j x₁ y₁-2*y₁*k)/r
    ∃ (O : ValuationSubring (AlgebraicClosure F)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap F (AlgebraicClosure F))
      0 < g ∧ g < 1 ∧ w 2=g^16 ∧ (∀ c : Q₂, w (algebraMap Q₂ F c)≤1 ↔ ‖c‖≤1) ∧
      w (h x₁)=g^28 ∧ w (d x₁)=g^8 ∧ w (z x₁ y₁)=g^18 ∧
      w y₁=g^8 ∧ w y₂=g^8 ∧ w r=g^14 ∧ w k=g^4 ∧
      w b ≤ g^14 ∧ w (jac D₁ D₂ (z x₁ y₁) r / (z x₁ y₁*r))=g^20 := by
  obtain ⟨O,g,gp,gl,v2,base,H,d₁,z₁,y₁',y₂',vr,vk,vb,det,_⟩ :=
    critical_pair_chart D₁ D₂ x₁ y₁ x₂ y₂ tr₁ tr₂ curve₁ curve₂ dx₁ dy₁ dx₂ cx₁ cy₁
  exact ⟨O,g,gp,gl,v2,base,H,d₁,z₁,y₁',y₂',vr,vk,vb,det⟩

theorem critical_pair (P : Square F) :
    let r := P.x₂-P.x₁
    let k := (z P.x₂ P.y₂-z P.x₁ P.y₁)/r
    let b := (j P.x₁ P.y₁-2*P.y₁*k)/r
    ∃ (O : ValuationSubring (AlgebraicClosure F)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap F (AlgebraicClosure F))
      0 < g ∧ g < 1 ∧ w 2=g^16 ∧ (∀ c : Q₂, w (algebraMap Q₂ F c)≤1 ↔ ‖c‖≤1) ∧
      w (h P.x₁)=g^28 ∧ w (d P.x₁)=g^8 ∧ w (z P.x₁ P.y₁)=g^18 ∧
      w P.y₁=g^8 ∧ w P.y₂=g^8 ∧ w r=g^14 ∧ w k=g^4 ∧
      w b ≤ g^14 ∧ w (jac P.D₁ P.D₂ (z P.x₁ P.y₁) r / (z P.x₁ P.y₁*r))=g^20 :=
  critical_pair_field P.D₁ P.D₂ P.x₁ P.y₁ P.x₂ P.y₂ P.tr₁ P.tr₂ P.curve₁ P.curve₂
    P.dx₁ P.dy₁ P.dx₂ P.cx₁ P.cy₁

end Wave17.M95.E1
end

/-! ## A primitive Gauss prolongation in arbitrary rank -/

noncomputable section
namespace Wave17.M95.E1
open Polynomial
open scoped Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- An independent unit Gauss parameter over a valuation ring of any rank.
The primitive-polynomial condition also records noncancellation in its residue. -/
theorem gauss_prolongation (V : ValuationSubring K) (u : F) (tr : Transcendental K u) :
    ∃ W : ValuationSubring F, W.comap (algebraMap K F)=V ∧
      ∀ p : V[X], p.map (IsLocalRing.residue V) ≠ 0 →
        W.valuation (aeval u (p.map V.subtype))=1 := by
  let f := (aeval u).toRingHom.comp (mapRingHom V.subtype)
  let I := RingHom.ker (mapRingHom (IsLocalRing.residue V))
  have : I.IsPrime := RingHom.ker_isPrime _
  have inj : Function.Injective f := (transcendental_iff_injective.mp tr).comp
    (Polynomial.map_injective _ (fun _ _ h => Subtype.ext h))
  let g : Localization.AtPrime I →+* F := IsLocalization.lift (M:=I.primeCompl) (g:=f) (fun p => isUnit_iff_ne_zero.mpr
    (fun eq => p.property (by rw [show (p:V[X])=0 from inj (eq.trans (map_zero f).symm)]; exact I.zero_mem)))
  obtain ⟨W,mem,loc⟩ := IsLocalRing.exists_factor_valuationRing (R:=Localization.AtPrime I) g
  let l := g.codRestrict W.toSubring mem
  have localMap : IsLocalHom l := loc
  have integral (p : V[X]) : f p ∈ W := by
    have e : g (algebraMap V[X] (Localization.AtPrime I) p)=f p := IsLocalization.lift_eq _ p
    exact e ▸ mem _
  have unit (p : V[X]) : W.valuation (f p)=1 ↔ p.map (IsLocalRing.residue V)≠0 := by
    let v := algebraMap V[X] (Localization.AtPrime I) p
    have eq : f p=(l v:F) := (IsLocalization.lift_eq _ p).symm
    rw [eq,← W.valuation_eq_one_iff, isUnit_map_iff l v,IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime I) I]
    rfl
  refine ⟨W,?_,fun p hp => (unit p).mpr hp⟩
  ext a
  change algebraMap K F a ∈ W ↔ a ∈ V
  constructor
  · intro ha
    by_contra hn
    have inv := (V.mem_or_inv_mem a).resolve_left hn
    let b : V := ⟨a⁻¹,inv⟩
    have an : a≠0 := by rintro rfl; exact hn V.zero_mem
    have one : W.valuation (algebraMap K F (b:K))=1 := by
      apply le_antisymm ((W.valuation_le_one_iff _).mpr (by simpa [f,b] using integral (C b)))
      change 1 ≤ W.valuation (algebraMap K F a⁻¹)
      rw [map_inv₀,map_inv₀,one_le_inv₀ (W.valuation.pos_iff.mpr ((_root_.map_ne_zero _).mpr an))]
      exact (W.valuation_le_one_iff _).mpr ha
    have red := (unit (C b)).mp (by simpa [f] using one)
    have hu : IsUnit b := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by simpa using red)
    obtain ⟨v,hv⟩ := hu
    have ev : ((v:V):K)=a⁻¹ := congrArg ((↑) : V → K) hv
    have back : (((v⁻¹:Vˣ):V):K)=a := by
      have e : ((v:V):K)*(((v⁻¹:Vˣ):V):K)=1 := congrArg ((↑) : V → K) v.mul_inv
      rw [ev] at e
      exact ((inv_mul_eq_one₀ an).mp e).symm
    exact hn (back ▸ ((v⁻¹:Vˣ):V).property)
  · intro ha
    let b : V := ⟨a,ha⟩
    simpa [f,b] using integral (C b)

end Wave17.M95.E1
end

/-! ## A primitive Gauss extension and its diagonal contribution -/

noncomputable section
namespace Wave17.M95.E1
open Polynomial Wave16.M93.ValuedChart
open scoped Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def positivePower {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (e : ℕ) (he : 0<e) : Valuation F Γ where
  toFun x := v x^e
  map_zero' := by simp [he.ne']
  map_one' := by simp
  map_mul' _ _ := by simp [mul_pow]
  map_add_le_max' x y := (pow_le_pow_left' (v.map_add x y) e).trans_eq
    ((show Monotone (fun a : Γ => a^e) from fun _ _ h => pow_le_pow_left' h e).map_max ..)

/-- At the critical pair or any later stage, adjoining a fresh abscissa and
a root of the actual secant equation realizes the next 7/16 diagonal gain.
The new place extends the specified old place exactly, so the construction
can be repeated even after the value 21/16 already occurs in the old field. -/
theorem critical_prolongation_primitive (V : ValuationSubring K) (e : ℕ) (he : 0<e) (ρ r m y : K) (B : V)
    (gpos : 0 < V.valuation ρ) (gsmall : V.valuation ρ < 1)
    (two : V.valuation 2^e=(V.valuation ρ)^16)
    (vr : V.valuation r^e=(V.valuation ρ)^14) (vy : V.valuation y^e=(V.valuation ρ)^8)
    (vm : V.valuation m ≤ 1) (U Z : F) (tr : Transcendental K U)
    (curve : let R := algebraMap K F r*U
      Z^2+2*(algebraMap K F y+algebraMap K F m*R)*Z =
        R*(R-algebraMap K F r)*(R-algebraMap K F (r*(B:K)))) :
    ∃ W : ValuationSubring F, W.comap (algebraMap K F)=V ∧
      (∀ p : V[X], p.map (IsLocalRing.residue V)≠0 → W.valuation (aeval U (p.map V.subtype))=1) ∧
      let g := W.valuation (algebraMap K F ρ)
      let R := algebraMap K F r*U
      let b := algebraMap K F (r*(B:K))
      let Q := 3*R^2-2*(algebraMap K F r+b)*R+algebraMap K F r*b-2*algebraMap K F m*Z
      W.valuation 2^e=g^16 ∧ W.valuation R^e=g^14 ∧ W.valuation Z^e=g^21 ∧
        W.valuation Q^e=g^28 ∧ W.valuation (Q/Z)^e=g^7 := by
  obtain ⟨W,extV,primitive⟩ := gauss_prolongation V U tr
  let w := positivePower W.valuation e he
  let φ := algebraMap K F
  let g := W.valuation (φ ρ)
  have equiv : V.valuation.IsEquiv (W.valuation.comap φ) := Valuation.isEquiv_of_val_le_one (fun a => by
    change V.valuation a≤1 ↔ W.valuation (algebraMap K F a)≤1
    rw [V.valuation_le_one_iff,W.valuation_le_one_iff,← extV]; rfl)
  have trans (a b : K) (h : V.valuation a=V.valuation b) : W.valuation (φ a)=W.valuation (φ b) :=
    le_antisymm ((equiv a b).mp h.le) ((equiv b a).mp h.ge)
  have gp : 0<g := W.valuation.pos_iff.mpr ((_root_.map_ne_zero _).mpr (V.valuation.pos_iff.mp gpos))
  have gl : g<1 := by
    apply lt_of_not_ge
    intro bad
    exact gsmall.not_ge (by simpa using (equiv 1 ρ).mpr (by simpa only [Valuation.comap_apply,map_one] using bad))
  have eqpow (a : K) (n : ℕ) (h : V.valuation a^e=V.valuation ρ^n) : w (φ a)=g^n := by
    have same : V.valuation (a^e)=V.valuation (ρ^n) := by rw [map_pow,map_pow,h]
    change W.valuation (φ a)^e=W.valuation (φ ρ)^n
    simpa only [map_pow] using trans (a^e) (ρ^n) same
  have w2 : w 2=g^16 := by simpa only [map_ofNat] using eqpow 2 16 two
  have wr := eqpow r 14 vr
  have wy := eqpow y 8 vy
  have wm : w (φ m)≤1 := by
    have h : W.valuation (φ m)≤1 := by simpa only [Valuation.comap_apply,map_one] using (equiv m 1).mp (by simpa only [map_one] using vm)
    exact pow_le_one₀ zero_le h
  have prim (p : V[X]) (h : p.map (IsLocalRing.residue V)≠0) : w (aeval U (p.map V.subtype))=1 := by
    change W.valuation _^e=1
    rw [primitive p h,one_pow]
  have u1 : w U=1 := by simpa using prim (X : V[X]) (by simp)
  let R := φ r * U
  let b := φ (r*(B:K))
  let P : V[X] := X*(X-1)*(X-C B)
  have pv : w (U*(U-1)*(U-φ (B:K)))=1 := by
    have hp : (P.map (IsLocalRing.residue V)).Monic := by simp [P]; monicity!
    simpa [P,φ] using prim P hp.ne_zero
  have vR : w R=g^14 := by simp [R,wr,u1]
  have vP : w (R*(R-φ r)*(R-b))=g^42 := by
    have e : R*(R-φ r)*(R-b)=(φ r)^3*(U*(U-1)*(U-φ (B:K))) := by dsimp [R,b]; rw [map_mul]; ring
    rw [e,map_mul,map_pow,pv,wr,mul_one,← pow_mul]
  have lin : w (2*(φ y+φ m*R)) ≤ g^24 := by
    rw [map_mul,w2,show (24:ℕ)=16+8 by decide,pow_add]
    apply mul_le_mul_right
    apply (w.map_add ..).trans
    rw [wy,map_mul,vR]
    exact max_le le_rfl ((mul_le_of_le_one_left zero_le wm).trans (pow_le_pow_of_le_one zero_le gl.le (by decide)))
  have vZ : w Z=g^21 := by
    apply quadratic_weight w _ _ Z _ (pow_pos gp 21) curve
    · exact lin.trans_lt (pow_lt_pow_right_of_lt_one₀ gp gl (by decide))
    · exact vP.trans (pow_mul g 21 2)
  have red3 : IsLocalRing.residue V (3:V) ≠ 0 := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    apply (V.valuation_eq_one_iff _).mpr
    change V.valuation (3:K)=1
    have small : V.valuation 2<1 := by
      by_contra! H
      exact (pow_lt_one₀ gpos.le gsmall (by decide : 16≠0)).not_ge (two ▸ one_le_pow_of_one_le' H e)
    rw [show (3:K)=1+2 by norm_num,V.valuation.map_add_eq_of_lt_left (by simpa using small),map_one]
  let p : V[X] := C 3*X^2-C (2*(1+B))*X+C B
  have nz : p.map (IsLocalRing.residue V)≠0 := by
    intro hz
    have c := congrArg (fun t : (IsLocalRing.ResidueField V)[X] => t.coeff 2) hz
    simp [p,coeff_C_mul,coeff_X_pow,coeff_one] at c
    exact c ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp red3)
  have full : w (3*U^2-2*(1+φ (B:K))*U+φ (B:K))=1 := by
    simpa [p,φ,map_ofNat] using prim p nz
  let q₀ := 3*R^2-2*(φ r+b)*R+φ r*b
  have vq : w q₀=g^28 := by
    have e : q₀=(φ r)^2*(3*U^2-2*(1+φ (B:K))*U+φ (B:K)) := by dsimp [q₀,R,b]; rw [map_mul]; ring
    rw [e,map_mul,map_pow,full,wr,mul_one,← pow_mul]
  have pert : w (2*φ m*Z)<w q₀ := by
    rw [map_mul,map_mul,w2,vZ,vq]
    calc
      _ ≤ g^16*g^21 := mul_le_mul_left (mul_le_of_le_one_right' wm) _
      _ = g^37 := (pow_add g 16 21).symm
      _ < _ := pow_lt_pow_right_of_lt_one₀ gp gl (by decide)
  have vq' : w (q₀-2*φ m*Z)=g^28 := (w.map_sub_eq_of_lt_left pert).trans vq
  have logQ : w ((q₀-2*φ m*Z)/Z)=g^7 := by
    rw [map_div₀,vq',vZ,div_eq_iff (pow_ne_zero _ gp.ne'),← pow_add]
  exact ⟨W,extV,primitive,w2,vR,vZ,vq',logQ⟩

end Wave17.M95.E1
end

/-! ## Coefficient bounds on a primitive Gauss field -/

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Polynomial Wave16.M93.ValuedChart Wave17.M94.Surface
open scoped Polynomial IntermediateField
variable {K F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

/-- A primitive residue polynomial at an independent Gauss parameter has value one. -/
def PrimitiveGauss (w : Valuation F Γ) (u : F) : Prop :=
  let V := (w.comap (algebraMap K F)).valuationSubring
  ∀ p : V[X], p.map (IsLocalRing.residue V) ≠ 0 → w (aeval u (p.map V.subtype))=1

private theorem primitive_unit (w : Valuation F Γ) (u : F) (h : PrimitiveGauss (K:=K) w u) : w u=1 := by
  simpa using h X (by simp)

private theorem primitive_coeff (w : Valuation F Γ) (u : F) (h : PrimitiveGauss (K:=K) w u)
    (p : K[X]) (i : ℕ) : w (algebraMap K F (p.coeff i)) ≤ w (aeval u p) := by
  classical
  by_cases hp : p=0
  · simp [hp]
  let V := (w.comap (algebraMap K F)).valuationSubring
  obtain ⟨j,hj,maxj⟩ := Finset.exists_max_image p.support
    (fun k => w (algebraMap K F (p.coeff k))) (Polynomial.support_nonempty.mpr hp)
  let c := p.coeff j
  have cn : c≠0 := Polynomial.mem_support_iff.mp hj
  have cp := w.pos_iff.mpr ((_root_.map_ne_zero (algebraMap K F)).mpr cn)
  have lower (k : ℕ) : w (algebraMap K F (p.coeff k)) ≤ w (algebraMap K F c) := by
    by_cases hk : k ∈ p.support
    · exact maxj _ hk
    · simp [notMem_support_iff.mp hk]
  let q := C c⁻¹ * p
  have lift : q ∈ lifts V.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro k
    refine ⟨⟨q.coeff k,?_⟩,rfl⟩
    change w (algebraMap K F (q.coeff k))≤1
    rw [show q.coeff k=c⁻¹*p.coeff k from coeff_C_mul ..,map_mul,map_inv₀,map_mul,map_inv₀,
      inv_mul_le_one₀ cp]
    exact lower k
  obtain ⟨a,ha⟩ := (lifts_iff_set_range _).mp lift
  have ax : a.coeff j=1 := by
    apply Subtype.ext
    have eq := congrArg (fun f:K[X] => f.coeff j) ha
    change (a.coeff j:K)=1
    change (a.map V.subtype).coeff j=q.coeff j at eq
    rw [coeff_map,show q.coeff j=c⁻¹*c from coeff_C_mul ..,inv_mul_cancel₀ cn] at eq
    exact eq
  have nz : a.map (IsLocalRing.residue V)≠0 := by
    intro e
    have eq := congrArg (fun f => Polynomial.coeff f j) e
    simp [coeff_map,ax] at eq
  have eq := h a nz
  rw [ha,show aeval u q=(algebraMap K F c)⁻¹*aeval u p by simp [q],map_mul,map_inv₀,
    inv_mul_eq_one₀ cp.ne'] at eq
  exact (lower i).trans_eq eq

/-- Arbitrary ambient derivations may differentiate the coefficients. The
coefficient and parameter estimates propagate to the entire rational field. -/
theorem primitive_gauss_bound {k : Type} [Field k] [Algebra k F] (w : Valuation F Γ)
    (u : F) (h : PrimitiveGauss (K:=K) w u) (A : Derivation k F F) (s : Γ)
    (base : ∀ a : K, bounded w A s (algebraMap K F a)) (du : bounded w A s u) :
    ∀ f ∈ (K⟮u⟯).toSubfield, bounded w A s f := by
  classical
  have unit := primitive_unit w u h
  have poly (p : K[X]) : bounded w A s (aeval u p) := by
    let m (i : ℕ) := algebraMap K F (p.coeff i)*u^i
    have term (i : ℕ) : w (m i)≤w (aeval u p) := by
      change w (_*u^i)≤_
      simpa only [map_mul,map_pow,unit,one_pow,mul_one] using
        (show w (algebraMap K F (p.coeff i))≤w (aeval u p) from primitive_coeff w u h p i)
    have bh (i : ℕ) := bounded_mul w A s (base (p.coeff i)) (bounded_pow w A s du i)
    have e : aeval u p=∑ i∈p.support,m i := by
      rw [aeval_eq_sum_range]; simp only [Algebra.smul_def]
      exact (Polynomial.sum_over_range p (f:=fun i a => algebraMap K F a*u^i) (by simp)).symm
    unfold bounded
    conv_lhs => rw [e,map_sum]
    induction p.support using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi]
      exact (w.map_add ..).trans (max_le ((bh i).trans (mul_le_mul_right (term i) s)) ih)
  intro f hf
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K f).mp hf
  exact bounded_div w A s (poly p) (poly q)

private theorem primitive_difference (w : Valuation F Γ) (t : F) (H : PrimitiveGauss (K:=K) w t)
    (b : K) (hb : w (algebraMap K F b) ≤ 1) : w (t-algebraMap K F b) = 1 := by
  have h := primitive_coeff w t H (X-C b) 1
  have ch : (X-C b : K[X]).coeff 1 = 1 := by simp
  rw [ch,map_one,map_one,map_sub,aeval_X,aeval_C] at h
  exact le_antisymm ((w.map_sub ..).trans (max_le (primitive_unit w t H).le hb)) h

/-- In the independent Gauss variable U the right side is r³ U(U−1)(U−b).
Its normalized derivative has the same norm, even at ties of the constant coefficient. -/
private theorem primitive_cubic (w : Valuation F Γ) (U : F) (H : PrimitiveGauss (K:=K) w U)
    (r b : K) (hb : w (algebraMap K F b) ≤ 1) (two : w 2 < 1)
    (T : Derivation K F F) (dU : T U=1) :
    let P := (algebraMap K F r)^3 * (U*(U-1)*(U-algebraMap K F b))
    w P = w (algebraMap K F r)^3 ∧ w (T P) = w P := by
  have u := primitive_unit w U H
  have d1 := primitive_difference w U H 1 (by simp)
  rw [map_one] at d1
  have d2 := primitive_difference w U H b hb
  let B := algebraMap K F b
  have d : T (U*(U-1)*(U-B)) = 3*U^2-2*(1+B)*U+B := by
    simp [B,Derivation.leibniz,smul_eq_mul,dU,Derivation.map_algebraMap];ring
  have three : w 3 = 1 := by
    rw [show (3:F)=1+2 by norm_num,w.map_add_eq_of_lt_left (by simpa using two),map_one]
  let q : K[X] := C 3*X^2 - C (2*(1+b))*X + C b
  have qc : q.coeff 2 = 3 := by simp [q,coeff_C_mul,coeff_X_pow,coeff_one]
  have lo := primitive_coeff w U H q 2
  rw [qc,map_ofNat,three] at lo
  have eq : aeval U q = 3*U^2-2*(1+B)*U+B := by simp [q,B,map_ofNat]
  rw [eq] at lo
  have hi : w (3*U^2-2*(1+B)*U+B) ≤ 1 := by
    apply (w.map_add ..).trans; apply max_le _ hb
    apply (w.map_sub ..).trans; apply max_le
    · simp [map_mul,map_pow,u,three]
    · rw [map_mul,map_mul,u,mul_one]
      exact mul_le_one' two.le ((w.map_add ..).trans (max_le (map_one w).le hb))
  dsimp only
  have val : w (U*(U-1)*(U-B)) = 1 := by simp only [map_mul,u,d1,d2,B,one_mul]
  have const : T ((algebraMap K F r)^3) = 0 := by rw [← map_pow,T.map_algebraMap]
  change w ((algebraMap K F r)^3*(U*(U-1)*(U-B))) = _ ∧ _ = _
  constructor
  · rw [map_mul,map_pow,val,mul_one]
  · rw [T.leibniz,const,smul_zero,add_zero,smul_eq_mul,d]
    rw [map_mul,le_antisymm hi lo,map_mul,val]


/-- A Gauss abscissa and the actual secant quadratic propagate a logarithmic
derivative bound to every rational function in both generators. -/
theorem secant_field_bound {k : Type} [Field k] [Algebra k F] (w : Valuation F Γ)
    (U Z c : F) (gauss : PrimitiveGauss (K:=K) w U) (r b : K)
    (hb : w (algebraMap K F b)≤1) (two : w 2<1)
    (T : Derivation K F F) (dU : T U=1) (memc : c ∈ K⟮U⟯)
    (rel : Z^2+c*Z=(algebraMap K F r)^3*(U*(U-1)*(U-algebraMap K F b)))
    (lin : w c^2 < w (algebraMap K F r)^3)
    (A : Derivation k F F) (s : Γ) (base : ∀ a : K, bounded w A s (algebraMap K F a))
    (au : bounded w A s U) (az : bounded w A s Z) :
    ∀ f ∈ ((K⟮U⟯).toSubfield⟮Z⟯).toSubfield, bounded w A s f := by
  let S := (K⟮U⟯).toSubfield
  let B := (algebraMap K F r)^3*(U*(U-1)*(U-algebraMap K F b))
  have cubic := primitive_cubic w U gauss r b hb two T dU
  have small : w c^2<w B := lin.trans_eq cubic.1.symm
  have lt : w c < w Z := by
    by_contra! le
    have h := w.map_add (Z^2) (c*Z)
    rw [show w (Z^2)=w Z^2 from map_pow ..,show w (c*Z)=w c*w Z from map_mul ..,rel] at h
    exact small.not_ge (h.trans (max_le (pow_le_pow_left' le 2) (by rw [pow_two]; exact mul_le_mul_right le _)))
  have linZ : w (c*Z) < w (Z^2) := by
    rw [map_mul,map_pow,pow_two]
    exact (mul_lt_mul_iff_left₀ (zero_le.trans_lt lt)).mpr lt
  have full : w B=w (Z^2) := (congrArg w rel.symm).trans (w.map_add_eq_of_lt_left linZ)
  have mu : U∈K⟮U⟯ := IntermediateField.mem_adjoin_simple_self K U
  have mb : B∈S := mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    (mul_mem (mul_mem mu (sub_mem mu (one_mem _))) (sub_mem mu (IntermediateField.algebraMap_mem _ _)))
  have tbase := primitive_gauss_bound w U gauss T 1 (fun a => by simp [bounded,T.map_algebraMap])
    (by simp [bounded,dU,primitive_unit w U gauss])
  apply quadratic_row_gain w A S ⟨c,memc⟩ ⟨-B,S.neg_mem mb⟩ Z (by change Z^2+c*Z+ -B=0; rw [rel]; exact add_neg_cancel B)
    s (primitive_gauss_bound w U gauss A s base au) az
  exact secant_orthogonal w T S B c Z (by simpa only [bounded,one_mul] using tbase)
    mb rel full.symm (linZ.trans_eq full.symm) cubic.2 two

end Wave17.M95.E1
end

/-! ## A bound for every rational function on the secant extension -/

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.ValuedChart Wave17.M94 Polynomial
open scoped Polynomial IntermediateField
variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The fresh partial has gain at least 7/16 on the entire secant function
field. The same place realizes equality on Z. Arbitrary derivatives on the
old field can also be prolonged whenever they meet the two generator bounds. -/
theorem critical_field_prolongation_data (V : ValuationSubring K) (ρ r m y : K) (B : V)
    (e : ℕ) (he : 0<e) (gpos : 0<V.valuation ρ) (gsmall : V.valuation ρ<1)
    (two : V.valuation 2^e=V.valuation ρ^16) (vr : V.valuation r^e=V.valuation ρ^14)
    (vy : V.valuation y^e=V.valuation ρ^8) (vm : V.valuation m≤1)
    (U Z : F) (D : Derivation K F F) (tr : Transcendental K U)
    (curve : let R := algebraMap K F r*U
      Z^2+2*(algebraMap K F y+algebraMap K F m*R)*Z=R*(R-algebraMap K F r)*(R-algebraMap K F (r*(B:K))))
    (dr : let R := algebraMap K F r*U
      D R=2*(algebraMap K F y+algebraMap K F m*R+Z))
    (dz : let R := algebraMap K F r*U
      let b := algebraMap K F (r*(B:K))
      D Z=3*R^2-2*(algebraMap K F r+b)*R+algebraMap K F r*b-2*algebraMap K F m*Z) :
    ∃ W : ValuationSubring F, W.comap (algebraMap K F)=V ∧
      let g := W.valuation (algebraMap K F ρ)
      let w := positivePower W.valuation e he
      let S := ((K⟮U⟯).toSubfield⟮Z⟯).toSubfield
      (w (algebraMap K F r * U)=g^14 ∧ w Z=g^21 ∧ w (D Z)=g^28) ∧
      w (D Z/Z)=g^7 ∧ (∀ f∈S, w (D f/f)≤g^7) ∧
      ∀ (k : Type) [Field k] [Algebra k F] (A : Derivation k F F) (rate : W.ValueGroup),
        (∀ a : K, bounded w A rate (algebraMap K F a)) →
        bounded w A rate U → bounded w A rate Z → ∀ f∈S, bounded w A rate f := by
  obtain ⟨W,extV,prim,w2,_,zv,qv,diag⟩ := critical_prolongation_primitive V e he ρ r m y B gpos gsmall two vr vy vm U Z tr curve
  let w := positivePower W.valuation e he
  let φ := algebraMap K F
  let g := W.valuation (φ ρ)
  let R := φ r*U
  let c := 2*(φ y+φ m*R)
  let S := K⟮U⟯
  have eqV : (w.comap φ).valuationSubring=V := by
    ext a
    change W.valuation (φ a)^e≤1 ↔ a ∈ V
    rw [pow_le_one_iff_of_nonneg zero_le he.ne',W.valuation_le_one_iff,← extV]
    rfl
  have H : PrimitiveGauss (K:=K) w U := by
    dsimp only [PrimitiveGauss]
    rw [eqV]
    intro p hp
    change W.valuation _^e=1
    rw [prim p hp,one_pow]
  have equiv : V.valuation.IsEquiv (W.valuation.comap φ) := Valuation.isEquiv_of_val_le_one (fun a => by
    change V.valuation a≤1 ↔ W.valuation (φ a)≤1
    rw [V.valuation_le_one_iff,W.valuation_le_one_iff,←extV]; rfl)
  have carry (a : K) (i : ℕ) (h : V.valuation a^e=V.valuation ρ^i) : w (φ a)=g^i := by
    rw [←map_pow,←map_pow] at h
    have eq := le_antisymm ((equiv _ _).mp h.le) ((equiv _ _).mp h.ge)
    change W.valuation (φ a)^e=W.valuation (φ ρ)^i
    simpa only [Valuation.comap_apply,map_pow] using eq
  have integr (a : K) (ha : a∈V) : w (φ a)≤1 := by
    have bound : W.valuation (φ a)≤1 := (W.valuation_le_one_iff _).mpr (by change a∈W.comap φ; rw [extV]; exact ha)
    exact pow_le_one₀ zero_le bound
  have gp : 0<g := W.valuation.pos_iff.mpr ((_root_.map_ne_zero φ).mpr (V.valuation.pos_iff.mp gpos))
  have gl : g<1 := by
    apply lt_of_not_ge; intro h
    exact gsmall.not_ge (by simpa using (equiv 1 ρ).mpr (by simpa only [Valuation.comap_apply,map_one] using h))
  have wz : w Z=g^21 := zv
  have wd : w (D Z)=g^28 := by rw [dz]; exact qv
  have w₂ : w 2=g^16 := w2
  have wr := carry r 14 vr
  have wy := carry y 8 vy
  have wu : w U=1 := by simpa using H X (by simp)
  have vR : w R=g^14 := by simp [R,wr,wu]
  have mr : w (φ m*R)≤g^14 := by rw [map_mul,vR]; exact mul_le_of_le_one_left zero_le (integr m ((V.valuation_le_one_iff _).mp vm))
  have high {i j : ℕ} (h:i<j) := pow_lt_pow_right_of_lt_one₀ gp gl h
  have yR : w (φ y+φ m*R)=g^8 :=
    (w.map_add_eq_of_lt_left ((mr.trans_lt (high (by decide))).trans_eq wy.symm)).trans wy
  have yc : w c=g^24 := by rw [show c=2*(φ y+φ m*R) from rfl,map_mul,w₂,yR,←pow_add]
  have dR : w (D R)=g^24 := by
    rw [dr,map_mul,w₂,w.map_add_eq_of_lt_left (wz.trans_lt ((high (by decide)).trans_eq yR.symm)),yR,←pow_add]
  have det : w (D U)=g^10 := by
    change w (D (φ r*U))=g^24 at dR
    rw [D.leibniz,D.map_algebraMap,smul_zero,add_zero,smul_eq_mul,map_mul,wr] at dR
    exact mul_left_cancel₀ (pow_ne_zero _ gp.ne') (dR.trans (pow_add g 14 10))
  let T := (D U)⁻¹ • D
  have au : T U=1 := inv_mul_cancel₀ (w.pos_iff.mp (det ▸ pow_pos gp 10))
  have cm : c∈S := by
    apply mul_mem (natCast_mem S 2)
    exact add_mem (S.algebraMap_mem y) (mul_mem (S.algebraMap_mem m) (mul_mem (S.algebraMap_mem r) (IntermediateField.mem_adjoin_simple_self K U)))
  have curve' : Z^2+c*Z=(φ r)^3*(U*(U-1)*(U-φ (B:K))) := by
    rw [show Z^2+c*Z=R*(R-φ r)*(R-φ (r*(B:K))) from curve,map_mul]
    dsimp only [R]; ring
  have small : w c^2 < w (φ r)^3 := by rw [yc,wr,←pow_mul,←pow_mul]; exact high (by decide)
  have pro (k : Type) [Field k] [Algebra k F] (A : Derivation k F F) (s : W.ValueGroup) :=
    secant_field_bound w U Z c H r (B:K) (integr B B.property) (w₂.trans_lt (pow_lt_one₀ gp.le gl (by decide)))
      T au cm curve' small A s
  refine ⟨W,extV,⟨vR,wz,wd⟩,?_,?_,pro⟩
  · rw [dz]; exact diag
  · intro f hf
    apply log_bound w D _ ((pro K D (g^7) (fun a => by simp [bounded,D.map_algebraMap]) ?_ ?_) f hf)
    · change w (D U)≤g^7*w U
      rw [det,wu,mul_one]; exact (high (by decide)).le
    · change w (D Z)≤g^7*w Z
      rw [wd,wz,←pow_add]

theorem critical_field_prolongation (V : ValuationSubring K) (ρ r m y : K) (B : V)
    (e : ℕ) (he : 0<e) (gpos : 0<V.valuation ρ) (gsmall : V.valuation ρ<1)
    (two : V.valuation 2^e=V.valuation ρ^16) (vr : V.valuation r^e=V.valuation ρ^14)
    (vy : V.valuation y^e=V.valuation ρ^8) (vm : V.valuation m≤1)
    (U Z : F) (D : Derivation K F F) (tr : Transcendental K U)
    (curve : let R := algebraMap K F r*U
      Z^2+2*(algebraMap K F y+algebraMap K F m*R)*Z=R*(R-algebraMap K F r)*(R-algebraMap K F (r*(B:K))))
    (dr : let R := algebraMap K F r*U
      D R=2*(algebraMap K F y+algebraMap K F m*R+Z))
    (dz : let R := algebraMap K F r*U
      let b := algebraMap K F (r*(B:K))
      D Z=3*R^2-2*(algebraMap K F r+b)*R+algebraMap K F r*b-2*algebraMap K F m*Z) :
    ∃ W : ValuationSubring F, W.comap (algebraMap K F)=V ∧
      let g := W.valuation (algebraMap K F ρ)
      let w := positivePower W.valuation e he
      let S := ((K⟮U⟯).toSubfield⟮Z⟯).toSubfield
      w (D Z/Z)=g^7 ∧ (∀ f∈S, w (D f/f)≤g^7) ∧
      ∀ (k : Type) [Field k] [Algebra k F] (A : Derivation k F F) (rate : W.ValueGroup),
        (∀ a : K, bounded w A rate (algebraMap K F a)) →
        bounded w A rate U → bounded w A rate Z → ∀ f∈S, bounded w A rate f := by
  obtain ⟨W,extV,_,diag,all,grow⟩ := critical_field_prolongation_data V ρ r m y B e he gpos gsmall two vr vy vm U Z D tr curve dr dz
  exact ⟨W,extV,diag,all,grow⟩


end Wave17.M95.E1
end

/-! ## The fixed subfield of a partial derivation -/

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.Native
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]

def partialConstants (D : Derivation Q₂ F F) : Subfield F where
  carrier := {a | D a=0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' := by intro a b ha hb; change D (a+b)=0; rw [map_add,ha,hb,add_zero]
  neg_mem' := by intro a h; change D (-a)=0; rw [map_neg,h,neg_zero]
  mul_mem' := by intro a b ha hb; change D (a*b)=0; rw [D.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  inv_mem' := by intro a ha; change D a⁻¹=0; rw [D.leibniz_inv,ha,smul_zero]

theorem equivalent_powers {k G H : Type*} [Field k] [LinearOrderedCommGroupWithZero G]
    [LinearOrderedCommGroupWithZero H] {v : Valuation k G} {w : Valuation k H} (eq : v.IsEquiv w)
    (a b : k) (i j : ℕ) (ha : v a^i=v b^j) : w a^i=w b^j := by
  rw [← map_pow,← map_pow] at ha ⊢
  exact le_antisymm ((eq _ _).mp ha.le) ((eq _ _).mp ha.ge)

end Wave17.M95.E1
end

/-! ## All fresh derivative bounds at the same valuation -/

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.Native Wave16.M93.ValuedChart Wave17.M94.Surface
open scoped IntermediateField
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]

private def overSubfield (D : Derivation Q₂ F F) (S : Subfield F) (fixed : S ≤ partialConstants D) :
    Derivation S F F where
  toFun := D
  map_add' := D.map_add
  map_smul' c x := by
    change D ((c:F)*x)=(c:F)*D x
    rw [D.leibniz,show D (c:F)=0 from fixed c.property,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- The new valuation fixes a specified old subfield and propagates all earlier
directional estimates through the same quadratic extension. -/
theorem extend_rows_data (W : ValuationSubring F) (S : Subfield F) (r y m b R Z : F)
    (rN : r≠0) (coeff : r∈S ∧ y∈S ∧ m∈S ∧ b∈S) (D : Derivation Q₂ F F)
    (fixed : S ≤ partialConstants D) (ind : D R≠0)
    (curve : Z^2+2*(y+m*R)*Z=R*(R-r)*(R-b))
    (dr : D R=2*(y+m*R+Z)) (dz : D Z=3*R^2-2*(r+b)*R+r*b-2*m*Z)
    (h₂ : W.valuation 2<1) (vr : W.valuation r^16=W.valuation 2^14)
    (vy : W.valuation y^16=W.valuation 2^8) (vm : m∈W) (vb : b/r∈W) :
    let T := ((S⟮R/r⟯).toSubfield⟮Z⟯).toSubfield
    ∃ V : ValuationSubring F, (W.valuation.comap S.subtype).IsEquiv (V.valuation.comap S.subtype) ∧
      (V.valuation R^16=V.valuation 2^14 ∧ V.valuation Z^16=V.valuation 2^21 ∧ V.valuation (D Z)^16=V.valuation 2^28) ∧
      V.valuation (D Z/Z)^16=V.valuation 2^7 ∧
      (∀ f∈T, V.valuation (D f/f)^16≤V.valuation 2^7) ∧
      ∀ (A : Derivation Q₂ F F) (v : V.ValueGroup),
        (∀ a:S, bounded (positivePower V.valuation 16 (by decide)) A v (a:F)) →
        bounded (positivePower V.valuation 16 (by decide)) A v (R/r) →
        bounded (positivePower V.valuation 16 (by decide)) A v Z →
        ∀ f∈T, bounded (positivePower V.valuation 16 (by decide)) A v f := by
  let w := W.valuation.comap S.subtype
  let V := w.valuationSubring
  let U := R/r
  obtain ⟨rS,yS,mS,bS⟩ := coeff
  have dr₀ : D r=0 := fixed rS
  let r' : S := ⟨r,rS⟩
  let y' : S := ⟨y,yS⟩
  let m' : S := ⟨m,mS⟩
  let b' : S := ⟨b,bS⟩
  let B : V := ⟨b'/r',by change W.valuation (b/r)≤1; exact (W.valuation_le_one_iff _).mpr vb⟩
  have tr : Transcendental S U := by
    apply transcendental_of_deriv (overSubfield D S fixed)
    change D (R/r)≠0
    rw [D.leibniz_div_const _ _ dr₀,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero rN) ind
  have restriction := w.isEquiv_valuation_valuationSubring
  have t2 : V.valuation 2<1 := by
    apply lt_of_not_ge; intro bad
    exact h₂.not_ge (by simpa only [w,Valuation.comap_apply,map_one,map_ofNat] using (restriction 1 2).mpr (by simpa only [map_one] using bad))
  have yr : r*U=R := by dsimp [U]; field_simp
  have br : (r':F)*((B:V):S)=b := by change r*(b/r)=b; field_simp
  obtain ⟨W',extV,weights,diag,all,grow⟩ := critical_field_prolongation_data V 2 r' m' y' B 16 (by decide)
    (V.valuation.pos_iff.mpr (by norm_num)) t2 rfl
    (equivalent_powers restriction r' 2 16 14 vr) (equivalent_powers restriction y' 2 16 8 vy)
    ((V.valuation_le_one_iff _).mpr (show m'∈V from (W.valuation_le_one_iff _).mpr vm))
    U Z (overSubfield D S fixed) tr
    (by change Z^2+2*(y+m*(r*U))*Z=(r*U)*(r*U-r)*(r*U-r*(((B:V):S):F)); rw [yr,br]; exact curve)
    (by change D (r*U)=2*(y+m*(r*U)+Z); rw [yr]; exact dr)
    (by change D Z=3*(r*U)^2-2*(r+r*(((B:V):S):F))*(r*U)+r*(r*(((B:V):S):F))-2*m*Z
        rw [br,yr]; exact dz)
  change W'.valuation (r*U)^16=W'.valuation 2^14 ∧ _ at weights
  rw [yr] at weights
  refine ⟨W',Valuation.isEquiv_of_val_le_one ?_,weights,diag,all,fun A v => grow Q₂ A v⟩
  intro a
  change a∈V ↔ W'.valuation (a:F)≤1
  rw [W'.valuation_le_one_iff,←extV]; rfl

theorem extend_rows (W : ValuationSubring F) (S : Subfield F) (r y m b R Z : F)
    (rN : r≠0) (coeff : r∈S ∧ y∈S ∧ m∈S ∧ b∈S) (D : Derivation Q₂ F F)
    (fixed : S ≤ partialConstants D) (ind : D R≠0)
    (curve : Z^2+2*(y+m*R)*Z=R*(R-r)*(R-b))
    (dr : D R=2*(y+m*R+Z)) (dz : D Z=3*R^2-2*(r+b)*R+r*b-2*m*Z)
    (h₂ : W.valuation 2<1) (vr : W.valuation r^16=W.valuation 2^14)
    (vy : W.valuation y^16=W.valuation 2^8) (vm : m∈W) (vb : b/r∈W) :
    let T := ((S⟮R/r⟯).toSubfield⟮Z⟯).toSubfield
    ∃ V : ValuationSubring F, (W.valuation.comap S.subtype).IsEquiv (V.valuation.comap S.subtype) ∧
      V.valuation (D Z/Z)^16=V.valuation 2^7 ∧
      (∀ f∈T, V.valuation (D f/f)^16≤V.valuation 2^7) ∧
      ∀ (A : Derivation Q₂ F F) (v : V.ValueGroup),
        (∀ a:S, bounded (positivePower V.valuation 16 (by decide)) A v (a:F)) →
        bounded (positivePower V.valuation 16 (by decide)) A v (R/r) →
        bounded (positivePower V.valuation 16 (by decide)) A v Z →
        ∀ f∈T, bounded (positivePower V.valuation 16 (by decide)) A v f := by
  obtain ⟨V,res,_,diag,all,grow⟩ := extend_rows_data W S r y m b R Z rN coeff D fixed ind curve dr dz h₂ vr vy vm vb
  exact ⟨V,res,diag,all,grow⟩

/-- The field generated by the two-point field and the indicated secant coordinates. -/
def stages {n : ℕ} (B : Subfield F) (R Z : Fin n → F) (J : Finset (Fin n)) : Subfield F :=
  Subfield.closure ((B:Set F) ∪ R '' (J:Set (Fin n)) ∪ Z '' (J:Set (Fin n)))

omit [CharZero F] [Algebra Q₂ F] in
private theorem stage_base {n : ℕ} (B : Subfield F) (R Z : Fin n → F) (J : Finset (Fin n)) :
    B ≤ stages B R Z J := fun _ h => Subfield.subset_closure (Or.inl (Or.inl h))

omit [CharZero F] [Algebra Q₂ F] in
private theorem stage_has {n : ℕ} (B : Subfield F) (R Z : Fin n → F) (J : Finset (Fin n))
    {i : Fin n} (h : i∈J) : R i∈stages B R Z J ∧ Z i∈stages B R Z J :=
  ⟨Subfield.subset_closure (Or.inl (Or.inr ⟨i,h,rfl⟩)),Subfield.subset_closure (Or.inr ⟨i,h,rfl⟩)⟩

omit [CharZero F] in
private theorem closed_derivatives (D : Derivation Q₂ F F) (s : Set F)
    (hs : ∀ i∈s, D i∈Subfield.closure s) {x : F} (hx : x∈Subfield.closure s) :
    D x∈Subfield.closure s := by
  let T := Subfield.closure s
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp
  | neg x _ ih => rw [map_neg]; exact T.neg_mem ih
  | add x y _ _ ih jh => rw [map_add]; exact T.add_mem ih jh
  | mul x y hx hy ih jh =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]; exact T.add_mem (T.mul_mem hx jh) (T.mul_mem hy ih)
  | inv x hx ih =>
    rw [D.leibniz_inv,smul_eq_mul]; exact T.mul_mem (by apply T.neg_mem; exact T.pow_mem (T.inv_mem hx) 2) ih

omit [CharZero F] in
private theorem bound_of_log {G : Type} [LinearOrderedCommGroupWithZero G] (w : Valuation F G)
    (D : Derivation Q₂ F F) (s : G) (x : F) (h : w (D x/x) ≤ s) : bounded w D s x := by
  by_cases z : x=0
  · simp [bounded,z]
  · rwa [map_div₀,div_le_iff₀ (w.pos_iff.mpr z)] at h

def sizeAt (W : ValuationSubring F) (p : ℕ) (a : F) := W.valuation a^16 ≤ W.valuation 2^p

omit [CharZero F] [Algebra Q₂ F] in
private theorem size_transport {W V : ValuationSubring F} {S : Subfield F}
    (e : (W.valuation.comap S.subtype).IsEquiv (V.valuation.comap S.subtype))
    {a : F} (ha : a∈S) (p : ℕ) : sizeAt W p a ↔ sizeAt V p a := by
  let a' : S := ⟨_,ha⟩
  change W.valuation a^16 ≤ W.valuation 2^p ↔ V.valuation a^16 ≤ V.valuation 2^p
  rw [←map_pow,←map_pow,←map_pow,←map_pow]
  exact e (a'^16) ((2:S)^p)

def controlledOn {n : ℕ} (B : Subfield F) (R Z : Fin n → F) (W : ValuationSubring F)
    (J : Finset (Fin n)) : Prop :=
  ∀ (A : Derivation Q₂ F F) (p : ℕ),
    (∀ I f, f∈stages B R Z I → A f∈stages B R Z I) →
    (∀ f∈B, sizeAt W p (A f/f)) →
    (∀ i∈J, sizeAt W p (A (R i)/R i) ∧ sizeAt W p (A (Z i)/Z i)) →
    ∀ f∈stages B R Z J, sizeAt W p (A f/f)

/-- All fresh partials attain the same sharp gain on the entire generated
field at a single place. The input is a valuation on the two-point field. -/
theorem joint_rows_data {n : ℕ} (B : Subfield F) (W₀ : ValuationSubring F)
    (r y m b : F) (rN : r≠0) (coeff : r∈B ∧ y∈B ∧ m∈B ∧ b∈B)
    (D : Fin n → Derivation Q₂ F F) (R Z : Fin n → F)
    (fixed : ∀ i, B ≤ partialConstants (D i))
    (off : ∀ i j, i≠j → D j (R i)=0 ∧ D j (Z i)=0)
    (ind : ∀ i, D i (R i)≠0)
    (curve : ∀ i, Z i^2+2*(y+m*R i)*Z i=R i*(R i-r)*(R i-b))
    (dr : ∀ i, D i (R i)=2*(y+m*R i+Z i))
    (dz : ∀ i, D i (Z i)=3*R i^2-2*(r+b)*R i+r*b-2*m*Z i)
    (h₂ : W₀.valuation 2<1) (vr : W₀.valuation r^16=W₀.valuation 2^14)
    (vy : W₀.valuation y^16=W₀.valuation 2^8) (vm : m∈W₀) (vb : b/r∈W₀) :
    ∃ W : ValuationSubring F, (W₀.valuation.comap B.subtype).IsEquiv (W.valuation.comap B.subtype) ∧
      controlledOn B R Z W Finset.univ ∧
      (∀ i, W.valuation (R i)^16=W.valuation 2^14 ∧ W.valuation (Z i)^16=W.valuation 2^21 ∧ W.valuation (D i (Z i))^16=W.valuation 2^28) ∧
      ∀ i, W.valuation (D i (Z i)/Z i)^16 = W.valuation 2^7 ∧
        ∀ f∈stages B R Z Finset.univ, W.valuation (D i f/f)^16 ≤ W.valuation 2^7 := by
  classical
  obtain ⟨hr,hy,hm,hb⟩ := coeff
  have stable (J : Finset (Fin n)) (i : Fin n) (a : F) (ha : a∈stages B R Z J) :
      D i a∈stages B R Z J := by
    let S := stages B R Z J
    have c := stage_base B R Z J
    apply closed_derivatives _ _ _ ha
    rintro f ((h | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩)
    · rw [show D i f=0 from fixed i h]; exact S.zero_mem
    · by_cases e : j=i
      · subst j
        obtain ⟨aR,aZ⟩ := stage_has B R Z J hj
        rw [dr]; exact S.mul_mem (natCast_mem S 2)
          (S.add_mem (S.add_mem (c hy) (S.mul_mem (c hm) aR)) aZ)
      · rw [(off _ _ e).1]; exact S.zero_mem
    · by_cases e : j=i
      · subst j
        obtain ⟨aR,aZ⟩ := stage_has B R Z J hj
        rw [dz]
        exact S.sub_mem (S.add_mem (S.sub_mem (S.mul_mem (natCast_mem S 3) (S.pow_mem aR 2))
          (S.mul_mem (S.mul_mem (natCast_mem S 2) (S.add_mem (c hr) (c hb))) aR)) (S.mul_mem (c hr) (c hb)))
          (S.mul_mem (S.mul_mem (natCast_mem S 2) (c hm)) aZ)
      · rw [(off _ _ e).2]; exact S.zero_mem
  let Good (W : ValuationSubring F) (J : Finset (Fin n)) :=
    (W₀.valuation.comap B.subtype).IsEquiv (W.valuation.comap B.subtype) ∧
    controlledOn B R Z W J ∧
    (∀ i∈J, W.valuation (R i)^16=W.valuation 2^14 ∧ W.valuation (Z i)^16=W.valuation 2^21 ∧ W.valuation (D i (Z i))^16=W.valuation 2^28) ∧
    ∀ i∈J, W.valuation (D i (Z i)/Z i)^16=W.valuation 2^7 ∧
      ∀ f∈stages B R Z J, W.valuation (D i f/f)^16≤W.valuation 2^7
  have build (J : Finset (Fin n)) : ∃ W : ValuationSubring F, Good W J := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨W₀,(fun _ _ => Iff.rfl),?_,by simp,by simp⟩
      intro A p _ base _ f hf
      apply base f
      simpa [stages] using hf
    | @insert k J nk ih =>
      obtain ⟨W,base,norms,weights,prior⟩ := ih
      let S := stages B R Z J
      have inc := stage_base B R Z J
      have zero : S ≤ partialConstants (D k) := by
        apply Subfield.closure_le.mpr
        rintro f ((ha|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
        · exact fixed k ha
        · exact (off i k (fun e => nk (e ▸ hi))).1
        · exact (off i k (fun e => nk (e ▸ hi))).2
      have hsmall : W.valuation 2<1 := by
        apply lt_of_not_ge; intro e
        exact h₂.not_ge (by simpa only [Valuation.comap_apply,map_one,map_ofNat] using (base 1 2).mpr (by simpa only [Valuation.comap_apply,map_one,map_ofNat] using e))
      have carry (a : B) (ha : (a:F)∈W₀) : (a:F)∈W := by
        rw [←W.valuation_le_one_iff]
        simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one] using (base a 1).mp (by simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one] using (W₀.valuation_le_one_iff _).mpr ha)
      obtain ⟨V,res,newWeights,eq,full,grow⟩ := extend_rows_data W S r y m b (R k) (Z k) rN
        ⟨inc hr,inc hy,inc hm,inc hb⟩ (D k) zero (ind k) (curve k) (dr k) (dz k) hsmall
        (equivalent_powers base ⟨r,hr⟩ 2 16 14 vr) (equivalent_powers base ⟨y,hy⟩ 2 16 8 vy)
        (carry ⟨m,hm⟩ vm) (carry ⟨b/r,B.div_mem hb hr⟩ vb)
      let H := S⟮R k/r⟯
      let T := (H.toSubfield⟮Z k⟯).toSubfield
      have old {a : F} (h : a∈S) : a∈T := (H.toSubfield⟮Z k⟯).algebraMap_mem (⟨_,H.algebraMap_mem ⟨_,h⟩⟩ : H.toSubfield)
      have freshR : R k∈T := by
        rw [show R k=r*(R k/r) by field_simp]
        exact T.mul_mem (old (inc hr)) ((H.toSubfield⟮Z k⟯).algebraMap_mem
          (⟨_,IntermediateField.mem_adjoin_simple_self S _⟩ : H.toSubfield))
      have union : stages B R Z (insert k J) ≤ T := by
        apply Subfield.closure_le.mpr
        rintro f ((ha|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
        · exact old (inc ha)
        · rcases Finset.mem_insert.mp hi with rfl|h
          · exact freshR
          · exact old (stage_has B R Z J h).1
        · rcases Finset.mem_insert.mp hi with rfl|h
          · exact IntermediateField.mem_adjoin_simple_self H.toSubfield _
          · exact old (stage_has B R Z J h).2
      refine ⟨V,fun a b => (base a b).trans (res ⟨(a:F),inc a.property⟩ ⟨(b:F),inc b.property⟩),?_,?_,?_⟩
      · intro A p stableA baseV tests f hf
        let w := positivePower V.valuation 16 (by decide)
        have testS {a : F} (ha : a∈S) := size_transport res (S.div_mem (stableA J _ ha) ha) p
        have bounds (a : S) : bounded w A (V.valuation 2^p) (a:F) := by
          apply bound_of_log
          apply (testS a.property).mp
          apply norms A p stableA (fun f hf => (testS (inc hf)).mpr (baseV f hf)) _ _ a.property
          intro i hi
          obtain ⟨hR,hZ⟩ := stage_has B R Z J hi
          obtain ⟨aR,aZ⟩ := tests i (Finset.mem_insert_of_mem hi)
          exact ⟨(testS hR).mpr aR,(testS hZ).mpr aZ⟩
        obtain ⟨aR,aZ⟩ := tests k (Finset.mem_insert_self k J)
        exact Wave17.M94.log_bound w A _ (grow A _ bounds (bounded_div w A _ (bound_of_log w A _ _ aR)
          (bounds ⟨_,inc hr⟩)) (bound_of_log w A _ _ aZ) f (union hf))
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact newWeights
        obtain ⟨x,z⟩ := stage_has B R Z J hi
        obtain ⟨wx,wz,wd⟩ := weights i hi
        exact ⟨equivalent_powers res ⟨_,x⟩ 2 16 14 wx,equivalent_powers res ⟨_,z⟩ 2 16 21 wz,
          equivalent_powers res ⟨_,stable J i _ z⟩ 2 16 28 wd⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact ⟨eq,fun f h => full f (union h)⟩
        have pd := prior i hi
        have zS := (stage_has B R Z J hi).2
        have neq : k≠i := fun e => nk (e.symm ▸ hi)
        refine ⟨equivalent_powers res ⟨_,S.div_mem (stable J i _ zS) zS⟩ 2 16 7 pd.1,?_⟩
        let w := positivePower V.valuation 16 (by decide)
        have onS (a : S) : bounded w (D i) (V.valuation 2^7) (a:F) := by
          apply bound_of_log
          let e : S := ⟨_,S.div_mem (stable J i _ a.property) a.property⟩
          have wh : W.valuation (e:F)^16≤W.valuation 2^7 := pd.2 _ a.property
          change V.valuation (e:F)^16 ≤ V.valuation 2^7
          rw [←map_pow,←map_pow] at wh ⊢
          exact (res (e^16) ((2:S)^7)).mp wh
        have ur : D i (R k/r)=0 := by rw [(D i).leibniz_div_const _ _ (show D i r=0 from fixed i hr),(off _ _ neq).1,smul_zero]
        intro f hf
        apply Wave17.M94.log_bound w (D i) _ (grow (D i) _ onS ?_ ?_ f (union hf))
        · simp [bounded,ur]
        · simp [bounded,(off _ _ neq).2]
  obtain ⟨W,base,norms,weights,all⟩ := build Finset.univ
  exact ⟨W,base,norms,fun i => weights i (Finset.mem_univ _),fun i => all i (Finset.mem_univ _)⟩

theorem joint_rows {n : ℕ} (B : Subfield F) (W₀ : ValuationSubring F)
    (r y m b : F) (rN : r≠0) (coeff : r∈B ∧ y∈B ∧ m∈B ∧ b∈B)
    (D : Fin n → Derivation Q₂ F F) (R Z : Fin n → F)
    (fixed : ∀ i, B ≤ partialConstants (D i))
    (off : ∀ i j, i≠j → D j (R i)=0 ∧ D j (Z i)=0)
    (ind : ∀ i, D i (R i)≠0)
    (curve : ∀ i, Z i^2+2*(y+m*R i)*Z i=R i*(R i-r)*(R i-b))
    (dr : ∀ i, D i (R i)=2*(y+m*R i+Z i))
    (dz : ∀ i, D i (Z i)=3*R i^2-2*(r+b)*R i+r*b-2*m*Z i)
    (h₂ : W₀.valuation 2<1) (vr : W₀.valuation r^16=W₀.valuation 2^14)
    (vy : W₀.valuation y^16=W₀.valuation 2^8) (vm : m∈W₀) (vb : b/r∈W₀) :
    ∃ W : ValuationSubring F, (W₀.valuation.comap B.subtype).IsEquiv (W.valuation.comap B.subtype) ∧
      ∀ i, W.valuation (D i (Z i)/Z i)^16 = W.valuation 2^7 ∧
        ∀ f∈stages B R Z Finset.univ, W.valuation (D i f/f)^16 ≤ W.valuation 2^7 := by
  obtain ⟨W,res,_,_,all⟩ := joint_rows_data B W₀ r y m b rN coeff D R Z fixed off ind curve dr dz h₂ vr vy vm vb
  exact ⟨W,res,all⟩


end Wave17.M95.E1
end

/-! ## The two residue-square obstructions at the critical pair -/

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- In residue characteristic two an integral element of an orthogonal quadratic
extension with a purely inseparable residual generator has square in the old
residue field. This detects the second residual extension of the anchor pair. -/
theorem quadratic_residue_square (w : Valuation F Γ) (two : w 2<1) (S : Subfield F)
    (X d : F) (uX : w X=1) (dS : d∈S) (square : Residue.Near w (X^2) d)
    (outside : ∀ a:S, ¬w (X-a)<1) (P : S[X]) (pm : P.Monic) (pd : P.natDegree=2) (pr : aeval X P=0)
    (f : F) (hf : f∈(S⟮X⟯).toSubfield) (fu : w f=1) :
    ∃ c : S, Residue.Near w (f^2) (c:F) := by
  obtain ⟨a,b,eq⟩ := linear_pair S X P pm pd pr f hf
  have wb : w ((b:F)*X)=w (b:F) := by rw [map_mul,uX,mul_one]
  have bi : w (b:F)≤1 := by
    by_contra! big
    have nb : (b:F)≠0 := w.pos_iff.mp (zero_lt_one.trans big)
    apply outside (-a/b)
    change w (X-(-(a:F)/(b:F)))<1
    rw [show X-(-(a:F)/(b:F))=f/b by rw [eq]; field_simp [nb]; ring,map_div₀,
      div_lt_one₀ (w.pos_iff.mpr nb),fu]; exact big
  have ai : w (a:F)≤1 := by
    have ea : (a:F)=f-(b:F)*X := by rw [eq]; ring
    rw [ea]; exact (w.map_sub ..).trans (max_le fu.le (wb ▸ bi))
  refine ⟨a^2+b^2*⟨d,dS⟩,?_⟩
  change w (f^2-((a:F)^2+(b:F)^2*d))<1
  rw [eq,show ∀ a b : F,(a+b*X)^2-(a^2+b^2*d)=2*(a*b*X)+b^2*(X^2-d) by intros; ring]
  apply w.map_add_lt
  · rw [map_mul,map_mul,map_mul,uX,mul_one]
    exact (mul_le_of_le_one_right' (mul_le_one' ai bi)).trans_lt two
  · rw [map_mul,map_pow]; exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le bi)).trans_lt square

end Wave17.M95.E1
end


noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]

/-- The normalized abscissa gives the first residual square root and the
normalized raw secant gives the second one. Both congruences are in the
residue field of the actual critical valuation. -/
theorem critical_residues (w : Valuation F Γ) (g : Γ) (gp : 0<g) (gl : g<1) (two : w 2=g^16)
    (x y X Y : F) (c₁ : y^2=x^3-x) (c₂ : Y^2=X^3-X)
    (vh : w (h x)=g^28) (vd : w (d x)=g^8) (vz : w (z x y)=g^18) (vy : w y=g^8)
    (vr : w (X-x)=g^14) (vk : w ((z X Y-z x y)/(X-x))=g^4) :
    let T := (h x)^4/128
    let A := 8*d x/(h x)^2
    let k := (z X Y-z x y)/(X-x)
    let B := 4*k/(d x*h x)
    w T=1 ∧ w A=1 ∧ w B=1 ∧ Residue.Near w (A^2) T⁻¹ ∧ Residue.Near w (B^2) A := by
  let H := h x
  let D := d x
  let R := X-x
  let k := (z X Y-z x y)/R
  let T := H^4/128
  let A := 8*D/H^2
  let B := 4*k/(D*H)
  change w H=g^28 at vh
  change w D=g^8 at vd
  change w R=g^14 at vr
  change w k=g^4 at vk
  have high {i j : ℕ} (e : i<j) := pow_lt_pow_right_of_lt_one₀ gp gl e
  have pos (i : ℕ) := pow_pos gp i
  have three : w (3:F)=1 := by
    rw [show (3:F)=1+2 by norm_num,w.map_add_eq_of_lt_left,map_one]
    rw [map_one,two]; exact pow_lt_one₀ gp.le gl (by decide)
  have four : w (4:F)=g^32 := by rw [show (4:F)=2^2 by norm_num,map_pow,two,←pow_mul]
  have eight : w (8:F)=g^48 := by rw [show (8:F)=2^3 by norm_num,map_pow,two,←pow_mul]
  have N : w (128:F)=g^112 := by rw [show (128:F)=2^7 by norm_num,map_pow,two,←pow_mul]
  have Dn : D≠0 := w.pos_iff.mp (vd ▸ pos 8)
  have Hn : H≠0 := w.pos_iff.mp (vh ▸ pos 28)
  have Rn : R≠0 := w.pos_iff.mp (vr ▸ pos 14)
  have Tval : w T=1 := by dsimp only [T]; rw [map_div₀,map_pow,vh,N,←pow_mul,div_self (pos 112).ne']
  have Aval : w A=1 := by dsimp only [A]; rw [map_div₀,map_mul,map_pow,eight,vd,vh,←pow_add,←pow_mul,div_self (pos 56).ne']
  have Bval : w B=1 := by dsimp only [B]; rw [map_div₀,map_mul,map_mul,four,vk,vd,vh,←pow_add,←pow_add,div_self (pos 36).ne']
  have a1 : Residue.Near w (D^2/2) 1 := by
    change w (D^2/2-1)<1
    rw [show D^2/2-1=(H+8*D-8)/6 by dsimp [D,H,h]; ring,map_div₀,div_lt_one₀ (w.pos_iff.mpr (by norm_num))]
    rw [show (6:F)=2*3 by norm_num,map_mul,two,three,mul_one]
    apply (w.map_sub ..).trans_lt; apply max_lt _ (eight.trans_lt (high (by decide)))
    apply (w.map_add ..).trans_lt; apply max_lt (vh.trans_lt (high (by decide))) _
    rw [map_mul,eight,vd,←pow_add]; exact high (by decide)
  have val1 := Residue.norm w a1 (map_one w)
  have aT : Residue.Near w (A^2) T⁻¹ := by
    change w (A^2-T⁻¹)<1
    have id : A^2-T⁻¹=(D^2/2-1)/T := by dsimp [A,T]; field_simp [Hn]; ring
    rw [id,map_div₀,Tval,div_one]; exact a1
  have wj : w (j x y)=g^28 := by
    change w (H-2*z x y)=g^28
    rw [w.map_sub_eq_of_lt_left (by rw [map_mul,two,vz,vh,←pow_add]; exact high (by decide)),vh]
  have yr : w (y+R)=g^8 := (w.map_add_eq_of_lt_left (vr.trans_lt ((high (by decide)).trans_eq vy.symm))).trans vy
  have krelation : (k^2-D)*R=j x y+(2*D-4+R)*R-2*(y+R)*k := by
    apply mul_right_cancel₀ Rn
    dsimp only [k]
    field_simp [Rn]
    dsimp [R,D,j,h,z,d]
    linear_combination c₂-c₁
  have sm : w ((k^2-D)*R)<w D*w R := by
    rw [krelation,vd,vr,←pow_add]
    apply (w.map_sub ..).trans_lt; apply max_lt
    · apply (w.map_add ..).trans_lt; apply max_lt (wj.trans_lt (high (by decide))) _
      have c : w (2*D-4+R)≤g^14 := by
        apply (w.map_add ..).trans; apply max_le _ vr.le
        apply (w.map_sub ..).trans; rw [map_mul,two,vd,←pow_add,four]
        exact max_le (high (by decide)).le (high (by decide)).le
      rw [map_mul,vr]
      exact (mul_le_mul_left c _).trans_lt (by rw [←pow_add]; exact high (by decide))
    · rw [map_mul,map_mul,two,yr,vk,←pow_add,←pow_add]; exact high (by decide)
  have k1 : Residue.Near w (k^2/D) 1 := by
    change w (k^2/D-1)<1
    rw [show k^2/D-1=(k^2-D)/D by field_simp,map_div₀,div_lt_one₀ (w.pos_iff.mpr Dn)]
    rw [map_mul] at sm
    exact (mul_lt_mul_iff_left₀ (w.pos_iff.mpr Rn)).mp sm
  refine ⟨Tval,Aval,Bval,aT,?_⟩
  change w (B^2-A)<1
  have id : B^2-A=(A/(D^2/2))*(k^2/D-D^2/2) := by dsimp [B,A]; field_simp [Dn,Hn]; ring
  rw [id,map_mul,map_div₀,Aval,val1,div_one,one_mul]
  exact Residue.trans w k1 (Residue.symm w a1)

end Wave17.M95.E1
end


/-! ## Orthogonality in the full two-anchor field -/

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F Γ : Type} [Field F] [CharZero F] [Algebra Q₂ F] [LinearOrderedCommGroupWithZero Γ]

omit [CharZero F] [Algebra Q₂ F] in
private theorem quadratic_relation (S : Subfield F) (x b c : F) (mb : b∈S) (mc : c∈S) (eq : x^2+b*x=c) :
    ∃ P : S[X], P.Monic ∧ P.natDegree=2 ∧ aeval x P=0 := by
  let P : S[X] := X^2+C ⟨b,mb⟩*X-C ⟨c,mc⟩
  exact ⟨P,by dsimp [P]; monicity!,by dsimp [P]; compute_degree!,by simp only [P,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C]; exact sub_eq_zero.mpr eq⟩

omit [CharZero F] in
private theorem ramified_step (w : Valuation F Γ) (δ : Derivation Q₂ F F) (rate g : Γ) (gp : 0<g) (gl : g<1)
    (S : Subfield F) (step next wt : ℤ) (old : layer w δ rate g step S) (x : F)
    (dx : bounded w δ rate x) (wx : w x=g^wt) (P : S[X]) (pm : P.Monic) (pd : P.natDegree=2) (pr : aeval x P=0)
    (cls : ∀ (i:ℕ), i<2 → ∀ (j:ℕ), j<2 → ∀ u v:ℤ, step*u+(i:ℤ)*wt=step*v+(j:ℤ)*wt → i=j)
    (grid : ∀ (i:ℕ) (u:ℤ), ∃ k:ℤ, step*u+(i:ℤ)*wt=next*k) :
    layer w δ rate g next (S⟮x⟯).toSubfield ∧
      ∀ f∈(S⟮x⟯).toSubfield, w f=1 → ∃ a:S, w (a:F)=1 ∧ Residue.Near w f (a:F) := by
  refine ⟨adjoin_layer w δ rate g gp gl S 2 step next wt old x dx wx P pm pd (by decide) pr cls grid,?_⟩
  apply unit_descends w S x P pm pd pr
  apply disjoint_weights w g gp gl S step wt x wx (fun a ha => (old a ha).2)
  intro i j eq
  have bad := cls 0 (by decide) 1 (by decide) i j (by simpa using eq)
  contradiction

omit [CharZero F] [Algebra Q₂ F] in
private theorem base_inside (S : Subfield F) (x : F) : S≤(S⟮x⟯).toSubfield :=
  fun a ha => (S⟮x⟯).algebraMap_mem ⟨a,ha⟩

/-- Every rational function in the two anchor points inherits the derivative
bound from six explicit generators. The hypotheses on the valuation are the
two primitive Gauss parameters and their computed weights. -/
theorem anchor_field_bound (w : Valuation F Γ) (g : Γ) (gp : 0<g) (gl : g<1) (two : w 2=g^16)
    (x y X Y : F) (c₁ : y^2=x^3-x) (c₂ : Y^2=X^3-X)
    (vh : w (h x)=g^28) (vd : w (d x)=g^8) (vz : w (z x y)=g^18) (vy : w y=g^8)
    (vr : w (X-x)=g^14) (vk : w ((z X Y-z x y)/(X-x))=g^4)
    (vB : AbsoluteValue (Q₂⟮(X-x)*z x y/4⟯) ℝ) (naB : IsNonarchimedean vB)
    (HB : gaussAt w (NormedField.toAbsoluteValue Q₂) ((X-x)*z x y/4))
    (HT : gaussAt w vB ((h x)^4/128))
    (dt : Derivation (Q₂⟮(X-x)*z x y/4⟯) F F) (dtT : dt ((h x)^4/128)=1)
    (δ : Derivation Q₂ F F) (rate : Γ) (dH : bounded w δ rate (h x)) (dd : bounded w δ rate (d x))
    (dz : bounded w δ rate (z x y)) (dr : bounded w δ rate (X-x)) (ds : bounded w δ rate (z X Y-z x y)) :
    ∀ f∈productField Q₂ x y X Y, bounded w δ rate f := by
  let H := h x
  let D := d x
  let Z := z x y
  let R := X-x
  let S' := z X Y-Z
  let T := H^4/128
  let U := R*Z/4
  let A := 8*D/H^2
  let B := 4*(S'/R)/(D*H)
  let K := Q₂⟮U⟯
  let S₀ := (K⟮T⟯).toSubfield
  let S₁ := (S₀⟮H^2⟯).toSubfield
  let S₂ := (S₁⟮H⟯).toSubfield
  let S₃ := (S₂⟮A⟯).toSubfield
  let S₄ := (S₃⟮Z⟯).toSubfield
  let S₅ := (S₄⟮B⟯).toSubfield
  let v := NormedField.toAbsoluteValue Q₂
  have Hn : H≠0 := w.pos_iff.mp (vh ▸ pow_pos gp 28)
  have Dn : D≠0 := w.pos_iff.mp (vd ▸ pow_pos gp 8)
  have Zn : Z≠0 := w.pos_iff.mp (vz ▸ pow_pos gp 18)
  have Rn : R≠0 := w.pos_iff.mp (vr ▸ pow_pos gp 14)
  have lit (i : ℕ) : bounded w δ rate (i:F) := by simp [bounded,δ.map_natCast]
  have ub := bounded_div w δ rate (bounded_mul w δ rate dr dz) (lit 4)
  have tb := bounded_div w δ rate (bounded_pow w δ rate dH 4) (lit 128)
  have ab := bounded_div w δ rate (bounded_mul w δ rate (lit 8) dd) (bounded_pow w δ rate dH 2)
  have bb := bounded_div w δ rate (bounded_mul w δ rate (lit 4) (bounded_div w δ rate ds dr)) (bounded_mul w δ rate dd dH)
  obtain ⟨vT,vA,vBB,resA,resB⟩ := critical_residues w g gp gl two x y X Y c₁ c₂ vh vd vz vy vr vk
  change w T=1 at vT
  change w A=1 at vA
  change w B=1 at vBB
  change Residue.Near w (A^2) T⁻¹ at resA
  change Residue.Near w (B^2) A at resB
  have qgrid (a : Q₂) (an : a≠0) : ∃ k:ℤ,v a=(v 2)^k := by
    refine ⟨a.valuation,?_⟩
    change ‖a‖=‖(2:Q₂)‖^a.valuation
    rw [Padic.norm_eq_zpow_neg_valuation an,show ‖(2:Q₂)‖=2⁻¹ from Padic.norm_p,inv_zpow']; norm_num
  have gridK := gauss_layer w (0:Derivation Q₂ F F) 1 (v:=v) Padic.nonarchimedean HB g gp.ne' 16
    (gauss_grid w v U HB 2 g 16 (by simpa only [map_ofNat] using two) qgrid) (by simp)
  have grid₀ := gauss_layer w (0:Derivation K F F) 1 naB HT g gp.ne' 16
    (fun a ha => (gridK a a.property).2 (by simpa using ha)) (by simp)
  have bK := gauss_bounds w δ rate v U HB (fun a => by simp [bounded,δ.map_algebraMap]) ub
  have b₀ := gauss_bounds w δ rate vB T HT (fun a => bK a a.property) tb
  have old₀ : layer w δ rate g 16 S₀ := fun f hf => ⟨b₀ f hf,(grid₀ f hf).2⟩
  have mT : T∈S₀ := IntermediateField.mem_adjoin_simple_self K T
  have mU : U∈S₀ := (K⟮T⟯).algebraMap_mem ⟨U,IntermediateField.mem_adjoin_simple_self Q₂ U⟩
  have dtbase := gauss_bounds w dt 1 vB T HT (fun a => by change w (dt (algebraMap K F a))≤_; rw [dt.map_algebraMap,map_zero]; exact zero_le) (by
    change w (dt T)≤1*w T; rw [dtT,vT,map_one,one_mul])
  have iT : w T⁻¹=1 := by rw [map_inv₀,vT,inv_one]
  have n2 : w (2:F)<1 := two.trans_lt (pow_lt_one₀ gp.le gl (by decide))
  have nSq (a : S₀) : ¬ Residue.Near w (a.val^2) T⁻¹ := by
    intro close
    apply no_square_approximation w dt S₀ T⁻¹ (fun f hf => by simpa [bounded] using dtbase f hf)
      (S₀.inv_mem mT) (iT ▸ zero_lt_one) _ n2 a a.property
    · rw [iT]; exact Residue.symm w close
    · rw [dt.leibniz_inv,dtT,smul_eq_mul,mul_one,w.map_neg,map_pow,map_inv₀,vT,inv_one,one_pow]
  obtain ⟨p,pm,pd,pr⟩ := quadratic_relation S₀ (H^2) 0 (128*T) S₀.zero_mem (S₀.mul_mem (natCast_mem S₀ 128) mT)
    (by dsimp [T]; ring)
  obtain ⟨old₁,down₁⟩ := ramified_step w δ rate g gp gl S₀ 16 8 56 old₀ (H^2) (bounded_pow w δ rate dH 2)
    (by rw [map_pow,vh,←pow_mul]; norm_num) p pm pd pr (by intros; omega) (fun i u => ⟨2*u+7*i,by ring⟩)
  have mH₂ : H^2∈S₁ := IntermediateField.mem_adjoin_simple_self S₀ (H^2)
  obtain ⟨q,qm,qd,qr⟩ := quadratic_relation S₁ H 0 (H^2) S₁.zero_mem mH₂ (by ring)
  obtain ⟨old₂,down₂⟩ := ramified_step w δ rate g gp gl S₁ 8 4 28 old₁ H dH
    (by simpa using vh) q qm qd qr (by intros; omega) (fun i u => ⟨2*u+7*i,by ring⟩)
  have hT : T⁻¹∈S₂ := base_inside _ _ (base_inside _ _ (S₀.inv_mem mT))
  have apartA (a : S₂) : ¬w (A-a)<1 := by
    intro ca
    have va := Residue.norm w (Residue.symm w ca) vA
    obtain ⟨b,vb,cb⟩ := down₂ _ a.property va
    obtain ⟨c,vc,cc⟩ := down₁ _ b.property vb
    have ca' := Residue.trans w ca (Residue.trans w cb cc)
    apply nSq c
    apply Residue.trans w _ resA
    simpa only [sq] using Residue.mul w (Residue.symm w ca') (Residue.symm w ca') vA.le vc.le
  have vH : H∈S₂ := IntermediateField.mem_adjoin_simple_self S₁ H
  let a₀ := 8/H^2
  have ma : a₀∈S₂ := S₂.div_mem (natCast_mem S₂ 8) (S₂.pow_mem vH 2)
  have mH (a : ℕ) : (a:F)∈S₂ := natCast_mem S₂ a
  obtain ⟨pa,pam,pad,par⟩ := quadratic_relation S₂ A (-(8/3)*a₀) (a₀^2*((H-2)/3))
    (S₂.mul_mem (S₂.neg_mem (S₂.div_mem (mH 8) (mH 3))) ma)
    (S₂.mul_mem (S₂.pow_mem ma 2) (S₂.div_mem (S₂.sub_mem vH (mH 2)) (mH 3))) (by
      have eq : D^2-8/3*D=(H-2)/3 := by dsimp [D,H,h]; ring
      change (8*D/H^2)^2+(-(8/3)*(8/H^2))*(8*D/H^2)=(8/H^2)^2*((H-2)/3)
      linear_combination (8/H^2)^2*eq)
  have b₃ := residue_layer w δ rate S₂ A pa pam pad par vA apartA (fun f hf => (old₂ f hf).1) ab
  have g₃ := residue_grid w (g^4) S₂ A pa pam pad par vA apartA (fun f hf fn => by
    obtain ⟨i,ei⟩ := (old₂ f hf).2 fn
    exact ⟨i,by rw [ei,zpow_mul]; norm_num⟩)
  have old₃ : layer w δ rate g 4 S₃ := by
    intro f hf; refine ⟨b₃ f hf,fun fn => ?_⟩
    obtain ⟨i,ei⟩ := g₃ f hf fn; exact ⟨i,by rw [ei,zpow_mul]; norm_num⟩
  have i₃ : S₂≤S₃ := base_inside _ _
  have mA : A∈S₃ := IntermediateField.mem_adjoin_simple_self S₂ A
  have mD : D∈S₃ := by
    rw [show D=A*H^2/8 by dsimp [A]; field_simp [Hn]]
    exact S₃.div_mem (S₃.mul_mem mA (S₃.pow_mem (i₃ vH) 2)) (natCast_mem _ 8)
  obtain ⟨pz,pzm,pzd,pzr⟩ := quadratic_relation S₃ Z (2*D) (D*(H-4*D+4)/3)
    (S₃.mul_mem (natCast_mem _ 2) mD) (S₃.div_mem (S₃.mul_mem mD (S₃.add_mem (S₃.sub_mem (i₃ vH)
      (S₃.mul_mem (natCast_mem _ 4) mD)) (natCast_mem _ 4))) (natCast_mem _ 3)) (by
      dsimp [Z,D,H,h,z,d]; linear_combination c₁)
  obtain ⟨b₄,downZ⟩ := ramified_step w δ rate g gp gl S₃ 4 2 18 old₃ Z dz
    (by simpa using vz) pz pzm pzd pzr (by intros; omega) (fun i u => ⟨2*u+9*i,by ring⟩)
  have i₄ : S₃≤S₄ := base_inside _ _
  have apartB (a : S₄) : ¬w (B-a)<1 := by
    intro ca
    have va := Residue.norm w (Residue.symm w ca) vBB
    obtain ⟨b,vb,cb⟩ := downZ _ a.property va
    obtain ⟨c,sq⟩ := quadratic_residue_square w n2 S₂ A T⁻¹ vA hT resA apartA pa pam pad par b b.property vb
    have close := Residue.trans w ca cb
    have near := Residue.mul w close close vb.le vBB.le
    apply apartA c
    apply Residue.trans w (Residue.symm w resB)
    exact Residue.trans w (by simpa only [pow_two] using near) sq
  have mZ : Z∈S₄ := IntermediateField.mem_adjoin_simple_self S₃ Z
  have mU₄ : U∈S₄ := i₄ (i₃ (base_inside _ _ (base_inside _ _ mU)))
  have mR : R∈S₄ := by
    rw [show R=4*U/Z by dsimp [U]; field_simp [Zn]]
    exact S₄.div_mem (S₄.mul_mem (natCast_mem _ 4) mU₄) mZ
  have mD₄ := i₄ mD
  have mH₄ := i₄ (i₃ vH)
  have mx : x∈S₄ := by rw [show x=D-1 by dsimp [D,d]; ring]; exact S₄.sub_mem mD₄ S₄.one_mem
  have my : y∈S₄ := by rw [show y=Z+D by dsimp [Z,D,z]; ring]; exact S₄.add_mem mZ mD₄
  let b₀ := 4/(D*H*R)
  have mb₀ : b₀∈S₄ := S₄.div_mem (natCast_mem _ 4) (S₄.mul_mem (S₄.mul_mem mD₄ mH₄) mR)
  have mj : j x y∈S₄ := S₄.sub_mem mH₄ (S₄.mul_mem (natCast_mem _ 2) mZ)
  have ml : l x∈S₄ := S₄.sub_mem (S₄.mul_mem (natCast_mem _ 3) mD₄) (natCast_mem _ 4)
  obtain ⟨pb,pbm,pbd,pbr⟩ := quadratic_relation S₄ B (2*(y+R)*b₀) (b₀^2*(j x y*R+l x*R^2+R^3))
    (S₄.mul_mem (S₄.mul_mem (natCast_mem _ 2) (S₄.add_mem my mR)) mb₀)
    (S₄.mul_mem (S₄.pow_mem mb₀ 2) (S₄.add_mem (S₄.add_mem (S₄.mul_mem mj mR)
      (S₄.mul_mem ml (S₄.pow_mem mR 2))) (S₄.pow_mem mR 3))) (by
      have eq : S'^2+2*(y+R)*S'=j x y*R+l x*R^2+R^3 := by
        dsimp [S',Z,R,j,h,l,d,z]; linear_combination c₂-c₁
      have sc : B=b₀*S' := by dsimp [B,b₀]; field_simp [Dn,Hn,Rn]
      rw [sc]; linear_combination b₀^2*eq)
  have all := residue_layer w δ rate S₄ B pb pbm pbd pbr vBB apartB (fun f hf => (b₄ f hf).1) bb
  have i₅ : S₄≤S₅ := base_inside _ _
  have mB : B∈S₅ := IntermediateField.mem_adjoin_simple_self S₄ B
  have mS : S'∈S₅ := by
    rw [show S'=B*(D*H)*R/4 by dsimp [B]; field_simp [Dn,Hn,Rn]]
    exact S₅.div_mem (S₅.mul_mem (S₅.mul_mem mB (i₅ (S₄.mul_mem mD₄ mH₄))) (i₅ mR)) (natCast_mem _ 4)
  let N : IntermediateField Q₂ F := { S₅ with
    algebraMap_mem' a := by
      exact i₅ (i₄ (i₃ (base_inside _ _ (base_inside _ _ ((K⟮T⟯).algebraMap_mem (algebraMap Q₂ K a)))))) }
  have le : productField Q₂ x y X Y≤N := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with hv|hv|hv|hv <;> rw [hv]
    · exact i₅ mx
    · exact i₅ my
    · rw [show X=x+R by dsimp [R]; ring]; exact i₅ (S₄.add_mem mx mR)
    · rw [show Y=y+R+S' by dsimp [R,S',Z,z,d]; ring]; exact S₅.add_mem (i₅ (S₄.add_mem my mR)) mS
  exact fun f hf => all _ (le hf)

end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart
open scoped IntermediateField
variable {F Γ : Type} [Field F] [CharZero F] [Algebra Q₂ F] [LinearOrderedCommGroupWithZero Γ]

/-- The two invariant anchor directions each gain ten sixteenths on every
function of the anchor field. The last bounds control their secant correction. -/
theorem anchor_rates (w : Valuation F Γ) (g : Γ) (gp : 0<g) (gl : g<1) (two : w 2=g^16)
    (x y X Y : F) (c₁ : y^2=x^3-x) (c₂ : Y^2=X^3-X)
    (vh : w (h x)=g^28) (vd : w (d x)=g^8) (vz : w (z x y)=g^18) (vy : w y=g^8) (vY : w Y=g^8)
    (vr : w (X-x)=g^14) (vk : w ((z X Y-z x y)/(X-x))=g^4)
    (vB : AbsoluteValue (Q₂⟮(X-x)*z x y/4⟯) ℝ) (naB : IsNonarchimedean vB)
    (HB : gaussAt w (NormedField.toAbsoluteValue Q₂) ((X-x)*z x y/4))
    (HT : gaussAt w vB ((h x)^4/128))
    (dt : Derivation (Q₂⟮(X-x)*z x y/4⟯) F F) (dtT : dt ((h x)^4/128)=1)
    (D : Derivation Q₂ F F) (c C : F) (vc : w c≤1) (vC : w C≤1)
    (dx : D x=c*(2*y)) (dy : D y=c*(3*x^2-1)) (dX : D X=C*(2*Y)) (dY : D Y=C*(3*X^2-1)) :
    let m := (Y-y)/(X-x)
    (∀ f∈productField Q₂ x y X Y, w (D f/f)≤g^10) ∧
      w (D x)≤g^24 ∧ w (D y-m*D x)≤g^28 ∧ w (D m)≤g^14 := by
  let r := X-x
  let S := z X Y-z x y
  let m := (Y-y)/r
  have rN : r≠0 := w.pos_iff.mp (vr ▸ pow_pos gp _)
  have high {i j:ℕ} (ij : i≤j) : g^j≤g^i := pow_le_pow_of_le_one gp.le gl.le ij
  have four : w 4=g^32 := by rw [show (4:F)=2^2 by norm_num,map_pow,two,←pow_mul]
  have eight : w 8=g^48 := by rw [show (8:F)=2^3 by norm_num,map_pow,two,←pow_mul]
  have three : w (3:F)≤1 := by
    rw [show (3:F)=1+2 by norm_num]; exact (w.map_add ..).trans (by rw [map_one,two]; exact max_le le_rfl (pow_le_one₀ gp.le gl.le))
  have vs : w S=g^18 := by
    change w (S/r)=g^4 at vk
    rw [map_div₀,div_eq_iff (w.pos_iff.mpr rN).ne',vr,←pow_add] at vk
    exact vk
  have vk' : w (m-1)=g^4 := by
    change w (S/r)=g^4 at vk
    rwa [show S/r=m-1 by dsimp [S,m,r,z,d]; field_simp [show X-x≠0 from rN]; ring] at vk
  have vj : w (j x y)≤g^28 := by
    apply (w.map_sub ..).trans; rw [vh,map_mul,two,vz,←pow_add]; exact max_le le_rfl (high (by decide))
  have vl : w (l x)≤g^8 := by
    apply (w.map_sub ..).trans; rw [map_mul,vd,four]; exact max_le (mul_le_of_le_one_left zero_le three) (high (by decide))
  have vj' : w (j X Y)≤g^28 := by
    have id : j X Y = (j x y+2*(l x)*r)+(3*r^2-2*S) := by dsimp [r,S,j,h,l,d,z]; ring
    rw [id]; apply (w.map_add ..).trans; apply max_le
    · apply (w.map_add ..).trans; apply max_le vj
      rw [map_mul,map_mul,two,vr]
      exact (mul_le_mul_left (mul_le_mul_right vl _) _).trans (by rw [←pow_add,←pow_add]; exact high (by decide))
    · apply (w.map_sub ..).trans; rw [map_mul,map_pow,vr,←pow_mul,map_mul,two,vs,←pow_add]
      exact max_le (mul_le_of_le_one_left zero_le three) (high (by decide))
  have deriv (a b s : F) (da : D a=s*(2*b)) (db : D b=s*(3*a^2-1)) :
      D (z a b)=s*j a b ∧ D (h a)=s*(4*l a*b) := by
    have n₃ : D (3:F)=0 := D.map_natCast 3
    have n₈ : D (8:F)=0 := D.map_natCast 8
    have n₂ : D (2:F)=0 := D.map_natCast 2
    constructor
    · simp [z,d,j,h,da,db]; ring
    · simp [h,l,d,Derivation.leibniz,Derivation.leibniz_pow,n₃,n₈,n₂,da,smul_eq_mul]; ring
  obtain ⟨dj,dh⟩ := deriv x y c dx dy
  have dj' := (deriv X Y C dX dY).1
  have scale {a s : F} {b : Γ} (hs : w s≤1) (v : w a≤b) : w (s*a)≤b :=
    (map_mul w s a).le.trans ((mul_le_of_le_one_left zero_le hs).trans v)
  have vx : w (D x)≤g^24 := by rw [dx]; exact scale vc (by rw [map_mul,two,vy,←pow_add])
  have vX : w (D X)≤g^24 := by rw [dX]; exact scale vC (by rw [map_mul,two,vY,←pow_add])
  have vdz : w (D (z x y))≤g^28 := dj ▸ scale vc vj
  have vdz' : w (D (z X Y))≤g^28 := dj' ▸ scale vC vj'
  have vr' : w (D r)≤g^24 := by rw [show D r=D X-D x from map_sub ..]; exact (w.map_sub ..).trans (max_le vX vx)
  have vs' : w (D S)≤g^28 := by rw [show D S=D (z X Y)-D (z x y) from map_sub ..]; exact (w.map_sub ..).trans (max_le vdz' vdz)
  have vdh : w (D (h x))≤g^38 := by
    rw [dh]; apply scale vc; rw [map_mul,map_mul,four,vy]
    exact (mul_le_mul_left (mul_le_mul_right vl _) _).trans (by rw [←pow_add,←pow_add]; exact high (by decide))
  have bd := anchor_field_bound w g gp gl two x y X Y c₁ c₂ vh vd vz vy vr vk vB naB HB HT dt dtT D (g^10)
    (by simpa only [bounded,vh,←pow_add] using vdh)
    (by change w (D (x+1))≤g^10*w (d x); rw [map_add,D.map_one_eq_zero,add_zero,vd,←pow_add]; exact vx.trans (high (by decide)))
    (by simpa only [bounded,vz,←pow_add] using vdz)
    (by change w (D r)≤g^10*w r; rwa [vr,←pow_add])
    (by change w (D S)≤g^10*w S; rwa [vs,←pow_add])
  have q (a b : F) (da : w (D a)≤g^24) (db : w (D (z a b))≤g^28) :
      w (D b-m*D a)≤g^28 := by
    have id : D b-m*D a=D (z a b)-(m-1)*D a := by simp [z,d]; ring
    rw [id]; apply (w.map_sub ..).trans; apply max_le db
    rw [map_mul,vk']; exact (mul_le_mul_right da _).trans_eq (pow_add g 4 24).symm
  have q₀ := q x y vx vdz
  refine ⟨fun f hf => log_bound w D _ (bd f hf),vx,q₀,?_⟩
  have line : m*r=Y-y := div_mul_cancel₀ _ rN
  have eq := congrArg D line
  change D (m*r)=D (Y-y) at eq
  rw [D.leibniz,show D r=D X-D x from map_sub ..,show D (Y-y)=D Y-D y from map_sub ..,smul_eq_mul,smul_eq_mul] at eq
  have dm : D m*r=(D Y-m*D X)-(D y-m*D x) := by linear_combination eq
  have upper := (w.map_sub (D Y-m*D X) (D y-m*D x)).trans (max_le (q X Y vX vdz') q₀)
  rw [←dm,map_mul,vr] at upper
  exact (mul_le_mul_iff_left₀ (pow_pos gp 14)).mp (upper.trans_eq (pow_add g 14 14))
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94.Surface
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F] {n : ℕ}

def corrected (A : Derivation Q₂ F F) (D : Fin n → Derivation Q₂ F F) (Z : Fin n → F) :
    Derivation Q₂ F F := A - ∑ i, (A (Z i)/D i (Z i)) • D i

omit [CharZero F] in
theorem corrected_det (A : Fin 2 → Derivation Q₂ F F) (D : Fin n → Derivation Q₂ F F) (Z : Fin n → F)
    (f : Fin 2 ⊕ Fin n → F) :
    (Matrix.of fun i j => Sum.elim (fun a => corrected (A a) D Z) D j (f i)/f i).det =
    (Matrix.of fun i j => Sum.elim A D j (f i)/f i).det := by
  let M := Matrix.of fun i j => Sum.elim A D j (f i)/f i
  let C := Matrix.of fun (i : Fin n) (a : Fin 2) => -(A a (Z i)/D i (Z i))
  let T : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) F := Matrix.fromBlocks 1 0 C 1
  have eq : Matrix.of (fun i j => Sum.elim (fun a => corrected (A a) D Z) D j (f i)/f i) = M*T := by
    ext i (a|b)
    · simp [T,M,C,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,corrected,add_div,
        Finset.sum_div,smul_eq_mul,←Finset.sum_neg_distrib,sub_eq_add_neg]
      congr 1
      funext j
      ring
    · simp [T,M,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  rw [eq,Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,mul_one,mul_one]

theorem corrected_bound (W : ValuationSubring F) (B : Subfield F) (R Z : Fin n → F)
    (D : Fin n → Derivation Q₂ F F) (A : Derivation Q₂ F F) (t q l : F)
    (norms : controlledOn B R Z W Finset.univ)
    (fixed : ∀ i, B ≤ partialConstants (D i))
    (off : ∀ i j, i≠j → D j (R i)=0 ∧ D j (Z i)=0)
    (old : ∀ f∈B, A f∈B) (base : ∀ f∈B, sizeAt W 10 (A f/f))
    (mt : t∈B) (mq : q∈B) (ml : l∈B)
    (atR : ∀ i, A (R i) = -t) (atZ : ∀ i, A (Z i) = -q-l*R i)
    (localD : ∀ J i, i∈J → D i (R i)∈stages B R Z J ∧ D i (Z i)∈stages B R Z J)
    (hr : ∀ i, W.valuation (R i)^16=W.valuation 2^14)
    (hdz : ∀ i, W.valuation (D i (Z i))^16=W.valuation 2^28)
    (hdr : ∀ i, sizeAt W 24 (D i (R i)))
    (ht : sizeAt W 24 t) (hq : sizeAt W 28 q) (hl : sizeAt W 14 l) :
    ∀ f∈stages B R Z Finset.univ, sizeAt W 10 (corrected A D Z f/f) := by
  let w := positivePower W.valuation 16 (by decide)
  let g := W.valuation 2
  have gp : 0<g := W.valuation.pos_iff.mpr (by norm_num)
  let c (i : Fin n) := A (Z i)/D i (Z i)
  let E := corrected A D Z
  have ev (f : F) : E f = A f-∑ i,c i*D i f := by simp [E,corrected,c]
  have eqB (f : F) (hf : f∈B) : E f=A f := by simp [ev,show ∀ i,D i f=0 from fun i => fixed i hf]
  have single (i : Fin n) (f : F) (away : ∀ j, j≠i → D j f=0) : E f=A f-c i*D i f := by
    rw [ev, Finset.sum_eq_single i] <;> simp_all
  have eqR (i) : E (R i)= -t-c i*D i (R i) := by
    rw [single i (R i) (fun j hj => (off i j (Ne.symm hj)).1),atR]
  have dn (i) : D i (Z i)≠0 := by
    intro h
    exact (pow_pos gp 28).ne' ((hdz i).symm.trans (by rw [h,map_zero,zero_pow (by decide)]))
  have eqZ (i) : E (Z i)=0 := by
    rw [single i (Z i) (fun j hj => (off i j (Ne.symm hj)).2),show c i*D i (Z i)=_ from div_mul_cancel₀ _ (dn i),sub_self]
  have ratio (i) : w (c i)≤1 := by
    change w (A (Z i)/D i (Z i))≤1
    rw [map_div₀,div_le_one₀ (w.pos_iff.mpr (dn i)),atZ,show w (D i (Z i))=g^28 from hdz i]
    apply (w.map_sub ..).trans
    rw [w.map_neg,map_mul,show w (R i)=g^14 from hr i]
    exact max_le hq ((mul_le_mul_left (show w l≤g^14 from hl) _).trans_eq (pow_add g 14 14).symm)
  apply norms E 10
  · intro J f hf
    let S := stages B R Z J
    have inc : B ≤ S := fun _ h => Subfield.subset_closure (Or.inl (Or.inl h))
    apply closed_derivatives _ _ _ hf
    rintro a ((ha | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
    · rw [eqB _ ha]; exact inc (old _ ha)
    · have r : R i∈S := Subfield.subset_closure (Or.inl (Or.inr ⟨i,hi,rfl⟩))
      obtain ⟨dR,dZ⟩ := localD J i hi
      have mc : c i∈S := S.div_mem (atZ i ▸ S.sub_mem (S.neg_mem (inc mq)) (S.mul_mem (inc ml) r)) dZ
      rw [eqR]; exact S.sub_mem (S.neg_mem (inc mt)) (S.mul_mem mc dR)
    · rw [eqZ]; exact S.zero_mem
  · intro f hf; rw [eqB _ hf]; exact base f hf
  · intro i _
    refine ⟨?_,by simp [eqZ,sizeAt]⟩
    change w (E (R i)/R i)≤g^10
    rw [map_div₀,show w (R i)=g^14 from hr i,div_le_iff₀ (pow_pos gp _),←pow_add,eqR]
    apply (w.map_sub ..).trans; rw [w.map_neg,map_mul]
    exact max_le ht ((mul_le_of_le_one_left zero_le (ratio i)).trans (hdr i))
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
variable {F G : Type} [Field F] [LinearOrderedCommGroupWithZero G]

/-- A separate bound on each column gives a bound on the determinant over an
arbitrary ordered value group, including matrices with dependent rows. -/
theorem determinant_bound {ι : Type} [Fintype ι] [DecidableEq ι] (w : Valuation F G)
    (M : Matrix ι ι F) (c : ι → G) (h : ∀ i j, w (M i j)≤c j) :
    w M.det ≤ ∏ i, c i := by
  classical
  rw [Matrix.det_apply]
  apply w.map_sum_le
  intro σ _
  have v : w (∏ i, M (σ i) i) ≤ ∏ i,c i := by rw [map_prod]; exact Finset.prod_le_prod (fun j _ => h _ j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using v
end Wave17.M95.E1
end

/-! ## Simultaneous estimates on every rational function of the power -/

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94.Surface Wave16.M93.Native
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F] {n : ℕ}

def curve : WeierstrassCurve Q₂ := ⟨0,0,0,-1,0⟩

open scoped IntermediateField

/-- A single dyadic place bounds all logarithmic determinants on the generated
field, with equality for the displayed secant tuple. The corrected anchor
directions and all fresh directions act on arbitrary rational functions. -/
theorem sharp_chart (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : P.curve=curve)
    (yn : ∀ i, P.y i≠0) :
    let x := P.x (.inl 0)
    let y := P.y (.inl 0)
    let r := P.x (.inl 1)-x
    let m := (P.y (.inl 1)-y)/r
    let f := Sum.elim (![z x y,r] : Fin 2 → F) (fun i => P.y (.inr i)-y-m*(P.x (.inr i)-x))
    ∃ W : ValuationSubring F, (∀ c : Q₂, algebraMap Q₂ F c ∈ W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      (∀ a : (Fin 2 ⊕ Fin n) → F, (∀ i, a i∈IntermediateField.adjoin Q₂ (Set.range P.x ∪ Set.range P.y)) →
        W.valuation (Matrix.of (fun i j => P.D j (a i)/a i)).det^16≤W.valuation 2^(20+7*n)) ∧
      (∀ i, f i≠0) ∧ W.valuation (Matrix.of (fun i j => P.D j (f i)/f i)).det^16 =
        W.valuation 2^(20+7*n) ∧
      W.valuation (Matrix.of (fun i j : Fin 2 => P.D (.inl j) (f (.inl i))/f (.inl i))).det^16=W.valuation 2^20 ∧
      (∀ k, W.valuation (P.D (.inr k) (f (.inr k))/f (.inr k))^16=W.valuation 2^7) ∧
      ∀ k, ∀ g∈IntermediateField.adjoin Q₂ (Set.range P.x ∪ Set.range P.y),
        W.valuation (P.D (.inr k) g/g)^16≤W.valuation 2^7 := by
  let x := P.x (.inl 0)
  let y := P.y (.inl 0)
  let X := P.x (.inl 1)
  let Y := P.y (.inl 1)
  let r := X-x
  let m := (Y-y)/r
  let b := m^2-3*x-r
  let R (i : Fin n) := P.x (.inr i)-x
  let Z (i : Fin n) := P.y (.inr i)-y-m*R i
  let A := (j x y)*(2*Y)/(z x y*r)
  let f : Fin 2 → F := ![z x y,r]
  have cur (i) : P.y i^2 = P.x i^3-P.x i := by simpa [eqE,curve,sub_eq_add_neg] using P.equation i
  have dx (i l) : P.D l (P.x i)=if i=l then 2*P.y i else 0 := by simpa [eqE,curve] using P.dx i l
  have dy (i l) : P.D l (P.y i)=if i=l then 3*P.x i^2-1 else 0 := by simpa [eqE,curve,sub_eq_add_neg] using P.dy i l
  have tr (i) : Transcendental Q₂ (P.x i) :=
    transcendental_of_deriv (P.D i) (by simpa [dx] using (mul_ne_zero (by norm_num : (2:F)≠0) (yn i)))
  have dr₁ : P.D (.inl 1) r=2*Y := by simp [r,x,X,Y,dx]
  have rN : r≠0 := by intro e; rw [e,map_zero] at dr₁; exact (mul_ne_zero (by norm_num) (yn _)) dr₁.symm
  have line : y+m*r=Y := by dsimp [m]; rw [div_mul_cancel₀ _ rN]; abel
  have loc : X=x+r := by dsimp [r]; abel
  have chord : r*b=3*x^2-1-2*y*m := by
    apply mul_left_cancel₀ rN
    have p₂ := cur (.inl 1)
    change Y^2=X^3-X at p₂
    rw [← line,loc] at p₂
    dsimp only [b]
    linear_combination p₂-cur (.inl 0)
  have dz₀ : P.D (.inl 0) (z x y)=j x y :=
    (differentials (P.D (.inl 0)) x y (by simp [x,y,dx]) (by simp [x,y,dy])).2.1
  have dz₁ : P.D (.inl 1) (z x y)=0 := by simp [z,d,x,y,dx,dy]
  have detA : (Matrix.of (fun i j : Fin 2 => P.D (.inl j) (f i)/f i)).det=A := by
    simp [Matrix.det_fin_two,f,dz₀,dz₁,dr₁,A,div_mul_div_comm]
  have k_eq : (z X Y-z x y)/r=m-1 := by dsimp [m,z,d,r]; field_simp [show X-x≠0 from rN]; ring
  have b_eq : (j x y-2*y*((z X Y-z x y)/r))/r=b := by
    rw [div_eq_iff rN,k_eq, mul_comm b r,chord]; dsimp [j,h,z,d]; ring
  have ja : jac (P.D (.inl 0)) (P.D (.inl 1)) (z x y) r/(z x y*r)=A := by
    rw [jac,dz₁,zero_mul,sub_zero,dz₀,dr₁]
  obtain ⟨O,g,gp,gl,v2,base,wh,wd,wz,vy,vY,vr,vk,vb,vA,vB,naB,HB,HT,dt,dtT⟩ :=
    critical_pair_chart (P.D (.inl 0)) (P.D (.inl 1)) x y X Y (tr _) (tr _) (cur _) (cur _)
      (by simp [x,y,dx]) (by simp [x,y,dy]) (by simp [X,Y,dx]) (by simp [x,dx]) (by simp [y,dy])
  let w := O.valuation.comap (algebraMap F (AlgebraicClosure F))
  change w ((z X Y-z x y)/r)=g^4 at vk
  rw [k_eq] at vk
  have vm : w m ≤ 1 := by
    conv_lhs => rw [show m=(m-1)+1 by ring]
    exact (w.map_add ..).trans (max_le (vk.le.trans (pow_le_one₀ gp.le gl.le)) (map_one w).le)
  change w ((j x y-2*y*((z X Y-z x y)/r))/r)≤g^14 at vb
  rw [b_eq] at vb
  change w (jac (P.D (.inl 0)) (P.D (.inl 1)) (z x y) r/(z x y*r))=g^20 at vA
  rw [ja] at vA
  let W := w.valuationSubring
  have power (v : F) (i : ℕ) (h : w v=g^i) : W.valuation v^16=W.valuation 2^i := by
    have e : w v^16=w 2^i := by rw [h,v2,← pow_mul,← pow_mul,Nat.mul_comm]
    rw [← map_pow,← map_pow] at e ⊢
    exact le_antisymm ((w.isEquiv_valuation_valuationSubring _ _).mp e.le) ((w.isEquiv_valuation_valuationSubring _ _).mp e.ge)
  have W2 : W.valuation 2<1 := by
    apply lt_of_not_ge
    intro bad
    have cmp := (w.isEquiv_valuation_valuationSubring 1 2).mpr (by simpa only [map_one] using bad)
    rw [map_one,v2] at cmp
    exact (pow_lt_one₀ gp.le gl (by decide : 16≠0)).not_ge cmp
  have fixed (i : Fin n) : P.D (.inr i) r=0 ∧ P.D (.inr i) y=0 ∧ P.D (.inr i) m=0 ∧
      P.D (.inr i) b=0 ∧ P.D (.inr i) A=0 := by
    have c₂ : P.D (.inr i) 2=0 := (P.D (.inr i)).map_natCast 2
    have c₃ : P.D (.inr i) 3=0 := (P.D (.inr i)).map_natCast 3
    have c₈ : P.D (.inr i) 8=0 := (P.D (.inr i)).map_natCast 8
    simp [r,x,y,X,Y,b,m,A,j,h,z,d,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,dx,dy,c₂,c₃,c₈]
  have indep (i : Fin n) : P.D (.inr i) (R i)≠0 := by simpa [R,x,dx] using (mul_ne_zero (by norm_num : (2:F)≠0) (yn (.inr i)))
  have off (i j : Fin n) (ne : i≠j) : P.D (.inr j) (R i)=0 ∧ P.D (.inr j) (Z i)=0 := by
    simp [R,Z,(fixed j).2.2.1,x,y,Derivation.leibniz,dx,dy,ne]
  have cubic (i : Fin n) : Z i^2+2*(y+m*R i)*Z i=R i*(R i-r)*(R i-b) := by
    have e := cur (.inr i)
    have e₀ := cur (.inl 0)
    change y^2=x^3-x at e₀
    have eX : P.x (.inr i)=x+R i := by dsimp [R]; ring
    have eY : P.y (.inr i)=y+m*R i+Z i := by dsimp [Z]; ring
    rw [eX,eY] at e
    have sum : r+b=m^2-3*x := by dsimp [b]; ring
    linear_combination e-e₀ - R i*chord + (R i)^2*sum
  have deriv (i : Fin n) : P.D (.inr i) (Z i) = 3*(R i)^2-2*(r+b)*R i+r*b-2*m*Z i := by
    have dR : P.D (.inr i) (R i)=2*P.y (.inr i) := by simp [R,x,dx]
    rw [show Z i=P.y (.inr i)-y-m*R i from rfl,map_sub,map_sub,(fixed i).2.1,sub_zero,
      (P.D (.inr i)).leibniz,(fixed i).2.2.1,smul_zero,add_zero,smul_eq_mul,dR,dy,chord]
    simp only [ite_true,eq_self]
    dsimp [Z,R,b]; ring
  have rawR (i : Fin n) : P.D (.inr i) (R i)=2*(y+m*R i+Z i) := by
    rw [show P.D (.inr i) (R i)=2*P.y (.inr i) by simp [R,x,dx]]
    dsimp only [Z]; ring
  let B := (productField Q₂ x y X Y).toSubfield
  have xB : x∈B := IntermediateField.subset_adjoin Q₂ _ (by simp)
  have yB : y∈B := IntermediateField.subset_adjoin Q₂ _ (by simp)
  have XB : X∈B := IntermediateField.subset_adjoin Q₂ _ (by simp)
  have YB : Y∈B := IntermediateField.subset_adjoin Q₂ _ (by simp)
  have rB := B.sub_mem XB xB
  have mB := B.div_mem (B.sub_mem YB yB) rB
  have bB := B.sub_mem (B.sub_mem (B.pow_mem mB 2) (B.mul_mem (natCast_mem B 3) xB)) rB
  have xd := B.add_mem xB B.one_mem
  have xz := B.sub_mem yB xd
  have xh := B.add_mem (B.sub_mem (B.mul_mem (natCast_mem B 3) (B.pow_mem xd 2))
    (B.mul_mem (natCast_mem B 8) xd)) (natCast_mem B 2)
  have xj := B.sub_mem xh (B.mul_mem (natCast_mem B 2) xz)
  have AB : A∈B := B.div_mem (B.mul_mem xj (B.mul_mem (natCast_mem B 2) YB)) (B.mul_mem xz rB)
  have fixedB (i : Fin n) : B≤partialConstants (P.D (.inr i)) := by
    let N : IntermediateField Q₂ F := { partialConstants (P.D (.inr i)) with
      algebraMap_mem' a := (P.D (.inr i)).map_algebraMap a }
    change productField Q₂ x y X Y ≤ N
    apply IntermediateField.adjoin_le_iff.mpr
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    change P.D (.inr i) f=0
    rcases hf with h|h|h|h <;> rw [h] <;> simp [x,y,X,Y,dx,dy]
  obtain ⟨V,res,norms,weights,whole⟩ := joint_rows_data B W r y m b rN ⟨rB,yB,mB,bB⟩ (fun i => P.D (.inr i)) R Z
    fixedB off indep cubic rawR deriv W2 (power _ 14 vr) (power _ 8 vy) vm
    (by change w (b/r)≤1; rw [map_div₀,div_le_one₀ (w.pos_iff.mpr rN),vr]; exact vb)
  have Vbase (c : Q₂) : algebraMap Q₂ F c∈V ↔ ‖c‖≤1 := by
    let u : B := ⟨_,(productField Q₂ x y X Y).algebraMap_mem c⟩
    rw [←base c]
    change algebraMap Q₂ F c∈V ↔ algebraMap Q₂ F c∈W
    rw [←V.valuation_le_one_iff,←W.valuation_le_one_iff]
    simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one] using (res u 1).symm
  have small : V.valuation 2<1 := by
    apply lt_of_not_ge; intro bad
    exact W2.not_ge (by simpa only [Valuation.comap_apply,map_one,map_ofNat] using (res 1 2).mpr (by simpa only [Valuation.comap_apply,map_one,map_ofNat] using bad))
  let L := fun i => (3*R i^2-2*(r+b)*R i+r*b-2*m*Z i)/Z i
  have all (i) : V.valuation (L i)^16=V.valuation 2^7 := by simpa only [L,←deriv] using (whole i).1
  have vAn : V.valuation A^16=V.valuation 2^20 := equivalent_powers res ⟨A,AB⟩ 2 16 20 (power _ 20 vA)
  have product : V.valuation (A*∏ i,L i)^16=V.valuation 2^(20+7*n) := by
    rw [map_mul,map_prod,mul_pow,←Finset.prod_pow,vAn]
    simp only [all,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_add,pow_mul]
  have old (i : Fin 2) (k : Fin n) : P.D (.inr k) (f i)=0 := by
    fin_cases i <;> simp [f,z,d,x,y,r,X,dy,dx]
  have eq := Frame.tail_determinant P.D f Z old (fun i j h => (off i j h).2)
  rw [detA] at eq
  simp_rw [deriv] at eq
  have inStage (g : F) (hg : g∈IntermediateField.adjoin Q₂ (Set.range P.x ∪ Set.range P.y)) :
      g∈stages B R Z Finset.univ := by
    let S := stages B R Z Finset.univ
    have oldB : B ≤ S := fun _ h => Subfield.subset_closure (Or.inl (Or.inl h))
    have Rs (i) : R i∈S := Subfield.subset_closure (Or.inl (Or.inr ⟨i,Finset.mem_univ _,rfl⟩))
    have Zs (i) : Z i∈S := Subfield.subset_closure (Or.inr ⟨i,Finset.mem_univ _,rfl⟩)
    change g∈S
    induction hg using IntermediateField.adjoin_induction with
    | mem a ha =>
      rcases ha with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rcases i with i|i
        · fin_cases i <;> first | exact oldB xB | exact oldB XB
        · rw [show P.x (.inr i)=x+R i by dsimp [R]; ring]; exact S.add_mem (oldB xB) (Rs i)
      · rcases i with i|i
        · fin_cases i <;> first | exact oldB yB | exact oldB YB
        · rw [show P.y (.inr i)=y+m*R i+Z i by dsimp [Z]; ring]
          exact S.add_mem (S.add_mem (oldB yB) (S.mul_mem (oldB mB) (Rs i))) (Zs i)
    | algebraMap a => exact oldB ((productField Q₂ x y X Y).algebraMap_mem a)
    | add _ _ _ _ ih jh => exact S.add_mem ih jh
    | mul _ _ _ _ ih jh => exact S.mul_mem ih jh
    | inv _ _ ih => exact S.inv_mem ih
  let E (a : Fin 2) := P.D (.inl a)
  let D (i : Fin n) := P.D (.inr i)
  let w' := positivePower V.valuation 16 (by decide)
  let γ := V.valuation 2
  have pass {f : F} (hf : f∈B) {p : ℕ} (v : w f≤g^p) : sizeAt V p f := by
    have ord : w (f^16)≤w ((2:F)^p) := by
      rw [map_pow,map_pow,v2,←pow_mul,Nat.mul_comm 16 p,pow_mul]; exact pow_le_pow_left' v 16
    have ord' := (w.isEquiv_valuation_valuationSubring _ _).mp ord
    exact (res ((⟨f,hf⟩:B)^16) ((2:B)^p)).mp ord' |> fun h =>
      (show sizeAt V p f by change V.valuation f^16≤V.valuation 2^p; rw [←map_pow,←map_pow]; exact h)
  have stableA (a : Fin 2) (f : F) (hf : f∈B) : E a f∈B := by
    change f∈productField Q₂ x y X Y at hf
    induction hf using IntermediateField.adjoin_induction with
    | mem k hk =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
      rcases hk with e|e|e|e <;> rw [e] <;> dsimp only [E,x,y,X,Y] <;> first
        | rw [dx]; split <;> first | exact B.zero_mem | exact B.mul_mem (natCast_mem B 2) yB | exact B.mul_mem (natCast_mem B 2) YB
        | rw [dy]; split <;> first | exact B.zero_mem | exact B.sub_mem (B.mul_mem (natCast_mem B 3) (B.pow_mem xB 2)) B.one_mem | exact B.sub_mem (B.mul_mem (natCast_mem B 3) (B.pow_mem XB 2)) B.one_mem
    | algebraMap c => rw [(E a).map_algebraMap]; exact B.zero_mem
    | add _ _ _ _ ih jh => rw [map_add]; exact B.add_mem ih jh
    | mul k l hk hl ih jh =>
      rw [(E a).leibniz,smul_eq_mul,smul_eq_mul]; exact B.add_mem (B.mul_mem hk jh) (B.mul_mem hl ih)
    | inv k hk ih => rw [(E a).leibniz_inv,smul_eq_mul]; exact B.mul_mem (B.neg_mem (B.pow_mem (B.inv_mem hk) 2)) ih
  have normD (i : Fin n) : sizeAt V 24 (D i (R i)) := by
    change w' (D i (R i))≤γ^24
    rw [show D i (R i)=_ from rawR i,map_mul,show w' 2=γ^16 from rfl,show 24=16+8 by decide,pow_add]
    apply mul_le_mul_right
    apply (w'.map_add ..).trans; apply max_le
    · apply (w'.map_add ..).trans; apply max_le
      · exact pass yB vy.le
      · rw [map_mul,show w' (R i)=γ^14 from (weights i).1]
        have wm : w' m ≤1 := by
          change V.valuation m^16≤1
          exact (show V.valuation m^16≤γ^0 from pass (f:=m) mB (by rw [pow_zero]; exact vm)).trans_eq (pow_zero γ)
        exact (mul_le_of_le_one_left zero_le wm).trans (pow_le_pow_of_le_one zero_le small.le (by decide))
    · exact (weights i).2.1.le.trans (pow_le_pow_of_le_one zero_le small.le (by decide))
  have localD (J : Finset (Fin n)) (i : Fin n) (hi : i∈J) :
      D i (R i)∈stages B R Z J ∧ D i (Z i)∈stages B R Z J := by
    let S := stages B R Z J
    have inc : B≤S := fun _ h => Subfield.subset_closure (Or.inl (Or.inl h))
    have sr : R i∈S := Subfield.subset_closure (Or.inl (Or.inr ⟨i,hi,rfl⟩))
    have sz : Z i∈S := Subfield.subset_closure (Or.inr ⟨i,hi,rfl⟩)
    change D i (R i)∈S ∧ D i (Z i)∈S
    rw [show D i (R i)=_ from rawR i,show D i (Z i)=_ from deriv i]
    exact ⟨S.mul_mem (natCast_mem S 2) (S.add_mem (S.add_mem (inc yB) (S.mul_mem (inc mB) sr)) sz),
      S.sub_mem (S.add_mem (S.sub_mem (S.mul_mem (natCast_mem S 3) (S.pow_mem sr 2))
        (S.mul_mem (S.mul_mem (natCast_mem S 2) (S.add_mem (inc rB) (inc bB))) sr)) (S.mul_mem (inc rB) (inc bB)))
        (S.mul_mem (S.mul_mem (natCast_mem S 2) (inc mB)) sz)⟩
  have highRows (a : Fin 2) : ∀ f∈stages B R Z Finset.univ, sizeAt V 10 (corrected (E a) D Z f/f) := by
    let c : F := if a=0 then 1 else 0
    let C : F := if a=1 then 1 else 0
    have rates := anchor_rates w g gp gl v2 x y X Y (cur _) (cur _) wh wd wz vy vY vr
      (show w ((z X Y-z x y)/r)=g^4 from k_eq ▸ vk) vB naB HB HT dt dtT (E a) c C
      (by dsimp [c]; split <;> simp) (by dsimp [C]; split <;> simp)
      (by fin_cases a <;> simp [E,c,x,y,dx]) (by fin_cases a <;> simp [E,c,x,y,dy])
      (by fin_cases a <;> simp [E,C,X,Y,dx]) (by fin_cases a <;> simp [E,C,X,Y,dy])
    let t := E a x
    let q := E a y-m*t
    let l := E a m
    have mt := stableA a _ xB
    have mq := B.sub_mem (stableA a _ yB) (B.mul_mem mB mt)
    have ml := stableA a _ mB
    have atR (i) : E a (R i)= -t := by simp [R,E,t,dx]
    have atZ (i) : E a (Z i)= -q-l*R i := by
      rw [show Z i=P.y (.inr i)-y-m*R i from rfl,map_sub,map_sub,(E a).leibniz,atR]
      have hz : E a (P.y (.inr i))=0 := by simp [E,dy]
      rw [hz,smul_eq_mul,smul_eq_mul]; dsimp only [q,l]; ring
    exact corrected_bound V B R Z D (E a) t q l norms fixedB off (stableA a)
      (fun f hf => pass (B.div_mem (stableA a _ hf) hf) (rates.1 f hf)) mt mq ml atR atZ localD
      (fun i => (weights i).1) (fun i => (weights i).2.2) normD (pass mt rates.2.1)
      (pass mq rates.2.2.1) (pass ml rates.2.2.2)
  have universal (a : Fin 2 ⊕ Fin n → F) (ha : ∀ i, a i∈IntermediateField.adjoin Q₂ (Set.range P.x ∪ Set.range P.y)) :
      V.valuation (Matrix.of (fun i j => P.D j (a i)/a i)).det^16 ≤ γ^(20+7*n) := by
    let M := Matrix.of fun i j => Sum.elim (fun k => corrected (E k) D Z) D j (a i)/a i
    have det : M.det=(Matrix.of (fun i j => P.D j (a i)/a i)).det := by
      rw [show M.det=_ from corrected_det E D Z a]
      congr 1; ext i (j|j) <;> rfl
    change w' _≤_
    rw [←det]
    let cost : Fin 2 ⊕ Fin n → V.ValueGroup := Sum.elim (fun _ => γ^10) (fun _ => γ^7)
    have bound := determinant_bound w' M cost (fun i j => by
      rcases j with j|j
      · exact highRows j _ (inStage _ (ha i))
      · exact (whole j).2 _ (inStage _ (ha i)))
    simpa only [cost,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,←pow_mul,←pow_add] using bound
  refine ⟨V,Vbase,small,universal,?_,?_,?_,?_,?_⟩
  · intro i
    rcases i with i|i
    · fin_cases i
      · exact (facts x y (tr _) (cur _)).2.1
      · exact rN
    · change Z i≠0
      intro hz
      have e := all i
      simp [L,hz] at e
      exact (pow_ne_zero 7 ((V.valuation.pos_iff.mpr (by norm_num : (2:F)≠0)).ne')) e.symm
  · change V.valuation (Matrix.of (fun i j => P.D j (Sum.elim f Z i)/Sum.elim f Z i)).det^16=_
    rw [eq]; exact product

  · change V.valuation (Matrix.of (fun i j : Fin 2 => P.D (.inl j) (f i)/f i)).det^16=_
    rw [detA]; exact vAn
  · exact fun i => (whole i).1
  · exact fun k g hg => (whole k).2 g (inStage g hg)

theorem attained_all_partials (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : P.curve=curve)
    (yn : ∀ i, P.y i≠0) :
    let x := P.x (.inl 0)
    let y := P.y (.inl 0)
    let r := P.x (.inl 1)-x
    let m := (P.y (.inl 1)-y)/r
    let f := Sum.elim (![z x y,r] : Fin 2 → F) (fun i => P.y (.inr i)-y-m*(P.x (.inr i)-x))
    ∃ W : ValuationSubring F, (∀ c : Q₂, algebraMap Q₂ F c ∈ W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      (∀ i, f i≠0) ∧ W.valuation (Matrix.of (fun i j => P.D j (f i)/f i)).det^16 =
        W.valuation 2^(20+7*n) ∧
      W.valuation (Matrix.of (fun i j : Fin 2 => P.D (.inl j) (f (.inl i))/f (.inl i))).det^16=W.valuation 2^20 ∧
      (∀ k, W.valuation (P.D (.inr k) (f (.inr k))/f (.inr k))^16=W.valuation 2^7) ∧
      ∀ k, ∀ g∈IntermediateField.adjoin Q₂ (Set.range P.x ∪ Set.range P.y),
        W.valuation (P.D (.inr k) g/g)^16≤W.valuation 2^7 := by
  obtain ⟨W,base,small,_,data⟩ := sharp_chart P eqE yn
  exact ⟨W,base,small,data⟩

theorem attained_power (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : P.curve=curve)
    (yn : ∀ i, P.y i≠0) :
    let x := P.x (.inl 0)
    let y := P.y (.inl 0)
    let r := P.x (.inl 1)-x
    let m := (P.y (.inl 1)-y)/r
    let f := Sum.elim (![z x y,r] : Fin 2 → F) (fun i => P.y (.inr i)-y-m*(P.x (.inr i)-x))
    ∃ W : ValuationSubring F, (∀ c : Q₂, algebraMap Q₂ F c ∈ W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      (∀ i, f i≠0) ∧ W.valuation (Matrix.of (fun i j => P.D j (f i)/f i)).det^16 =
        W.valuation 2^(20+7*n) := by
  obtain ⟨W,base,two,nonzero,gain,_⟩ := attained_all_partials P eqE yn
  exact ⟨W,base,two,nonzero,gain⟩

end Wave17.M95.E1
end

/-! ## The fifth and sixth determinant witnesses -/

noncomputable section
namespace Wave17.M95.E1
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]

/-- Every factor number here is explicit. The valuations in the two assertions
can differ. In degree two on the fivefold the half-slope scalar misses the
displayed tuple, while in degree one on the sixfold the displayed tuple is exact. -/
theorem five_six_witnesses {G : Type} [Field G] [CharZero G] [Algebra Q₂ G] (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin 3))
    (Q : Frame.ProductChart Q₂ G (Fin 2 ⊕ Fin 4)) (pE : P.curve=curve) (qE : Q.curve=curve)
    (py : ∀ i, P.y i≠0) (qy : ∀ i, Q.y i≠0) :
    (∃ (W : ValuationSubring F) (u : (Fin 2 ⊕ Fin 3) → Fˣ),
      (∀ c : Q₂, algebraMap Q₂ F c∈W ↔ ‖c‖≤1) ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:F))).det
      W.valuation J^16=W.valuation 2^41 ∧ W.valuation J^2<W.valuation ((2:F)^5)) ∧
    (∃ (W : ValuationSubring G) (u : (Fin 2 ⊕ Fin 4) → Gˣ),
      (∀ c : Q₂, algebraMap Q₂ G c∈W ↔ ‖c‖≤1) ∧
      W.valuation (Matrix.of (fun i j => Q.D j (u i)/(u i:G))).det = W.valuation ((2:G)^3)) := by
  constructor
  · obtain ⟨W,hW,small,nonzero,eq⟩ := attained_power P pE py
    let f := Sum.elim (![Wave17.M94.Surface.z (P.x (.inl 0)) (P.y (.inl 0)), P.x (.inl 1)-P.x (.inl 0)] : Fin 2 → F)
      (fun i => P.y (.inr i)-P.y (.inl 0)-
        ((P.y (.inl 1)-P.y (.inl 0))/(P.x (.inl 1)-P.x (.inl 0)))*(P.x (.inr i)-P.x (.inl 0)))
    let J := (Matrix.of (fun i j => P.D j (f i)/f i)).det
    have e : W.valuation J^16=W.valuation 2^41 := eq
    refine ⟨W,fun i => Units.mk0 (f i) (nonzero i),hW,e,?_⟩
    change W.valuation J^2<W.valuation ((2:F)^5)
    rw [map_pow]
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 16≠0)).mp
    rw [← pow_mul,show 2*16=16*2 by decide,pow_mul,e,← pow_mul,← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ (W.valuation.pos_iff.mpr (by norm_num)) small (by decide)
  · obtain ⟨W,hW,_,nonzero,eq⟩ := attained_power Q qE qy
    refine ⟨W,fun i => Units.mk0 _ (nonzero i),hW,?_⟩
    apply (pow_left_inj₀ zero_le zero_le (by decide : 16≠0)).mp
    rw [map_pow,← pow_mul]
    exact eq

end Wave17.M95.E1
end

/-! ## The uniformizer in the first exterior slot -/

noncomputable section
namespace Wave17.M95.Wedge
variable {R E H : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup H] [Module R H]
variable {n : ℕ}

theorem first_slot (A : E [⋀^Fin (n+1)]→ₗ[R] H) (M : Submodule R E) (l : E) :
    inserted A M l = image (A.curryLeft l) M := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,v,rfl⟩
    let z := Function.update (fun j => (v j : E)) i l
    let σ := Equiv.swap (0:Fin (n+1)) i
    have hi (j : Fin n) : σ j.succ ≠ i := fun e => Fin.succ_ne_zero j (σ.injective (e.trans (Equiv.swap_apply_left 0 i).symm))
    let u : Fin n → M := fun j => v (σ j.succ)
    have eq : z ∘ σ = Fin.cons l (fun j => (u j:E)) := by
      funext k; cases k using Fin.cases with
      | zero => simp [z,σ]
      | succ j => simp [z,u,Function.update_of_ne (hi j)]
    have mem : A (z ∘ σ) ∈ image (A.curryLeft l) M :=
      eq ▸ (Submodule.subset_span (Set.mem_range_self u) : (A.curryLeft l) (fun j => (u j:E)) ∈ image (A.curryLeft l) M)
    change A z ∈ _
    by_cases equal : i=0
    · subst i; simpa [σ] using mem
    · rw [A.map_swap z (Ne.symm equal)] at mem
      exact (Submodule.neg_mem_iff _).mp mem
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    let v : Fin (n+1) → M := Fin.cons (0:M) u
    apply Submodule.subset_span
    refine ⟨0,v,congrArg A ?_⟩
    funext k; cases k using Fin.cases <;> simp [v]

end Wave17.M95.Wedge

namespace Wave17.M95
open Wedge KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

def wedgeLeft (n : ℕ) (l : Ω[F⁄K]) : (⋀[F]^n Ω[F⁄K]) →ₗ[W] ⋀[F]^(n+1) Ω[F⁄K] :=
  (exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti F (n+1)).curryLeft l)).restrictScalars W

/-- Multiplication by the uniformizer logarithm is one linear map on the
preceding exterior lattice, with its sign fixed by the first slot. -/
theorem dvr_wedge_left [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) (n : ℕ) :
    image (wedgeMap (K:=K) W (n+1)) (logarithmic W) =
      image (wedgeMap (K:=K) W (n+1)) (ordinary W) ⊔
      (image (wedgeMap (K:=K) W n) (ordinary W)).map (wedgeLeft W n (dlog (uniformizerUnit W π hπ))) := by
  rw [dvr_wedge_expansion W π hπ (n+1),first_slot]
  congr 1
  unfold image
  rw [Submodule.map_span,← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext v
  change _ = exteriorPower.alternatingMapLinearEquiv _ (exteriorPower.ιMulti F n _)
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end Wave17.M95
end

/-! ## The generated function field in every dimension -/

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93 Wave16.M93.Native
open scoped LaurentSeries IntermediateField

/-- Independent generic points of the fixed curve with their invariant partials. -/
structure Factors (ι : Type) [DecidableEq ι] where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [alg : Algebra Q₂ K]
  x : ι → K
  y : ι → K
  D : ι → Derivation Q₂ K K
  ny : ∀ i, y i ≠ 0
  eqn : ∀ i, (y i)^2=(x i)^3-x i
  dx : ∀ i j, D j (x i) = if i=j then 2*y i else 0
  dy : ∀ i j, D j (y i) = if i=j then 3*(x i)^2-1 else 0

attribute [instance] Factors.field Factors.charZero Factors.alg

private def Factors.reindex {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (P : Factors ι)
    (e : κ ≃ ι) : Factors κ where
  K := P.K
  x := P.x ∘ e
  y := P.y ∘ e
  D := P.D ∘ e
  ny i := P.ny _
  eqn i := P.eqn _
  dx i j := by simpa only [Function.comp_apply,Equiv.apply_eq_iff_eq] using P.dx (e i) (e j)
  dy i j := by simpa only [Function.comp_apply,Equiv.apply_eq_iff_eq] using P.dy (e i) (e j)

section
variable {L : Type} [Field L] [CharZero L] [Algebra Q₂ L]
local instance : CharZero L⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=L)).injective
local instance : Algebra Q₂ L⸨X⸩ :=
  ((HahnSeries.C (Γ:=ℤ) (R:=L)).comp (algebraMap Q₂ L)).toAlgebra' (fun _ _ => mul_comm ..)
local instance : Module Q₂ L⸨X⸩ := (inferInstance : Algebra Q₂ L⸨X⸩).toModule
local instance : SMul Q₂ L⸨X⸩ := (inferInstance : Algebra Q₂ L⸨X⸩).toSMul
private abbrev emb : L →+* L⸨X⸩ := HahnSeries.C

private def constantDerivative (A : Derivation Q₂ L L) : Derivation Q₂ L⸨X⸩ L⸨X⸩ where
  toFun f := f.map A.toLinearMap.toAddMonoidHom
  map_add' f g := by ext i; simp
  map_one_eq_zero' := by ext i; by_cases h:i=0 <;> simp [HahnSeries.coeff_one,h]
  map_smul' c f := by
    change ((emb (algebraMap Q₂ L c)*f).map A.toLinearMap.toAddMonoidHom) = emb (algebraMap Q₂ L c)*f.map A.toLinearMap.toAddMonoidHom
    ext i; simp [emb,HahnSeries.C_apply,A.leibniz,A.map_algebraMap,smul_eq_mul]
  leibniz' f g := by
    change (f*g).map _=f*g.map _+g*f.map _
    ext i
    let t:=A.toLinearMap.toAddMonoidHom
    have sub (v:L⸨X⸩) : (v.map t).support⊆v.support := Function.support_comp_subset (map_zero t) _
    rw [mul_comm g (f.map t),HahnSeries.coeff_add,HahnSeries.coeff_mul_right' g.isPWO_support (sub g),HahnSeries.coeff_mul_left' f.isPWO_support (sub f)]
    simp only [HahnSeries.map_coeff,HahnSeries.coeff_mul,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,LinearMap.toAddMonoidHom_coe,Derivation.coeFn_coe,t]
    simp only [mul_comm (g.coeff _) (A (f.coeff _))]

omit [CharZero L] in
private theorem constantDerivative_emb (A : Derivation Q₂ L L) (b : L) :
    constantDerivative A (emb b)=emb (A b) := by
  ext i; by_cases h:i=0 <;> simp [constantDerivative,emb,HahnSeries.C_apply,h]

private def variableDerivative (B : Derivation L L⸨X⸩ L⸨X⸩) : Derivation Q₂ L⸨X⸩ L⸨X⸩ where
  toFun := B
  map_add' := B.map_add
  map_smul' c f := by
    change B (emb (algebraMap Q₂ L c)*f)=emb (algebraMap Q₂ L c)*B f
    have e:=B.map_smul (algebraMap Q₂ L c) f
    rw [Algebra.smul_def,LaurentSeries.algebraMap_apply] at e
    simpa only [emb,HahnSeries.C_mul_eq_smul] using e
  map_one_eq_zero' := B.map_one_eq_zero
  leibniz' := B.leibniz

private def Factors.next {n : ℕ} (P : Factors (Fin n)) : Factors (Fin (n+1)) := by
  let X := Stratum.chartX P.K
  let Y := Stratum.chartY (-1:P.K) 0
  let B := scaleD (differential X Y)⁻¹ (seriesD P.K)
  obtain ⟨c,ny,nn⟩ := Stratum.laurent_model (-1:P.K) 0
  obtain ⟨_,dx,dy⟩ := normalized (-1:P.K) 0 X Y c ny nn
  have ce : Y^2=X^3-X := by simpa [X,Y,sub_eq_add_neg] using c
  have de : B Y=3*X^2-1 := by simpa [B,sub_eq_add_neg] using dy
  have zx (i) : constantDerivative (P.D i) X=0 := by
    ext k; by_cases h:k=(-2) <;> simp [constantDerivative,X,Stratum.chartX,h]
  have zy (i) : constantDerivative (P.D i) Y=0 := by
    let A := constantDerivative (P.D i)
    have h := congrArg A ce
    simp only [map_sub,A.leibniz_pow,show A X=0 from zx i,sub_zero,smul_eq_mul,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp (show Y*A Y=0 by linear_combination h/2)).resolve_left ny
  have outer (a : P.K) : variableDerivative B (emb a)=0 := by
    change B (emb a)=0
    simpa only [LaurentSeries.algebraMap_apply] using B.map_algebraMap a
  have zs (i : Fin n) : (0:Fin (n+1))≠i.succ := (Fin.succ_ne_zero i).symm
  refine { K := P.K⸨X⸩
           x := Fin.cons X (emb ∘ P.x)
           y := Fin.cons Y (emb ∘ P.y)
           D := Fin.cons (variableDerivative B) (constantDerivative ∘ P.D)
           ny := ?_, eqn := ?_, dx := ?_, dy := ?_ }
  · intro i; cases i using Fin.cases with
    | zero => exact ny
    | succ i => exact (_root_.map_ne_zero _).mpr (P.ny i)
  · intro i; cases i using Fin.cases with
    | zero => exact ce
    | succ i => simpa only [Fin.cons_succ,Function.comp_apply,map_pow,map_sub] using congrArg emb (P.eqn i)
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply,zs,Fin.succ_ne_zero,
        Fin.succ_inj,eq_self,ite_true,ite_false]
    · exact dx
    · exact zx _
    · exact outer _
    · rw [constantDerivative_emb,P.dx]
      split <;> simp only [map_mul,map_ofNat,map_zero]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply,zs,Fin.succ_ne_zero,
        Fin.succ_inj,eq_self,ite_true,ite_false]
    · exact de
    · exact zy _
    · exact outer _
    · rw [constantDerivative_emb,P.dy]
      split <;> simp only [map_mul,map_ofNat,map_zero,map_sub,map_pow,map_one]

end

/-- Iterating the Laurent coordinate construction gives a genuinely populated
power in every dimension. -/
def factors : (n : ℕ) → Factors (Fin n)
  | 0 => { K:=Q₂, x:=Fin.elim0, y:=Fin.elim0, D:=Fin.elim0, ny:=fun i => i.elim0,
           eqn:=fun i => i.elim0, dx:=fun i => i.elim0, dy:=fun i => i.elim0 }
  | n+1 => (factors n).next


/-- The ordered coordinate field is the subfield generated by the affine points. -/
abbrev generated {ι : Type} [DecidableEq ι] (P : Factors ι) :=
  IntermediateField.adjoin Q₂ (Set.range P.x ∪ Set.range P.y)

variable {ι : Type} [DecidableEq ι] (P : Factors ι)

private def restrictPartial (j : ι) : Derivation Q₂ (generated P) (generated P) := by
  let T := generated P
  have hx (i : ι) : P.x i ∈ T := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_range_self _))
  have hy (i : ι) : P.y i ∈ T := IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self _))
  have stable (a:P.K) (ha:a∈T) : P.D j a∈T := by
    induction ha using IntermediateField.adjoin_induction with
    | mem a h =>
      rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [P.dx]; split
        · exact T.mul_mem (natCast_mem T _) (hy i)
        · exact T.zero_mem
      · rw [P.dy]; split
        · exact T.sub_mem (T.mul_mem (natCast_mem T _) (T.toSubfield.pow_mem (hx i) 2)) T.one_mem
        · exact T.zero_mem
    | algebraMap a => rw [(P.D j).map_algebraMap]; exact T.zero_mem
    | add x y _ _ ih jh => rw [map_add]; exact T.add_mem ih jh
    | inv x hx ih => rw [(P.D j).leibniz_inv,smul_eq_mul]; exact T.mul_mem (T.neg_mem (T.toSubfield.pow_mem (T.inv_mem hx) 2)) ih
    | mul x y hx hy ih jh => rw [(P.D j).leibniz,smul_eq_mul,smul_eq_mul]; exact T.add_mem (T.mul_mem hx jh) (T.mul_mem hy ih)
  exact { toFun := fun a => ⟨P.D j a,stable a a.property⟩
          map_add' := fun a b => Subtype.ext ((P.D j).map_add ..)
          map_smul' := fun a b => Subtype.ext ((P.D j).map_smul ..)
          map_one_eq_zero' := Subtype.ext (P.D j).map_one_eq_zero
          leibniz' := fun a b => Subtype.ext ((P.D j).leibniz ..) }

def rationalFactors : Factors ι where
  K := generated P
  x i := ⟨P.x i, IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_range_self _))⟩
  y i := ⟨P.y i, IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self _))⟩
  D := restrictPartial P
  ny i := fun h => P.ny i (congrArg Subtype.val h)
  eqn i := Subtype.ext (P.eqn i)
  dx i j := by
    apply Subtype.ext
    split <;> rename_i eq
    · change P.D j (P.x i)=2*P.y i
      simp [P.dx,eq]
    · change P.D j (P.x i)=0
      simp [P.dx,eq]
  dy i j := by
    apply Subtype.ext
    split <;> rename_i eq
    · change P.D j (P.y i)=3*(P.x i)^2-1
      simp [P.dy,eq]
    · change P.D j (P.y i)=0
      simp [P.dy,eq]

theorem rational_generation : generated (rationalFactors P) = ⊤ := by
  let T := generated P
  let N := generated (rationalFactors P)
  have inc : T ≤ N.map T.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro a (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨(rationalFactors P).x i,IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_range_self _)),rfl⟩
    · exact ⟨(rationalFactors P).y i,IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_range_self _)),rfl⟩
  apply top_unique
  intro a _
  obtain ⟨b,hb,eq⟩ := inc a.property
  exact (T.val.injective eq) ▸ hb

def powerFactors (n : ℕ) : Factors (Fin 2 ⊕ Fin n) :=
  rationalFactors ((factors (2+n)).reindex finSumFinEquiv)

theorem power_generation (n : ℕ) : generated (powerFactors n) = ⊤ := rational_generation _

def chart : Frame.ProductChart Q₂ P.K ι where
  curve := curve
  x := P.x
  y := P.y
  D := P.D
  equation i := by simpa [curve,sub_eq_add_neg] using P.eqn i
  dx i j := by simpa [curve] using P.dx i j
  dy i j := by simpa [curve,sub_eq_add_neg] using P.dy i j

end Wave17.M95.E1
end

/-! ## Invariant volume and an attained archive membership -/

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Factors ι)

def invariantForm (i : ι) : Ω[P.K⁄Q₂] := (2*P.y i)⁻¹ • D Q₂ P.K (P.x i)

omit [Fintype ι] in
theorem partial_invariant (i j : ι) :
    (P.D j).liftKaehlerDifferential (invariantForm P i) = if i=j then 1 else 0 := by
  rw [invariantForm,map_smul,Derivation.liftKaehlerDifferential_comp_D,P.dx,smul_eq_mul]
  split
  · exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) (P.ny i))
  · exact mul_zero _

omit [Fintype ι] in
/-- The generic product volume is normalized by the actual invariant vector fields. -/
theorem volume_coordinate {d : ℕ} (e : Fin d ≃ ι) :
    determinantCoordinate (P.D ∘ e) (exteriorPower.ιMulti P.K d (invariantForm P ∘ e))=1 := by
  unfold determinantCoordinate
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change (Matrix.of (fun i j : Fin d => (P.D (e j)).liftKaehlerDifferential (invariantForm P (e i)))).det=1
  simp_rw [partial_invariant,Equiv.apply_eq_iff_eq]
  exact Matrix.det_one

def invariantBasis (gen : generated P=⊤) : Module.Basis ι P.K Ω[P.K⁄Q₂] := by
  let δ := D Q₂ P.K
  let N := Submodule.span P.K (Set.range (invariantForm P))
  have hx (i : ι) : δ (P.x i) ∈ N := by
    have eq : δ (P.x i) = (2*P.y i) • invariantForm P i := by
      rw [invariantForm,smul_smul,mul_inv_cancel₀ (mul_ne_zero (by norm_num) (P.ny i)),one_smul]
    rw [eq]; exact N.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  have hy (i : ι) : δ (P.y i) ∈ N := by
    have eq := congrArg δ (P.eqn i)
    simp only [map_sub,δ.leibniz_pow] at eq
    have e : (2*P.y i) • δ (P.y i) = (3*(P.x i)^2-1) • δ (P.x i) := by linear_combination (norm := module) eq
    have n := mul_ne_zero (by norm_num : (2:P.K)≠0) (P.ny i)
    have mem : (2*P.y i) • δ (P.y i) ∈ N := e ▸ N.smul_mem _ (hx i)
    simpa only [← mul_smul, inv_mul_cancel₀ n,one_smul] using N.smul_mem (2*P.y i)⁻¹ mem
  refine Module.Basis.mk (v:=invariantForm P) (Fintype.linearIndependent_iff.mpr ?_) ?_
  · intro a za j
    have eq := congrArg (P.D j).liftKaehlerDifferential za
    simpa [map_sum,partial_invariant,smul_eq_mul,mul_ite] using eq
  · rw [← KaehlerDifferential.span_range_derivation]
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    have mem : f ∈ generated P := gen ▸ IntermediateField.mem_top
    change δ f ∈ N
    induction mem using IntermediateField.adjoin_induction with
    | mem a ha => rcases ha with ⟨i,rfl⟩ | ⟨i,rfl⟩; exacts [hx i,hy i]
    | algebraMap a => rw [δ.map_algebraMap]; exact N.zero_mem
    | add f g _ _ ih jh => rw [map_add]; exact N.add_mem ih jh
    | inv f _ ih => rw [δ.leibniz_inv]; exact N.smul_mem _ ih
    | mul f g _ _ ih jh => rw [δ.leibniz]; exact N.add_mem (N.smul_mem _ jh) (N.smul_mem _ ih)

theorem rational_dimension (gen : generated P=⊤) :
    FiniteDimensional P.K Ω[P.K⁄Q₂] ∧ Module.finrank P.K Ω[P.K⁄Q₂]=Fintype.card ι :=
  ⟨Module.Finite.of_basis (invariantBasis P gen),Module.finrank_eq_card_basis (invariantBasis P gen)⟩

/-- On a concrete generated dyadic function field in each dimension 2+n, a
single place and explicit rational logarithms attain the stated determinant.
At the same place the corresponding scaled top form belongs to the archive lattice. -/
theorem attained_in_archive (n : ℕ) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ (W : ValuationSubring P.K) (u : (Fin 2 ⊕ Fin n) → P.Kˣ),
      (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:P.K))).det
      W.valuation J^16=W.valuation 2^(20+7*n) ∧ InLogLattice W 1 (J • ω) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  obtain ⟨W,base,small,nonzero,eq⟩ := attained_power (chart P) rfl P.ny
  let x := P.x (.inl 0)
  let y := P.y (.inl 0)
  let r := P.x (.inl 1)-x
  let m := (P.y (.inl 1)-y)/r
  let f := Sum.elim (![Wave17.M94.Surface.z x y,r] : Fin 2 → P.K)
    (fun i => P.y (.inr i)-y-m*(P.x (.inr i)-x))
  let u (i) := Units.mk0 (f i) (nonzero i)
  refine ⟨W,u,base,small,eq,?_⟩
  obtain ⟨fin,dim⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fin
  refine (Frame.indexed_archive W e (by simpa [P] using dim) P.D _ (volume_coordinate P e) _).mpr ⟨u,le_rfl⟩

end Wave17.M95.E1
end

/-! ## Ground-field scalars and invariant volume on the concrete powers -/

noncomputable section
namespace Wave17.M95.E1
open LangSilvermanConjecture.Arithmetic.AbelianHeights

/-- Both quantifiers range over the generated function field. A chosen partial
has the full 7/16 gain on every rational function at the very place realizing
the determinant. -/
theorem attained_direction (n : ℕ) (k : Fin n) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ (W : ValuationSubring P.K) (u : (Fin 2 ⊕ Fin n) → P.Kˣ),
      (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      (∀ f : P.K, W.valuation (P.D (.inr k) f/f)^16≤W.valuation 2^7) ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:P.K))).det
      W.valuation J^16=W.valuation 2^(20+7*n) ∧ InLogLattice W 1 (J • ω) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  obtain ⟨W,base,small,nonzero,eq,_,_,all⟩ := attained_all_partials (chart P) rfl P.ny
  let x := P.x (.inl 0)
  let y := P.y (.inl 0)
  let r := P.x (.inl 1)-x
  let m := (P.y (.inl 1)-y)/r
  let f := Sum.elim (![Wave17.M94.Surface.z x y,r] : Fin 2 → P.K)
    (fun i => P.y (.inr i)-y-m*(P.x (.inr i)-x))
  let u (i) := Units.mk0 (f i) (nonzero i)
  have row (a : P.K) := all k a (show a∈generated P from power_generation n ▸ IntermediateField.mem_top)
  refine ⟨W,u,base,small,row,eq,?_⟩
  obtain ⟨fin,dim⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fin
  exact (Frame.indexed_archive W e (by simpa [P] using dim) P.D _ (volume_coordinate P e) _).mpr ⟨u,le_rfl⟩

private theorem cyclic_five {F : Type} [Field F] [CharZero F] (W : ValuationSubring F)
    (small : W.valuation 2<1) (J : F) (e : W.valuation J^16=W.valuation 2^41) :
    ¬ ∃ a : W, (2:F)^5=(a:F)*J^2 := by
  rintro ⟨a,ha⟩
  have le : W.valuation ((2:F)^5) ≤ W.valuation (J^2) :=
    (W.valuation_le_iff ..).mpr ⟨a,ha.symm⟩
  have strict : W.valuation J^2<W.valuation ((2:F)^5) := by
    rw [map_pow]
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 16≠0)).mp
    rw [← pow_mul,show 2*16=16*2 by decide,pow_mul,e,← pow_mul,← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ (W.valuation.pos_iff.mpr (by norm_num)) small (by decide)
  exact strict.not_ge (by simpa only [map_pow] using le)

/-- The half-slope scalar at tensor degree two misses the cyclic line of this
fivefold determinant. All alternative logarithmic tuples are allowed by the
archive predicate. -/
theorem fivefold_cyclic_obstruction :
    let P := powerFactors 3
    ∃ (W : ValuationSubring P.K) (u : (Fin 2 ⊕ Fin 3) → P.Kˣ),
      (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:P.K))).det
      W.valuation J^16=W.valuation 2^41 ∧ ¬ ∃ a : W, (2:P.K)^5=(a:P.K)*J^2 := by
  let P := powerFactors 3
  obtain ⟨W,u,hW,small,_,eq,_⟩ := attained_direction 3 0
  let J := (Matrix.of (fun i j => P.D j (u i)/(u i:P.K))).det
  have e : W.valuation J^16=W.valuation 2^41 := eq
  exact ⟨W,u,hW,e,cyclic_five W small J e⟩

/-- At the constructed place all ground-field scalars above the attained cost
give actual archive membership. -/
theorem local_power_scalar (n k : ℕ) (bound : 20+7*n≤k*16) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      InLogLattice W 1 ((2:P.K)^k • ω) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  obtain ⟨W,u,hW,small,eq,_⟩ := attained_in_archive n
  obtain ⟨fin,dim⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fin
  refine ⟨W,hW,(Frame.indexed_archive W e (by simpa [P] using dim) P.D _ (volume_coordinate P e) _).mpr ⟨u,?_⟩⟩
  apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 16≠0)).mp
  rw [map_pow,←pow_mul]
  exact (pow_le_pow_of_le_one zero_le small.le bound).trans_eq eq.symm

/-- On the concrete sixfold the scalar is the ground-field element eight. -/
theorem sixfold_eight_in_archive :
    let P := powerFactors 4
    let e := (finSumFinEquiv (m:=2) (n:=4)).symm
    let ω := exteriorPower.ιMulti P.K 6 (invariantForm P ∘ e)
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      InLogLattice W 1 ((2:P.K)^3 • ω) :=
  local_power_scalar 4 3 (by decide)

end Wave17.M95.E1
end

/-! ## Exact optimality with two fixed functions and arbitrary mixed tails -/

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94.Surface LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {F G : Type} [Field F] [LinearOrderedCommGroupWithZero G]

omit [LinearOrderedCommGroupWithZero G] in
private theorem anchor_block {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Algebra K F]
    (D : Fin 2 ⊕ ι → Derivation K F F) (a : Fin 2 → F) (z : ι → F)
    (off : ∀ i j, D (.inr j) (a i)=0) :
    (Matrix.of (fun i j => D j (Sum.elim a z i)/Sum.elim a z i)).det =
      (Matrix.of (fun i j => D (.inl j) (a i)/a i)).det *
        (Matrix.of (fun i j => D (.inr j) (z i)/z i)).det := by
  let A := Matrix.of fun i j => D (.inl j) (a i)/a i
  let C := Matrix.of fun i j => D (.inl j) (z i)/z i
  let M := Matrix.of fun i j => D (.inr j) (z i)/z i
  have eq : Matrix.of (fun i j => D j (Sum.elim a z i)/Sum.elim a z i) = Matrix.fromBlocks A 0 C M := by
    ext (i|i) (j|j) <;> first | rfl | simp [off]
  rw [eq,Matrix.det_fromBlocks_zero₁₂]

variable {n : ℕ}

def firstPair (P : Factors (Fin 2 ⊕ Fin n)) : Fin 2 → P.K :=
  ![z (P.x (.inl 0)) (P.y (.inl 0)),P.x (.inl 1)-P.x (.inl 0)]

def fixedPairDet (P : Factors (Fin 2 ⊕ Fin n)) (v : Fin n → P.Kˣ) : P.K :=
  (Matrix.of fun i j => P.D j (Sum.elim (firstPair P) (fun l => (v l:P.K)) i)/
    Sum.elim (firstPair P) (fun l => (v l:P.K)) i).det

/-- Fix only the first two functions. Every remaining function may depend
rationally on every point and may couple the fresh factors. The optimum in
this class is achieved at one dyadic place on each concrete product. -/
theorem fixed_pair_optimum (n : ℕ) :
    let P := powerFactors n
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      IsGreatest (Set.range fun v : Fin n → P.Kˣ => W.valuation (fixedPairDet P v)^16)
        (W.valuation 2^(20+7*n)) ∧
      (∀ i (f : P.K), W.valuation (P.D (.inr i) f/f)^16 ≤ W.valuation 2^7) := by
  let P := powerFactors n
  let r := P.x (.inl 1)-P.x (.inl 0)
  let m := (P.y (.inl 1)-P.y (.inl 0))/r
  let Z (i : Fin n) := P.y (.inr i)-P.y (.inl 0)-m*(P.x (.inr i)-P.x (.inl 0))
  obtain ⟨W,base,small,nz,att,pair,_,whole⟩ := attained_all_partials (chart P) rfl P.ny
  have rows (i : Fin n) (f : P.K) : W.valuation (P.D (.inr i) f/f)^16 ≤ W.valuation 2^7 :=
    whole i f (show f∈generated P from power_generation n ▸ IntermediateField.mem_top)
  refine ⟨W,base,small,⟨?_,?_⟩,rows⟩
  · let v (i : Fin n) := Units.mk0 (Z i) (nz (.inr i))
    exact ⟨v,att⟩
  · rintro _ ⟨v,rfl⟩
    let a := firstPair P
    let M := Matrix.of (fun i j => P.D (.inr j) (v i)/(v i:P.K))
    let w := positivePower W.valuation 16 (by decide)
    have bound := determinant_bound w M (fun _ => W.valuation 2^7) (fun i j => rows j _)
    have old (i : Fin 2) (j : Fin n) : P.D (.inr j) (a i)=0 := by
      fin_cases i <;> simp [a,firstPair,z,d,P.dx,P.dy]
    change W.valuation (Matrix.of (fun i j => P.D j (Sum.elim a (fun k => (v k:P.K)) i) /
       Sum.elim a (fun k => (v k:P.K)) i)).det^16 ≤ _
    have hpair : W.valuation (Matrix.of (fun i j : Fin 2 => P.D (.inl j) (a i)/a i)).det^16=W.valuation 2^20 := pair
    rw [anchor_block P.D a _ old,map_mul,mul_pow,hpair,pow_add]
    apply mul_le_mul_right
    change w M.det ≤ _
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul] using bound

private theorem span_pairs_principal {F ι : Type} [Field F] (W : ValuationSubring F) (f : ι → F)
    (j : ι) (bound : ∀ a, W.valuation (f a)≤W.valuation (f j)) {x : F}
    (hx : x∈Submodule.span W (Set.range fun v : Fin 2 → ι => f (v 0)*f (v 1))) :
    ∃ c : W, x=(c:F)*(f j)^2 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v,rfl⟩ := h
    obtain ⟨a,ha⟩ := (W.valuation_le_iff ..).mp (bound (v 0))
    obtain ⟨b,hb⟩ := (W.valuation_le_iff ..).mp (bound (v 1))
    exact ⟨a*b,by change f (v 0)*f (v 1)=(a:F)*b*(f j)^2; rw [←ha,←hb]; ring⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,(add_mul ..).symm⟩
  | smul c u _ hu =>
    obtain ⟨a,rfl⟩ := hu
    exact ⟨c*a,(mul_assoc ..).symm⟩

/-- No collection of mixed tails paired with these anchors, including a finite
linear combination of products of two such fivefold wedges, can supply the
half-slope scalar. -/
theorem fivefold_fixed_pair_exclusion :
    let P := powerFactors 3
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      (2:P.K)^5 ∉ Submodule.span W
        (Set.range fun v : Fin 2 → Fin 3 → P.Kˣ => fixedPairDet P (v 0)*fixedPairDet P (v 1)) := by
  let P := powerFactors 3
  obtain ⟨W,base,small,opt,_⟩ := fixed_pair_optimum 3
  obtain ⟨j,hj⟩ := opt.1
  have bound (v) : W.valuation (fixedPairDet P v) ≤ W.valuation (fixedPairDet P j) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 16≠0)).mp ((opt.2 (Set.mem_range_self v)).trans_eq hj.symm)
  refine ⟨W,base,fun h => ?_⟩
  obtain ⟨c,hc⟩ := span_pairs_principal W _ j bound h
  have e : W.valuation (fixedPairDet P j)^16=W.valuation 2^41 := hj
  exact cyclic_five W small _ e ⟨c,hc⟩

end Wave17.M95.E1
end

/-! ## Tangent-line witnesses at an affine centre -/

noncomputable section
namespace Wave17.M95.Frame
variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι] [DecidableEq ι]

private theorem single_column {A : Type*} [CommRing A] (M : Matrix ι ι A) (k : ι)
    (off : ∀ i j, i≠j → j≠k → M i j=0) : M.det=∏ i,M i i := by
  classical
  rw [Matrix.det_apply,Finset.sum_eq_single (1:Equiv.Perm ι)]
  · simp
  · intro σ _ ne
    have moved : ∃ j, j≠k ∧ σ j≠j := by
      by_contra! no
      apply ne
      ext j
      by_cases jk : j=k
      · subst j
        by_contra h
        exact h (σ.injective ((no _ h).trans rfl))
      · exact no j jk
    obtain ⟨j,jk,nj⟩ := moved
    have h : (∏ i,M (σ i) i)=0 := Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ j) (off _ _ nj jk)
    rw [h,smul_zero]
  · simp

variable (P : ProductChart K F ι) (W : ValuationSubring F)

private theorem ordinate_integral (a₁ a₂ a₃ a₄ a₆ x : W) (y : F)
    (eq : y^2+((a₁:F)*x+a₃)*y=(x:F)^3+((a₂:F)*x^2+a₄*x+a₆)) : y∈W := by
  let w := W.valuation
  by_contra ny
  have high : 1<w y := lt_of_not_ge (fun h => ny ((W.valuation_le_one_iff _).mp h))
  have rhs : w ((x:F)^3+((a₂:F)*x^2+a₄*x+a₆))≤1 := (W.valuation_le_one_iff _).mpr
    ((x^3+(a₂*x^2+a₄*x+a₆):W).property)
  have linear : w ((a₁:F)*x+a₃)≤1 := (W.valuation_le_one_iff _).mpr ((a₁*x+a₃:W).property)
  have lower : w (((a₁:F)*x+a₃)*y) < w (y^2) := by
    rw [map_mul,map_pow,pow_two]; exact (mul_lt_mul_iff_left₀ (zero_lt_one.trans high)).mpr (linear.trans_lt high)
  rw [←eq,w.map_add_eq_of_lt_left lower,map_pow] at rhs
  exact (one_lt_pow₀ high (by decide : 2≠0)).not_ge rhs

/-- An affine anchor handles every mixture of affine and infinite points in
a dyadic supersingular chart. At a pole the witness is the tangent-line
residual of the affine anchor. All witnesses use the same anchor. -/
theorem affine_chart_cover [CharP (IsLocalRing.ResidueField W) 2] (k : ι) (anchor : P.x k∈W)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:F)=algebraMap K F P.curve.a₁ ∧ (a₂:F)=algebraMap K F P.curve.a₂ ∧
      (a₃:F)=algebraMap K F P.curve.a₃ ∧ (a₄:F)=algebraMap K F P.curve.a₄ ∧ (a₆:F)=algebraMap K F P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0) :
    let m := (P.D k (P.y k))/(P.D k (P.x k))
    ∃ f : ι → Fˣ, (∀ i, (P.x i∈W → (f i:F)=psiThree (a₁:F) a₂ a₃ a₄ a₆ (P.x i)) ∧
      (P.x i∉W → (f i:F)=P.y i-P.y k-m*(P.x i-P.x k))) ∧
      1 ≤ W.valuation (Matrix.of (fun i j => P.D j (f i)/(f i:F))).det := by
  classical
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := coeff
  let w := W.valuation
  have twoW : IsLocalRing.residue W (2:W)=0 := (map_ofNat _ 2).trans (CharP.cast_eq_zero _ 2)
  have two : w 2<1 := by
    change W.valuation ((2:W):F)<1
    rwa [← W.valuation_lt_one_iff,← IsLocalRing.residue_eq_zero_iff]
  have eq (i) : (P.y i)^2+((a₁:F)*P.x i+a₃)*P.y i=(P.x i)^3+((a₂:F)*(P.x i)^2+a₄*P.x i+a₆) := by
    simpa only [e₁,e₂,e₃,e₄,e₆] using P.equation i
  have xn (i) (hi : P.x i∈W) := ordinate_integral W a₁ a₂ a₃ a₄ a₆ ⟨_,hi⟩ (P.y i) (eq i)
  let X : W := ⟨_,anchor⟩
  let Y : W := ⟨_,xn k anchor⟩
  let U : W := 2*Y+a₁*X+a₃
  let V : W := 3*X^2+2*a₂*X+a₄-a₁*Y
  let m := (V:F)/(U:F)
  have uunit : w (U:F)=1 := (W.valuation_eq_one_iff U).mp
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by simpa [U,twoW,red₁] using red₃))
  have wx (i) : P.D i (P.x i)=2*P.y i+(a₁:F)*P.x i+a₃ := by simp [P.dx,e₁,e₃]
  have wy (i) : P.D i (P.y i)=3*P.x i^2+2*(a₂:F)*P.x i+a₄-(a₁:F)*P.y i := by simp [P.dy,e₁,e₂,e₄]
  have tang : P.D k (P.y k)/P.D k (P.x k)=m := by rw [wx,wy]; rfl
  have int (a : W) : w (a:F)≤1 := (W.valuation_le_one_iff _).mpr a.property
  have mint : w m ≤ 1 := by dsimp only [m]; rw [map_div₀,uunit,div_one]; exact int _
  have constant (j : ι) : P.D j (a₁:F)=0 ∧ P.D j (a₂:F)=0 ∧ P.D j (a₃:F)=0 ∧
      P.D j (a₄:F)=0 ∧ P.D j (a₆:F)=0 := by simp [e₁,e₂,e₃,e₄,e₆,Derivation.map_algebraMap]
  have dm (j : ι) (jk : j≠k) : P.D j m=0 := by
    have h₂ : P.D j 2=0 := (P.D j).map_natCast 2
    have h₃ : P.D j 3=0 := (P.D j).map_natCast 3
    change P.D j ((3*P.x k^2+2*(a₂:F)*P.x k+a₄-(a₁:F)*P.y k)/(2*P.y k+(a₁:F)*P.x k+a₃))=0
    simp [Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,P.dx,P.dy,jk.symm,e₁,e₂,e₃,e₄,h₂,h₃]
  let f (i) : F := if P.x i∈W then psiThree (a₁:F) a₂ a₃ a₄ a₆ (P.x i)
      else P.y i-P.y k-m*(P.x i-P.x k)
  have diag (i : ι) : 1≤w (P.D i (f i)/f i) := by
    by_cases hi : P.x i∈W
    · simpa [f,hi] using (affine_witness W (P.D i) a₁ a₂ a₃ a₄ a₆ ⟨_,hi⟩ ⟨_,xn i hi⟩
        red₁ red₃ (constant i) (eq i) (wx i)).2
    · have ne : i≠k := fun e => hi (e ▸ anchor)
      have h := infinity_depth w (a₁:F) a₂ a₃ a₄ a₆ _ _ (int _) (int _) (int _) (int _) (int _) (eq i)
        (lt_of_not_ge (fun h => hi ((W.valuation_le_one_iff _).mp h)))
      let t := w (P.y i)/w (P.x i)
      have ht : 1<t := h.1
      have parts := infinity_partials w (a₁:F) a₂ a₃ a₄ _ _ t ht (int _) (int _) (int _) (int _) two h.2.1 h.2.2
      have z (q : ℕ) (nz : q≠0) := one_lt_pow₀ ht nz
      have rx : w (P.x i-P.x k)≤t^2 := (w.map_sub ..).trans (max_le h.2.1.le ((int X).trans (z 2 (by decide)).le))
      have ry : w (P.y i-P.y k)≤t^3 := (w.map_sub ..).trans (max_le h.2.2.le ((int Y).trans (z 3 (by decide)).le))
      have residual : w (P.y i-P.y k-m*(P.x i-P.x k))≤t^3 := (w.map_sub ..).trans
        (max_le ry (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le mint).trans (rx.trans (pow_le_pow_right' ht.le (by decide)))))
      have dominates : w (m * P.D i (P.x i)) < w (P.D i (P.y i)) := by
        rw [map_mul,wx,wy,parts.2]
        exact (mul_le_of_le_one_left zero_le mint).trans_lt (parts.1.trans_le (pow_le_pow_right' ht.le (by decide)))
      have gain := residual_gain w (P.D i) (P.x i) (P.y i) (P.x k) (P.y k) m
        (by simp [P.dx,ne.symm]) (by simp [P.dy,ne.symm]) (dm i ne) dominates t (zero_lt_one.trans ht) (by rw [wy]; exact parts.2) residual
      exact ht.le.trans (by simpa [f,hi] using gain)
  have nz (i) : f i≠0 := by intro h; have h' := diag i; simp [h] at h'
  let u (i) := Units.mk0 (f i) (nz i)
  refine ⟨u,fun i => ⟨fun h => by simp [u,f,h],fun h => by simp [u,f,h,tang]⟩,?_⟩
  change 1≤w (Matrix.of fun i j => P.D j (f i)/f i).det
  rw [single_column _ k]
  · rw [map_prod]; exact Finset.one_le_prod (fun i _ => diag i)
  · intro i j ne jk
    change P.D j (f i)/f i=0
    apply div_eq_zero_iff.mpr; left
    by_cases hi : P.x i∈W
    · have h₂ : P.D j 2=0 := (P.D j).map_natCast 2
      have h₃ : P.D j 3=0 := (P.D j).map_natCast 3
      have h₄ : P.D j 4=0 := (P.D j).map_natCast 4
      simp [f,hi,psiThree,Derivation.leibniz,Derivation.leibniz_pow,P.dx,ne,e₁,e₂,e₃,e₄,e₆,h₂,h₃,h₄]
    · simp [f,hi,Derivation.leibniz,P.dx,P.dy,ne,jk.symm,dm j jk]

end Wave17.M95.Frame
end

/-! ## Descent of arbitrary good-frame tuples -/

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]

/-- A good-frame tuple descends to the literal archive lattice whenever its
entries have ground-rational representatives up to constants. Row scaling is
computed before moving back across the valuation restriction. -/
theorem descended_determinant (φ : F →+* E) (u : Lˣ)
    (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*T j (φ x))
    (g : ι → Eˣ) (lifted : ∀ i, ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(g i:E))
    : ∃ f : ι → Fˣ, φ (Matrix.of (fun i j => D j (f i)/(f i:F))).det =
      (algebraMap L E (u:L))^(Fintype.card ι)*(Matrix.of (fun i j => T j (g i)/(g i:E))).det := by
  choose x c eq using lifted
  have nz (i) : x i≠0 := by
    intro h
    have n := mul_ne_zero ((_root_.map_ne_zero (algebraMap L E)).mpr (c i).ne_zero) (g i).ne_zero
    exact n ((eq i).symm.trans (by rw [h,map_zero]))
  let v (i) := Units.mk0 (x i) (nz i)
  let M := Matrix.of (fun i j => D j (v i)/(v i:F))
  let N := Matrix.of (fun i j => T j (g i)/(g i:E))
  let t := algebraMap L E (u:L)
  have cov : φ.mapMatrix M = t • N := by
    ext i j
    change φ (D j (x i)/x i)=t*(T j (g i)/(g i:E))
    rw [map_div₀,compatible,eq i,mul_div_assoc]
    exact congrArg (t * ·) (raw_coordinates (T j) (c i) (g i))
  exact ⟨v,by change φ M.det=t^_ * N.det; rw [RingHom.map_det,cov,Matrix.det_smul]⟩

theorem descend_at_cost (φ : F →+* E) (W : ValuationSubring E) (u : Lˣ)
    (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*T j (φ x))
    {d : ℕ} (index : Fin d ≃ ι) [FiniteDimensional F Ω[F⁄K]] (dim : Module.finrank F Ω[F⁄K]=d)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate (D ∘ index) ω=1)
    (g : ι → Eˣ) (lifted : ∀ i, ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(g i:E))
    (a : F) (cost : W.valuation (φ a) ≤ W.valuation (algebraMap L E (u:L))^d *
      W.valuation (Matrix.of (fun i j => T j (g i)/(g i:E))).det) :
    InLogLattice (W.comap φ) 1 (a • ω) := by
  obtain ⟨v,detM⟩ := descended_determinant φ u D T compatible g lifted
  let M := Matrix.of (fun i j => D j (v i)/(v i:F))
  change φ M.det=_ at detM
  rw [←Fintype.card_congr index,Fintype.card_fin] at detM
  have h : W.valuation (φ a)≤W.valuation (φ M.det) := by
    rw [detM,map_mul,map_pow]; exact cost
  apply (indexed_archive (W.comap φ) index dim D ω frame a).2
  refine ⟨v,?_⟩
  have same : (W.valuation.comap φ).IsEquiv (W.comap φ).valuation := Valuation.isEquiv_of_val_le_one (fun z => by
    rw [Valuation.comap_apply,W.valuation_le_one_iff,(W.comap φ).valuation_le_one_iff]; rfl)
  exact (same _ _).mp h

theorem descend_witness (φ : F →+* E) (W : ValuationSubring E) (u : Lˣ)
    (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*T j (φ x))
    {d : ℕ} (index : Fin d ≃ ι) [FiniteDimensional F Ω[F⁄K]] (dim : Module.finrank F Ω[F⁄K]=d)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate (D ∘ index) ω=1)
    (g : ι → Eˣ) (lifted : ∀ i, ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(g i:E))
    (det : 1≤W.valuation (Matrix.of (fun i j => T j (g i)/(g i:E))).det)
    (a : F) (scalar : W.valuation (φ a) ≤ W.valuation (algebraMap L E (u:L))^d) :
    InLogLattice (W.comap φ) 1 (a • ω) := by
  apply descend_at_cost φ W u D T compatible index dim ω frame g lifted a
  exact scalar.trans (le_mul_of_one_le_right' det)

variable {n : ℕ}

/-- A finite pool of descended witnesses for a prepared all-pole chart. The
coordinate and coefficient hypotheses are the ordinary Weierstrass change of
variables. No membership in a logarithmic lattice is an input. -/
theorem pole_pool_descends (φ : F →+* E) (P : ProductChart L E (Fin 2 ⊕ Fin n))
    (u : Lˣ) (q l c : E) (X Y : (Fin 2 ⊕ Fin n) → F)
    (xmap : ∀ i, φ (X i)=(algebraMap L E (u:L))^2*P.x i+q)
    (ymap : ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*P.y i+(algebraMap L E (u:L))^2*l*P.x i+c)
    (A₁ A₂ A₃ A₄ : F)
    (c₁ : φ A₁=algebraMap L E (u:L)*algebraMap L E P.curve.a₁-2*l)
    (c₂ : φ A₂=(algebraMap L E (u:L))^2*algebraMap L E P.curve.a₂-3*q+φ A₁*l+l^2)
    (c₃ : φ A₃=(algebraMap L E (u:L))^3*algebraMap L E P.curve.a₃-φ A₁*q-2*c)
    (c₄ : φ A₄=(algebraMap L E (u:L))^4*algebraMap L E P.curve.a₄-2*q*φ A₂-3*q^2+l*φ A₃+(c+q*l)*φ A₁+2*l*c)
    (dist : P.x (.inl 1)≠P.x (.inl 0)) (i j : Fin 5) (k : Fin 2 ⊕ Fin n) :
    ∃ (x : F) (w : Lˣ), φ x=algebraMap L E (w:L)*poleWitness P i j k := by
  let t := algebraMap L E (u:L)
  have tN : t≠0 := (_root_.map_ne_zero (algebraMap L E)).mpr u.ne_zero
  let r := P.x (.inl 0)
  let h := P.y (.inl 0)
  let R := P.x (.inl 1)-r
  let m := secant P
  let r₀ := X (.inl 0)
  let h₀ := Y (.inl 0)
  let R₀ := X (.inl 1)-r₀
  let m₀ := (Y (.inl 1)-h₀)/R₀
  have rM : φ r₀=t^2*r+q := xmap _
  have hM : φ h₀=t^3*h+t^2*l*r+c := ymap _
  have RM : φ R₀=t^2*R := by dsimp only [R₀,R]; rw [map_sub,xmap,rM]; ring
  have mM : φ m₀=t*m+l := by
    dsimp only [m₀,m,secant]
    rw [map_div₀,map_sub,ymap,hM,RM]
    have nR : R≠0 := sub_ne_zero.mpr dist
    change _=t*((P.y (.inl 1)-h)/R)+l
    change ((t^3*P.y (.inl 1)+t^2*l*P.x (.inl 1)+c)-(t^3*h+t^2*l*r+c))/(t^2*R)=_
    field_simp [tN,nR]
    dsimp only [R]; ring
  let a := algebraMap L E
  let G : Fin 5 → E := ![b₁ (a P.curve.a₁) m,b₂ (a P.curve.a₁) (a P.curve.a₂) r m,
    b₃ (a P.curve.a₁) (a P.curve.a₃) r h,b₄ (a P.curve.a₁) (a P.curve.a₂) (a P.curve.a₃) (a P.curve.a₄) r h m,R]
  have cov (v z : E) := moving_covariance (a P.curve.a₁) (a P.curve.a₂) (a P.curve.a₃) (a P.curve.a₄)
    t q l c r h m R v z
  have one (z : Fin 5) : ∃ (x : F) (w : Lˣ), φ x=algebraMap L E (w:L)*G z := by
    obtain ⟨e₁,e₂,e₃,e₄,_,_⟩ := cov r h
    change b₁ _ _ = _ at e₁
    fin_cases z
    · exact ⟨b₁ A₁ m₀,u,by simpa [map_ofNat,b₁,c₁,mM,G,a,t] using e₁⟩
    · exact ⟨b₂ A₁ A₂ r₀ m₀,u^2,by simpa [map_ofNat,b₂,c₂,c₁,mM,rM,G,a,t] using e₂⟩
    · exact ⟨b₃ A₁ A₃ r₀ h₀,u^3,by simpa [map_ofNat,b₃,c₃,c₁,hM,rM,G,a,t] using e₃⟩
    · exact ⟨b₄ A₁ A₂ A₃ A₄ r₀ h₀ m₀,u^4,by simpa [map_ofNat,b₄,c₄,c₃,c₂,c₁,rM,hM,mM,G,a,t] using e₄⟩
    · exact ⟨R₀,u^2,by simpa [G,t] using RM⟩
  rcases k with k|k
  · fin_cases k <;> first | exact one i | exact one j
  · refine ⟨Y (.inr k)-h₀-m₀*(X (.inr k)-r₀),u^3,?_⟩
    have e := (cov (P.x (.inr k)) (P.y (.inr k))).2.2.2.2.2
    simpa [poleWitness,map_sub,ymap,xmap,hM,mM,rM,t,r,h,m,secant] using e

end Wave17.M95.Frame
end

/-! ## The native lattice on a prepared dyadic pole chart -/

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]

variable {n : ℕ}

/-- The scaled original form lies in the native archive lattice on every
prepared pole chart with at least six factors. The input estimates concern
only point depths, coefficients, the secant and the Weierstrass coordinate change. -/
theorem prepared_pole_archive (φ : F →+* E) (P : ProductChart L E (Fin 2 ⊕ Fin n))
    (u : Lˣ) (q l c : E) (X Y : (Fin 2 ⊕ Fin n) → F)
    (xmap : ∀ i, φ (X i)=(algebraMap L E (u:L))^2*P.x i+q)
    (ymap : ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*P.y i+(algebraMap L E (u:L))^2*l*P.x i+c)
    (A₁ A₂ A₃ A₄ : F)
    (c₁ : φ A₁=algebraMap L E (u:L)*algebraMap L E P.curve.a₁-2*l)
    (c₂ : φ A₂=(algebraMap L E (u:L))^2*algebraMap L E P.curve.a₂-3*q+φ A₁*l+l^2)
    (c₃ : φ A₃=(algebraMap L E (u:L))^3*algebraMap L E P.curve.a₃-φ A₁*q-2*c)
    (c₄ : φ A₄=(algebraMap L E (u:L))^4*algebraMap L E P.curve.a₄-2*q*φ A₂-3*q^2+l*φ A₃+(c+q*l)*φ A₁+2*l*c)
    (dist : P.x (.inl 1)≠P.x (.inl 0))
    (W : ValuationSubring E) [CharP (IsLocalRing.ResidueField W) 2] (hn : 4 ≤ n)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E P.curve.a₁ ∧ (a₂:E)=algebraMap L E P.curve.a₂ ∧
      (a₃:E)=algebraMap L E P.curve.a₃ ∧ (a₄:E)=algebraMap L E P.curve.a₄ ∧
      (a₆:E)=algebraMap L E P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    (poles : ∀ i, 1 < W.valuation (P.x i))
    (order₁ : depth P W (.inl 0) ≤ depth P W (.inl 1))
    (order₂ : ∀ i : Fin n, depth P W (.inl 1) ≤ depth P W (.inr i))
    (slope : W.valuation (secant P) ≤ depth P W (.inl 1))
    (D : (Fin 2 ⊕ Fin n) → Derivation K F F)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*P.D j (φ x))
    [FiniteDimensional F Ω[F⁄K]] (dim : Module.finrank F Ω[F⁄K]=2+n)
    (ω : ⋀[F]^(2+n) Ω[F⁄K])
    (frame : determinantCoordinate (D ∘ (finSumFinEquiv (m:=2) (n:=n)).symm) ω=1)
    (a : F) (scalar : W.valuation (φ a) ≤ W.valuation (algebraMap L E (u:L))^(2+n)) :
    InLogLattice (W.comap φ) 1 (a • ω) := by
  obtain ⟨i,j,g,hw,bound⟩ := pole_chart_cover P W hn a₁ a₂ a₃ a₄ a₆ coeff red₁ red₃ poles order₁ order₂ dist slope
  apply descend_witness φ W u D P.D compatible _ dim ω frame g _ bound a scalar
  intro k
  rw [hw k]
  exact pole_pool_descends φ P u q l c X Y xmap ymap A₁ A₂ A₃ A₄ c₁ c₂ c₃ c₄ dist i j k

end Wave17.M95.Frame
end

/-! ## A single node in the archive sum -/

noncomputable section
namespace Wave17.M95.Node
open AlgebraicGeometry CategoryTheory NumberField
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting (Node nodeSum)

/-- Passing from a local node contribution to the literal global sum requires
the other fibres to have no nodes and this geometric fibre to have just one. -/
theorem nodeSum_single {E : Type} [Field E] [NumberField E] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (𝓞 E))) (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (q : Node f P.asIdeal) (m : ℕ) (thickness : q.1.2=m)
    (one : ∀ z : Node f P.asIdeal, z=q)
    (away : ∀ Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Q≠P → IsEmpty (Node f Q.asIdeal)) :
    nodeSum f = (m:ℝ)*Real.log (Ideal.absNorm P.asIdeal) := by
  unfold nodeSum
  rw [finsum_eq_single _ P (by intro Q ne; let _ := away Q ne; exact finsum_of_isEmpty _)]
  rw [finsum_eq_single _ q (by intro z ne; exact (ne (one z)).elim),thickness]

end Wave17.M95.Node
end

/-! ## Ground-field witnesses at an affine centre -/

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]

/-- Every valuation with an affine centre on at least one factor gives literal
archive membership over the original field. The raw division polynomial and
the raw tangent residuals descend through every translation and shear. -/
theorem affine_lifted_cover (φ : F →+* E) (P : ProductChart L E ι)
    (u : Lˣ) (q l c : E) (X Y : ι → F)
    (xmap : ∀ i, φ (X i)=(algebraMap L E (u:L))^2*P.x i+q)
    (ymap : ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*P.y i+(algebraMap L E (u:L))^2*l*P.x i+c)
    (A₁ A₂ A₃ A₄ A₆ : F)
    (c₁ : φ A₁=algebraMap L E (u:L)*algebraMap L E P.curve.a₁-2*l)
    (c₂ : φ A₂=(algebraMap L E (u:L))^2*algebraMap L E P.curve.a₂-3*q+φ A₁*l+l^2)
    (c₃ : φ A₃=(algebraMap L E (u:L))^3*algebraMap L E P.curve.a₃-φ A₁*q-2*c)
    (c₄ : φ A₄=(algebraMap L E (u:L))^4*algebraMap L E P.curve.a₄-2*q*φ A₂-3*q^2+l*φ A₃+(c+q*l)*φ A₁+2*l*c)
    (c₆ : φ A₆=(algebraMap L E (u:L))^6*algebraMap L E P.curve.a₆-q*φ A₄-q^2*φ A₂-q^3+
      c*φ A₃+q*c*φ A₁+c^2)
    (W : ValuationSubring E) [CharP (IsLocalRing.ResidueField W) 2] (k : ι) (anchor : P.x k∈W)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E P.curve.a₁ ∧ (a₂:E)=algebraMap L E P.curve.a₂ ∧
      (a₃:E)=algebraMap L E P.curve.a₃ ∧ (a₄:E)=algebraMap L E P.curve.a₄ ∧ (a₆:E)=algebraMap L E P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    : ∃ g : ι → Eˣ, 1≤W.valuation (Matrix.of (fun i j => P.D j (g i)/(g i:E))).det ∧
      ∀ i, ∃ (x:F) (c:Lˣ), φ x=algebraMap L E (c:L)*(g i:E) := by
  obtain ⟨g,fg,bound⟩ := affine_chart_cover P W k anchor a₁ a₂ a₃ a₄ a₆ coeff red₁ red₃
  refine ⟨g,bound,?_⟩
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := coeff
  let t := algebraMap L E (u:L)
  have tN : t≠0 := (_root_.map_ne_zero (algebraMap L E)).mpr u.ne_zero
  let U₀ := 2*Y k+A₁*X k+A₃
  let V₀ := 3*(X k)^2+2*A₂*X k+A₄-A₁*Y k
  let U := 2*P.y k+(a₁:E)*P.x k+a₃
  let V := 3*(P.x k)^2+2*(a₂:E)*P.x k+a₄-(a₁:E)*P.y k
  have Ueq : φ U₀=t^3*U := by simp [U₀,U,t,map_ofNat,xmap,ymap,c₃,c₁,e₁,e₃]; ring
  have Veq : φ V₀=t^4*V+t^3*l*U := by
    simp [V₀,V,U,t,map_ofNat,xmap,ymap,c₄,c₃,c₂,c₁,e₁,e₂,e₃,e₄]
    ring
  have un : U≠0 := by
    let Xk : W := ⟨_,anchor⟩
    have curve : (P.y k)^2+((a₁:E)*P.x k+a₃)*P.y k=(P.x k)^3+((a₂:E)*(P.x k)^2+a₄*P.x k+a₆) := by
      simpa only [e₁,e₂,e₃,e₄,e₆] using P.equation k
    have ymem := ordinate_integral W a₁ a₂ a₃ a₄ a₆ Xk _ curve
    let Yk : W := ⟨_,ymem⟩
    let Uw : W := 2*Yk+a₁*Xk+a₃
    have two : IsLocalRing.residue W (2:W)=0 := (map_ofNat _ 2).trans (CharP.cast_eq_zero _ 2)
    have n : IsLocalRing.residue W Uw≠0 := by simpa [Uw,two,red₁] using red₃
    intro hz
    exact n (by rw [show Uw=0 from Subtype.ext hz,map_zero])
  have tan : φ (V₀/U₀)=t*(V/U)+l := by rw [map_div₀,Veq,Ueq]; field_simp [tN,un]
  have vX : P.D k (P.x k)=U := by simp [P.dx,U,e₁,e₃]
  have vY : P.D k (P.y k)=V := by simp [P.dy,V,e₁,e₂,e₄]
  intro i
  by_cases hi : P.x i∈W
  · refine ⟨psiThree A₁ A₂ A₃ A₄ A₆ (X i),u^8,?_⟩
    rw [(fg i).1 hi]
    have cov := psiThree_covariance (a₁:E) a₂ a₃ a₄ a₆ t q l c (P.x i)
    simpa [psiThree,map_ofNat,xmap,c₆,c₄,c₃,c₂,c₁,e₁,e₂,e₃,e₄,e₆,t] using cov
  · refine ⟨Y i-Y k-(V₀/U₀)*(X i-X k),u^3,?_⟩
    rw [(fg i).2 hi,vX,vY,map_sub,map_sub,map_mul,map_sub,tan,ymap,ymap,xmap,xmap]
    simp only [Units.val_pow_eq_pow_val, map_pow]
    dsimp only [t]; ring

theorem affine_chart_archive (φ : F →+* E) (P : ProductChart L E ι)
    (u : Lˣ) (q l c : E) (X Y : ι → F)
    (xmap : ∀ i, φ (X i)=(algebraMap L E (u:L))^2*P.x i+q)
    (ymap : ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*P.y i+(algebraMap L E (u:L))^2*l*P.x i+c)
    (A₁ A₂ A₃ A₄ A₆ : F)
    (c₁ : φ A₁=algebraMap L E (u:L)*algebraMap L E P.curve.a₁-2*l)
    (c₂ : φ A₂=(algebraMap L E (u:L))^2*algebraMap L E P.curve.a₂-3*q+φ A₁*l+l^2)
    (c₃ : φ A₃=(algebraMap L E (u:L))^3*algebraMap L E P.curve.a₃-φ A₁*q-2*c)
    (c₄ : φ A₄=(algebraMap L E (u:L))^4*algebraMap L E P.curve.a₄-2*q*φ A₂-3*q^2+l*φ A₃+(c+q*l)*φ A₁+2*l*c)
    (c₆ : φ A₆=(algebraMap L E (u:L))^6*algebraMap L E P.curve.a₆-q*φ A₄-q^2*φ A₂-q^3+
      c*φ A₃+q*c*φ A₁+c^2)
    (W : ValuationSubring E) [CharP (IsLocalRing.ResidueField W) 2] (k : ι) (anchor : P.x k∈W)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E P.curve.a₁ ∧ (a₂:E)=algebraMap L E P.curve.a₂ ∧
      (a₃:E)=algebraMap L E P.curve.a₃ ∧ (a₄:E)=algebraMap L E P.curve.a₄ ∧ (a₆:E)=algebraMap L E P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    (D : ι → Derivation K F F) (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*P.D j (φ x))
    {d : ℕ} (index : Fin d ≃ ι) [FiniteDimensional F Ω[F⁄K]] (dim : Module.finrank F Ω[F⁄K]=d)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate (D ∘ index) ω=1)
    (a : F) (scalar : W.valuation (φ a) ≤ W.valuation (algebraMap L E (u:L))^d) :
    InLogLattice (W.comap φ) 1 (a • ω) := by
  obtain ⟨g,bound,lifted⟩ := affine_lifted_cover φ P u q l c X Y xmap ymap A₁ A₂ A₃ A₄ A₆ c₁ c₂ c₃ c₄ c₆ W k anchor a₁ a₂ a₃ a₄ a₆ coeff red₁ red₃
  exact descend_witness φ W u D P.D compatible index dim ω frame g lifted bound a scalar

end Wave17.M95.Frame
end

/-! ## Invariant differentials of secant addition -/

noncomputable section
namespace Wave17.M95.Frame

variable {F : Type} [Field F]

/-- Coordinates of the sum with a fixed point, on the unequal-abscissa chart. -/
def chordX (a₁ a₂ x X m : F) := m^2+a₁*m-a₂-x-X
def chordY (a₁ a₃ x y m z : F) := -y-m*(z-x)-a₁*z-a₃

private theorem chord_root (a₁ a₂ a₃ a₄ a₆ x y X Y : F)
    (diff : X≠x)
    (P : y^2+(a₁*x+a₃)*y=x^3+(a₂*x^2+a₄*x+a₆))
    (Q : Y^2+(a₁*X+a₃)*Y=X^3+(a₂*X^2+a₄*X+a₆)) :
    let m := (Y-y)/(X-x)
    let z := chordX a₁ a₂ x X m
    let b := chordY a₁ a₃ x y m z
    (∀ t : F, (t^3+(a₂*t^2+a₄*t+a₆))-(y+m*(t-x))^2-(a₁*t+a₃)*(y+m*(t-x))=
      (t-x)*(t-X)*(t-z)) ∧ b^2+(a₁*z+a₃)*b=z^3+(a₂*z^2+a₄*z+a₆) ∧
    (3*x^2+2*a₂*x+a₄-a₁*y)-m*(2*y+a₁*x+a₃)=(x-X)*(x-z) ∧
    (3*X^2+2*a₂*X+a₄-a₁*Y)-m*(2*Y+a₁*X+a₃)=(X-x)*(X-z) := by
  let m := (Y-y)/(X-x)
  let z := chordX a₁ a₂ x X m
  have mn : m*(X-x)=Y-y := div_mul_cancel₀ _ (sub_ne_zero.mpr diff)
  have line : Y=y+m*(X-x) := by linear_combination -mn
  have coef : a₄ - 2*m*y + 2*m^2*x - a₁*y+a₁*m*x-a₃*m=x*X+x*z+X*z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
    rw [line] at Q
    dsimp only [z,chordX]
    linear_combination P-Q
  have root (t : F) : (t^3+(a₂*t^2+a₄*t+a₆))-(y+m*(t-x))^2-(a₁*t+a₃)*(y+m*(t-x))=
      (t-x)*(t-X)*(t-z) := by
    dsimp only [z,chordX] at *
    linear_combination (t-x)*coef-P
  refine ⟨root,?_,?_,?_⟩
  · have atz := root z
    change (chordY a₁ a₃ x y m z)^2+_=_
    unfold chordY
    linear_combination -atz
  · change _=(x-X)*(x-z)
    dsimp only [z,chordX] at coef ⊢
    linear_combination coef
  · change (3*X^2+2*a₂*X+a₄-a₁*Y)-m*(2*Y+a₁*X+a₃)=(X-x)*(X-z)
    rw [line]
    dsimp only [z,chordX] at coef ⊢
    linear_combination coef

/-- Differentiating the group law in either argument transports the invariant
vector field. The two velocities may be scaled independently. -/
theorem chord_differentials {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (a₁ a₂ a₃ a₄ a₆ x y X Y c e : F)
    (diff : X≠x) (P : y^2+(a₁*x+a₃)*y=x^3+(a₂*x^2+a₄*x+a₆))
    (Q : Y^2+(a₁*X+a₃)*Y=X^3+(a₂*X^2+a₄*X+a₆))
    (fix : D a₁=0 ∧ D a₂=0 ∧ D a₃=0)
    (dx : D x=c*(2*y+a₁*x+a₃)) (dy : D y=c*(3*x^2+2*a₂*x+a₄-a₁*y))
    (dX : D X=e*(2*Y+a₁*X+a₃)) (dY : D Y=e*(3*X^2+2*a₂*X+a₄-a₁*Y)) :
    let m := (Y-y)/(X-x)
    let z := chordX a₁ a₂ x X m
    let b := chordY a₁ a₃ x y m z
    b^2+(a₁*z+a₃)*b=z^3+(a₂*z^2+a₄*z+a₆) ∧
    D z=(c+e)*(2*b+a₁*z+a₃) ∧ D b=(c+e)*(3*z^2+2*a₂*z+a₄-a₁*b) := by
  let m := (Y-y)/(X-x)
  let z := chordX a₁ a₂ x X m
  let b := chordY a₁ a₃ x y m z
  obtain ⟨_,eqn,hx,hX⟩ := chord_root a₁ a₂ a₃ a₄ a₆ x y X Y diff P Q
  change _-m*_=(x-X)*(x-z) at hx
  change _-m*_=(X-x)*(X-z) at hX
  have r := sub_ne_zero.mpr diff
  have mn : m*(X-x)=Y-y := div_mul_cancel₀ _ r
  have dm : D m=c*(x-z)+e*(X-z) := by
    have h := congrArg D mn
    simp only [D.leibniz,map_sub,smul_eq_mul,dx,dy,dX,dY] at h
    apply mul_right_cancel₀ r
    linear_combination h-c*hx+e*hX
  have dz : D z=(c+e)*(2*b+a₁*z+a₃) := by
    change D (m^2+a₁*m-a₂-x-X)=_
    simp only [map_add,map_sub,D.leibniz,D.leibniz_pow,dx,dX,dm,fix.1,fix.2.1,smul_eq_mul,nsmul_eq_mul]
    dsimp only [b,chordY]
    linear_combination 2*e*mn
  refine ⟨eqn,dz,?_⟩
  change D (-y-m*(z-x)-a₁*z-a₃)=_
  simp only [map_neg,map_sub,D.leibniz,dx,dy,dm,dz,fix.1,fix.2.2,smul_eq_mul]
  change _=(c+e)*(3*z^2+2*a₂*z+a₄-a₁*b)
  dsimp only [b,chordY,z,chordX] at *
  linear_combination -(2*c+e)*hx

end Wave17.M95.Frame
end

/-! ## Adding the anchor to several factors -/

noncomputable section
namespace Wave17.M95.Frame
variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι] [DecidableEq ι]

private def anchorCoefficient (k : ι) (S : Finset ι) (j : ι) : F := if j=k then 1 else if j∈S then -1 else 0

def shear (D : ι → Derivation K F F) (k : ι) (S : Finset ι) (j : ι) : Derivation K F F :=
  if j=k then ∑ l, anchorCoefficient (F:=F) k S l • D l else D j

private theorem shear_axes (D : ι → Derivation K F F) (k : ι) (S : Finset ι) (nk : k∉S)
    (f h : ι → F) (axis : ∀ i j, D j (f i)=(if i=j then h i else 0) + if i∈S ∧ k=j then h i else 0) :
    ∀ i j, shear D k S j (f i)=if i=j then h i else 0 := by
  intro i j
  by_cases jk : j=k
  · subst j
    have sum : shear D k S k (f i) = anchorCoefficient (F:=F) k S i*h i + if i∈S then anchorCoefficient (F:=F) k S k*h i else 0 := by
      by_cases si : i∈S <;> simp [shear,axis,si,mul_add,Finset.sum_add_distrib,mul_ite]
    rw [sum]
    by_cases ik : i=k <;> by_cases si : i∈S <;> simp_all [anchorCoefficient]
  · simp [shear,jk,axis,Ne.symm jk]

/-- Subtracting the selected columns from the anchor column preserves every
logarithmic Jacobian of a tuple on the original field. -/
theorem shear_determinant (D : ι → Derivation K F F) (k : ι) (S : Finset ι) (f : ι → F) :
    (Matrix.of fun i j => shear D k S j (f i)/f i).det =
      (Matrix.of fun i j => D j (f i)/f i).det := by
  let M := Matrix.of fun i j => D j (f i)/f i
  have e : (Matrix.of fun i j => shear D k S j (f i)/f i) =
      M.updateCol k (fun row => ∑ j, (anchorCoefficient (F:=F) k S j) • M row j) := by
    ext i j
    by_cases jk : j=k
    · subst j
      simp [shear,M,Matrix.updateCol,Finset.sum_div,mul_div_assoc]
    · simp [shear,M,Matrix.updateCol,jk]
  rw [e,Matrix.det_updateCol_sum]; simp [anchorCoefficient,M]

variable (P : ProductChart K F ι)

def anchorSlope (i k : ι) := (P.y i-P.y k)/(P.x i-P.x k)

def shiftedX (k : ι) (S : Finset ι) (i : ι) := if i∈S then
  chordX (algebraMap K F P.curve.a₁) (algebraMap K F P.curve.a₂) (P.x k) (P.x i) (anchorSlope P i k) else P.x i

def shiftedY (k : ι) (S : Finset ι) (i : ι) := if i∈S then
  chordY (algebraMap K F P.curve.a₁) (algebraMap K F P.curve.a₃) (P.x k) (P.y k) (anchorSlope P i k) (shiftedX P k S i) else P.y i

/-- Replace each selected point by its sum with the anchor. Its coordinate
vector fields are the determinant-one change of the original partials. -/
def translateFactors (k : ι) (S : Finset ι) (nk : k∉S) (diff : ∀ i∈S, P.x i≠P.x k) : ProductChart K F ι := by
  let φ := algebraMap K F
  let x := shiftedX P k S
  let y := shiftedY P k S
  let U (i : ι) := 2*y i+φ P.curve.a₁*x i+φ P.curve.a₃
  let V (i : ι) := 3*(x i)^2+2*φ P.curve.a₂*x i+φ P.curve.a₄-φ P.curve.a₁*y i
  let eqn (i : ι) := (y i)^2+(φ P.curve.a₁*x i+φ P.curve.a₃)*y i=
    (x i)^3+(φ P.curve.a₂*(x i)^2+φ P.curve.a₄*x i+φ P.curve.a₆)
  have all (i j : ι) : eqn i ∧
      P.D j (x i)=(if i=j then U i else 0)+(if i∈S ∧ k=j then U i else 0) ∧
      P.D j (y i)=(if i=j then V i else 0)+if i∈S ∧ k=j then V i else 0 := by
    by_cases si : i∈S
    · let c : F := if k=j then 1 else 0
      let e : F := if i=j then 1 else 0
      have hd := chord_differentials (P.D j) (φ P.curve.a₁) (φ P.curve.a₂) (φ P.curve.a₃)
        (φ P.curve.a₄) (φ P.curve.a₆) (P.x k) (P.y k) (P.x i) (P.y i) c e (diff i si)
        (P.equation k) (P.equation i) (by simp [φ,Derivation.map_algebraMap])
        (by simp [P.dx,c,φ,ite_mul]) (by simp [P.dy,c,φ,ite_mul])
        (by simp [P.dx,e,φ,ite_mul]) (by simp [P.dy,e,φ,ite_mul])
      simpa only [eqn,U,V,x,y,shiftedY,shiftedX,anchorSlope,si, ↓reduceIte, true_and,
        c,e,add_mul,ite_mul,one_mul,zero_mul,add_comm] using hd
    · simpa [eqn,x,y,U,V,shiftedX,shiftedY,si,φ] using And.intro (P.equation i) (And.intro (P.dx i j) (P.dy i j))
  exact {
    curve := P.curve
    x := x
    y := y
    D := shear P.D k S
    equation := fun i => (all i i).1
    dx := shear_axes P.D k S nk x U (fun i j => (all i j).2.1)
    dy := shear_axes P.D k S nk y V (fun i j => (all i j).2.2) }

end Wave17.M95.Frame
end

/-! ## Preparation of every all-pole valuation -/

noncomputable section
namespace Wave17.M95.Frame
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def ProductChart.reindex {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (P : ProductChart K F ι) (e : κ ≃ ι) : ProductChart K F κ where
  curve := P.curve
  x := P.x ∘ e
  y := P.y ∘ e
  D := P.D ∘ e
  equation i := P.equation _
  dx i j := by simpa using P.dx (e i) (e j)
  dy i j := by simpa using P.dy (e i) (e j)

private theorem perm_pair {ι : Type} [DecidableEq ι] (a b k j : ι) (ab : a≠b) (kj : k≠j) :
    ∃ e : Equiv.Perm ι, e a=k ∧ e b=j := by
  let p := Equiv.swap a k
  have pa : p a=k := Equiv.swap_apply_left ..
  have ne : a≠p.symm j := fun h => kj (pa ▸ (congrArg p h).trans (p.apply_symm_apply j))
  refine ⟨(Equiv.swap b (p.symm j)).trans p,?_,?_⟩
  · change p (Equiv.swap b (p.symm j) a)=k
    rw [Equiv.swap_apply_of_ne_of_ne ab ne,pa]
  · change p (Equiv.swap b (p.symm j) b)=j
    rw [Equiv.swap_apply_left,p.apply_symm_apply]

variable {n : ℕ} (P : ProductChart K F (Fin 2 ⊕ Fin n)) (W : ValuationSubring F)

/-- At an all-pole valuation, adding the shallowest point to each point with
an oversized secant and reordering gives the two ordered anchors. The new
coordinates remain rational and the change of vector fields has determinant one. -/
theorem prepare_poles (inj : Function.Injective P.x)
    (integral : ∀ a∈({P.curve.a₁,P.curve.a₂,P.curve.a₃,P.curve.a₄,P.curve.a₆} : Set K), algebraMap K F a∈W)
    (poles : ∀ i, 1<W.valuation (P.x i)) :
    ∃ (k : Fin 2 ⊕ Fin n) (S : Finset (Fin 2 ⊕ Fin n)) (nk : k∉S) (sep : ∀ i∈S,P.x i≠P.x k)
      (e : Equiv.Perm (Fin 2 ⊕ Fin n)),
      let Q := (translateFactors P k S nk sep).reindex e
      (∀ i, 1<W.valuation (Q.x i)) ∧ depth Q W (.inl 0) ≤ depth Q W (.inl 1) ∧
      (∀ i : Fin n, depth Q W (.inl 1) ≤ depth Q W (.inr i)) ∧ Q.x (.inl 1)≠Q.x (.inl 0) ∧
      W.valuation (secant Q)≤depth Q W (.inl 1) := by
  let w := W.valuation
  let φ := algebraMap K F
  have int (a) (ha : a∈({P.curve.a₁,P.curve.a₂,P.curve.a₃,P.curve.a₄,P.curve.a₆}:Set K)) : w (φ a)≤1 :=
    (W.valuation_le_one_iff _).2 (integral a ha)
  have v₁ := int P.curve.a₁ (by simp)
  have v₂ := int P.curve.a₂ (by simp)
  have v₃ := int P.curve.a₃ (by simp)
  have v₄ := int P.curve.a₄ (by simp)
  have v₆ := int P.curve.a₆ (by simp)
  have vals (i) := infinity_depth w _ _ _ _ _ _ _ v₁ v₂ v₃ v₄ v₆ (P.equation i) (poles i)
  obtain ⟨k,_,least⟩ := Finset.univ.exists_min_image (depth P W) ⟨Sum.inl 0,Finset.mem_univ _⟩
  let S := Finset.univ.filter (fun i => i≠k ∧ depth P W i<w (anchorSlope P i k))
  have sel (i) : i∈S ↔ i≠k ∧ depth P W i<w (anchorSlope P i k) := by simp [S]
  have nk : k∉S := fun h => ((sel k).1 h).1 rfl
  have sep (i) (si : i∈S) := inj.ne ((sel i).1 si).1
  let Q := translateFactors P k S nk sep
  have xk : Q.x k=P.x k := by change shiftedX P k S k=_; simp [shiftedX,nk]
  have yk : Q.y k=P.y k := by change shiftedY P k S k=_; simp [shiftedY,nk]
  have dk : depth Q W k=depth P W k := by change w (Q.y k)/w (Q.x k)=_; rw [xk,yk]
  have atPoint (i) : 1<w (Q.x i) ∧ depth Q W k≤depth Q W i ∧
      (i≠k → Q.x i≠Q.x k ∧ w (anchorSlope Q i k)≤depth Q W i) := by
    have le := least i (Finset.mem_univ i)
    by_cases si : i∈S
    · let t := depth P W i
      let m := anchorSlope P i k
      have big : t<w m := ((sel i).1 si).2
      have ht : 1<t := (vals i).1
      have curve : (Q.y i)^2+(φ P.curve.a₁*Q.x i+φ P.curve.a₃)*Q.y i=
        (Q.x i)^3+(φ P.curve.a₂*(Q.x i)^2+φ P.curve.a₄*Q.x i+φ P.curve.a₆) := Q.equation i
      have xi : Q.x i=chordX (φ P.curve.a₁) (φ P.curve.a₂) (P.x k) (P.x i) m := by
        change shiftedX P k S i=_; simp [shiftedX,si,m,φ]
      rw [xi] at curve
      obtain ⟨vx,vy,sl⟩ := replace_large_secant w _ _ _ _ _ (P.x k) (P.y k) (P.x i) m (Q.y i) t ht.le
        v₁ v₂ v₃ v₄ v₆ ((vals k).2.1.le.trans (pow_le_pow_left' le 2)) ((vals k).2.2.le.trans (pow_le_pow_left' le 3))
        (vals i).2.1.le big curve
      change w (chordX _ _ _ _ _)=_ at vx
      rw [←xi] at vx
      have pos := one_lt_pow₀ (ht.trans big) (by decide : 2≠0)
      have dn : depth Q W i=w m := by
        change w (Q.y i)/w (Q.x i)=w m
        rw [vy,vx,div_eq_iff (pow_ne_zero _ (zero_lt_one.trans (ht.trans big)).ne'),←pow_succ']
      refine ⟨pos.trans_eq vx.symm,dk.le.trans (le.trans (big.le.trans_eq dn.symm)),fun _ => ⟨?_,?_⟩⟩
      · intro h
        have eq := congrArg w (h.trans xk)
        rw [vx,(vals k).2.1] at eq
        exact (pow_lt_pow_left₀ (le.trans_lt big) zero_le (by decide : 2≠0)).ne eq.symm
      · change w ((Q.y i-Q.y k)/(Q.x i-Q.x k))≤_
        rw [xk,yk,xi,dn]; exact sl.le
    · have xi : Q.x i=P.x i := by change shiftedX P k S i=_; simp [shiftedX,si]
      have yi : Q.y i=P.y i := by change shiftedY P k S i=_; simp [shiftedY,si]
      have di : depth Q W i=depth P W i := by change w (Q.y i)/w (Q.x i)=_; rw [xi,yi]
      refine ⟨(poles i).trans_eq (congrArg w xi).symm,dk.le.trans (le.trans_eq di.symm),fun ne => ⟨?_,?_⟩⟩
      · rw [xi,xk]; exact inj.ne ne
      · change w ((Q.y i-Q.y k)/(Q.x i-Q.x k))≤_
        rw [yi,yk,xi,xk,di]; exact le_of_not_gt (fun hi => si ((sel i).2 ⟨ne,hi⟩))
  let a : Fin 2 ⊕ Fin n := .inl 0
  let b : Fin 2 ⊕ Fin n := .inl 1
  have ab : a≠b := fun h => (by decide : (0:Fin 2)≠1) (Sum.inl.inj h)
  have non : (Finset.univ.erase k).Nonempty := by
    by_cases ak : a=k
    · exact ⟨b,Finset.mem_erase.mpr ⟨ak ▸ ab.symm,Finset.mem_univ _⟩⟩
    · exact ⟨a,Finset.mem_erase.mpr ⟨ak,Finset.mem_univ _⟩⟩
  obtain ⟨j,jmem,sec⟩ := (Finset.univ.erase k).exists_min_image (depth Q W) non
  have jk := (Finset.mem_erase.mp jmem).1
  obtain ⟨e,ek,ej⟩ := perm_pair a b k j ab jk.symm
  refine ⟨k,S,nk,sep,e,fun i => (atPoint (e i)).1,?_,?_,?_,?_⟩
  · change depth Q W (e a)≤depth Q W (e b); rw [ek,ej]; exact (atPoint j).2.1
  · intro l
    change depth Q W (e b)≤depth Q W (e (.inr l)); rw [ej]
    exact sec _ (Finset.mem_erase.mpr ⟨fun eq => Sum.inr_ne_inl (e.injective (eq.trans ek.symm)),Finset.mem_univ _⟩)
  · change Q.x (e b)≠Q.x (e a); rw [ek,ej]; exact ((atPoint j).2.2 jk).1
  · change w (anchorSlope Q (e b) (e a))≤depth Q W (e b); rw [ek,ej]; exact ((atPoint j).2.2 jk).2

end Wave17.M95.Frame
end

/-! ## The archive upper bound at every dyadic supersingular centre -/

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]

/-- The raw Weierstrass coordinates over the original field, with the usual
translation, shear and scaling to a model over the larger constant field. -/
structure RawModel (φ : F →+* E) (P : ProductChart L E ι) (u : Lˣ) where
  q : E
  l : E
  c : E
  X : ι → F
  Y : ι → F
  A : WeierstrassCurve F
  xmap : ∀ i, φ (X i)=(algebraMap L E (u:L))^2*P.x i+q
  ymap : ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*P.y i+(algebraMap L E (u:L))^2*l*P.x i+c
  c₁ : φ A.a₁=algebraMap L E (u:L)*algebraMap L E P.curve.a₁-2*l
  c₂ : φ A.a₂=(algebraMap L E (u:L))^2*algebraMap L E P.curve.a₂-3*q+φ A.a₁*l+l^2
  c₃ : φ A.a₃=(algebraMap L E (u:L))^3*algebraMap L E P.curve.a₃-φ A.a₁*q-2*c
  c₄ : φ A.a₄=(algebraMap L E (u:L))^4*algebraMap L E P.curve.a₄-2*q*φ A.a₂-3*q^2+l*φ A.a₃+(c+q*l)*φ A.a₁+2*l*c
  c₆ : φ A.a₆=(algebraMap L E (u:L))^6*algebraMap L E P.curve.a₆-q*φ A.a₄-q^2*φ A.a₂-q^3+c*φ A.a₃+q*c*φ A.a₁+c^2

variable {φ : F →+* E} {P : ProductChart L E ι} {u : Lˣ}

/-- The simultaneous additions on the good model have rational coordinates
over the raw field. This is the secant addition law under a Weierstrass change. -/
theorem RawModel.shifted_explicit (B : RawModel φ P u) (k : ι) (S : Finset ι)
    (nk : k∉S) (sep : ∀ i∈S,P.x i≠P.x k) :
    let Q := translateFactors P k S nk sep
    let M (i : ι) := (B.Y i-B.Y k)/(B.X i-B.X k)
    let X (i : ι) := if i∈S then chordX B.A.a₁ B.A.a₂ (B.X k) (B.X i) (M i) else B.X i
    let Y (i : ι) := if i∈S then chordY B.A.a₁ B.A.a₃ (B.X k) (B.Y k) (M i) (X i) else B.Y i
    (∀ i, φ (X i)=(algebraMap L E (u:L))^2*Q.x i+B.q) ∧
      ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*Q.y i+(algebraMap L E (u:L))^2*B.l*Q.x i+B.c := by
  let t := algebraMap L E (u:L)
  let M (i : ι) := (B.Y i-B.Y k)/(B.X i-B.X k)
  let X (i : ι) := if i∈S then chordX B.A.a₁ B.A.a₂ (B.X k) (B.X i) (M i) else B.X i
  let Y (i : ι) := if i∈S then chordY B.A.a₁ B.A.a₃ (B.X k) (B.Y k) (M i) (X i) else B.Y i
  have n : t≠0 := (_root_.map_ne_zero (algebraMap L E)).mpr u.ne_zero
  have sec (i) (h : i∈S) : φ (M i)=t*anchorSlope P i k+B.l := by
    dsimp only [M,anchorSlope]; rw [map_div₀,map_sub,map_sub,B.ymap,B.ymap,B.xmap,B.xmap]
    change ((t^3*P.y i+t^2*B.l*P.x i+B.c)-(t^3*P.y k+t^2*B.l*P.x k+B.c)) /
      ((t^2*P.x i+B.q)-(t^2*P.x k+B.q)) = _
    rw [show (t^2*P.x i+B.q)-(t^2*P.x k+B.q)=t^2*(P.x i-P.x k) by ring]
    field_simp [n,sub_ne_zero.mpr (sep i h)]; ring
  have xeq (i) : φ (X i)=t^2*shiftedX P k S i+B.q := by
    by_cases h : i∈S
    · simp [X,shiftedX,h,chordX,B.c₂,B.c₁,B.xmap,sec i h,t]; ring
    · simpa [X,shiftedX,h,t] using B.xmap i
  refine ⟨xeq,fun i => ?_⟩
  change φ (Y i)=t^3*shiftedY P k S i+t^2*B.l*shiftedX P k S i+B.c
  by_cases h : i∈S
  · simp [Y,h,shiftedY,chordY,B.c₃,B.c₁,B.xmap,B.ymap,sec i h,xeq,t]; ring
  · simpa [Y,h,shiftedY,shiftedX,t] using B.ymap i

theorem RawModel.shifted_coordinates (B : RawModel φ P u) (k : ι) (S : Finset ι)
    (nk : k∉S) (sep : ∀ i∈S,P.x i≠P.x k) :
    let Q := translateFactors P k S nk sep
    ∃ (X Y : ι → F), (∀ i, φ (X i)=(algebraMap L E (u:L))^2*Q.x i+B.q) ∧
      ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*Q.y i+(algebraMap L E (u:L))^2*B.l*Q.x i+B.c := by
  obtain ⟨x,y⟩ := B.shifted_explicit k S nk sep
  exact ⟨_,_,x,y⟩

variable {n : ℕ}

/-- All extending valuations with this dyadic supersingular good model satisfy
the archive test in every dimension at least six. Both affine and pole centres
are included. Point order, generic secant bounds and successful witnesses are conclusions. -/
theorem dyadic_stabilization (φ : F →+* E) (P : ProductChart L E (Fin 2 ⊕ Fin n))
    [CharZero E] (u : Lˣ) (B : RawModel φ P u) (W : ValuationSubring E)
    [CharP (IsLocalRing.ResidueField W) 2] (hn : 4≤n) (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E P.curve.a₁ ∧ (a₂:E)=algebraMap L E P.curve.a₂ ∧
      (a₃:E)=algebraMap L E P.curve.a₃ ∧ (a₄:E)=algebraMap L E P.curve.a₄ ∧ (a₆:E)=algebraMap L E P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    (D : (Fin 2 ⊕ Fin n) → Derivation K F F)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*P.D j (φ x))
    [FiniteDimensional F Ω[F⁄K]] (dim : Module.finrank F Ω[F⁄K]=2+n)
    (ω : ⋀[F]^(2+n) Ω[F⁄K])
    (frame : determinantCoordinate (D ∘ (finSumFinEquiv (m:=2) (n:=n)).symm) ω=1)
    (a : F) (scalar : W.valuation (φ a)≤W.valuation (algebraMap L E (u:L))^(2+n)) :
    InLogLattice (W.comap φ) 1 (a • ω) := by
  classical
  by_cases affine : ∃ i, P.x i∈W
  · obtain ⟨i,hi⟩ := affine
    exact affine_chart_archive φ P u B.q B.l B.c B.X B.Y B.xmap B.ymap _ _ _ _ _ B.c₁ B.c₂ B.c₃ B.c₄ B.c₆
      W i hi _ _ _ _ _ coeff red₁ red₃ D compatible _ dim ω frame a scalar
  let w := W.valuation
  have poles (i) : 1<w (P.x i) := lt_of_not_ge (fun h => affine ⟨i,(W.valuation_le_one_iff _).mp h⟩)
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := coeff
  have coeInt (z : W) : w (z:E)≤1 := (W.valuation_le_one_iff _).mpr z.property
  have integers (b) (hb : b∈({P.curve.a₁,P.curve.a₂,P.curve.a₃,P.curve.a₄,P.curve.a₆}:Set L)) : algebraMap L E b∈W := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> simp only [←e₁,←e₂,←e₃,←e₄,←e₆,SetLike.coe_mem]
  have two : w (2:E)<1 := by
    change W.valuation ((2:W):E)<1
    rw [← ValuationSubring.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff]
    exact (map_ofNat (IsLocalRing.residue W) 2).trans (CharP.cast_eq_zero _ 2)
  have inj : Function.Injective P.x := by
    intro i j eq
    by_contra ne
    change i≠j at ne
    have dx : P.D i (P.x i)=0 := (congrArg (P.D i) eq).trans (by simp [P.dx,ne.symm])
    have U : 2*P.y i+algebraMap L E P.curve.a₁*P.x i+algebraMap L E P.curve.a₃=0 := by simpa [P.dx] using dx
    have dTwo : P.D i 2=0 := (P.D i).map_natCast 2
    have dd : P.D i (2*P.y i+algebraMap L E P.curve.a₁*P.x i+algebraMap L E P.curve.a₃)=P.D i 0 := congrArg (P.D i) U
    simp only [map_zero,map_add,Derivation.leibniz,dTwo,Derivation.map_algebraMap,
      smul_eq_mul,dx,mul_zero,add_zero] at dd
    have dy : P.D i (P.y i)=0 := (mul_eq_zero.mp dd).resolve_left (by norm_num)
    have eqn : P.y i^2+((a₁:E)*P.x i+a₃)*P.y i=P.x i^3+((a₂:E)*P.x i^2+a₄*P.x i+a₆) := by
      simpa only [e₁,e₂,e₃,e₄,e₆] using P.equation i
    obtain ⟨hp,vx,vy⟩ := infinity_depth w _ _ _ _ _ _ _ (coeInt a₁) (coeInt a₂) (coeInt a₃) (coeInt a₄) (coeInt a₆) eqn (poles i)
    have h := (infinity_partials w (a₁:E) a₂ a₃ a₄ _ _ _ hp (coeInt a₁) (coeInt a₂) (coeInt a₃) (coeInt a₄) two vx vy).2
    have zero : 3*(P.x i)^2+2*(a₂:E)*P.x i+a₄-(a₁:E)*P.y i=0 := by simpa [P.dy,e₁,e₂,e₄] using dy
    rw [zero,map_zero] at h
    exact (pow_pos (zero_lt_one.trans hp) 4).ne' h.symm
  obtain ⟨k,S,nk,sep,e,all,le₁,le₂,diff,slope⟩ := prepare_poles P W inj integers poles
  let T := translateFactors P k S nk sep
  let Q := T.reindex e
  obtain ⟨i,j,g,witness,bound⟩ := pole_chart_cover Q W hn a₁ a₂ a₃ a₄ a₆ ⟨e₁,e₂,e₃,e₄,e₆⟩ red₁ red₃ all le₁ le₂ diff slope
  obtain ⟨X,Y,xmap,ymap⟩ := B.shifted_coordinates k S nk sep
  let f := g ∘ e.symm
  have lifts (h) : ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(f h:E) := by
    change ∃ (x:F) (c:Lˣ), φ x=algebraMap L E (c:L)*(g (e.symm h):E)
    rw [witness (e.symm h)]
    exact pole_pool_descends φ Q u B.q B.l B.c (X ∘ e) (Y ∘ e) (fun b => xmap _) (fun b => ymap _)
      _ _ _ _ B.c₁ B.c₂ B.c₃ B.c₄ diff i j _
  apply descend_witness φ W u D P.D compatible _ dim ω frame f lifts _ a scalar
  let M := Matrix.of fun i j => shear P.D k S j (f i)/(f i:E)
  have reindex : (Matrix.of fun i j => Q.D j (g i)/(g i:E))=M.submatrix e e := by
    ext i j
    change shear P.D k S (e j) (g i)/(g i:E) = shear P.D k S (e j) (g (e.symm (e i)))/(g (e.symm (e i)):E)
    rw [e.symm_apply_apply]
  rw [reindex,Matrix.det_submatrix_equiv_self] at bound
  exact bound.trans_eq (congrArg w (shear_determinant P.D k S (fun i => (f i:E))))

end Wave17.M95.Frame
end

/-! ## A finite good-model extension of each concrete dyadic power -/

noncomputable section
namespace Wave17.M95.E1
variable {F E : Type} [Field F] [Field E]

/-- Every valuation of the function field can be prolonged through the finite
good-model extension, with exactly its original valuation ring on restriction. -/
theorem prolong_ring (φ : F →+* E) (V : ValuationSubring F) :
    ∃ W : ValuationSubring E, W.comap φ=V := by
  let f := φ.comp V.subtype
  obtain ⟨W,mem,h⟩ := IsLocalRing.exists_factor_valuationRing f
  let l := f.codRestrict W.toSubring mem
  have localMap : IsLocalHom l := h
  refine ⟨W,?_⟩
  ext x
  change φ x∈W ↔ x∈V
  refine ⟨fun hx => ?_,fun hx => mem ⟨x,hx⟩⟩
  by_contra hn
  have inv := (V.mem_or_inv_mem x).resolve_left hn
  have xn : x≠0 := fun h => hn (h ▸ V.zero_mem)
  let a : V := ⟨_,inv⟩
  have au : IsUnit (l a) := isUnit_iff_exists_inv.mpr ⟨⟨_,hx⟩,Subtype.ext (by change φ x⁻¹ * φ x=1; rw [←map_mul,inv_mul_cancel₀ xn,map_one])⟩
  obtain ⟨v,hv⟩ := (isUnit_map_iff l a).mp au
  have back : (((v⁻¹:Vˣ):V):F)=x := by
    have e := congrArg (V.subtype) v.mul_inv
    change ((v:V):F)*(((v⁻¹:Vˣ):V):F)=1 at e
    rw [hv] at e
    change x⁻¹*_=1 at e
    exact ((inv_mul_eq_one₀ xn).mp e).symm
  exact hn (back ▸ ((v⁻¹:Vˣ):V).property)

/-- The three good-model constants already lie in a finite extension. -/
theorem finite_flex (F : Type) [Field F] [CharZero F] :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      ∃ u r b : E, u^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ b^2=r^3-r := by
  classical
  obtain ⟨u,r,b,hu,hr,hb,_⟩ := Wave16.M93.Quartic.exists_good_model (K:=AlgebraicClosure F)
  let s : Finset (AlgebraicClosure F) := {u,r,b}
  let E := IntermediateField.adjoin F (s:Set (AlgebraicClosure F))
  have incl (a) (ha : a∈s) : a∈E := IntermediateField.subset_adjoin F _ ha
  refine ⟨E,IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),
    ⟨u,incl _ (by simp [s])⟩,⟨r,incl _ (by simp [s])⟩,⟨b,incl _ (by simp [s])⟩,
    Subtype.ext hu,Subtype.ext hr,Subtype.ext hb⟩

private theorem lift_partial [CharZero F] [Algebra F E] [FiniteDimensional F E]
    {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) :
    ∃ δ : Derivation ℤ E E, ∀ x, δ (algebraMap F E x)=algebraMap F E (D x) := by
  let : Differential F := ⟨D.restrictScalars ℤ⟩
  let := Differential.differentialFiniteDimensional F E
  let : DifferentialAlgebra F E := Differential.differentialAlgebraFiniteDimensional
  exact ⟨Differential.deriv,DifferentialAlgebra.deriv_algebraMap⟩

private def constants {ι : Type} (δ : ι → Derivation ℤ E E) : Subfield E where
  carrier := {x | ∀ j, δ j x=0}
  one_mem' _ := Derivation.map_one_eq_zero _
  zero_mem' _ := map_zero _
  add_mem' ha hb j := by rw [map_add,ha j,hb j,add_zero]
  mul_mem' ha hb j := by rw [Derivation.leibniz,ha j,hb j,smul_zero,smul_zero,add_zero]
  neg_mem' ha j := by rw [map_neg,ha j,neg_zero]
  inv_mem' a ha j := by change δ j a⁻¹=0; rw [Derivation.leibniz_inv,ha j,smul_zero]

private def overConstants {ι : Type} (δ : ι → Derivation ℤ E E) (j : ι) : Derivation (constants δ) E E where
  toFun := δ j
  map_add' := (δ j).map_add
  map_smul' a x := by change δ j ((a:E)*x)=(a:E)*δ j x; rw [Derivation.leibniz,a.property j,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := (δ j).map_one_eq_zero
  leibniz' := (δ j).leibniz

private theorem flex_constants [CharZero E] (δ : Derivation ℤ E E) (u r b : E)
    (hu : u^2=2) (hr : 3*r^4-6*r^2-1=0) (hb : b^2=r^3-r) : δ u=0 ∧ δ r=0 ∧ δ b=0 := by
  have un : u≠0 := by rintro rfl; norm_num at hu
  have rn : r≠0 := by rintro rfl; norm_num at hr
  have r1 : r^2≠1 := by intro h; rw [show r^4=(r^2)^2 by ring,h] at hr; norm_num at hr
  have bn := (Wave16.M93.Quartic.flex_data r b hr hb).1
  have two : δ 2=0 := δ.map_natCast 2
  have three : δ 3=0 := δ.map_natCast 3
  have six : δ 6=0 := δ.map_natCast 6
  have U := congrArg δ hu; have R := congrArg δ hr; have B := congrArg δ hb
  simp only [δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,two] at U
  simp only [map_sub,δ.leibniz,δ.leibniz_pow,δ.map_one_eq_zero,map_zero,three,six,smul_eq_mul,nsmul_eq_mul] at R
  have cut : 12*r*(r^2-1)*δ r=0 := by linear_combination R
  have zr := (mul_eq_zero.mp cut).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) rn) (sub_ne_zero.mpr r1))
  simp only [map_sub,δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,zr,mul_zero,sub_self] at B
  exact ⟨(mul_eq_zero.mp (show 2*u*δ u=0 by linear_combination U)).resolve_left (mul_ne_zero (by norm_num) un),zr,
    (mul_eq_zero.mp (show 2*b*δ b=0 by linear_combination B)).resolve_left (mul_ne_zero (by norm_num) bn)⟩

/-- The good equation, its actual coordinate vector fields, and the raw descent
data exist simultaneously over a finite extension of the product field. -/
theorem good_chart_coordinates {ι : Type} [Fintype ι] [DecidableEq ι] (P : Factors ι)
    {E : Type} [Field E] [CharZero E] [Algebra P.K E] [FiniteDimensional P.K E]
    (U R B : E) (hu : U^2=2) (hr : 3*R^4-6*R^2-1=0) (hb : B^2=R^3-R) :
    ∃ (C : Subfield E) (u : Cˣ) (r b : C) (Q : Frame.ProductChart C E ι),
      (u:C)^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ b^2=r^3-r ∧
      Q.curve=Wave16.M93.Quartic.good (u:C) r b ∧
      (∃ B : Frame.RawModel (algebraMap P.K E) Q u, B.X=P.x ∧ B.Y=P.y ∧
        B.A=(curve.baseChange P.K)) ∧
      (∀ i, algebraMap P.K E (P.x i)=((u:C):E)^2*Q.x i+(r:E)) ∧
      (∀ i, algebraMap P.K E (P.y i)=((u:C):E)^3*Q.y i+((u:C):E)^2*((3*(r:E)^2-1)/(2*(b:E)))*Q.x i+(b:E)) ∧
      (∀ c : Q₂, algebraMap P.K E (algebraMap Q₂ P.K c)∈C) ∧
      ∀ j x, algebraMap P.K E (P.D j x)=(algebraMap C E (u:C))*Q.D j (algebraMap P.K E x) := by
  choose δ commute using fun j => lift_partial (E:=E) (P.D j)
  let C := constants δ
  have fixed (j) := flex_constants (δ j) U R B hu hr hb
  have un : U≠0 := by rintro rfl; norm_num at hu
  let uC : C := ⟨U,fun j => (fixed j).1⟩
  let rC : C := ⟨R,fun j => (fixed j).2.1⟩
  let bC : C := ⟨B,fun j => (fixed j).2.2⟩
  let u : Cˣ := Units.mk0 uC (fun e => un (congrArg C.subtype e))
  let s := (3*R^2-1)/(2*B)
  obtain ⟨bn,ss,_⟩ := Wave16.M93.Quartic.flex_data R B hr hb
  change s^2=3*R at ss
  have bs : 2*B*s=3*R^2-1 := by dsimp only [s]; field_simp
  let φ := algebraMap P.K E
  let x i := (φ (P.x i)-R)/U^2
  let y i := (φ (P.y i)-B-s*U^2*x i)/U^3
  have xx (i) : φ (P.x i)=U^2*x i+R := by dsimp only [x]; field_simp; ring
  have yy (i) : φ (P.y i)=U^3*y i+U^2*s*x i+B := by dsimp only [y]; field_simp; ring
  let A := Wave16.M93.Quartic.good uC rC bC
  let T (j) : Derivation C E E := U⁻¹ • overConstants δ j
  have lift (j) (z : E) : T j z=U⁻¹*δ j z := rfl
  have w (j i) : δ j (φ (P.x i))=if i=j then 2*φ (P.y i) else 0 := by rw [commute,P.dx]; split <;> simp [φ,map_ofNat]
  have v (j i) : δ j (φ (P.y i))=if i=j then 3*φ (P.x i)^2-1 else 0 := by rw [commute,P.dy]; split <;> simp [φ,map_ofNat]
  have ds (j) : δ j s=0 := by
    have d₂ : δ j 2=0 := (δ j).map_natCast 2
    have d₃ : δ j 3=0 := (δ j).map_natCast 3
    simp [s,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,fixed,d₂,d₃]
  have dx (i j) : T j (x i)=if i=j then 2*y i+(2*s/U)*x i+2*B/U^3 else 0 := by
    rw [lift]; change U⁻¹*δ j ((φ (P.x i)-R)/U^2)=_
    rw [(δ j).leibniz_div_const _ _ (by simp [Derivation.leibniz_pow,fixed]),map_sub,(fixed j).2.1,w]
    by_cases ij : i=j
    · subst j; simp [yy i,smul_eq_mul]; field_simp
    · simp [ij]
  have dy (i j) : T j (y i)=if i=j then 3*x i^2-(2*s/U)*y i else 0 := by
    have dU : T j U=0 := by rw [lift,(fixed j).1,mul_zero]
    have dB : T j B=0 := by rw [lift,(fixed j).2.2,mul_zero]
    have dS : T j s=0 := by rw [lift,ds,mul_zero]
    have dY : T j (φ (P.y i))=U⁻¹*(if i=j then 3*φ (P.x i)^2-1 else 0) := by rw [lift,v]
    change T j ((φ (P.y i)-B-s*U^2*x i)/U^3)=_
    rw [(T j).leibniz_div_const _ _ (by simp [Derivation.leibniz_pow,dU])]
    simp only [map_sub,Derivation.leibniz,Derivation.leibniz_pow,dY,dB,dS,dU,dx,smul_eq_mul,mul_zero,nsmul_zero,add_zero,sub_zero]
    by_cases ij : i=j
    · subst j; simp only [↓reduceIte,xx]
      field_simp [un]
      linear_combination -bs-2*U^2*x i*ss
    · simp [ij]
  let Q : Frame.ProductChart C E ι := {
    curve := A
    x := x
    y := y
    D := T
    equation := fun i => by
      have ce : (φ (P.y i))^2=(φ (P.x i))^3-φ (P.x i) := by simpa [φ] using congrArg φ (P.eqn i)
      rw [xx,yy] at ce
      have ce' : (B+s*U^2*x i+U^3*y i)^2=(R+U^2*x i)^3-(R+U^2*x i) := by linear_combination ce
      have h := ((Wave16.M93.Quartic.good_model U R B hu hr hb).2.1 (x i) (y i)).1 ce'
      change (y i)^2+((2*s/U)*x i+2*B/U^3)*y i=(x i)^3+(0*x i^2+0*x i+0)
      linear_combination h
    dx := fun i j => dx i j
    dy := fun i j => by
      change T j (y i)=if i=j then 3*x i^2+2*0*x i+0-(2*s/U)*y i else 0
      simpa only [mul_zero,zero_mul,add_zero] using dy i j }
  refine ⟨C,u,rC,bC,Q,Subtype.ext hu,Subtype.ext hr,Subtype.ext hb,rfl,?_,xx,yy,?_,?_⟩
  · refine ⟨{
      q := R
      l := s
      c := B
      X := P.x
      Y := P.y
      A := (⟨0,0,0,-1,0⟩ : WeierstrassCurve P.K)
      xmap := xx
      ymap := yy
      c₁ := by change φ 0=U*(2*s/U)-2*s; rw [map_zero]; field_simp; ring
      c₂ := by change φ 0=U^2*0-3*R+φ 0*s+s^2; rw [map_zero]; linear_combination -ss
      c₃ := by change φ 0=U^3*(2*B/U^3)-φ 0*R-2*B; rw [map_zero]; field_simp; ring
      c₄ := by change φ (-1)=U^4*0-2*R*φ 0-3*R^2+s*φ 0+(B+R*s)*φ 0+2*s*B; simp; linear_combination -bs
      c₆ := by change φ 0=U^6*0-R*φ (-1)-R^2*φ 0-R^3+B*φ 0+R*B*φ 0+B^2; simp; linear_combination -hb },rfl,rfl,by ext <;> simp [curve]⟩
  · intro c j
    rw [commute,Derivation.map_algebraMap,map_zero]
  · intro j f
    change φ (P.D j f)=U*T j (φ f)
    rw [lift,commute]; dsimp only [φ]; field_simp

theorem good_chart {ι : Type} [Fintype ι] [DecidableEq ι] (P : Factors ι)
    {E : Type} [Field E] [CharZero E] [Algebra P.K E] [FiniteDimensional P.K E]
    (U R B : E) (hu : U^2=2) (hr : 3*R^4-6*R^2-1=0) (hb : B^2=R^3-R) :
    ∃ (C : Subfield E) (u : Cˣ) (r b : C) (Q : Frame.ProductChart C E ι),
      (u:C)^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ b^2=r^3-r ∧
      Q.curve=Wave16.M93.Quartic.good (u:C) r b ∧
      Nonempty (Frame.RawModel (algebraMap P.K E) Q u) ∧
      (∀ i, algebraMap P.K E (P.x i)=((u:C):E)^2*Q.x i+(r:E)) ∧
      (∀ i, algebraMap P.K E (P.y i)=((u:C):E)^3*Q.y i+((u:C):E)^2*((3*(r:E)^2-1)/(2*(b:E)))*Q.x i+(b:E)) ∧
      (∀ c : Q₂, algebraMap P.K E (algebraMap Q₂ P.K c)∈C) ∧
      ∀ j x, algebraMap P.K E (P.D j x)=(algebraMap C E (u:C))*Q.D j (algebraMap P.K E x) := by
  obtain ⟨C,u,r,b,Q,h₁,h₂,h₃,hQ,⟨raw,_⟩,xx,yy,c,d⟩ := good_chart_coordinates P U R B hu hr hb
  exact ⟨C,u,r,b,Q,h₁,h₂,h₃,hQ,⟨raw⟩,xx,yy,c,d⟩

end Wave17.M95.E1
end

/-! ## The half-slope upper bound at every dyadic valuation -/

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights

/-- On the actual generated powers of the negative-sign dyadic curve, every
valuation above two accepts the half-slope scalar in dimensions at least six.
The scalar may also be a rational function with the indicated valuation. -/
theorem stabilized_power (n : ℕ) (hn : 4≤n) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∀ (V : ValuationSubring P.K), V.valuation 2<1 → ∀ a : P.K,
      V.valuation a^2≤V.valuation 2^(2+n) → InLogLattice V 1 (a • ω) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
  change ∀ V : ValuationSubring P.K, V.valuation 2<1 → ∀ a : P.K, V.valuation a^2≤V.valuation 2^(2+n) → InLogLattice V 1 (a • ω)
  intro V small a cost
  obtain ⟨E,fin,U,R,B,hU,hR,hB⟩ := finite_flex P.K
  let _ : FiniteDimensional P.K E := fin
  let φ := algebraMap P.K E
  obtain ⟨W,rest⟩ := prolong_ring φ V
  have same : (W.valuation.comap φ).IsEquiv V.valuation := Valuation.isEquiv_of_val_le_one (fun v => by
    rw [Valuation.comap_apply,W.valuation_le_one_iff,V.valuation_le_one_iff]
    change v∈W.comap φ ↔ v∈V; rw [rest])
  have two : W.valuation 2<1 := by
    apply lt_of_not_ge
    intro h
    have z := (same 1 2).mp (by simpa [Valuation.comap_apply,φ,map_ofNat] using h)
    exact small.not_ge (by simpa only [map_one] using z)
  have twoResidue : (2:IsLocalRing.ResidueField W)=0 := by
    rw [←map_ofNat (IsLocalRing.residue W) 2,IsLocalRing.residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
    exact two
  have chr : CharP (IsLocalRing.ResidueField W) 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).2 twoResidue
  obtain ⟨C,u,r,b,Q,hu,hr,hb,good,⟨raw⟩,_,_,_,compat⟩ := good_chart P U R B hU hR hB
  let f := algebraMap C E
  let w := W.valuation.comap f
  have wtwo : w 2<1 := by simpa [w,Valuation.comap_apply,f,map_ofNat] using two
  obtain ⟨c1,c3,_⟩ := Wave16.M93.Quartic.good_integral w wtwo (u:C) r b hu hr hb
  rw [←good] at c1 c3
  have int1 : f Q.curve.a₁∈W := (W.valuation_le_one_iff _).mp c1.le
  have int3 : f Q.curve.a₃∈W := (W.valuation_le_one_iff _).mp c3.le
  let A₁ : W := ⟨_,int1⟩
  let A₃ : W := ⟨_,int3⟩
  have red₁ : IsLocalRing.residue W A₁=0 := (IsLocalRing.residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff A₁).2 c1)
  have red₃ : IsLocalRing.residue W A₃≠0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff A₃).2 c3)
  obtain ⟨fd,rank⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fd
  have dim : Module.finrank P.K Ω[P.K⁄Q₂]=2+n := by simpa [P] using rank
  have vu : W.valuation (f (u:C))^2=W.valuation 2 := by rw [←map_pow,←map_pow,hu,map_ofNat]
  have scalar : W.valuation (φ a) ≤ W.valuation (f (u:C))^(2+n) := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (by decide : 2≠0)).mp
    rw [←pow_mul,pow_mul']
    rw [vu,←map_pow,←map_pow]
    have c' : V.valuation (a^2)≤V.valuation ((2:P.K)^(2+n)) := by simpa only [map_pow] using cost
    simpa only [Valuation.comap_apply,map_pow,map_ofNat] using (same _ _).mpr c'
  rw [←rest]
  exact Frame.dyadic_stabilization φ Q u raw W hn A₁ 0 A₃ 0 0
    ⟨rfl,by simp [good,Wave16.M93.Quartic.good],rfl,by simp [good,Wave16.M93.Quartic.good],by simp [good,Wave16.M93.Quartic.good]⟩
    red₁ red₃ P.D compat dim ω (volume_coordinate P e) a scalar

/-- Eight times the ordinary invariant sixfold volume lies in the literal
logarithmic lattice at every dyadic valuation, including valuations of higher rank. -/
theorem sixfold_all_valuations :
    let P := powerFactors 4
    let e := (finSumFinEquiv (m:=2) (n:=4)).symm
    let ω := exteriorPower.ιMulti P.K 6 (invariantForm P ∘ e)
    ∀ V : ValuationSubring P.K, V.valuation 2<1 → InLogLattice V 1 ((8:P.K) • ω) := by
  dsimp only
  intro V h
  apply stabilized_power 4 (by decide) V h
  rw [show (8:(powerFactors 4).K)=2^3 by norm_num,map_pow,←pow_mul]

end Wave17.M95.E1
end

/-! ## A good component bounding all rational derivatives -/

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.ValuedChart
open scoped IntermediateField Polynomial
variable {E ι : Type} [Field E] (C : Subfield E)

def coordField (x y : ι → E) (J : Finset ι) : Subfield E :=
  Subfield.closure ((C:Set E) ∪ x '' (J:Set ι) ∪ y '' (J:Set ι))

private theorem base_mem (x y : ι → E) (J : Finset ι) : C ≤ coordField C x y J :=
  fun _ h => Subfield.subset_closure (Or.inl (Or.inl h))

private theorem xy_mem (x y : ι → E) (J : Finset ι) {i : ι} (hi : i∈J) :
    x i∈coordField C x y J ∧ y i∈coordField C x y J :=
  ⟨Subfield.subset_closure (Or.inl (Or.inr ⟨i,hi,rfl⟩)),Subfield.subset_closure (Or.inr ⟨i,hi,rfl⟩)⟩

private theorem stableClosure (D : Derivation C E E) (s : Set E)
    (hs : ∀ i∈s, D i∈Subfield.closure s) {x : E} (hx : x∈Subfield.closure s) : D x∈Subfield.closure s := by
  let T := Subfield.closure s
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp
  | neg x _ ih => rw [map_neg]; exact T.neg_mem ih
  | add x y _ _ ih jh => rw [map_add]; exact T.add_mem ih jh
  | mul x y hx hy ih jh => rw [D.leibniz,smul_eq_mul,smul_eq_mul]; exact T.add_mem (T.mul_mem hx jh) (T.mul_mem hy ih)
  | inv x hx ih => rw [D.leibniz_inv,smul_eq_mul]; exact T.mul_mem (by apply T.neg_mem; exact T.pow_mem (T.inv_mem hx) 2) ih

private def fixedSubfield (D : Derivation C E E) : Subfield E where
  carrier := {a | D a=0}
  zero_mem' := map_zero _
  one_mem' := D.map_one_eq_zero
  add_mem' ha hb := (D.map_add ..).trans (by rw [ha,hb,add_zero])
  mul_mem' ha hb := (D.leibniz ..).trans (by rw [ha,hb,smul_zero,smul_zero,add_zero])
  neg_mem' ha := (map_neg D _).trans (by rw [ha,neg_zero])
  inv_mem' a ha := (D.leibniz_inv a).trans (by rw [ha,smul_zero])

private def relativePartial (D : Derivation C E E) (S : Subfield E) (fixed : S≤fixedSubfield C D) :
    Derivation S E E where
  toFun := D
  map_add' := D.map_add
  map_smul' z x := by change D ((z:E)*x)=(z:E)*D x; rw [D.leibniz,show D (z:E)=0 from fixed z.property,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

variable [Fintype ι] [DecidableEq ι]

/-- A good dyadic component is constructed by adjoining each independent abscissa
with Gauss value one. Its ordinate is integral and the derivative of its quadratic
is a unit. All invariant partials preserve the valuation bound on every rational function. -/
theorem component_place [CharZero E] (P : Frame.ProductChart C E ι) (O : ValuationSubring E)
    (two : O.valuation 2<1) (c₁ : O.valuation (P.curve.a₁:E)<1) (c₃ : O.valuation (P.curve.a₃:E)=1)
    (c₂ : P.curve.a₂=0) (c₄ : P.curve.a₄=0) (c₆ : P.curve.a₆=0) (ind : ∀ i, P.D i (P.x i)≠0) :
    ∃ W : ValuationSubring E, (O.valuation.comap C.subtype).IsEquiv (W.valuation.comap C.subtype) ∧
      ∀ j f, f∈coordField C P.x P.y Finset.univ → W.valuation (P.D j f)≤W.valuation f := by
  classical
  let cs (J : Finset ι) := coordField C P.x P.y J
  have stab (J : Finset ι) (j) (f) (hf : f∈cs J) : P.D j f∈cs J := by
    refine stableClosure C (P.D j) _ ?_ hf
    rintro z ((hc|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
    · rw [show P.D j z=0 from (P.D j).map_algebraMap (⟨z,hc⟩:C)]; exact (cs J).zero_mem
    · rw [P.dx]; split
      · obtain ⟨hx,hy⟩ := xy_mem C P.x P.y J hi
        exact (cs J).add_mem ((cs J).add_mem ((cs J).mul_mem (natCast_mem _ 2) hy) ((cs J).mul_mem (base_mem C _ _ J P.curve.a₁.property) hx)) (base_mem C _ _ J P.curve.a₃.property)
      · exact (cs J).zero_mem
    · rw [P.dy]; split
      · obtain ⟨hx,hy⟩ := xy_mem C P.x P.y J hi
        simp only [c₂,c₄,map_zero,mul_zero,zero_mul,add_zero]
        exact (cs J).sub_mem ((cs J).mul_mem (natCast_mem _ 3) ((cs J).pow_mem hx 2)) ((cs J).mul_mem (base_mem C _ _ J P.curve.a₁.property) hy)
      · exact (cs J).zero_mem
  let Good (V : ValuationSubring E) (J : Finset ι) :=
    (O.valuation.comap C.subtype).IsEquiv (V.valuation.comap C.subtype) ∧
    ∀ j f, f∈cs J → V.valuation (P.D j f)≤V.valuation f
  have build (J : Finset ι) : ∃ W : ValuationSubring E, Good W J := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨O,(fun _ _ => Iff.rfl),fun j f hf => ?_⟩
      have fc : f∈C := by simpa [cs,coordField] using hf
      rw [show P.D j f=0 from (P.D j).map_algebraMap (⟨f,fc⟩:C),map_zero]; exact zero_le
    | @insert k J nk ih =>
      obtain ⟨V,base,prior⟩ := ih
      let S := cs J
      have fixed : S≤fixedSubfield C (P.D k) := by
        apply Subfield.closure_le.mpr
        rintro z ((hc|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
        · exact (P.D k).map_algebraMap (⟨z,hc⟩:C)
        · change P.D k (P.x i)=0; simp [P.dx,show i≠k from fun e => nk (e ▸ hi)]
        · change P.D k (P.y i)=0; simp [P.dy,show i≠k from fun e => nk (e ▸ hi)]
      have tr := Wave16.M93.Native.transcendental_of_deriv (relativePartial C (P.D k) S fixed) (u:=P.x k) (ind k)
      let V₀ := V.comap S.subtype
      obtain ⟨W,res,gauss⟩ := gauss_prolongation V₀ (P.x k) tr
      let w := W.valuation
      have same : (V.valuation.comap S.subtype).IsEquiv (w.comap S.subtype) := Valuation.isEquiv_of_val_le_one (fun z => by
        rw [Valuation.comap_apply,Valuation.comap_apply,V.valuation_le_one_iff,W.valuation_le_one_iff]
        change z∈V₀ ↔ z∈W.comap (algebraMap S E); rw [res])
      have cbase : (O.valuation.comap C.subtype).IsEquiv (w.comap C.subtype) := fun r t =>
        (base r t).trans (same (⟨_,base_mem C _ _ J r.property⟩:S) (⟨_,base_mem C _ _ J t.property⟩:S))
      have prim : PrimitiveGauss (K:=S) w (P.x k) := by
        unfold PrimitiveGauss
        have eq : (w.comap (algebraMap S E)).valuationSubring=V₀ := by ext t; exact (W.valuation_le_one_iff _).trans (show (t:E)∈W ↔ t∈V₀ by change t∈W.comap (algebraMap S E) ↔ _; rw [res])
        rw [eq]; exact gauss
      have vx : w (P.x k)=1 := by simpa using prim (Polynomial.X) (by simp)
      have ct (a : C) : O.valuation (a:E)<1 ↔ w (a:E)<1 := by
        simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one,not_le] using not_congr (cbase 1 a)
      have wt : w 2<1 := (ct 2).mp two
      have wa1 := (ct P.curve.a₁).mp c₁
      have wa3 : w (P.curve.a₃:E)=1 := le_antisymm
        ((cbase P.curve.a₃ 1).mp (by simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one] using c₃.le))
        ((cbase 1 P.curve.a₃).mp (by simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one] using c₃.ge))
      let b := (P.curve.a₁:E)*P.x k+P.curve.a₃
      have wb : w b=1 := by
        change w ((P.curve.a₁:E)*P.x k+P.curve.a₃)=1
        rw [w.map_add_eq_of_lt_right,wa3]; rw [map_mul,vx,mul_one,wa3]; exact wa1
      have amap (c : C) : algebraMap C E c=(c:E) := rfl
      have eqn : P.y k^2+b*P.y k=P.x k^3 := by simpa [c₂,c₄,c₆,b,amap] using P.equation k
      have wy : w (P.y k)≤1 := by
        by_contra! high
        have low : w (b*P.y k)<w ((P.y k)^2) := by rw [map_mul,wb,one_mul,map_pow,pow_two]; exact lt_mul_of_one_lt_right (zero_lt_one.trans high) high
        have ee := congrArg w eqn
        rw [w.map_add_eq_of_lt_left low,map_pow,map_pow,vx,one_pow] at ee
        exact (one_lt_pow₀ high (by decide : 2≠0)).ne' ee
      have sep : w (2*P.y k+b)=1 := by
        rw [w.map_add_eq_of_lt_right,wb]; rw [map_mul,wb]; exact (mul_le_of_le_one_right' wy).trans_lt wt
      let H := S⟮P.x k⟯
      let T := (H.toSubfield⟮P.y k⟯).toSubfield
      have old {z:E} (hz : z∈S) : z∈H.toSubfield := H.algebraMap_mem ⟨z,hz⟩
      have up {z:E} (hz : z∈H.toSubfield) : z∈T := (H.toSubfield⟮P.y k⟯).algebraMap_mem ⟨z,hz⟩
      have xH : P.x k∈H.toSubfield := IntermediateField.mem_adjoin_simple_self _ _
      have union : cs (insert k J) ≤ T := by
        apply Subfield.closure_le.mpr
        rintro z ((hc|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
        · exact up (old (base_mem C _ _ J hc))
        · rcases Finset.mem_insert.mp hi with rfl|hi
          · exact up xH
          · exact up (old (xy_mem C P.x P.y J hi).1)
        · rcases Finset.mem_insert.mp hi with rfl|hi
          · exact IntermediateField.mem_adjoin_simple_self _ _
          · exact up (old (xy_mem C P.x P.y J hi).2)
      refine ⟨W,cbase,fun j f hf => ?_⟩
      have du : Wave16.M93.ValuedChart.bounded w (P.D j) 1 (P.x k) := by
        unfold Wave16.M93.ValuedChart.bounded; rw [vx,one_mul,P.dx]; split
        · simpa only [b,amap,add_assoc] using sep.le
        · simp
      have dz : w (P.D j (P.y k))≤1 := by
        rw [P.dy]; split
        · simp only [c₂,c₄,map_zero,mul_zero,zero_mul,add_zero]
          apply (w.map_sub ..).trans; rw [map_mul,map_mul,map_pow,vx,one_pow,mul_one]
          exact max_le (Wave17.M94.ordinary w 3) ((mul_le_of_le_one_right' wy).trans wa1.le)
        · simp
      have onS (a : S) : Wave16.M93.ValuedChart.bounded w (P.D j) 1 (a:E) := by
        unfold Wave16.M93.ValuedChart.bounded; rw [one_mul]
        exact (same (⟨_,stab J j _ a.property⟩:S) a).mp (prior j _ a.property)
      have full := Wave17.M94.etale_quadratic w (P.D j) 1 H.toSubfield
        (primitive_gauss_bound w (P.x k) prim (P.D j) 1 onS du) b (-(P.x k)^3) (P.y k)
        (H.toSubfield.add_mem (H.toSubfield.mul_mem (old (base_mem C _ _ J P.curve.a₁.property)) xH) (old (base_mem C _ _ J P.curve.a₃.property)))
        (H.toSubfield.neg_mem (H.toSubfield.pow_mem xH 3)) (by linear_combination eqn) wy wb.le sep dz f (union hf)
      simpa only [Wave16.M93.ValuedChart.bounded,one_mul] using full
  exact build Finset.univ

end Wave17.M95.E1
end

/-! ## The exact unrestricted threshold from six factors onwards -/

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights

/-- One vertical place bounds every logarithmic Jacobian of the generated
function field. All functions in all columns are unrestricted. -/
theorem component_lower (n : ℕ) :
    let P := powerFactors n
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ f : (Fin 2 ⊕ Fin n) → P.Kˣ,
        V.valuation (Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det ^ 2 ≤ V.valuation 2^(2+n) := by
  let P := powerFactors n
  obtain ⟨V,_,base,small,_,_⟩ := attained_in_archive n
  obtain ⟨E,fin,U,R,B,hU,hR,hB⟩ := finite_flex P.K
  let _ : FiniteDimensional P.K E := fin
  let φ := algebraMap P.K E
  obtain ⟨O,rest⟩ := prolong_ring φ V
  have old : (O.valuation.comap φ).IsEquiv V.valuation := Valuation.isEquiv_of_val_le_one (fun v => by
    rw [Valuation.comap_apply,O.valuation_le_one_iff,V.valuation_le_one_iff]
    change v∈O.comap φ ↔ v∈V; rw [rest])
  have twoO : O.valuation 2<1 := by
    apply lt_of_not_ge; intro h
    exact small.not_ge (by simpa only [map_one] using (old 1 2).mp (by simpa [Valuation.comap_apply,φ,map_ofNat] using h))
  obtain ⟨C,u,r,b,Q,hu,hr,hb,good,_,xm,ym,ground,compat⟩ := good_chart P U R B hU hR hB
  let cVal := O.valuation.comap C.subtype
  have cs : cVal 2<1 := twoO
  obtain ⟨a₁,a₃,_⟩ := Wave16.M93.Quartic.good_integral cVal cs (u:C) r b hu hr hb
  rw [←good] at a₁ a₃
  have un := u.ne_zero
  have dx (i) : Q.D i (Q.x i)≠0 := by
    intro h
    have c := compat i (P.x i)
    change φ (P.D i (P.x i))=(u:C)*Q.D i (φ (P.x i)) at c
    rw [xm, map_add, Derivation.leibniz,h,smul_zero] at c
    have du : Q.D i ((u:C):E)=0 := (Q.D i).map_algebraMap _
    have dr : Q.D i (r:E)=0 := (Q.D i).map_algebraMap _
    simp [du,dr,Derivation.leibniz_pow,P.dx,φ,map_ofNat,P.ny] at c
  obtain ⟨W,baseC,whole⟩ := component_place C Q O twoO a₁ a₃ (by rw [good]; rfl) (by rw [good]; rfl) (by rw [good]; rfl) dx
  let H := coordField C Q.x Q.y Finset.univ
  have const {z:E} (hz:z∈C) : z∈H := Subfield.subset_closure (Or.inl (Or.inl hz))
  have xcoord (i) : Q.x i∈H := Subfield.subset_closure (Or.inl (Or.inr ⟨i, Finset.mem_univ _,rfl⟩))
  have ycoord (i) : Q.y i∈H := Subfield.subset_closure (Or.inr ⟨i,Finset.mem_univ _,rfl⟩)
  have uh := const (u:C).property
  have rh := const r.property
  have bh := const b.property
  have sh : (3*(r:E)^2-1)/(2*(b:E))∈H := H.div_mem (H.sub_mem (H.mul_mem (natCast_mem _ 3) (H.pow_mem rh 2)) H.one_mem) (H.mul_mem (natCast_mem _ 2) bh)
  have mem (f : P.K) : φ f∈H := by
    have hf : f∈generated P := power_generation n ▸ IntermediateField.mem_top
    change φ f∈H
    induction hf using IntermediateField.adjoin_induction with
    | mem f h =>
      rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
      · rw [show φ (P.x i)=_ from xm i]; exact H.add_mem (H.mul_mem (H.pow_mem uh 2) (xcoord i)) rh
      · rw [show φ (P.y i)=_ from ym i]; exact H.add_mem (H.add_mem (H.mul_mem (H.pow_mem uh 3) (ycoord i)) (H.mul_mem (H.mul_mem (H.pow_mem uh 2) sh) (xcoord i))) bh
    | algebraMap a => exact const (ground a)
    | add a b _ _ ha hb => rw [map_add]; exact H.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact H.mul_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact H.inv_mem ha
  let T := W.comap φ
  let w := W.valuation
  let t := w ((u:C):E)
  have wt : t^2=w 2 := by change w (C.subtype (u:C))^2=w 2; rw [←map_pow,←map_pow,hu,map_ofNat]
  have eqT : (w.comap φ).IsEquiv T.valuation := Valuation.isEquiv_of_val_le_one (fun z => by
    rw [Valuation.comap_apply,W.valuation_le_one_iff,T.valuation_le_one_iff]; rfl)
  have wtwo : w 2<1 := by
    apply lt_of_not_ge; intro h
    have z2 : ((2:C):E)=(2:E) := map_ofNat C.subtype 2
    apply twoO.not_ge
    simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one,z2] using (baseC 1 2).mpr (by simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one,z2] using h)
  refine ⟨T,fun c => ?_,?_,fun f => ?_⟩
  · let z : C := ⟨_,ground c⟩
    have eq : (φ (algebraMap Q₂ P.K c)∈O ↔ φ (algebraMap Q₂ P.K c)∈W) := by
      rw [←O.valuation_le_one_iff,←W.valuation_le_one_iff]
      simpa only [Valuation.comap_apply,Subfield.subtype_apply,map_one] using baseC z 1
    change φ (algebraMap Q₂ P.K c)∈W ↔ _
    rw [←eq]; change algebraMap Q₂ P.K c∈O.comap φ ↔ _; rw [rest]; exact base c
  · apply lt_of_not_ge; intro h
    exact wtwo.not_ge (by simpa only [Valuation.comap_apply,map_one,map_ofNat] using (eqT 1 2).mpr (by simpa only [map_one] using h))
  · let M := Matrix.of fun i j => P.D j (f i)/(f i:P.K)
    have entry (i j) : (w.comap φ) (M i j)≤t := by
      change w (φ (P.D j (f i)/(f i:P.K))) ≤ t
      have hu := whole j _ (mem (f i))
      have zpos := w.pos_iff.mpr ((_root_.map_ne_zero φ).mpr (f i).ne_zero)
      have l : w (Q.D j (φ (f i))/φ (f i))≤1 := by rw [map_div₀,div_le_one₀ zpos]; exact hu
      rw [map_div₀,show φ (P.D j (f i))=_ from compat j (f i),mul_div_assoc,map_mul]
      exact mul_le_of_le_one_right' l
    have det := determinant_bound (w.comap φ) M (fun _ => t) entry
    have det' : w (φ M.det)≤t^(2+n) := by simpa [P] using det
    have cmp : w (φ M.det)^2 ≤ w 2^(2+n) := (pow_le_pow_left' det' 2).trans_eq (by rw [←pow_mul,pow_mul',wt])
    change T.valuation M.det^2 ≤ T.valuation 2^(2+n)
    rw [←map_pow,←map_pow]
    exact (eqT _ _).mp (by simpa only [Valuation.comap_apply,map_pow,map_ofNat] using cmp)

/-- A single extending valuation rejects every scalar below the half-slope.
Together with the all-valuation upper bound this gives the exact threshold
for every generated power of dimension at least six. -/
theorem stabilized_exact (n : ℕ) (hn : 4≤n) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ a : P.K, InLogLattice V 1 (a • ω) ↔ V.valuation a^2≤V.valuation 2^(2+n) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  obtain ⟨V,base,small,all⟩ := component_lower n
  obtain ⟨fin,rank⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fin
  refine ⟨V,base,small,fun a => ⟨fun h => ?_,stabilized_power n hn V small a⟩⟩
  obtain ⟨f,bound⟩ := (Frame.indexed_archive V e (by simpa [P] using rank) P.D _ (volume_coordinate P e) a).mp h
  exact (pow_le_pow_left' bound 2).trans (all f)

end Wave17.M95.E1
end

/-! ## Interpolating the moving-frame and square covers -/

noncomputable section
namespace Wave17.M95.E1
open Wave17.M95.Frame Wave17.M94.Surface Wave16.M93.Native
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F] {n : ℕ}

private theorem raw_ordinates {ι : Type} [DecidableEq ι] (R : ProductChart Q₂ F ι)
    (eqE : R.curve=curve) (i : ι) : R.y i≠0 := by
  intro hy
  have ce : (R.y i)^2=(R.x i)^3-R.x i := by simpa [eqE,curve,sub_eq_add_neg] using R.equation i
  have de : R.D i (R.y i)=3*(R.x i)^2-1 := by simpa [eqE,curve,sub_eq_add_neg] using R.dy i i
  rw [hy,map_zero] at de
  rw [hy,zero_pow (by decide)] at ce
  have hx : R.x i=0 := by linear_combination 3*ce/2-(R.x i)*de/2
  rw [hx] at de
  norm_num at de

/-- Both functions in the sharp square cover depend only on the selected pair.
Every complementary partial annihilates them. -/
theorem square_anchors (R : ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : R.curve=curve)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) (small : w 2<1) :
    ∃ f : Fin 2 → Fˣ, (∀ i k, R.D (.inr k) (f i)=0) ∧
      w 2^5≤w (Matrix.of (fun i j : Fin 2 => R.D (.inl j) (f i)/(f i:F))).det^4 := by
  let x (i : Fin 2) := R.x (.inl i)
  let y (i : Fin 2) := R.y (.inl i)
  let T (i : Fin 2) := R.D (.inl i)
  have eqn (i) : (y i)^2=(x i)^3-x i := by simpa [y,x,eqE,curve,sub_eq_add_neg] using R.equation (.inl i)
  have dx (i j) : T j (x i)=if i=j then 2*y i else 0 := by simp [T,x,y,R.dx,eqE,curve]
  have dy (i j) : T j (y i)=if i=j then 3*(x i)^2-1 else 0 := by simp [T,x,y,R.dy,eqE,curve,sub_eq_add_neg]
  have nx (i) : T i (x i)≠0 := by simp only [dx,ite_true,eq_self]; exact mul_ne_zero (by norm_num) (raw_ordinates R eqE _)
  have tr (i) := transcendental_of_deriv (T i) (nx i)
  let S := IntermediateField.adjoin Q₂ ({x 0,y 0}:Set F)
  let C : IntermediateField Q₂ F := { partialConstants (T 1) with algebraMap_mem' := (T 1).map_algebraMap }
  have fix : S≤C := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z (hz|hz)
    · rw [hz]; change T 1 (x 0)=0; simp [dx]
    · rw [Set.mem_singleton_iff.mp hz]; change T 1 (y 0)=0; simp [dy]
  let T' : Derivation S F F := {
    toFun := T 1
    map_add' := (T 1).map_add
    map_smul' c a := by change T 1 ((c:F)*a)=(c:F)*T 1 a; rw [(T 1).leibniz,show T 1 (c:F)=0 from fix c.property,smul_zero,add_zero,smul_eq_mul]
    map_one_eq_zero' := (T 1).map_one_eq_zero
    leibniz' := (T 1).leibniz }
  have independent := transcendental_of_deriv T' (u:=x 1) (nx 1)
  obtain ⟨a,b,ha,hb,an,bn,bound⟩ := upper w small (T 0) (T 1) (x 0) (y 0) (x 1) (y 1)
    (tr 0) (tr 1) independent (eqn 0) (eqn 1) (by simp [dx]) (by simp [dy]) (by simp [dx]) (by simp [dy])
    (by simp [dx]) (by simp [dy]) (by simp [dx]) (by simp [dy])
  let f : Fin 2 → Fˣ := ![Units.mk0 a an,Units.mk0 b bn]
  refine ⟨f,?_,?_⟩
  · intro i k
    let A := R.D (.inr k)
    have cx (j) : A (x j)=0 := by simp [A,x,R.dx]
    have cy (j) : A (y j)=0 := by simp [A,y,R.dy]
    have cd (j) : A (d (x j))=0 := by simp [d,cx]
    have cz (j) : A (z (x j) (y j))=0 := by simp [z,cd,cy]
    have ch (j) : A (h (x j))=0 := by
      simp [h,Derivation.leibniz,Derivation.leibniz_pow,cd,
        show A (3:F)=0 from A.map_natCast 3,show A (8:F)=0 from A.map_natCast 8,
        show A (2:F)=0 from A.map_natCast 2]
    change A (f i)=0
    fin_cases i
    · change A a=0
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [cz,ch,cd]
    · change A b=0
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
      rcases hb with rfl|rfl|rfl|rfl <;> simp [cz,ch,cd]
  · convert bound using 1
    congr 2
    simp [f,Matrix.det_fin_two,jac,T]
    ring

/-- Elimination of the depth in a multiplicative value group, without taking roots. -/
theorem interpolate_values {G : Type*} [LinearOrderedCommGroupWithZero G] (b t M : G)
    (n : ℕ) (hn : n≤4) (ht : 0<t) (first : t^n≤t^4*M) (second : b*t^(4*n)≤M^4) :
    b^(4-n)≤M^16 := by
  have eq : t^4=t^n*t^(4-n) := by rw [←pow_add,Nat.add_sub_of_le hn]
  rw [eq,mul_assoc] at first
  have one : 1≤t^(4-n)*M := (le_mul_iff_one_le_right (pow_pos ht n)).mp first
  calc
    _ ≤ b^(4-n)*(t^(4-n)*M)^(4*n) := le_mul_of_one_le_right' (one_le_pow_of_one_le' one _)
    _ = (b*t^(4*n))^(4-n)*M^(4*n) := by
      simp only [mul_pow,←pow_mul,←mul_assoc]; rw [show (4-n)*4*n=4*n*(4-n) by ring]
    _ ≤ (M^4)^(4-n)*M^(4*n) := mul_le_mul_left (pow_le_pow_left' second _) _
    _ = M^16 := by rw [←pow_mul,←pow_add,show 4*(4-n)+4*n=16 by omega]

end Wave17.M95.E1
end


noncomputable section
namespace Wave17.M95.E1
open Wave17.M95.Frame
variable {F L E : Type} [Field F] [CharZero F] [Algebra Q₂ F] [Field L] [Field E] [CharZero E] [Algebra L E]
variable {n : ℕ}
abbrev logDet {K H ι : Type} [Field K] [Field H] [Algebra K H] [Fintype ι] [DecidableEq ι]
    (D : ι → Derivation K H H) (f : ι → Hˣ) :=
  (Matrix.of fun i j => D j (f i)/(f i:H)).det

/-- A prepared pole chart carries a complete rational tuple at the interpolated
cost. The second candidate replaces the two moving coefficients by the sharp
square cover and retains the same secant residuals on every other factor. -/
theorem short_pole_cover (hn : n≤4) (φ : F →+* E) (u : Lˣ)
    (Q : ProductChart L E (Fin 2 ⊕ Fin n)) (R : ProductChart Q₂ F (Fin 2 ⊕ Fin n))
    (eqE : R.curve=curve) (B : RawModel φ Q u)
    (compatible : ∀ j x, φ (R.D j x)=(algebraMap L E (u:L))*Q.D j (φ x))
    (W : ValuationSubring E) [CharP (IsLocalRing.ResidueField W) 2]
    (hu : W.valuation (algebraMap L E (u:L))^2=W.valuation 2)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E Q.curve.a₁ ∧ (a₂:E)=algebraMap L E Q.curve.a₂ ∧
      (a₃:E)=algebraMap L E Q.curve.a₃ ∧ (a₄:E)=algebraMap L E Q.curve.a₄ ∧ (a₆:E)=algebraMap L E Q.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    (poles : ∀ i, 1<W.valuation (Q.x i)) (o₁ : depth Q W (.inl 0)≤depth Q W (.inl 1))
    (o₂ : ∀ i : Fin n, depth Q W (.inl 1)≤depth Q W (.inr i))
    (distinct : Q.x (.inl 1)≠Q.x (.inl 0)) (slope : W.valuation (secant Q)≤depth Q W (.inl 1)) :
    ∃ g : (Fin 2 ⊕ Fin n) → Eˣ,
      (∀ i, ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(g i:E)) ∧
      W.valuation 2^(4-n) ≤ W.valuation (Matrix.of (fun i j => Q.D j (g i)/(g i:E))).det^16 := by
  let w := W.valuation
  let t := depth Q W (.inl 1)
  let v := algebraMap L E (u:L)
  have vn : v≠0 := (_root_.map_ne_zero _).mpr u.ne_zero
  have small : w (2:E)<1 := by
    change W.valuation ((2:W):E)<1
    rw [←ValuationSubring.valuation_lt_one_iff,←IsLocalRing.residue_eq_zero_iff]
    exact (map_ofNat _ 2).trans (CharP.cast_eq_zero _ 2)
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := coeff
  have int (a : W) := (W.valuation_le_one_iff (a:E)).mpr a.property
  have pos := (infinity_depth w (a₁:E) a₂ a₃ a₄ a₆ _ _ (int _) (int _) (int _) (int _) (int _)
    (by simpa only [e₁,e₂,e₃,e₄,e₆] using Q.equation (.inl 1)) (poles (.inl 1))).1
  have tp : 0<t := zero_lt_one.trans pos
  obtain ⟨i,j,g,form,moving,tail⟩ := pole_chart_estimates Q W a₁ a₂ a₃ a₄ a₆ ⟨e₁,e₂,e₃,e₄,e₆⟩
    red₁ red₃ poles o₁ o₂ distinct slope
  let Lift (s : (Fin 2 ⊕ Fin n) → Eˣ) := ∀ h, ∃ (x:F) (c:Lˣ), φ x=algebraMap L E (c:L)*(s h:E)
  have lg : Lift g := by
    intro h
    rw [form h]
    exact pole_pool_descends φ Q u B.q B.l B.c B.X B.Y B.xmap B.ymap _ _ _ _ B.c₁ B.c₂ B.c₃ B.c₄ distinct i j h
  obtain ⟨a,old,anchor⟩ := square_anchors R eqE (w.comap φ) (by simpa only [Valuation.comap_apply,map_ofNat] using small)
  let p (i : Fin 2) := Units.map (φ:F →* E) (a i)
  let f := Sum.elim p (fun i : Fin n => g (.inr i))
  have lf : Lift f := by
    rintro (i|h)
    · exact ⟨a i,1,by simp [f,p]⟩
    · exact lg (.inr h)
  let M := Matrix.of fun i j : Fin 2 => R.D (.inl j) (a i)/(a i:F)
  let N := Matrix.of fun i j : Fin 2 => Q.D (.inl j) (p i)/(p i:E)
  have cov : φ.mapMatrix M=v • N := by
    ext i j
    change φ (R.D (.inl j) (a i)/(a i:F))=v*(Q.D (.inl j) (φ (a i))/φ (a i))
    rw [map_div₀,compatible,mul_div_assoc]
  have det : φ M.det=v^2*N.det := by rw [RingHom.map_det,cov,Matrix.det_smul,Fintype.card_fin]
  have pair : w (2:E) ≤ w N.det^4 := by
    change w (φ 2)^5≤w (φ M.det)^4 at anchor
    rw [map_ofNat,det,map_mul,map_pow,mul_pow,hu,pow_succ] at anchor
    change w 2^4 * w 2 ≤ w 2^4 * w N.det^4 at anchor
    exact (mul_le_mul_iff_right₀ (pow_pos (w.pos_iff.mpr (by norm_num : (2:E)≠0)) 4)).mp anchor
  have pinned (h : Fin 2) (k : Fin n) : Q.D (.inr k) (p h)=0 := by
    have eq := compatible (.inr k) (a h)
    rw [old,map_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left vn
  have off (k l : Fin n) (ne : k≠l) : Q.D (.inr l) (g (.inr k))=0 := by
    rw [form]
    simp [poleWitness,secant,Derivation.leibniz,Derivation.leibniz_div,Q.dx,Q.dy,ne]
  let H (i : Fin n) := Q.D (.inr i) (g (.inr i))/(g (.inr i):E)
  have block : logDet Q.D f=N.det*∏ i,H i := by
    have eq : (fun i => (f i:E))=Sum.elim (fun i => (p i:E)) (fun i => (g (.inr i):E)) := by
      funext i; cases i <;> rfl
    change (Matrix.of fun i j => Q.D j ((fun l => (f l:E)) i)/((fun l => (f l:E)) i)).det=_
    rw [eq]; exact tail_determinant Q.D _ _ pinned off
  have prodDepth : t^n≤∏ k : Fin n, depth Q W (.inr k) := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Finset.prod_le_prod (s:=Finset.univ) (fun k _ => o₂ k)
  have gains : t^n≤∏ k,w (H k) := prodDepth.trans (Finset.prod_le_prod (fun k _ => tail k))
  let best := max (w (logDet Q.D g)) (w (logDet Q.D f))
  have left : t^n≤t^4*best := calc
    _ ≤ _ := prodDepth.trans moving
    _ ≤ (t^2*t^2)*best := mul_le_mul' (mul_le_mul_left (pow_le_pow_left' o₁ 2) (t^2)) (le_max_left ..)
    _ = _ := by rw [←pow_add]
  have right : w (2:E)*t^(4*n)≤best^4 := calc
    _ ≤ (w N.det)^4*(∏ k,w (H k))^4 := mul_le_mul' pair (by simpa only [←pow_mul,Nat.mul_comm n 4] using pow_le_pow_left' gains 4)
    _ = w (logDet Q.D f)^4 := by rw [block,map_mul,map_prod,mul_pow]
    _ ≤ _ := pow_le_pow_left' (le_max_right ..) 4
  have h := interpolate_values (w (2:E)) t best n hn tp left right
  rcases le_total (w (logDet Q.D f)) (w (logDet Q.D g)) with le|le
  · exact ⟨g,lg,by simpa only [best,max_eq_left le] using h⟩
  · exact ⟨f,lf,by simpa only [best,max_eq_right le] using h⟩

end Wave17.M95.E1
end


noncomputable section
namespace Wave17.M95.Frame
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]

/-- Elementary addition of an anchor commutes with the change of constant field
and the scalar multiplying the invariant vector fields. -/
theorem shear_compatible (φ : F →+* E) (t : E) (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=t*T j (φ x)) (k : ι) (S : Finset ι) (j : ι) (x : F) :
    φ (shear D k S j x)=t*shear T k S j (φ x) := by
  by_cases jk : j=k
  · subst j
    simp [shear,compatible,Finset.mul_sum,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change φ (if i=k then 1 else if i∈S then -1 else 0)*(t*T i (φ x)) =
      t*((if i=k then 1 else if i∈S then -1 else 0)*T i (φ x))
    split_ifs <;> simp
  · simpa [shear,jk] using compatible j x

end Wave17.M95.Frame

namespace Wave17.M95.E1
open Wave17.M95.Frame LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {F L E : Type} [Field F] [CharZero F] [Algebra Q₂ F] [Field L] [Field E] [CharZero E] [Algebra L E]
    {n : ℕ}

/-- Every dyadic valuation on the raw field accepts the indicated cost,
provided the two Weierstrass charts are related by the specified change. -/
theorem power_chart_cover (φ : F →+* E) (u : Lˣ)
    (P : ProductChart L E (Fin 2 ⊕ Fin n)) (R : ProductChart Q₂ F (Fin 2 ⊕ Fin n))
    (eqE : R.curve=curve) (B : RawModel φ P u) (BX : B.X=R.x) (BY : B.Y=R.y) (BA : B.A=R.curve.baseChange F)
    (compatible : ∀ j x, φ (R.D j x)=(algebraMap L E (u:L))*P.D j (φ x))
    (W : ValuationSubring E) [CharP (IsLocalRing.ResidueField W) 2]
    (hu : W.valuation (algebraMap L E (u:L))^2=W.valuation 2)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E P.curve.a₁ ∧ (a₂:E)=algebraMap L E P.curve.a₂ ∧
      (a₃:E)=algebraMap L E P.curve.a₃ ∧ (a₄:E)=algebraMap L E P.curve.a₄ ∧ (a₆:E)=algebraMap L E P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    : ∃ f : (Fin 2 ⊕ Fin n) → Fˣ, W.valuation 2^(8*(2+n)+(4-n)) ≤ W.valuation (φ (logDet R.D f))^16 := by
  classical
  let w := W.valuation
  let v := algebraMap L E (u:L)
  have small : w (2:E)<1 := by
    change W.valuation ((2:W):E)<1
    rw [←ValuationSubring.valuation_lt_one_iff,←IsLocalRing.residue_eq_zero_iff]
    exact (map_ofNat _ 2).trans (CharP.cast_eq_zero _ 2)
  have scale : (w v^(2+n))^16=(w (2:E))^(8*(2+n)) := by
    rw [←pow_mul,show (2+n)*16=2*(8*(2+n)) by omega,pow_mul,hu]
  have scale' : w (2:E)^(8*(2+n)+(4-n))=(w v^(2+n))^16 * w (2:E)^(4-n) := by
    rw [scale,pow_add]
  have descend (g : (Fin 2 ⊕ Fin n) → Eˣ) (lifted : ∀ i, ∃ (x:F) (c:Lˣ), φ x=algebraMap L E (c:L)*(g i:E))
      (bound : w (2:E)^(4-n)≤w (logDet P.D g)^16) :
      ∃ f : (Fin 2 ⊕ Fin n) → Fˣ, w 2^(8*(2+n)+(4-n))≤w (φ (logDet R.D f))^16 := by
    obtain ⟨f,det⟩ := descended_determinant φ u R.D P.D compatible g lifted
    refine ⟨f,?_⟩; change φ (logDet R.D f)=v^_*logDet P.D g at det
    rw [det,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,map_mul,map_pow,mul_pow,scale']
    exact mul_le_mul_right bound _
  by_cases aff : ∃ i, P.x i∈W
  · obtain ⟨i,hi⟩ := aff
    obtain ⟨g,bound,lifted⟩ := affine_lifted_cover φ P u B.q B.l B.c B.X B.Y B.xmap B.ymap _ _ _ _ _
      B.c₁ B.c₂ B.c₃ B.c₄ B.c₆ W i hi _ _ _ _ _ coeff red₁ red₃
    exact descend g lifted ((pow_le_one₀ zero_le small.le).trans (one_le_pow_of_one_le' bound 16))
  have poles (i) : 1<w (P.x i) := lt_of_not_ge (fun h => aff ⟨i,(W.valuation_le_one_iff _).mp h⟩)
  obtain ⟨e₁,e₂,e₃,e₄,e₆⟩ := coeff
  have ints (b) (hb : b∈({P.curve.a₁,P.curve.a₂,P.curve.a₃,P.curve.a₄,P.curve.a₆}:Set L)) : algebraMap L E b∈W := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> simp only [←e₁,←e₂,←e₃,←e₄,←e₆,SetLike.coe_mem]
  have injR : Function.Injective R.x := by
    intro i j h
    by_contra ne
    have de := congrArg (R.D i) h
    simp [R.dx,Ne.symm ne,eqE,curve] at de
    exact raw_ordinates R eqE i de
  have inj : Function.Injective P.x := by
    intro i j h
    apply injR; apply φ.injective
    rw [←BX,B.xmap,B.xmap,h]
  obtain ⟨k,S,nk,sep,e,all,ord₁,ord₂,dist,slope⟩ := prepare_poles P W inj ints poles
  have sepR (i) (h : i∈S) : R.x i≠R.x k := injR.ne (fun eq => (sep i h) (congrArg P.x eq))
  let T := translateFactors P k S nk sep
  let Q := T.reindex e
  let U := (translateFactors R k S nk sepR).reindex e
  obtain ⟨xx,yy⟩ := B.shifted_explicit k S nk sep
  let B' : RawModel φ Q u := {
    q := B.q, l := B.l, c := B.c, X := U.x, Y := U.y, A := B.A
    xmap := fun i => by
      change φ (shiftedX R k S (e i))=_
      by_cases h : e i∈S <;> simpa [Q,T,ProductChart.reindex,shiftedX,anchorSlope,BX,BY,BA,h] using xx (e i)
    ymap := fun i => by
      change φ (shiftedY R k S (e i))=_
      by_cases h : e i∈S <;> simpa [Q,T,ProductChart.reindex,shiftedY,shiftedX,anchorSlope,BX,BY,BA,h] using yy (e i)
    c₁ := B.c₁, c₂ := B.c₂, c₃ := B.c₃, c₄ := B.c₄, c₆ := B.c₆ }
  have comp (i x) : φ (U.D i x)=v*Q.D i (φ x) := shear_compatible φ v R.D P.D compatible k S (e i) x
  have cover : ∃ g : (Fin 2 ⊕ Fin n) → Eˣ, (∀ i, ∃ (x:F) (c:Lˣ), φ x=algebraMap L E (c:L)*(g i:E)) ∧
      w (2:E)^(4-n)≤w (logDet Q.D g)^16 := by
    by_cases hn : n≤4
    · exact short_pole_cover hn φ u Q U eqE B' comp W hu _ _ _ _ _ ⟨e₁,e₂,e₃,e₄,e₆⟩ red₁ red₃ all ord₁ ord₂ dist slope
    obtain ⟨i,j,g,form,bound⟩ := pole_chart_cover Q W (by omega : 4≤n) a₁ a₂ a₃ a₄ a₆
      ⟨e₁,e₂,e₃,e₄,e₆⟩ red₁ red₃ all ord₁ ord₂ dist slope
    refine ⟨g,?_,?_⟩
    · intro h
      rw [form h]
      exact pole_pool_descends φ Q u B'.q B'.l B'.c B'.X B'.Y B'.xmap B'.ymap _ _ _ _ B'.c₁ B'.c₂ B'.c₃ B'.c₄ dist i j h
    · rw [show 4-n=0 by omega,pow_zero]
      exact one_le_pow_of_one_le' bound 16
  obtain ⟨g,lifted,bound⟩ := cover
  let f := g ∘ e.symm
  apply descend f (fun i => lifted (e.symm i))
  let M := Matrix.of fun i j => shear P.D k S j (f i)/(f i:E)
  have reindex : (Matrix.of fun i j => Q.D j (g i)/(g i:E))=M.submatrix e e := by
    ext i j
    change shear P.D k S (e j) (g i)/(g i:E) = shear P.D k S (e j) (g (e.symm (e i)))/(g (e.symm (e i)):E)
    rw [e.symm_apply_apply]
  change w (2:E)^(4-n)≤w (Matrix.of (fun i j => Q.D j (g i)/(g i:E))).det^16 at bound
  rw [reindex,Matrix.det_submatrix_equiv_self] at bound
  have det : M.det=(Matrix.of fun i j => P.D j (f i)/(f i:E)).det := shear_determinant P.D k S (fun i => (f i:E))
  rw [det] at bound
  exact bound

theorem short_chart_archive (hn : n≤4) (φ : F →+* E) (u : Lˣ)
    (P : ProductChart L E (Fin 2 ⊕ Fin n)) (R : ProductChart Q₂ F (Fin 2 ⊕ Fin n))
    (eqE : R.curve=curve) (B : RawModel φ P u) (BX : B.X=R.x) (BY : B.Y=R.y) (BA : B.A=R.curve.baseChange F)
    (compatible : ∀ j x, φ (R.D j x)=(algebraMap L E (u:L))*P.D j (φ x))
    (W : ValuationSubring E) [CharP (IsLocalRing.ResidueField W) 2]
    (hu : W.valuation (algebraMap L E (u:L))^2=W.valuation 2)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E P.curve.a₁ ∧ (a₂:E)=algebraMap L E P.curve.a₂ ∧
      (a₃:E)=algebraMap L E P.curve.a₃ ∧ (a₄:E)=algebraMap L E P.curve.a₄ ∧ (a₆:E)=algebraMap L E P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    [FiniteDimensional F Ω[F⁄Q₂]] (dim : Module.finrank F Ω[F⁄Q₂]=2+n)
    (ω : ⋀[F]^(2+n) Ω[F⁄Q₂])
    (frame : determinantCoordinate (R.D ∘ (finSumFinEquiv (m:=2) (n:=n)).symm) ω=1)
    (a : F) (cost : W.valuation (φ a)^16≤W.valuation 2^(20+7*n)) :
    InLogLattice (W.comap φ) 1 (a • ω) := by
  obtain ⟨f,cover⟩ := power_chart_cover φ u P R eqE B BX BY BA compatible W hu a₁ a₂ a₃ a₄ a₆ coeff red₁ red₃
  rw [show 8*(2+n)+(4-n)=20+7*n by omega] at cover
  apply (indexed_archive (W.comap φ) _ dim R.D ω frame a).2
  refine ⟨f,?_⟩
  have same : (W.valuation.comap φ).IsEquiv (W.comap φ).valuation := Valuation.isEquiv_of_val_le_one (fun v => by
    rw [Valuation.comap_apply,W.valuation_le_one_iff,(W.comap φ).valuation_le_one_iff]; rfl)
  exact (same _ _).mp ((pow_le_pow_iff_left₀ zero_le zero_le (by decide : 16≠0)).mp (cost.trans cover))

end Wave17.M95.E1
end


noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
/-- On the generated function field, the interpolated threshold suffices at every
dyadic valuation for every scalar, in dimensions two through six. -/
theorem power_cover (n : ℕ) :
    let P := powerFactors n
    ∀ V : ValuationSubring P.K, V.valuation 2<1 → ∃ f : (Fin 2 ⊕ Fin n) → P.Kˣ,
      V.valuation 2^(8*(2+n)+(4-n)) ≤ V.valuation (Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det^16 := by
  let P := powerFactors n
  change ∀ V : ValuationSubring P.K, V.valuation 2<1 → _
  intro V small
  obtain ⟨E,fin,U,R,B,hU,hR,hB⟩ := finite_flex P.K
  let _ : FiniteDimensional P.K E := fin
  let φ := algebraMap P.K E
  obtain ⟨W,rest⟩ := prolong_ring φ V
  have same : (W.valuation.comap φ).IsEquiv V.valuation := Valuation.isEquiv_of_val_le_one (fun v => by
    rw [Valuation.comap_apply,W.valuation_le_one_iff,V.valuation_le_one_iff]
    change v∈W.comap φ ↔ v∈V; rw [rest])
  have two : W.valuation 2<1 := by
    apply lt_of_not_ge
    intro h
    have z := (same 1 2).mp (by simpa [Valuation.comap_apply,φ,map_ofNat] using h)
    exact small.not_ge (by simpa only [map_one] using z)
  have twoResidue : (2:IsLocalRing.ResidueField W)=0 := by
    rw [←map_ofNat (IsLocalRing.residue W) 2,IsLocalRing.residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
    exact two
  have chr : CharP (IsLocalRing.ResidueField W) 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).2 twoResidue
  obtain ⟨C,u,r,b,Q,hu,hr,hb,good,⟨raw,xx,yy,aa⟩,_,_,_,compat⟩ := good_chart_coordinates P U R B hU hR hB
  let f := algebraMap C E
  let w := W.valuation.comap f
  have wtwo : w 2<1 := by simpa [w,Valuation.comap_apply,f,map_ofNat] using two
  obtain ⟨c1,c3,_⟩ := Wave16.M93.Quartic.good_integral w wtwo (u:C) r b hu hr hb
  rw [←good] at c1 c3
  have int1 : f Q.curve.a₁∈W := (W.valuation_le_one_iff _).mp c1.le
  have int3 : f Q.curve.a₃∈W := (W.valuation_le_one_iff _).mp c3.le
  let A₁ : W := ⟨_,int1⟩
  let A₃ : W := ⟨_,int3⟩
  have red₁ : IsLocalRing.residue W A₁=0 := (IsLocalRing.residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff A₁).2 c1)
  have red₃ : IsLocalRing.residue W A₃≠0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff A₃).2 c3)
  have vu : W.valuation (f (u:C))^2=W.valuation 2 := by rw [←map_pow,←map_pow,hu,map_ofNat]
  obtain ⟨f,cost⟩ := power_chart_cover φ u Q (chart P) rfl raw xx yy aa compat W vu A₁ 0 A₃ 0 0
    ⟨rfl,by simp [good,Wave16.M93.Quartic.good],rfl,by simp [good,Wave16.M93.Quartic.good],by simp [good,Wave16.M93.Quartic.good]⟩ red₁ red₃
  let M := Matrix.of fun i j => P.D j (f i)/(f i:P.K)
  refine ⟨f,?_⟩
  change W.valuation 2^(8*(2+n)+(4-n))≤W.valuation (φ M.det)^16 at cost
  change V.valuation 2^(8*(2+n)+(4-n))≤V.valuation M.det^16
  rw [←map_pow,←map_pow]; apply (same _ _).mp
  simpa only [Valuation.comap_apply,map_pow,map_ofNat] using cost

theorem short_power_upper (n : ℕ) (hn : n≤4) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∀ (V : ValuationSubring P.K), V.valuation 2<1 → ∀ a : P.K,
      V.valuation a^16≤V.valuation 2^(20+7*n) → InLogLattice V 1 (a • ω) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
  change ∀ V : ValuationSubring P.K, V.valuation 2<1 → ∀ a : P.K, V.valuation a^16≤V.valuation 2^(20+7*n) → InLogLattice V 1 (a • ω)
  intro V small a cost
  obtain ⟨fd,rank⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fd
  have dim : Module.finrank P.K Ω[P.K⁄Q₂]=2+n := by simpa [P] using rank
  obtain ⟨g,cover⟩ := power_cover n V small
  rw [show 8*(2+n)+(4-n)=20+7*n by omega] at cover
  exact (Frame.indexed_archive V e dim P.D ω (volume_coordinate P e) a).2
    ⟨g,(pow_le_pow_iff_left₀ zero_le zero_le (by decide : 16≠0)).mp (cost.trans cover)⟩

end Wave17.M95.E1
end

/-! ## The integral scalar threshold on the fivefold -/

noncomputable section
namespace Wave17.M95.E1
open LangSilvermanConjecture.Arithmetic.AbelianHeights

/-- The good component gives an unrestricted necessary half-slope bound
in every dimension at least two, including before stabilization. -/
theorem component_necessary (n : ℕ) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ a : P.K, InLogLattice V 1 (a • ω) → V.valuation a^2≤V.valuation 2^(2+n) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  obtain ⟨V,base,small,all⟩ := component_lower n
  obtain ⟨fd,rank⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fd
  refine ⟨V,base,small,fun a h => ?_⟩
  obtain ⟨f,bound⟩ := (Frame.indexed_archive V e (by simpa [P] using rank) P.D _ (volume_coordinate P e) a).mp h
  exact (pow_le_pow_left' bound 2).trans (all f)

/-- At tensor degree one the original-field powers of two are decided exactly.
This integral grid has the same cutoff for exponents 40/16 and 41/16. -/
theorem fivefold_integral_cut (k : ℕ) :
    let P := powerFactors 3
    let e := (finSumFinEquiv (m:=2) (n:=3)).symm
    let ω := exteriorPower.ιMulti P.K 5 (invariantForm P ∘ e)
    (∀ W : ValuationSubring P.K, W.valuation 2<1 → InLogLattice W 1 ((2:P.K)^k • ω)) ↔ 41≤16*k := by
  let P := powerFactors 3
  let e := (finSumFinEquiv (m:=2) (n:=3)).symm
  let ω := exteriorPower.ιMulti P.K 5 (invariantForm P ∘ e)
  constructor
  · intro test
    obtain ⟨W,_,small,all⟩ := component_necessary 3
    have bound := all ((2:P.K)^k) (test W small)
    rw [map_pow,←pow_mul] at bound
    have v := (pow_right_strictAnti₀ (W.valuation.pos_iff.mpr (by norm_num : (2:P.K)≠0)) small).le_iff_ge.mp bound
    omega
  · intro bound W small
    apply short_power_upper 3 (by decide) W small
    rw [map_pow,←pow_mul]
    exact pow_le_pow_of_le_one zero_le small.le (by omega)

end Wave17.M95.E1
end

/-! ## Exact fixed-field costs and the least stabilization dimension -/

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights

/-- At a single extension of the dyadic place, all functions in every slot
satisfy the exact obstruction. Above six the good component supplies it. -/
theorem sharp_divisor (n : ℕ) :
    let P := powerFactors n
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ f : (Fin 2 ⊕ Fin n) → P.Kˣ, V.valuation (Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det^16
        ≤ V.valuation 2^(8*(2+n)+(4-n)) := by
  let P := powerFactors n
  by_cases hn : n≤4
  · obtain ⟨V,base,small,all,_⟩ := sharp_chart (chart P) rfl P.ny
    refine ⟨V,base,small,fun f => ?_⟩
    rw [show 8*(2+n)+(4-n)=20+7*n by omega]
    exact all (fun i => (f i:P.K)) (fun i => show (f i:P.K)∈generated P from power_generation n ▸ IntermediateField.mem_top)
  obtain ⟨V,base,small,all⟩ := component_lower n
  refine ⟨V,base,small,fun f => ?_⟩
  have h := pow_le_pow_left' (all f) 8
  rw [←pow_mul,←pow_mul] at h
  simpa only [show 4-n=0 by omega,Nat.add_zero,Nat.mul_comm 8 (2+n)] using h

/-- The dividing line at the extremal place is the literal archive
logarithmic exterior lattice, for every scalar of the function field. -/
theorem sharp_archive_place (n : ℕ) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ a : P.K, InLogLattice V 1 (a • ω) ↔ V.valuation a^16≤V.valuation 2^(8*(2+n)+(4-n)) := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
  obtain ⟨fd,rank⟩ := rational_dimension P (power_generation n)
  let _ : FiniteDimensional P.K Ω[P.K⁄Q₂] := fd
  obtain ⟨V,base,small,all⟩ := sharp_divisor n
  obtain ⟨g,cover⟩ := power_cover n V small
  refine ⟨V,base,small,fun a => ?_⟩
  rw [Frame.indexed_archive V e (by simpa [P] using rank) P.D ω (volume_coordinate P e) a]
  constructor
  · rintro ⟨f,le⟩; exact (pow_le_pow_left' le 16).trans (all f)
  · intro le; exact ⟨g,(pow_le_pow_iff_left₀ zero_le zero_le (by decide : 16≠0)).mp (le.trans cover)⟩

/-- Admissibility at dimension d and tensor degree m on the fixed dyadic
function field. Dimension zero is outside the positive-dimensional problem. -/
def dyadicTest : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | 1, m, k => Wave16.M93.Native.logTest Wave17.M94.Isogeny.x Wave17.M94.Isogeny.y m (2^k)
      (NormedField.toAbsoluteValue Q₂)
  | n+2, m, k =>
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    ∀ V : ValuationSubring P.K, V.valuation 2<1 → (2:P.K)^k∈tensorLattice V (P.D ∘ e) m

theorem power_scalar_exact (n m k : ℕ) :
    dyadicTest (n+2) m k ↔ (8*(2+n)+(4-n))*m≤16*k := by
  let P := powerFactors n
  let e := (finSumFinEquiv (m:=2) (n:=n)).symm
  let places := {V : ValuationSubring P.K | V.valuation 2<1}
  have coordinate (f : (Fin 2 ⊕ Fin n) → P.Kˣ) :
      (logJacobian (P.D ∘ e) (f ∘ e)).det=(Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det :=
    Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => P.D j (f i)/(f i:P.K))
  apply dyadic_tensor_threshold (2+n) (8*(2+n)+(4-n)) 16 (by decide) (P.D ∘ e) places (fun _ h => h) _ _ m k
  · intro V hv
    obtain ⟨f,hf⟩ := power_cover n V hv
    exact ⟨f ∘ e,by rw [coordinate]; exact hf⟩
  · obtain ⟨V,_,hV,h⟩ := sharp_divisor n
    refine ⟨V,hV,fun f => ?_⟩
    have le := h (f ∘ e.symm)
    rw [←coordinate] at le
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using le

def costSet (d : ℕ) : Set ℝ := {r | ∃ (m k : ℕ), 0 < m ∧ dyadicTest d m k ∧ r=(k:ℝ)/m}

def fixedFieldCost (d : ℕ) : ℝ := sInf (costSet d)

private theorem least_cost (d N e : ℕ) (he : 0<e) (law : ∀ m k, dyadicTest d m k ↔ N*m≤e*k) :
    IsLeast (costSet d) ((N:ℝ)/e) := by
  refine ⟨⟨e,N,he,(law e N).mpr (by rw [Nat.mul_comm]),rfl⟩,?_⟩
  rintro _ ⟨m,k,hm,test,rfl⟩
  apply (div_le_div_iff₀ (by exact_mod_cast he) (by exact_mod_cast hm)).mpr
  have le := (law m k).mp test
  rw [Nat.mul_comm e k] at le
  exact_mod_cast le

theorem one_cost : fixedFieldCost 1=7/8 := (least_cost 1 7 8 (by decide) curve_anchor).csInf_eq

/-- A least admissible ratio, attained already at tensor degree sixteen. -/
theorem power_cost (n : ℕ) : fixedFieldCost (n+2)=(8*(2+n)+(4-n):ℕ)/ (16:ℝ) :=
  (least_cost (n+2) (8*(2+n)+(4-n)) 16 (by decide) (power_scalar_exact n)).csInf_eq

def defect (d : ℕ) : ℝ := fixedFieldCost d-(d:ℝ)/2

theorem sharp_profile :
    defect 1=3/8 ∧ defect 2=1/4 ∧ defect 3=3/16 ∧ defect 4=1/8 ∧
    defect 5=1/16 ∧ defect 6=0 ∧ fixedFieldCost 5=41/16 ∧ fixedFieldCost 6=3 := by
  have h₂ := power_cost 0
  have h₃ := power_cost 1
  have h₄ := power_cost 2
  have h₅ := power_cost 3
  have h₆ := power_cost 4
  norm_num at h₂ h₃ h₄ h₅ h₆
  norm_num [defect,one_cost,h₂,h₃,h₄,h₅,h₆]

/-- On the concrete curve the two-cover ramp is attained at each dimension
from two through six. -/
theorem exact_defect_ramp (d : ℕ) (h₂ : 2 ≤ d) (h₆ : d ≤ 6) :
    defect d = ((6-(d:ℝ))/4)*defect 2 := by
  obtain ⟨_,two,three,four,five,six,_⟩ := sharp_profile
  interval_cases d <;> norm_num [two,three,four,five,six]

theorem stabilization_is_least : IsLeast {a : ℕ | ∀ d, a≤d → 1≤d → defect d=0} 6 := by
  constructor
  · intro d hd _
    have d2 : 2≤d := by omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' d2
    have h := power_cost n
    rw [show 4-n=0 by omega,Nat.add_zero] at h
    unfold defect; rw [h]; push_cast; ring
  · intro a ha
    by_contra! lt
    have fail := ha 5 (by omega) (by decide)
    have pos := sharp_profile.2.2.2.2.1
    linarith
end Wave17.M95.E1
end
