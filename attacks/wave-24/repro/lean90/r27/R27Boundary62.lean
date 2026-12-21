import R27Origin62
noncomputable section
namespace Origin62
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open Module IsLocalRing
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
section Params
variable {R : Type} [CommRing R] [IsRegularLocalRing R]

theorem emptyCross : Crossing (⊤ : Ideal R) := by
  classical
  obtain ⟨s,hc,hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨↥s,inferInstance,Subtype.val,Subtype.val_injective,?_,?_,0,Fin.elim0,
    Function.injective_of_subsingleton _,?_⟩
  · rw [Subtype.range_val]; exact hs.symm
  · rw [Nat.card_eq_fintype_card,Fintype.card_coe,hc,IsRegularLocalRing.spanFinrank_maximalIdeal]
  · simp

theorem oneCross (r : R) (hr : r ∈ maximalIdeal R) (h : r ∉ maximalIdeal R ^ 2) :
    Crossing (Ideal.span {r}) := by
  classical
  let a : maximalIdeal R := ⟨r,hr⟩
  let v : CotangentSpace R := (maximalIdeal R).toCotangent a
  have hv : v ≠ 0 := fun e => h (((maximalIdeal R).toCotangent_eq_zero a).mp e)
  have li : LinearIndepOn (ResidueField R) id {v} := (linearIndepOn_singleton_iff _).mpr hv
  let s := li.extend (Set.subset_univ _)
  let b : Basis (↥s) (ResidueField R) (CotangentSpace R) := Basis.extend li
  let j : ↥s := ⟨v,li.subset_extend _ (Set.mem_singleton v)⟩
  have bj : b j = v := Basis.extend_apply_self li j
  let _ := FiniteDimensional.fintypeBasisIndex b
  choose z hz using fun i : ↥s => (maximalIdeal R).toCotangent_surjective (b i)
  let w := Function.update z j a
  have hw (i : ↥s) : (maximalIdeal R).toCotangent (w i) = b i := by
    by_cases e : i = j
    · subst i; rw [show w j = a from Function.update_self ..,bj]
    · rw [show w i = z i from Function.update_of_ne e ..,hz]
  have span : Submodule.span R (Set.range w) = ⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, show (maximalIdeal R).toCotangent ∘ w = ⇑b from funext hw,b.span_eq]
  refine ⟨↥s,inferInstance,fun i => (w i).val,?_,?_,?_,1,fun _ => j,
    Function.injective_of_subsingleton _,?_⟩
  · intro i k e
    apply b.injective
    rw [← hw,← hw,show w i = w k from Subtype.ext e]
  · have ss := congrArg (Submodule.map (maximalIdeal R).subtype) span
    rw [Submodule.map_span,Submodule.map_subtype_top,← Set.range_comp] at ss
    exact ss.symm
  · rw [← finrank_eq_nat_card_basis b]
    exact ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm
  · rw [Fin.prod_univ_one]
    dsimp only
    rw [show w j = a from Function.update_self ..]
end Params

open MvPolynomial
theorem parameter (P : PrimeSpectrum (Bi ℚ)) (i : Fin 2) :
    algebraMap (Bi ℚ) (Localization.AtPrime P.asIdeal) (X i) ∉
      (maximalIdeal (Localization.AtPrime P.asIdeal))^2 := by
  intro h
  have hX := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime P.asIdeal) P.asIdeal (X i)).mp
    ((Ideal.pow_le_self (by decide : 2 ≠ 0)) h)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal,← Ideal.map_pow] at h
  obtain ⟨a,ha,h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal) _ _).mp h
  have hd : pderiv i (a * X i) ∈ P.asIdeal := by
    rw [pow_two] at h
    refine Submodule.mul_induction_on (C := fun z => pderiv i z ∈ P.asIdeal) h ?_ ?_
    · intro x hx y hy
      rw [pderiv_mul]
      exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ hy) (P.asIdeal.mul_mem_right _ hx)
    · intro x y hx hy
      rw [map_add]
      exact P.asIdeal.add_mem hx hy
  rw [pderiv_mul,pderiv_X_self,mul_one] at hd
  exact ha ((P.asIdeal.add_mem_iff_right (P.asIdeal.mul_mem_left _ hX)).mp hd)

theorem idealAt_affine {S : Scheme.{0}} (I : S.IdealSheafData) (x : S)
    (U : S.affineOpens) (h : x ∈ U.val) :
    idealAt I x = (I.ideal U).map (S.presheaf.germ U.val x h).hom := by
  unfold idealAt
  refine le_antisymm ?_ ?_
  swap
  · exact le_iSup_of_le U (le_iSup_of_le h le_rfl)
  refine iSup_le fun V => iSup_le fun hv => ?_
  obtain ⟨f,hf,hx⟩ := U.property.exists_basicOpen_le (V := V.val) ⟨x,hv⟩ h
  let W : S.affineOpens := S.affineBasicOpen (U := U) f
  have hW : x ∈ W.val := hx
  have gm (T : S.affineOpens) (e : W ≤ T) (ht : x ∈ T.val) :
      (S.presheaf.germ T.val x ht).hom =
        (S.presheaf.germ W.val x hW).hom.comp (S.presheaf.map (homOfLE e).op).hom :=
    congrArg CommRingCat.Hom.hom (S.presheaf.germ_res (homOfLE e) x hW).symm
  rw [gm V hf hv,gm U (S.affineBasicOpen_le f) h,← Ideal.map_map,← Ideal.map_map]
  erw [I.map_ideal_basicOpen U f]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (I.ideal_le_comap_ideal (U := W) hf))

section Affine
variable {S : Scheme.{0}} (j : sp (Bi ℚ) ⟶ S) [IsOpenImmersion j]

def patch : S.affineOpens := ⟨j ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion j⟩

def onPatch : Bi ℚ ≃+* Γ(S,(patch j).val) :=
  ((j.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of (Bi ℚ))).symm.commRingCatIsoToRingEquiv

def localEquiv (y : PrimeSpectrum (Bi ℚ)) : O (j y) ≃+* Localization.AtPrime y.asIdeal :=
  (@asIso _ _ _ _ (j.stalkMap y) (IsOpenImmersion.instIsIsoCommRingCatStalkMap j y) ≪≫
    Spec.stalkIso (.of (Bi ℚ)) y).commRingCatIsoToRingEquiv

theorem compat (y : PrimeSpectrum (Bi ℚ)) (hy : j y ∈ (patch j).val) (r : Bi ℚ) :
    localEquiv j y ((S.presheaf.germ (patch j).val (j y) hy).hom (onPatch j r)) =
      algebraMap (Bi ℚ) (Localization.AtPrime y.asIdeal) r := by
  have he : (j.appIso ⊤).inv ≫ S.presheaf.germ (j ''ᵁ ⊤) (j y) hy ≫ j.stalkMap y =
      (sp (Bi ℚ)).presheaf.germ ⊤ y trivial := by
    erw [Scheme.Hom.germ_stalkMap,← Category.assoc,Scheme.Hom.appIso_inv_app]
    exact TopCat.Presheaf.germ_res _ _ _ _
  have h : (Scheme.ΓSpecIso (.of (Bi ℚ))).inv ≫ (j.appIso ⊤).inv ≫
      S.presheaf.germ (j ''ᵁ ⊤) (j y) hy ≫ j.stalkMap y ≫ (Spec.stalkIso (.of (Bi ℚ)) y).hom =
      CommRingCat.ofHom (algebraMap (Bi ℚ) (Localization.AtPrime y.asIdeal)) := by
    erw [← Category.assoc _ (j.stalkMap y),← Category.assoc (j.appIso ⊤).inv,he,
      ← Category.assoc,← Spec.algebraMap_stalkIso_inv,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

theorem regular (y : PrimeSpectrum (Bi ℚ)) : IsRegularLocalRing (O (j y)) :=
  IsRegularLocalRing.of_ringEquiv (localEquiv j y).symm

theorem restriction (r : Bi ℚ) (x : S) (hx : x ∈ (patch j).val) :
    x ∈ S.basicOpen (onPatch j r) ↔ ∃ y : PrimeSpectrum (Bi ℚ), j y = x ∧ r ∉ y.asIdeal := by
  have hr : (patch j).val = j.opensRange := j.image_top_eq_opensRange
  obtain ⟨y,rfl⟩ := Scheme.Hom.mem_opensRange.mp (hr ▸ hx : x ∈ j.opensRange)
  rw [S.mem_basicOpen _ _ hx]
  have u := compat j y hx r
  constructor
  · intro h
    refine ⟨y,rfl,?_⟩
    have hu := h.map (localEquiv j y)
    rw [u] at hu
    change PrimeSpectrum (Bi ℚ) at y
    exact fun z => ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y.asIdeal) y.asIdeal r).mpr z) hu
  · rintro ⟨z,hz,hn⟩
    obtain rfl := j.isOpenEmbedding.injective hz
    have hu : IsUnit (algebraMap (Bi ℚ) (Localization.AtPrime z.asIdeal) r) :=
      IsLocalization.map_units _ (⟨r,hn⟩ : z.asIdeal.primeCompl)
    rw [← u] at hu
    exact (MulEquiv.isUnit_map (localEquiv j z)).mp hu

end Affine

theorem principalBoundary {S : Scheme.{0}} (U : S.affineOpens)
    (V : S.Opens) (a : Γ(S,U.val))
    (ha : Ideal.IsRadical (Ideal.span {a}))
    (loc : ∀ x ∈ U.val, x ∈ V ↔ x ∈ S.basicOpen a)
    (x : S) (hx : x ∈ U.val) :
    idealAt (vanishing (X := S) (V : Set S)ᶜ) x =
      Ideal.span {(S.presheaf.germ U.val x hx).hom a} := by
  rw [idealAt_affine _ x U hx,vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,
    TopologicalSpace.Closeds.coe_closure,V.isOpen.isClosed_compl.closure_eq]
  have e : U.property.fromSpec ⁻¹' (V : Set S)ᶜ =
      PrimeSpectrum.zeroLocus ((Ideal.span {a}) : Set Γ(S,U.val)) := by
    rw [PrimeSpectrum.zeroLocus_span,← compl_compl (PrimeSpectrum.zeroLocus _),
      ← PrimeSpectrum.basicOpen_eq_zeroLocus_compl,← U.property.fromSpec_preimage_basicOpen]
    ext y
    have hm : U.property.fromSpec y ∈ (U.val : Set S) := by
      rw [← U.property.range_fromSpec]
      exact ⟨y,rfl⟩
    exact not_congr (loc _ hm)
  erw [e,PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,ha.radical,
    Ideal.map_span,Set.image_singleton]

attribute [local instance] MvPolynomial.gradedAlgebra
abbrev Zchart := Proj.basicOpen (gr ℚ) (X 2)
theorem zOpen (F : Frame ℚ) (x : plane ℚ) (hx : x ∈ (patch F.embed).val) :
    x ∈ Zchart ↔ x ∈ (plane ℚ).basicOpen (onPatch F.embed (F.d (X 2))) := by
  rw [restriction _ _ _ hx]
  have h : (patch F.embed).val = F.embed.opensRange := F.embed.image_top_eq_opensRange
  obtain ⟨y,rfl⟩ := Scheme.Hom.mem_opensRange.mp (h ▸ hx : x ∈ F.embed.opensRange)
  have iff : F.embed y ∈ Zchart ↔ F.d (X 2) ∉ (show PrimeSpectrum (Bi ℚ) from y).asIdeal := by
    rw [Frame.asAway,Scheme.Hom.comp_apply]
    let a := spMap F.read y
    change a ∈ Proj.awayι (gr ℚ) F.H F.lin Nat.one_pos ⁻¹ᵁ Proj.basicOpen (gr ℚ) (X 2) ↔ _
    erw [Proj.awayι_preimage_basicOpen _ F.lin Nat.one_pos (isHomogeneous_X ℚ 2) Nat.one_pos,
      PrimeSpectrum.mem_basicOpen]
    have hp := isHomogeneous_X_pow (R := ℚ) (2 : Fin 3) 1
    change F.read (F.frac hp) ∉ (show PrimeSpectrum (Bi ℚ) from y).asIdeal ↔ _
    rw [F.read_frac,pow_one]
  rw [iff]
  constructor
  · exact fun h' => ⟨y,rfl,h'⟩
  · rintro ⟨z,hz,hn⟩
    obtain rfl := F.embed.isOpenEmbedding.injective hz
    exact hn

theorem lineCross (F : Frame ℚ) (y : PrimeSpectrum (Bi ℚ))
    (hz : F.d (X 2) = 1 ∨ ∃ i, F.d (X 2) = X i) :
    Crossing (idealAt (vanishing (X := plane ℚ) (Zchart : Set (plane ℚ))ᶜ) (F.embed y)) := by
  let j := F.embed
  have : IsOpenImmersion j := by unfold j; infer_instance
  let a := onPatch j (F.d (X 2))
  have ha : (Ideal.span {a}).IsRadical := by
    rcases hz with h|⟨i,h⟩
    · have eq : a = 1 := by unfold a; rw [h,map_one]
      rw [eq,Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
    · have hp : Prime a := by
        unfold a
        rw [h,MulEquiv.prime_iff]
        exact MvPolynomial.X_prime
      exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical
  have hmem : j y ∈ (patch j).val := by
    change j y ∈ j ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact Scheme.Hom.mem_opensRange.mpr ⟨y,rfl⟩
  have rg := regular j y
  have e := principalBoundary (patch j) Zchart a ha (zOpen F) (j y) hmem
  rw [e]
  let b := ((plane ℚ).presheaf.germ (patch j).val (j y) hmem).hom a
  have he : localEquiv j y b =
      algebraMap (Bi ℚ) (Localization.AtPrime y.asIdeal) (F.d (X 2)) := compat j y hmem _
  by_cases hb : IsUnit b
  · rw [Ideal.span_singleton_eq_top.mpr hb]
    exact emptyCross
  apply oneCross b hb
  intro h
  have hm := Ideal.mem_map_of_mem (localEquiv j y).toRingHom h
  rw [Ideal.map_pow] at hm
  have le : Ideal.map (localEquiv j y).toRingHom (maximalIdeal (O (j y))) ≤
      maximalIdeal (Localization.AtPrime y.asIdeal) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    exact fun h => hb ((MulEquiv.isUnit_map (localEquiv j y)).mp h)
  have he' : algebraMap (Bi ℚ) (Localization.AtPrime y.asIdeal) (F.d (X 2)) ∈
      maximalIdeal (Localization.AtPrime y.asIdeal)^2 := by
    rw [← he]
    exact Ideal.pow_right_mono le 2 hm
  rcases hz with h|⟨i,h⟩
  · rw [h,map_one] at he
    exact hb ((MulEquiv.isUnit_map _).mp (he.symm ▸ isUnit_one))
  · rw [h] at he'
    exact parameter y i he'

theorem snc : HasSimpleNormalCrossings (vanishing (X := model.X) (Set.range model.base.ι)ᶜ) := by
  have ez : Set.range model.base.ι = (Zchart : Set (plane ℚ)) := by
    rw [actualOpen]
    exact congrArg (fun U : (plane ℚ).Opens => (U : Set (plane ℚ))) (Frame.range (std 2))
  change HasSimpleNormalCrossings (vanishing (X := plane ℚ) (Set.range model.base.ι)ᶜ)
  erw [ez]
  intro x
  obtain ⟨i,y,rfl⟩ := (coordCover ℚ).exists_eq x
  change Fin 3 at i
  change PrimeSpectrum (Bi ℚ) at y
  apply lineCross (std i) y
  fin_cases i
  · exact .inr ⟨1,(std (R := ℚ) 0).var 1⟩
  · exact .inr ⟨1,(std (R := ℚ) 1).var 1⟩
  · exact .inl (std (R := ℚ) 2).unit

end Origin62
