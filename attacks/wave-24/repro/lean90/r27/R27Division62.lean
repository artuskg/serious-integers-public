import R27Integral62
import R27Successor62
noncomputable section
namespace Origin62
namespace Division
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta Seat58 Seat59 Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues NumberField
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1400000
variable {X Y Z W : Scheme.{0}}

theorem atClosed (x : X) (hx : IsClosed ({x} : Set X)) :
    idealAt (vanishing {x}) x = IsLocalRing.maximalIdeal (O x) := by
  obtain ⟨U,hu,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let t : U := ⟨x,hxU⟩
  let p := hu.primeIdealOf t
  have he : hu.fromSpec ⁻¹' ({x} : Set X) = {p} := by
    ext y
    change hu.fromSpec y = x ↔ y = p
    exact ⟨fun h => hu.fromSpec.isOpenEmbedding.injective (h.trans (hu.fromSpec_primeIdealOf t).symm),
      fun h => h.symm ▸ hu.fromSpec_primeIdealOf t⟩
  rw [idealAt_affine _ x ⟨U,hu⟩ hxU,vanishing,Scheme.IdealSheafData.vanishingIdeal_ideal,
    TopologicalSpace.Closeds.coe_closure,hx.closure_eq]
  erw [he,PrimeSpectrum.vanishingIdeal_singleton]
  let alg : Algebra Γ(X,U) (O x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) p.asIdeal := hu.isLocalization_stalk t
  exact IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal (O x)

theorem generator (I : X.IdealSheafData) (h : IsEffectiveCartier I) (x : X) :
    ∃ e : O x, e ∈ (O x)⁰ ∧ idealAt I x = Ideal.span {e} := by
  obtain ⟨U,hx,r,hr,he⟩ := h x
  let t : U.val := ⟨x,hx⟩
  have hu : IsAffineOpen U.val := U.property
  let alg : Algebra Γ(X,U.val) (O x) := (X.presheaf.germ U.val x hx).hom.toAlgebra
  have loc : IsLocalization.AtPrime (O x) (hu.primeIdealOf t).asIdeal := hu.isLocalization_stalk t
  refine ⟨(X.presheaf.germ U.val x hx).hom r,?_,?_⟩
  · exact IsLocalization.nonZeroDivisors_le_comap (hu.primeIdealOf t).asIdeal.primeCompl (O x) hr
  · rw [idealAt_affine _ x U hx,he,Ideal.map_span,Set.image_singleton]

theorem pull (I : X.IdealSheafData) (g : Y ⟶ X) [QuasiCompact g] (y : Y) :
    Ideal.map (g.stalkMap y).hom (idealAt I (g y)) ≤ idealAt (I.comap g) y := by
  let J := I.comap g
  by_cases h : y ∈ J.support
  swap
  · rw [offSupport _ _ h]; exact le_top
  obtain ⟨z,rfl⟩ := (show y ∈ Set.range J.subschemeι from by rw [J.range_subschemeι]; exact h)
  let j := J.subschemeι
  let k := j ≫ g
  have he : idealAt J (j z) = RingHom.ker (j.stalkMap z).hom :=
    (congrArg (fun A => idealAt A (j z)) J.ker_subschemeι.symm).trans (Successor.kernel j z)
  have hI : I ≤ k.ker := by
    rw [Scheme.Hom.ker_comp,J.ker_subschemeι]
    exact I.le_map_comap _
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show k z ∈ (⊤ : X.Opens) from trivial)
  change Ideal.map (g.stalkMap (j z)).hom (idealAt I (k z)) ≤ idealAt J (j z)
  erw [he,idealAt_affine I _ ⟨U,hU⟩ hx,Ideal.map_map,Ideal.map_le_iff_le_comap]
  intro r hr
  have v := hI ⟨U,hU⟩ hr
  rw [Scheme.Hom.ker_apply] at v
  have e : (k.app U).hom r = 0 := v
  have t := k.germ_stalkMap_apply U z hx r
  change (k.stalkMap z).hom ((X.presheaf.germ U (k z) hx).hom r) =
    (J.subscheme.presheaf.germ (k ⁻¹ᵁ U) z hx).hom ((k.app U).hom r) at t
  rw [e,map_zero,Scheme.Hom.stalkMap_comp] at t
  exact t

variable {f : BinaryPolynomial} {x : State f} (a : Centre x) (g : X ⟶ x.G.X)

theorem power [QuasiCompact g] (z : X) :
    Ideal.map (g.stalkMap z).hom (idealAt x.Z (g z)) ≤
    idealAt ((vanishing {a.pt}).comap g) z ^ a.k := by
  by_cases h : g z = a.pt
  · have le : idealAt x.Z (g z) ≤ idealAt (vanishing {a.pt}) (g z) ^ a.k := by
      rw [h,atClosed _ (x.closed _ a.mem)]
      exact a.order
    refine (Ideal.map_mono (f := (g.stalkMap z).hom) le).trans ?_
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (pull _ g z) _
  have off : z ∉ ((vanishing {a.pt}).comap g).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change g z ∉ ((vanishing {a.pt}).support : Set x.G.X)
    rw [Successor.centreSupport a]
    exact h
  rw [offSupport _ _ off,Ideal.top_pow]; exact le_top

abbrev values (z : X) (b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z)) (i : Fin 2) :=
  (g.stalkMap z).hom (b (germ x.L (x.s i) (g z) trivial))

abbrev exc (z : X) := idealAt ((vanishing {a.pt}).comap g) z
abbrev original (z : X) := Ideal.map (g.stalkMap z).hom (idealAt x.Z (g z))

theorem divide [QuasiCompact g] (z : X) (e : O z) (reg : e ∈ (O z)⁰)
    (he : exc a g z = Ideal.span {e}) (b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z)) :
    ∃! d : Fin 2 → O z, ∀ i, values g z b i = e^a.k * d i := by
  have h : original (x := x) g z ≤ Ideal.span {e^a.k} := by
    rw [← Ideal.span_singleton_pow,← he]
    exact power a g z
  have mem (i : Fin 2) : ∃ t, values g z b i = e^a.k * t := by
    apply Ideal.mem_span_singleton.mp
    apply h
    apply Ideal.mem_map_of_mem
    rw [Successor.allFrames x _ b]
    exact Ideal.subset_span ⟨i,rfl⟩
  choose d hd using mem
  exact ⟨d,hd,fun t ht => funext fun i =>
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem reg _)).mp ((ht i).symm.trans (hd i))⟩

open scoped Pointwise in
theorem residual (z : X) (e : O z) (he : exc a g z = Ideal.span {e})
    (b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z)) (d : Fin 2 → O z)
    (hd : ∀ i, values g z b i = e^a.k * d i) :
    original (x := x) g z = exc a g z ^ a.k * Ideal.span (Set.range d) := by
  rw [original,Successor.allFrames x _ b,he,Ideal.map_span,Ideal.span_singleton_pow,Ideal.span_mul_span]
  congr 1
  ext t
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,rfl,_,⟨i,rfl⟩,(hd i).symm⟩
  · rintro ⟨_,rfl,_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,hd i⟩

theorem uniqueIdeal {R : Type} [CommRing R] {e : R} (reg : e ∈ R⁰)
    (J K : Ideal R) (h : Ideal.span {e} * J = Ideal.span {e} * K) : J = K := by
  have eq {I L : Ideal R} (p : Ideal.span {e} * I ≤ Ideal.span {e} * L) : I ≤ L := by
    intro z hz
    obtain ⟨y,hy,he⟩ := Ideal.span_singleton_mul_le_span_singleton_mul.mp p z hz
    exact ((mul_cancel_left_mem_nonZeroDivisors reg).mp he).symm ▸ hy
  exact le_antisymm (eq h.le) (eq h.ge)

theorem joint [QuasiCompact g] (c : Blows (vanishing {a.pt}) g) (z : X) :
    (∃ e, e ∈ (O z)⁰ ∧ exc a g z = Ideal.span {e}) ∧
    ∃! J : Ideal (O z), original (x := x) g z = exc a g z ^ a.k * J ∧
      ∀ e : O z, e ∈ (O z)⁰ → exc a g z = Ideal.span {e} →
      ∀ b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z),
      ∃! d : Fin 2 → O z, (∀ i, values g z b i = e^a.k * d i) ∧ J = Ideal.span (Set.range d) := by
  obtain ⟨t,rt,et⟩ := generator _ c.cartier z
  have ht : exc a g z = Ideal.span {t} := et
  obtain ⟨b,_⟩ := x.ideal (g z)
  obtain ⟨d,hd,_⟩ := divide a g z t rt ht b
  have eq := residual a g z t ht b d hd
  let J := Ideal.span (Set.range d)
  have uniq (K : Ideal (O z)) (h : original (x := x) g z = exc a g z ^ a.k * K) : K = J := by
    apply uniqueIdeal (pow_mem rt a.k)
    rw [← Ideal.span_singleton_pow,← ht,← h]; exact eq
  refine ⟨⟨t,rt,ht⟩,J,⟨eq,?_⟩,fun K hk => uniq K hk.1⟩
  intro e r he f
  obtain ⟨u,hu,unique⟩ := divide a g z e r he f
  exact ⟨u,⟨hu,(uniq _ (residual a g z e he f u hu)).symm⟩,fun _ l => unique _ l.1⟩

theorem frames {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b c : M ≃ₗ[R] R) : ∃ u : R, IsUnit u ∧ ∀ z, c z = u * b z := by
  have h (z : M) : c z = c (b.symm 1) * b z := by
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_smul,smul_eq_mul,mul_one,b.symm_apply_apply]
  exact ⟨_,isUnit_iff_dvd_one.mpr ⟨_,(c.apply_symm_apply 1).symm.trans (h _)⟩,h⟩

theorem generators {R : Type} [CommRing R] {e t : R} (reg : e ∈ R⁰)
    (eq : Ideal.span {e} = Ideal.span {t}) : ∃ u : R, IsUnit u ∧ t = e*u := by
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
    (show t ∈ Ideal.span {e} by rw [eq]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp
    (show e ∈ Ideal.span {t} by rw [← eq]; exact Ideal.subset_span (Set.mem_singleton _))
  refine ⟨u,isUnit_iff_dvd_one.mpr ⟨v,?_⟩,hu⟩
  apply (mul_cancel_left_mem_nonZeroDivisors reg).mp
  rw [mul_one,← mul_assoc,← hu,← hv]

theorem change (z : X) (e t : O z) (reg : e ∈ (O z)⁰)
    (he : exc a g z = Ideal.span {e}) (ht : exc a g z = Ideal.span {t})
    (b c : stalk x.L (g z) ≃ₗ[O (g z)] O (g z)) (d h : Fin 2 → O z)
    (hd : ∀ i, values g z b i = e^a.k * d i)
    (hh : ∀ i, values g z c i = t^a.k * h i) :
    ∃ u v : O z, IsUnit u ∧ IsUnit v ∧ t = e*u ∧
      (∀ i, values g z c i = v * values g z b i) ∧ ∀ i, u^a.k * h i = v * d i := by
  obtain ⟨u,hu,eu⟩ := generators reg (he.symm.trans ht)
  obtain ⟨r,hr,er⟩ := frames b c
  let v := (g.stalkMap z).hom r
  have ev (i : Fin 2) : values g z c i = v * values g z b i := by
    unfold values
    rw [er,map_mul]
  refine ⟨u,v,hu,hr.map _,eu,ev,fun i => ?_⟩
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem reg a.k)).mp
  rw [← mul_assoc,← mul_pow,← eu,← hh,ev,hd,mul_left_comm]

theorem away (z : X) (out : g z ≠ a.pt) : exc a g z = ⊤ := by
  apply offSupport
  rw [Scheme.IdealSheafData.support_comap]
  change g z ∉ ((vanishing {a.pt}).support : Set x.G.X)
  rw [Successor.centreSupport a]
  exact out

theorem awayRatio (z : X) (out : g z ≠ a.pt) (e : O z)
    (he : exc a g z = Ideal.span {e}) (b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z))
    (d : Fin 2 → O z) (hd : ∀ i, values g z b i = e^a.k * d i) (r : O z) :
    (IsUnit (values g z b 1) ∧ values g z b 0 = r * values g z b 1) ↔
      (IsUnit (d 1) ∧ d 0 = r * d 1) := by
  have h := (Ideal.span_singleton_eq_top.mp (he.symm.trans (away a g z out))).pow a.k
  rw [hd,hd,mul_left_comm r,h.mul_right_inj]
  exact and_congr_left' ⟨fun e => isUnit_of_mul_isUnit_right e,h.mul⟩

theorem ordered :
    ∃ (Y X : Scheme.{0}) (p : Y ⟶ x.G.Y) (g : X ⟶ x.G.X) (j : X ⟶ Y)
      (v : sp (OpenPlane x.G.B) ⟶ Y) (w : sp BinaryPolynomial ⟶ X),
      AlgebraicGeometry.IsIntegral Y ∧ AlgebraicGeometry.IsIntegral X ∧ topologicalKrullDim X = 2 ∧
      IsProper p ∧ Blows (vanishing {x.G.j a.pt}) p ∧
      IsProper g ∧ Blows (vanishing {a.pt}) g ∧ IsPullback j g p x.G.j ∧
      IsOpenImmersion v ∧ IsPullback (𝟙 _) v x.G.u p ∧
      IsOpenImmersion w ∧ IsPullback (𝟙 _) w x.G.base.ι g ∧
      spMap (genericPlane x.G.pos) ≫ v = w ≫ j ∧
      ∀ z : X, (∃ e, e ∈ (O z)⁰ ∧ exc a g z = Ideal.span {e}) ∧
        ∃! J : Ideal (O z), original (x := x) g z = exc a g z ^ a.k * J ∧
          ∀ e : O z, e ∈ (O z)⁰ → exc a g z = Ideal.span {e} →
          ∀ b : stalk x.L (g z) ≃ₗ[O (g z)] O (g z),
          ∃! d : Fin 2 → O z, (∀ i, (g.stalkMap z).hom (b (germ x.L (x.s i) _ trivial)) =
            e^a.k * d i) ∧ J = Ideal.span (Set.range d) := by
  obtain ⟨Y,X,p,g,j,v,w,iy,ix,dim,hp,b,hg,c,sq,hv,sv,hw,sw,eq⟩ := Integral.models a
  exact ⟨Y,X,p,g,j,v,w,iy,ix,dim,hp,b,hg,c,sq,hv,sv,hw,sw,eq,joint a g c⟩

end Division
end Origin62
