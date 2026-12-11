import Wave17_M95_Stabilization_ValueGroup_Archimedean_And_BMYNode

/-! # Module 95 · Importing consumer, exact public types and boundary cases -/

set_option autoImplicit false

noncomputable section
namespace Wave17.M95
open KaehlerDifferential
open scoped TensorProduct
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
include W
theorem check_ordinary_eq_range (A : Type) [CommRing A] [Algebra A K] [Algebra A W]
    [Algebra A F] [IsScalarTower A K F] [IsScalarTower A W F] :
    ordinary (K := K) W = LinearMap.range (KaehlerDifferential.map A K W F) :=
  ordinary_eq_range (K := K) (F := F) (W := W) (A := A)
omit W in
theorem check_dlog_mul (u v : Fˣ) :
    dlog (K := K) (u * v) = dlog u + dlog v :=
  dlog_mul (K := K) (F := F) (u := u) (v := v)
omit W in
theorem check_ordinary_from_nonzero (x : F) (hx : x ≠ 0) :
    D K F x = x • dlog (K := K) (Units.mk0 x hx) :=
  ordinary_from_nonzero (K := K) (F := F) (x := x) (hx := hx)
omit W in
theorem check_ordinary_from_one_add (x : F) (hx : 1 + x ≠ 0) :
    D K F x = (1 + x) • dlog (K := K) (Units.mk0 (1 + x) hx) :=
  ordinary_from_one_add (K := K) (F := F) (x := x) (hx := hx)
theorem check_ordinary_le_logarithmic : ordinary (K := K) W ≤ logarithmic W :=
  ordinary_le_logarithmic (K := K) (F := F) (W := W)
theorem check_logClass_eq_zero (u : Fˣ) :
    logClass (K := K) W u = 0 ↔ dlog (K := K) u ∈ ordinary W :=
  logClass_eq_zero (K := K) (F := F) (W := W) (u := u)
theorem check_logClass_unit (u : Fˣ) (h : u ∈ W.unitGroup) :
    logClass (K := K) W u = 0 :=
  logClass_unit (K := K) (F := F) (W := W) (u := u) (h := h)
theorem check_logClass_constant (u : Kˣ) :
    logClass (K := K) W (Units.map (algebraMap K F : K →* F) u) = 0 :=
  logClass_constant (K := K) (F := F) (W := W) (u := u)
theorem check_valueSurjection_surjective : Function.Surjective (valueSurjection (K := K) W) :=
  valueSurjection_surjective (K := K) (F := F) (W := W)
theorem check_unit_torsion_class (g : RelativeGamma (K := K) W) (n : ℕ)
    (ht : n • g = 0) (hu : IsUnit (n : W)) : relativeClass W g = 0 :=
  unit_torsion_class (K := K) (F := F) (W := W) (g := g) (n := n) (ht := ht) (hu := hu)
theorem check_tame_equality
    (tame : ∀ g : RelativeGamma (K := K) W, ∃ n : ℕ, n • g = 0 ∧ IsUnit (n : W)) :
    logarithmic (K := K) W = ordinary W :=
  tame_equality (K := K) (F := F) (W := W) (tame := tame)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_unit_and_inverse (u : Fˣ) :
    u ∈ W.unitGroup ↔ (u : F) ∈ W ∧ ((u⁻¹ : Fˣ) : F) ∈ W :=
  unit_and_inverse (F := F) (W := W) (u := u)
theorem check_constant_unit_iff (u : Additive Kˣ) :
    constants (F := F) u ∈ W.unitGroup.toAddSubgroup ↔
      u ∈ (W.comap (algebraMap K F)).unitGroup.toAddSubgroup :=
  constant_unit_iff (K := K) (F := F) (W := W) (u := u)
theorem check_baseValueHom_injective : Function.Injective (baseValueHom (K := K) W) :=
  baseValueHom_injective (K := K) (F := F) (W := W)
theorem check_base_range : (baseValueHom (K := K) W).range =
    (relativeDenominator (K := K) W).map (QuotientAddGroup.mk' W.unitGroup.toAddSubgroup) :=
  base_range (K := K) (F := F) (W := W)
open scoped TensorProduct
theorem check_canonicalValueMap_surjective : Function.Surjective (canonicalValueMap (K := K) W) :=
  canonicalValueMap_surjective (K := K) (F := F) (W := W)
theorem check_value_on_field_unit (u : Fˣ) (a : W) :
    valueSurjection (K := K) W (a ⊗ₜ[ℤ] (QuotientAddGroup.mk (Additive.ofMul u) : RelativeGamma (K := K) W)) =
      a • logClass W u :=
  value_on_field_unit (K := K) (F := F) (W := W) (u := u) (a := a)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95
open KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_uniformizer_kills (π : W) (hπ : Irreducible π) :
    π • dlog (K := K) (uniformizerUnit W π hπ) = D K F (π : F) :=
  uniformizer_kills (K := K) (F := F) (W := W) (π := π) (hπ := hπ)
theorem check_dvr_generators [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    logarithmic (K := K) W = ordinary W ⊔
      Submodule.span W {dlog (K := K) (uniformizerUnit W π hπ)} :=
  dvr_generators (K := K) (F := F) (W := W) (π := π) (hπ := hπ)
theorem check_uniformizer_sandwich [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    ordinary (K := K) W ≤ logarithmic W ∧ ∀ x ∈ logarithmic (K := K) W, π • x ∈ ordinary W :=
  uniformizer_sandwich (K := K) (F := F) (W := W) (π := π) (hπ := hπ)
theorem check_log_residue_surjection [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    ∃ f : IsLocalRing.ResidueField W →ₗ[W] LogQuot (K := K) W, Function.Surjective f ∧
      f 1 = logClass W (uniformizerUnit W π hπ) :=
  log_residue_surjection (K := K) (F := F) (W := W) (π := π) (hπ := hπ)
theorem check_log_residue_dimension [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) :
    ∃ m : Module (IsLocalRing.ResidueField W) (LogQuot (K := K) W),
      letI := m
      IsScalarTower W (IsLocalRing.ResidueField W) (LogQuot (K := K) W) ∧
      Module.Finite (IsLocalRing.ResidueField W) (LogQuot (K := K) W) ∧
      Module.finrank (IsLocalRing.ResidueField W) (LogQuot (K := K) W) ≤ 1 :=
  log_residue_dimension (K := K) (F := F) (W := W) (π := π) (hπ := hπ)
theorem check_four_lattice_exact {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (M L : Submodule R E) (h : M ≤ L) :
    ∃ j : (L ⧸ M.comap L.subtype) →ₗ[R] E ⧸ M,
      Function.Injective j ∧ Function.Exact j (Submodule.factor h) ∧ Function.Surjective (Submodule.factor h) :=
  four_lattice_exact (R := R) (E := E) (M := M) (L := L) (h := h)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95
namespace Wedge
open Function
variable {R E H : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup H] [Module R H] {d : ℕ}
variable (A : E [⋀^Fin d]→ₗ[R] H)
theorem check_image_mono {M L : Submodule R E} (h : M ≤ L) : image A M ≤ image A L :=
  image_mono (R := R) (E := E) (H := H) (d := d) (A := A) (M := M) (L := L) (h := h)
theorem check_expansion (M : Submodule R E) (l : E) :
    image A (M ⊔ Submodule.span R {l}) = image A M ⊔ inserted A M l :=
  expansion (R := R) (E := E) (H := H) (d := d) (A := A) (M := M) (l := l)
theorem check_annihilate (M : Submodule R E) {l : E} (π : R) (hπ : π • l ∈ M)
    {z : H} (hz : z ∈ image A (M ⊔ Submodule.span R {l})) : π • z ∈ image A M :=
  annihilate (R := R) (E := E) (H := H) (d := d) (A := A) (M := M) (l := l) (π := π) (hπ := hπ) (z := z) (hz := hz)
theorem check_image_span {ι : Type*} (g : ι → E) :
    image A (Submodule.span R (Set.range g)) =
      Submodule.span R (Set.range fun v : Fin d → ι => A (g ∘ v)) :=
  image_span (R := R) (E := E) (H := H) (d := d) (A := A) (ι := ι) (g := g)
end Wedge
open Wedge KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_archive_wedge (d : ℕ) (z : ⋀[F]^d Ω[F⁄K]) :
    InLogLattice W 1 z ↔ z ∈ image (wedgeMap W d) (logarithmic (K := K) W) :=
  archive_wedge (K := K) (F := F) (W := W) (d := d) (z := z)
theorem check_dvr_wedge_expansion [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) (d : ℕ) :
    image (wedgeMap W d) (logarithmic (K := K) W) = image (wedgeMap W d) (ordinary W) ⊔
      inserted (wedgeMap W d) (ordinary W) (dlog (uniformizerUnit W π hπ)) :=
  dvr_wedge_expansion (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (d := d)
theorem check_dvr_wedge_killed [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) (d : ℕ)
    {z : ⋀[F]^d Ω[F⁄K]} (hz : InLogLattice W 1 z) :
    π • z ∈ image (wedgeMap W d) (ordinary W) :=
  dvr_wedge_killed (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (d := d) (z := z) (hz := hz)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95
open Wedge
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_comparable_in_line {E : Type*} [AddCommGroup E] [Module F E] [Module W E]
    [IsScalarTower W F E] (line : Module.finrank F E = 1) (x y : E) :
    (∃ a : W, a • x = y) ∨ (∃ a : W, a • y = x) :=
  comparable_in_line (F := F) (W := W) (E := E) (line := line) (x := x) (y := y)
theorem check_line_quotient_length [IsDiscreteValuationRing W] {E : Type*}
    [AddCommGroup E] [Module F E] [Module W E] [IsScalarTower W F E]
    (line : Module.finrank F E = 1) (L N : Submodule W E)
    (π : W) (hπ : Irreducible π) (hk : ∀ x ∈ L, π • x ∈ N) :
    Module.length W (L ⧸ N.comap L.subtype) ≤ 1 :=
  line_quotient_length (F := F) (W := W) (E := E) (line := line) (L := L) (N := N) (π := π) (hπ := hπ) (hk := hk)
theorem check_top_wedge_one_bit [IsDiscreteValuationRing W] [FiniteDimensional F Ω[F⁄K]]
    (d : ℕ) (topDegree : Module.finrank F Ω[F⁄K] = d) (π : W) (hπ : Irreducible π) :
    Module.length W (latticeQuotient (image (wedgeMap (K := K) W d) (logarithmic W))
      (image (wedgeMap (K := K) W d) (ordinary W))) ≤ 1 :=
  top_wedge_one_bit (K := K) (F := F) (W := W) (d := d) (topDegree := topDegree) (π := π) (hπ := hπ)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95
open Wedge KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_inLogLattice_single [FiniteDimensional F Ω[F⁄K]] (d : ℕ) (topDegree : Module.finrank F Ω[F⁄K] = d)
    (z : ⋀[F]^d Ω[F⁄K]) :
    InLogLattice W 1 z ↔ ∃ (u : Fin d → Fˣ) (a : W), z = a • wedgeMap (K := K) W d (dlog ∘ u) :=
  inLogLattice_single (K := K) (F := F) (W := W) (d := d) (topDegree := topDegree) (z := z)
theorem check_prime_to_residue_equality (p : ℕ) [CharP (IsLocalRing.ResidueField W) p] (hp : p.Prime)
    (ht : ∀ g : RelativeGamma (K := K) W, ∃ n : ℕ, ¬ p ∣ n ∧ n • g = 0) :
    logarithmic (K := K) W = ordinary W :=
  prime_to_residue_equality (K := K) (F := F) (W := W) (p := p) (hp := hp) (ht := ht)
theorem check_base_uniformizer_equality [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (c : K) (hc : (π : F) = algebraMap K F c) :
    logarithmic (K := K) W = ordinary W :=
  base_uniformizer_equality (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (c := c) (hc := hc)
theorem check_maximal_ideal_witness (x : W) (hx : x ∈ IsLocalRing.maximalIdeal W) :
    ∃ u : Wˣ, (u : W) = 1+x ∧ D K F (x:F) =
      (u : W) • dlog (K := K) (Units.map W.subtype.toMonoidHom u) :=
  maximal_ideal_witness (K := K) (F := F) (W := W) (x := x) (hx := hx)
namespace E1
open Wave17.M94.Surface
theorem check_square_anchor {L : Type} [Field L] [CharZero L] [Algebra Q₂ L] (P : Square L) (a : Q₂) :
    (∀ W : ValuationSubring L, (∀ b : Q₂, algebraMap Q₂ L b ∈ W ↔ ‖b‖ ≤ 1) →
      algebraMap Q₂ L a • topForm P ∈ image (wedgeMap (K := Q₂) W 2) (logarithmic (K := Q₂) W)) ↔
      ‖a‖^4 ≤ ‖(2:Q₂)‖^5 :=
  square_anchor (L := L) (P := P) (a := a)
theorem check_curve_anchor (m k : ℕ) :
    Wave16.M93.Native.logTest Wave17.M94.Isogeny.x Wave17.M94.Isogeny.y m (2^k)
      (NormedField.toAbsoluteValue Q₂) ↔ 7*m ≤ 8*k :=
  curve_anchor (m := m) (k := k)
theorem check_secant_prolongation {A : Type*} [CommRing A] (x h m r R Z : A)
    (P₁ : h^2 = x^3-x) (P₂ : (h+m*r)^2 = (x+r)^3-(x+r))
    (P₃ : (h+m*R+Z)^2 = (x+R)^3-(x+R)) :
    r * (Z^2 + 2*(h+m*R)*Z) = R*(R-r)*(r*(R+r+3*x-m^2)) :=
  secant_prolongation (A := A) (x := x) (h := h) (m := m) (r := r) (R := R) (Z := Z) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃)
theorem check_secant_partial {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra B A]
    (D : Derivation B A A) (x h m R Z : A)
    (hx : D x = 0) (hh : D h = 0) (hm : D m = 0)
    (dX : D (x+R) = 2*(h+m*R+Z)) (dY : D (h+m*R+Z) = 3*(x+R)^2-1) :
    D Z = 3*R^2 + (6*x-2*m^2)*R + 3*x^2-1-2*m*h-2*m*Z :=
  secant_partial (A := A) (B := B) (D := D) (x := x) (h := h) (m := m) (R := R) (Z := Z) (hx := hx) (hh := hh) (hm := hm) (dX := dX) (dY := dY)
end E1
end Wave17.M95
end

noncomputable section
namespace Wave17.M95.Frame
variable {A : Type*} [CommRing A]
theorem check_determinant (a₁ a₂ a₃ a₄ : A) :
    (jacobian a₁ a₂ a₃ a₄).det = 3*a₃^2 - 2*a₁*a₂*a₃ + a₁^2*a₄ :=
  determinant (A := A) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄)
theorem check_residue_determinant {k : Type*} [Field k] [CharP k 2] (φ : A →+* k)
    {a₁ a₂ a₃ a₄ : A} (h₁ : φ a₁ = 0) (h₃ : φ a₃ ≠ 0) :
    φ (jacobian a₁ a₂ a₃ a₄).det = (φ a₃)^2 ∧ φ (jacobian a₁ a₂ a₃ a₄).det ≠ 0 :=
  residue_determinant (A := A) (k := k) (φ := φ) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (h₁ := h₁) (h₃ := h₃)
theorem check_moving_differentials {B E : Type*} [CommRing B] [Algebra B A]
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
      a₄ • D r - a₃ • e :=
  moving_differentials (A := A) (B := B) (E := E) (D := D) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (r := r) (h := h) (m := m) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₆ := h₆) (point := point)
theorem check_loss_accounting {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {σ t : G} (hs : σ ≤ t) {n : ℕ} (τ : Fin n → G) (hτ : ∀ i, t ≤ τ i) :
    2 • σ + 2 • t - ∑ i, τ i ≤ 4 • t - n • t :=
  loss_accounting (G := G) (σ := σ) (t := t) (hs := hs) (n := n) (τ := τ) (hτ := hτ)
theorem check_stabilization_loss {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {σ t : G} (ht : 0 ≤ t) (hs : σ ≤ t) {n : ℕ} (hn : 4 ≤ n)
    (τ : Fin n → G) (hτ : ∀ i, t ≤ τ i) :
    2 • σ + 2 • t - ∑ i, τ i ≤ 4 • t - n • t ∧ 4 • t - n • t ≤ 0 :=
  stabilization_loss (G := G) (σ := σ) (t := t) (ht := ht) (hs := hs) (n := n) (hn := hn) (τ := τ) (hτ := hτ)
theorem check_ramp (d : ℕ) (hd : 2 ≤ d) (h6 : d ≤ 6) (t D : ℝ) :
    min (4*t) D - (d-2:ℝ)*t ≤ (6-d:ℝ)/4*D :=
  ramp (d := d) (hd := hd) (h6 := h6) (t := t) (D := D)
theorem check_defect_ramp (d : ℕ) (hd : 2 ≤ d) (h6 : d ≤ 6) (δ₂ δd : ℝ)
    (cover : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, δd ≤ min (4*t) (δ₂+ε) - (d-2:ℝ)*t) :
    δd ≤ (6-d:ℝ)/4*δ₂ :=
  defect_ramp (d := d) (hd := hd) (h6 := h6) (δ₂ := δ₂) (δd := δd) (cover := cover)
theorem check_sharp_values (α : ℕ → ℝ) (h₁ : α 1 = 7/8) (h₂ : α 2 = 5/4)
    (lower : ∀ d : ℕ, 3 ≤ d → d ≤ 6 → 2*(5/8:ℝ)+((d:ℝ)-2)*7/16 ≤ α d)
    (upper : ∀ d : ℕ, 3 ≤ d → d ≤ 6 → α d - (d:ℝ)/2 ≤ (6-(d:ℝ))/4*(α 2-1)) :
    (α 1-1/2=3/8 ∧ α 2-1=1/4 ∧ α 3-3/2=3/16 ∧ α 4-2=1/8 ∧
      α 5-5/2=1/16 ∧ α 6-3=0) ∧ α 5=41/16 ∧ 5/2<α 5 ∧ α 6=3 :=
  sharp_values (α := α) (h₁ := h₁) (h₂ := h₂) (lower := lower) (upper := upper)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
theorem check_ordered_ramp {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (n : ℕ) (hn : n ≤ 4) (t D : G) :
    4 • (min (4 • t) D - n • t) ≤ (4-n) • D :=
  ordered_ramp (G := G) (n := n) (hn := hn) (t := t) (D := D)
theorem check_two_point_wedge {A E H : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    [AddCommGroup H] [Module A H] (ω : E [⋀^Fin 2]→ₗ[A] H) (e dm dR : E) (r m R : A) :
    ω ![e+r • dm, e+r • dm+R • dm+m • dR] =
      R • ω ![e,dm] + m • ω ![e,dR] + (r*m) • ω ![dm,dR] :=
  two_point_wedge (A := A) (E := E) (H := H) (ω := ω) (e := e) (dm := dm) (dR := dR) (r := r) (m := m) (R := R)
variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
theorem check_residual_partial (D : Derivation K F F) (X Y r h m : F)
    (hr : D r = 0) (hh : D h = 0) (hm : D m = 0) :
    D (Y-h-m*(X-r)) = D Y - m*D X :=
  residual_partial (K := K) (F := F) (D := D) (X := X) (Y := Y) (r := r) (h := h) (m := m) (hr := hr) (hh := hh) (hm := hm)
theorem check_residual_gain (w : Valuation F Γ) (D : Derivation K F F) (X Y r h m : F)
    (hr : D r = 0) (hh : D h = 0) (hm : D m = 0)
    (dominates : w (m * D X) < w (D Y)) (t : Γ) (tpos : 0 < t)
    (depthY : w (D Y) = t^4) (residual_bound : w (Y-h-m*(X-r)) ≤ t^3) :
    t ≤ w (D (Y-h-m*(X-r)) / (Y-h-m*(X-r))) :=
  residual_gain (K := K) (F := F) (Γ := Γ) (w := w) (D := D) (X := X) (Y := Y) (r := r) (h := h) (m := m) (hr := hr) (hh := hh) (hm := hm) (dominates := dominates) (t := t) (tpos := tpos) (depthY := depthY) (residual_bound := residual_bound)
theorem check_tail_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Fin 2 ⊕ ι → Derivation K F F) (f : Fin 2 → F) (z : ι → F)
    (old : ∀ i j, D (.inr j) (f i) = 0) (off : ∀ i j, i ≠ j → D (.inr j) (z i) = 0) :
    (Matrix.of (fun i j : Fin 2 ⊕ ι => D j (Sum.elim f z i) / Sum.elim f z i)).det =
      (Matrix.of (fun i j : Fin 2 => D (.inl j) (f i) / f i)).det *
      ∏ i, D (.inr i) (z i) / z i :=
  tail_determinant (K := K) (F := F) (ι := ι) (D := D) (f := f) (z := z) (old := old) (off := off)
theorem check_tail_valuation_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Valuation F Γ)
    (D : Fin 2 ⊕ ι → Derivation K F F) (f : Fin 2 → F) (z : ι → F)
    (old : ∀ i j, D (.inr j) (f i) = 0) (off : ∀ i j, i ≠ j → D (.inr j) (z i) = 0)
    (a : Γ) (b : ι → Γ) (anchor : a ≤ w (Matrix.of (fun i j : Fin 2 => D (.inl j) (f i)/f i)).det)
    (tail : ∀ i, b i ≤ w (D (.inr i) (z i)/z i)) :
    a * ∏ i, b i ≤ w (Matrix.of (fun i j : Fin 2 ⊕ ι => D j (Sum.elim f z i)/Sum.elim f z i)).det :=
  tail_valuation_bound (K := K) (F := F) (Γ := Γ) (ι := ι) (w := w) (D := D) (f := f) (z := z) (old := old) (off := off) (a := a) (b := b) (anchor := anchor) (tail := tail)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) {d : ℕ}
theorem check_determinant_log (D : Fin d → Derivation K F F) (u : Fin d → Fˣ) :
    determinantCoordinate D (wedgeMap (K := K) W d (dlog ∘ u)) = (logJacobian D u).det :=
  determinant_log (K := K) (F := F) (W := W) (d := d) (D := D) (u := u)
theorem check_archive_determinant_test [FiniteDimensional F Ω[F⁄K]]
    (dim : Module.finrank F Ω[F⁄K] = d) (D : Fin d → Derivation K F F)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate D ω = 1) (a : F) :
    InLogLattice W 1 (a • ω) ↔ ∃ u : Fin d → Fˣ, W.valuation a ≤ W.valuation (logJacobian D u).det :=
  archive_determinant_test (K := K) (F := F) (W := W) (d := d) (dim := dim) (D := D) (ω := ω) (frame := frame) (a := a)
theorem check_row_gains (D : Fin d → Derivation K F F) (b : Fin d → F)
    (gain : ∀ i (u : Fˣ), ∃ r : W, (D i u)/(u:F) = b i * r) (u : Fin d → Fˣ) :
    ∃ r : W, (logJacobian D u).det = (∏ i, b i) * r :=
  row_gains (K := K) (F := F) (W := W) (d := d) (D := D) (b := b) (gain := gain) (u := u)
theorem check_all_witness_obstruction [FiniteDimensional F Ω[F⁄K]]
    (dim : Module.finrank F Ω[F⁄K] = d) (D : Fin d → Derivation K F F)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate D ω = 1) (b : Fin d → F)
    (gain : ∀ i (u : Fˣ), ∃ r : W, (D i u)/(u:F) = b i * r)
    (a : F) (bad : W.valuation (∏ i, b i) < W.valuation a) : ¬ InLogLattice W 1 (a • ω) :=
  all_witness_obstruction (K := K) (F := F) (W := W) (d := d) (dim := dim) (D := D) (ω := ω) (frame := frame) (b := b) (gain := gain) (a := a) (bad := bad)
namespace E1
theorem check_gain_sum (n : ℕ) :
    (5/8:ℚ) + 5/8 + ∑ _ : Fin n, (7/16:ℚ) = (20 + 7*(n:ℚ))/16 :=
  gain_sum (n := n)
theorem check_optimized_excess (d : ℕ) (h₂ : 2 ≤ d) (h₆ : d ≤ 6) :
    IsGreatest {z : ℝ | ∃ t : ℝ, 0 ≤ t ∧ z = min (4*t) (1/4) - ((d:ℝ)-2)*t}
      ((6-(d:ℝ))/16) :=
  optimized_excess (d := d) (h₂ := h₂) (h₆ := h₆)
theorem check_integral_fivefold_resolution :
    (∀ k : ℤ, 41 ≤ 16*k ↔ 5 ≤ 2*k) ∧
    (¬ (2*41 ≤ 16*(5:ℤ))) ∧ (2*5 ≤ 2*(5:ℤ)) :=
  integral_fivefold_resolution
end E1
end Wave17.M95
end

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal NNReal TensorProduct
universe u v
variable (S T : System.{u,v})
theorem check_J_eq_sInf (q : ℝ) : J S q = sInf {a | ∃ v : S.V, S.ev v = 1 ∧ mass S q v = a} :=
  J_eq_sInf (S := S) (q := q)
theorem check_mass_smul (q : ℝ) (hq : 0 ≤ q) (a : ℂ) (v : S.V) :
    mass S q (a • v) = ‖a‖ₑ ^ q * mass S q v :=
  mass_smul (S := S) (q := q) (hq := hq) (a := a) (v := v)
theorem check_one_factor (q : ℝ) (hq : 0 < q) (v : S.V) :
    J S q * ‖S.ev v‖ₑ ^ q ≤ mass S q v :=
  one_factor (S := S) (q := q) (hq := hq) (v := v)
theorem check_slice_commute {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (f : U →ₗ[ℂ] ℂ) (g : V →ₗ[ℂ] ℂ) (v : U ⊗[ℂ] V) :
    g (slice f v) = f (contract g v) :=
  slice_commute (U := U) (V := V) (f := f) (g := g) (v := v)
theorem check_pure_mass (q : ℝ) (hq : 0 ≤ q) [SFinite T.μ] (x : S.V) (y : T.V) :
    mass (prod S T) q (x ⊗ₜ[ℂ] y) = mass S q x * mass T q y :=
  pure_mass (S := S) (T := T) (q := q) (hq := hq) (x := x) (y := y)
theorem check_mixed_step (q : ℝ) (hq : 0 < q) [SFinite T.μ] (c : ℝ≥0∞)
    (left : ∀ w, c * ‖S.ev w‖ₑ ^ q ≤ mass S q w) (v : (prod S T).V) :
    (c * J T q) * ‖(prod S T).ev v‖ₑ ^ q ≤ mass (prod S T) q v :=
  mixed_step (S := S) (T := T) (q := q) (hq := hq) (c := c) (left := left) (v := v)
theorem check_pure_eval (x : S.V) (n : ℕ) : (power S n).ev (purePower S x n) = (S.ev x)^(n+1) :=
  pure_eval (S := S) (x := x) (n := n)
theorem check_pure_power_mass (q : ℝ) (hq : 0 ≤ q) [SFinite S.μ] (x : S.V) (n : ℕ) :
    mass (power S n) q (purePower S x n) = (mass S q x)^(n+1) :=
  pure_power_mass (S := S) (q := q) (hq := hq) (x := x) (n := n)
theorem check_mixed_power (q : ℝ) (hq : 0 < q) [SFinite S.μ] (n : ℕ) (v : (power S n).V) :
    (J S q)^(n+1) * ‖(power S n).ev v‖ₑ ^ q ≤ mass (power S n) q v :=
  mixed_power (S := S) (q := q) (hq := hq) (n := n) (v := v)
theorem check_tensorization (q : ℝ) (hq : 0 < q) [SFinite S.μ] (n : ℕ) :
    J (power S n) q = (J S q)^(n+1) :=
  tensorization (S := S) (q := q) (hq := hq) (n := n)
end Wave17.M95.Arch
end

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal ComplexConjugate TensorProduct
universe u v
variable {S T : System.{u,v}}
variable (C : RealForm S)
theorem check_mass_conjugate (q : ℝ) (v : S.V) : mass S q (C.conjV v) = mass S q v :=
  mass_conjugate (S := S) (C := C) (q := q) (v := v)
theorem check_add_mass (q : ℝ) (hq : 0 < q) (v w : S.V) :
    mass S q (v+w) ≤ (2:ℝ≥0∞)^(max (q-1) 0) * (mass S q v + mass S q w) :=
  add_mass (S := S) (q := q) (hq := hq) (v := v) (w := w)
theorem check_symmetrized_mass (q : ℝ) (hq : 0 < q) (v : S.V) :
    mass S q ((2:ℂ)⁻¹ • (v + C.conjV v)) ≤ (2:ℝ≥0∞)^(max (1-q) 0) * mass S q v :=
  symmetrized_mass (S := S) (C := C) (q := q) (hq := hq) (v := v)
theorem check_real_bounds (q : ℝ) (hq : 0 < q) :
    J S q ≤ realJ C q ∧ realJ C q ≤ (2:ℝ≥0∞)^(max (1-q) 0) * J S q :=
  real_bounds (S := S) (C := C) (q := q) (hq := hq)
theorem check_real_power_bounds [SFinite S.μ] (q : ℝ) (hq : 0 < q) (n : ℕ) :
    (J S q)^(n+1) ≤ realJ (C.power n) q ∧
    realJ (C.power n) q ≤ (2:ℝ≥0∞)^(max (1-q) 0) * (J S q)^(n+1) :=
  real_power_bounds (S := S) (C := C) (q := q) (hq := hq) (n := n)
theorem check_real_power_eq [SFinite S.μ] (q : ℝ) (hq : 1 ≤ q) (n : ℕ) :
    realJ (C.power n) q = (J S q)^(n+1) :=
  real_power_eq (S := S) (C := C) (q := q) (hq := hq) (n := n)
end Wave17.M95.Arch
end

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal ComplexConjugate
universe u v
variable {S : System.{u,v}} (C : RealForm S)
theorem check_pluriform_real_bound [SFinite S.μ] (m n : ℕ) (hm : 3 ≤ m) :
    (J S (2/(m:ℝ)))^(n+1) ≤ realJ (C.power n) (2/(m:ℝ)) ∧
    realJ (C.power n) (2/(m:ℝ)) ≤ (2:ℝ≥0∞)^(1-2/(m:ℝ))*(J S (2/(m:ℝ)))^(n+1) :=
  pluriform_real_bound (S := S) (C := C) (m := m) (n := n) (hm := hm)
theorem check_asymmetric_mass (q : ℝ) (x : ℂ × ℂ) : mass asymmetric q x = ‖x.1‖ₑ^q :=
  asymmetric_mass (q := q) (x := x)
theorem check_asymmetric_complex (q : ℝ) (hq : 0 < q) : J asymmetric q = 0 :=
  asymmetric_complex (q := q) (hq := hq)
theorem check_asymmetric_real_two :
    (⨅ v : {v : ℂ × ℂ // asymmetric.ev v = 1 ∧ v.2 = conj v.1}, mass asymmetric (2:ℝ) v.val) = 1 :=
  asymmetric_real_two
end Wave17.M95.Arch
end

noncomputable section
namespace Wave17.M95.Node
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve (PlaneRing IsDualising jacobianWith)
open MvPolynomial
variable {A : Type} [CommRing A]
theorem check_plane_dualising (P : Poly A) :
    ∃ δ : Derivation A (PlaneRing P) (PlaneRing P), IsDualising δ ∧
      ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (hamiltonian P p) :=
  plane_dualising (A := A) (P := P)
theorem check_split_derivation (a : A) :
    ∃ δ : Derivation A (Ring a) (Ring a), IsDualising δ ∧
    δ (coord a 0) = coord a 0 ∧ δ (coord a 1) = -coord a 1 ∧
    LinearMap.range δ.liftKaehlerDifferential = jacIdeal a :=
  split_derivation (A := A) (a := a)
theorem check_coord_zero (a : A) (i : Fin 2) : Ideal.Quotient.mk (jacIdeal a) (coord a i) = 0 :=
  coord_zero (A := A) (a := a) (i := i)
theorem check_coord_product (a : A) : coord a 0 * coord a 1 = algebraMap A (Ring a) a :=
  coord_product (A := A) (a := a)
theorem check_coker_constant (a : A) : baseMap a a = 0 :=
  coker_constant (A := A) (a := a)
theorem check_base_surjective (a : A) : Function.Surjective (baseMap a) :=
  base_surjective (A := A) (a := a)
theorem check_split_length (π : A) [IsDomain A] [IsDiscreteValuationRing A] (hu : Irreducible π) (m : ℕ) :
    Module.length (Ring (π^m)) (Coker (π^m)) = m ∧ Module.length A (Coker (π^m)) = m :=
  split_length (A := A) (π := π) (hu := hu) (m := m)
end Wave17.M95.Node
end

noncomputable section
namespace Wave17.M95.Node
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting (NodeRing IsNode IsThick Node nodeSum)
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve (IsDualising)
variable {A : Type} [CommRing A]
theorem check_isNode_at_origin (a : A) (y : Spec (.of (NodeRing a)))
    (hy : ∀ i, coord a i ∈ y.asIdeal) :
    IsNode (Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing a)))) y a :=
  isNode_at_origin (A := A) (a := a) (y := y) (hy := hy)
theorem check_geometric_node (P : Ideal A) [P.IsPrime] (π : A) (hπ : π ∈ P) (prim : π ∉ P^2)
    (m : ℕ) (hm : 0 < m) :
    ∃ q : Node (Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing (π^m))))) P,
      q.1.2 = m :=
  geometric_node (A := A) (P := P) (π := π) (hπ := hπ) (prim := prim) (m := m) (hm := hm)
theorem check_dvr_geometric_node [IsDomain A] [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)
    (m : ℕ) (hm : 0 < m) :
    ∃ q : Node (Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing (π^m))))) (IsLocalRing.maximalIdeal A),
      q.1.2 = m :=
  dvr_geometric_node (A := A) (π := π) (hπ := hπ) (m := m) (hm := hm)
theorem check_dualising_cokernel_length [IsDomain A] [IsDiscreteValuationRing A]
    (π : A) (hπ : Irreducible π) (m : ℕ) :
    ∃ δ : Derivation A (NodeRing (π^m)) (NodeRing (π^m)), IsDualising δ ∧
      δ (coord (π^m) 0) = coord (π^m) 0 ∧ δ (coord (π^m) 1) = -coord (π^m) 1 ∧
      Module.length (NodeRing (π^m)) ((NodeRing (π^m)) ⧸ LinearMap.range δ.liftKaehlerDifferential) = m :=
  dualising_cokernel_length (A := A) (π := π) (hπ := hπ) (m := m)
theorem check_nodeSum_summand {E : Type} [Field E] [NumberField E]
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (π : 𝓞 E) (hπ : π ∈ P.asIdeal)
    (prim : π ∉ P.asIdeal ^ 2) (m : ℕ) (hm : 0 < m) :
    ∃ q : Node (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 E) (NodeRing (π^m))))) P.asIdeal,
      q.1.2 = m ∧ (q.1.2:ℝ) * Real.log (Ideal.absNorm P.asIdeal) = m * Real.log (Ideal.absNorm P.asIdeal) :=
  nodeSum_summand (E := E) (P := P) (π := π) (hπ := hπ) (prim := prim) (m := m) (hm := hm)
end Wave17.M95.Node
end

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory Set Cardinal
open scoped ENNReal Classical
theorem check_arbitrary_measure_counterexample :
    ∃ μ : Measure ℝ, J (power (atomSystem μ) 1) 1 ≠ (J (atomSystem μ) 1)^2 :=
  arbitrary_measure_counterexample
end Wave17.M95.Arch
end

noncomputable section
namespace Wave17.M95.Frame
open scoped BigOperators
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem check_minor_bound (w : Valuation F Γ) (g : ι → Fin 2 → F) (h : κ → Fin 2 → F)
    {u v : Fin 2 → F} {a b t : Γ} (hu : expansionBound w g u a) (hv : expansionBound w h v b)
    (bound : ∀ i j, w (bracket (g i) (h j)) ≤ t) : w (bracket u v) ≤ a*b*t :=
  minor_bound (F := F) (Γ := Γ) (ι := ι) (κ := κ) (w := w) (g := g) (h := h) (u := u) (v := v) (a := a) (b := b) (t := t) (hu := hu) (hv := hv) (bound := bound)
theorem check_inverse_coordinates (W : ValuationSubring F) (J : Matrix (Fin 3) (Fin 3) W)
    (unit : IsUnit J.det) (β z : Fin 3 → Fin 2 → F)
    (jac : ∀ i, β i = ∑ j, (J i j : F) • z j) :
    ∀ i, expansionBound W.valuation β (z i) 1 :=
  inverse_coordinates (F := F) (W := W) (J := J) (unit := unit) (β := β) (z := z) (jac := jac)
theorem check_distinct_minor_bound (w : Valuation F Γ) (g : ι → Fin 2 → F) (β : Fin 3 → Fin 2 → F)
    (b₀ b₁ b₂ m : Γ) (h₀ : b₀ ≤ b₁) (h₁ : b₁ ≤ b₂)
    (bounds : ∀ i, expansionBound w g (β i) (![b₀,b₁,b₂] i))
    (minor : ∀ i j, w (bracket (g i) (g j)) ≤ m)
    {u v : Fin 2 → F} (hu : expansionBound w β u 1) (hv : expansionBound w β v 1) :
    w (bracket u v) ≤ b₁*b₂*m :=
  distinct_minor_bound (F := F) (Γ := Γ) (ι := ι) (w := w) (g := g) (β := β) (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) (m := m) (h₀ := h₀) (h₁ := h₁) (bounds := bounds) (minor := minor) (u := u) (v := v) (hu := hu) (hv := hv)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable {ι : Type*} [Fintype ι] {g : ι → Fin 2 → F}
variable {w : Valuation F Γ} {s t : Γ}
theorem check_moving_coefficient_weights (W : ValuationSubring F) (a₁ a₂ a₃ a₄ : W) (r h m : F)
    (s t : W.ValueGroup) (hs : 1 ≤ s) (hst : s ≤ t)
    (wr : W.valuation r ≤ s^2) (wh : W.valuation h ≤ s^3) (wm : W.valuation m ≤ t) :
    W.valuation (b₁ (a₁:F) m) ≤ t ∧ W.valuation (b₂ (a₁:F) a₂ r m) ≤ t^2 ∧
    W.valuation (b₃ (a₁:F) a₃ r h) ≤ s^3 ∧ W.valuation (b₄ (a₁:F) a₂ a₃ a₄ r h m) ≤ s^3*t :=
  moving_coefficient_weights (F := F) (W := W) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (r := r) (h := h) (m := m) (s := s) (t := t) (hs := hs) (hst := hst) (wr := wr) (wh := wh) (wm := wm)
theorem check_beta_coefficients (w : Valuation F Γ) (s t : Γ) (hs : 1 ≤ s) (hst : s ≤ t)
    (g : ι → Fin 2 → F) (r h m : F) (dr₁ dr₂ dr₃ dr₄ : Fin 2 → F)
    (wr : w r ≤ s^2) (wh : w h ≤ s^3) (wm : w m ≤ t)
    (b1 : expansionBound w g dr₁ t) (b2 : expansionBound w g dr₂ (t^2))
    (b3 : expansionBound w g dr₃ (s^3)) (b4 : expansionBound w g dr₄ (s^3*t)) :
    expansionBound w g (dr₂ + m • dr₁) (t^2) ∧
    expansionBound w g (dr₄ - (2*r) • dr₂ + m • dr₃ + (h-2*r*m) • dr₁) (s^2*t^2) ∧
    expansionBound w g ((-r) • dr₄ + r^2 • dr₂ + (h-r*m) • dr₃ + (-r*h+r^2*m) • dr₁) (s^4*t^2) :=
  beta_coefficients (F := F) (Γ := Γ) (ι := ι) (w := w) (s := s) (t := t) (hs := hs) (hst := hst) (g := g) (r := r) (h := h) (m := m) (dr₁ := dr₁) (dr₂ := dr₂) (dr₃ := dr₃) (dr₄ := dr₄) (wr := wr) (wh := wh) (wm := wm) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F) {d : ℕ}
theorem check_tensor_determinant_test (D : Fin d → Derivation K F F) (m : ℕ) (a : F) :
    a ∈ tensorLattice W D m ↔ ∃ u : Fin d → Fˣ, W.valuation a ≤ W.valuation (logJacobian D u).det ^ m :=
  tensor_determinant_test (K := K) (F := F) (W := W) (d := d) (D := D) (m := m) (a := a)
theorem check_tensor_one_archive [FiniteDimensional F Ω[F⁄K]] (dimension : Module.finrank F Ω[F⁄K] = d)
    (D : Fin d → Derivation K F F) (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate D ω=1) (a : F) :
    a ∈ tensorLattice W D 1 ↔ InLogLattice W 1 (a • ω) :=
  tensor_one_archive (K := K) (F := F) (W := W) (d := d) (dimension := dimension) (D := D) (ω := ω) (frame := frame) (a := a)
theorem check_dyadic_tensor_threshold {L : Type} [Field L] [Algebra E1.Q₂ L]
    (d n e : ℕ) (en : e ≠ 0) (D : Fin d → Derivation E1.Q₂ L L)
    (places : Set (ValuationSubring L)) (small : ∀ W ∈ places, W.valuation 2 < 1)
    (cover : ∀ W ∈ places, ∃ u, W.valuation 2 ^ n ≤ W.valuation (logJacobian D u).det ^ e)
    (divisor : ∃ W ∈ places, ∀ u, W.valuation (logJacobian D u).det ^ e ≤ W.valuation 2 ^ n)
    (m k : ℕ) : (∀ W ∈ places, (2:L)^k ∈ tensorLattice W D m) ↔ n*m ≤ e*k :=
  dyadic_tensor_threshold (L := L) (d := d) (n := n) (e := e) (en := en) (D := D) (places := places) (small := small) (cover := cover) (divisor := divisor) (m := m) (k := k)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (D : Fin 2 → Derivation K F F)
theorem check_anchor_minor (W : ValuationSubring F) [CharP (IsLocalRing.ResidueField W) 2]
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
    ∃ i j, 1 ≤ (s^2*t^2)*W.valuation (bracket (logColumn D (f i)) (logColumn D (f j))) :=
  anchor_minor (K := K) (F := F) (D := D) (W := W) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (r := r) (h := h) (m := m) (R := R) (constant := constant) (red₁ := red₁) (red₃ := red₃) (point := point) (s := s) (t := t) (hs := hs) (hst := hst) (wr := wr) (wh := wh) (wm := wm) (wR := wR) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (v₄ := v₄) (diagonal := diagonal)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
theorem check_raw_coordinates (D : Derivation K F F) (v : Kˣ) (f : F) :
    D (algebraMap K F (v:K)*f) / (algebraMap K F (v:K)*f) = D f/f :=
  raw_coordinates (K := K) (F := F) (D := D) (v := v) (f := f)
theorem check_full_good_minor {n : ℕ} (hn : 4 ≤ n) (w : Valuation F Γ)
    (D : Fin 2 ⊕ Fin n → Derivation K F F) (f : Fin 2 → F) (z : Fin n → F)
    (old : ∀ i j, D (.inr j) (f i)=0)
    (off : ∀ i j, i ≠ j → D (.inr j) (z i)=0)
    (s t : Γ) (hs : 1 ≤ s) (hst : s ≤ t)
    (anchor : 1 ≤ s^2*t^2*w (Matrix.of (fun i j : Fin 2 => D (.inl j) (f i)/f i)).det)
    (tail : ∀ i, t ≤ w (D (.inr i) (z i)/z i)) :
    1 ≤ w (Matrix.of (fun i j : Fin 2 ⊕ Fin n => D j (Sum.elim f z i)/Sum.elim f z i)).det :=
  full_good_minor (K := K) (F := F) (Γ := Γ) (n := n) (hn := hn) (w := w) (D := D) (f := f) (z := z) (old := old) (off := off) (s := s) (t := t) (hs := hs) (hst := hst) (anchor := anchor) (tail := tail)
theorem check_scale_full_minor {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Valuation F Γ)
    (D : ι → Derivation K F F) (a : F) (f : ι → F) :
    w (Matrix.of (fun i j => ((a • D j) (f i))/f i)).det =
      w a ^ Fintype.card ι * w (Matrix.of (fun i j => D j (f i)/f i)).det :=
  scale_full_minor (K := K) (F := F) (Γ := Γ) (ι := ι) (w := w) (D := D) (a := a) (f := f)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Node
open BogomolovMiyaokaYau.Arithmetic.SmoothCurve (IsDualising)
theorem check_length_at_support {R : Type*} [CommRing R] (I P : Ideal R) [P.IsPrime]
    (units : ∀ x ∉ P, IsUnit (Ideal.Quotient.mk I x)) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) =
      Module.length R (R ⧸ I) :=
  length_at_support (R := R) (I := I) (P := P) (units := units)
theorem check_closed_stalk_length {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (π : A) (hπ : Irreducible π) (m : ℕ) (hm : 0 < m) :
    ∃ (δ : Derivation A (Ring (π^m)) (Ring (π^m))) (P : Ideal (Ring (π^m))) (hP : P.IsMaximal),
      letI : P.IsPrime := hP.isPrime
      IsDualising δ ∧ (∀ i, coord (π^m) i ∈ P) ∧ algebraMap A (Ring (π^m)) π ∈ P ∧
      stalkLength (LinearMap.range δ.liftKaehlerDifferential) P = m :=
  closed_stalk_length (A := A) (π := π) (hπ := hπ) (m := m) (hm := hm)
theorem check_component_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (W : ValuationSubring F) [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (p : K) (hp : (π:F)=algebraMap K F p) (u v : Fˣ) (m : ℕ)
    (chart : (u:F)*(v:F)=(π:F)^m) :
    logarithmic (K:=K) W = ordinary W ∧
    dlog (K:=K) u + dlog (K:=K) v = 0 ∧
    Module.length W (LogQuot (K:=K) W) = 0 :=
  component_comparison (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (p := p) (hp := hp) (u := u) (v := v) (m := m) (chart := chart)
end Wave17.M95.Node
end

noncomputable section
namespace Wave17.M95.E1
open Polynomial Wave16.M93.ValuedChart Wave17.M94.Surface
open scoped Polynomial IntermediateField
variable {K F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
theorem check_no_square_approximation (w : Valuation F Γ) (T : Derivation K F F) (S : Subfield F) (P : F)
    (base : ∀ x ∈ S, w (T x) ≤ w x) (mem : P ∈ S) (unit : 0 < w P)
    (deriv : w (T P) = w P) (two : w 2 < 1) (a : F) (ha : a ∈ S) :
    ¬ w (P-a^2) < w P :=
  no_square_approximation (K := K) (F := F) (Γ := Γ) (w := w) (T := T) (S := S) (P := P) (base := base) (mem := mem) (unit := unit) (deriv := deriv) (two := two) (a := a) (ha := ha)
theorem check_secant_orthogonal (w : Valuation F Γ) (T : Derivation K F F) (S : Subfield F)
    (P c z : F) (base : ∀ x ∈ S, w (T x) ≤ w x) (mem : P ∈ S)
    (rhs : z^2+c*z=P) (weight : w (z^2)=w P) (small : w (c*z)<w P)
    (deriv : w (T P)=w P) (two : w 2<1) (a b : S) :
    w ((a:F)+b*z) = max (w a) (w (b:F)*w z) :=
  secant_orthogonal (K := K) (F := F) (Γ := Γ) (w := w) (T := T) (S := S) (P := P) (c := c) (z := z) (base := base) (mem := mem) (rhs := rhs) (weight := weight) (small := small) (deriv := deriv) (two := two) (a := a) (b := b)
theorem check_quadratic_row_gain (w : Valuation F Γ) (D : Derivation K F F) (S : Subfield F)
    (A B : S) (z : F) (rel : z^2+(A:F)*z+(B:F)=0) (rate : Γ)
    (base : ∀ x ∈ S, bounded w D rate x) (new : bounded w D rate z)
    (orthogonal : ∀ a b : S, w ((a:F)+b*z) = max (w a) (w (b:F)*w z)) :
    ∀ f ∈ (S⟮z⟯).toSubfield, bounded w D rate f :=
  quadratic_row_gain (K := K) (F := F) (Γ := Γ) (w := w) (D := D) (S := S) (A := A) (B := B) (z := z) (rel := rel) (rate := rate) (base := base) (new := new) (orthogonal := orthogonal)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.ValuedChart Wave17.M94.Surface Polynomial
open scoped IntermediateField Polynomial
variable {K F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
theorem check_gauss_secant_cubic (w : Valuation F Γ) (v : AbsoluteValue K ℝ) (U : F) (H : gaussAt w v U)
    (r b : K) (hb : w (algebraMap K F b) ≤ 1) (two : w 2 < 1)
    (T : Derivation K F F) (dU : T U=1) :
    let P := (algebraMap K F r)^3 * (U*(U-1)*(U-algebraMap K F b))
    w P = w (algebraMap K F r)^3 ∧ w (T P) = w P :=
  gauss_secant_cubic (K := K) (F := F) (Γ := Γ) (w := w) (v := v) (U := U) (H := H) (r := r) (b := b) (hb := hb) (two := two) (T := T) (dU := dU)
theorem check_prolong_secant (v : AbsoluteValue K ℝ) (na : IsNonarchimedean v) (U z c : F)
    (tr : Transcendental K U) (T : Derivation K F F) (dU : T U=1)
    (r b : K) (vb : v b ≤ 1) (two : v 2 < 1)
    (rel : z^2+c*z=(algebraMap K F r)^3*(U*(U-1)*(U-algebraMap K F b)))
    (small : ∀ W : ValuationSubring F, gaussAt W.valuation v U → W.valuation c^2 < W.valuation (algebraMap K F r)^3) :
    ∃ W : ValuationSubring F, gaussAt W.valuation v U ∧
      W.valuation z^2 = W.valuation (algebraMap K F r)^3 ∧
      ∀ a b : K⟮U⟯, W.valuation ((a:F)+b*z) = max (W.valuation a) (W.valuation (b:F)*W.valuation z) :=
  prolong_secant (K := K) (F := F) (v := v) (na := na) (U := U) (z := z) (c := c) (tr := tr) (T := T) (dU := dU) (r := r) (b := b) (vb := vb) (two := two) (rel := rel) (small := small)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.Frame
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (w : Valuation F Γ)
theorem check_infinity_depth (a₁ a₂ a₃ a₄ a₆ x y : F)
    (a1 : w a₁ ≤ 1) (a2 : w a₂ ≤ 1) (a3 : w a₃ ≤ 1) (a4 : w a₄ ≤ 1) (a6 : w a₆ ≤ 1)
    (curve : y^2+(a₁*x+a₃)*y=x^3+(a₂*x^2+a₄*x+a₆)) (infty : 1 < w x) :
    let t := w y / w x
    1 < t ∧ w x = t^2 ∧ w y = t^3 :=
  infinity_depth (F := F) (Γ := Γ) (w := w) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (x := x) (y := y) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a6 := a6) (curve := curve) (infty := infty)
theorem check_infinity_partials (a₁ a₂ a₃ a₄ x y : F) (t : Γ) (ht : 1 < t)
    (a1 : w a₁ ≤ 1) (a2 : w a₂ ≤ 1) (a3 : w a₃ ≤ 1) (a4 : w a₄ ≤ 1)
    (two : w 2 < 1) (vx : w x=t^2) (vy : w y=t^3) :
    w (2*y+a₁*x+a₃) < t^3 ∧ w (3*x^2+2*a₂*x+a₄-a₁*y) = t^4 :=
  infinity_partials (F := F) (Γ := Γ) (w := w) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (x := x) (y := y) (t := t) (ht := ht) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (two := two) (vx := vx) (vy := vy)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95
open scoped TensorProduct
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_relative_index_kills (π : W) (hπ : Irreducible π) (e : ℕ) (c : Kˣ) (u : Wˣ)
    (ram : algebraMap K F (c:K) = (u:W)*(π:F)^e) :
    e • logClass (K:=K) W (uniformizerUnit W π hπ) = 0 :=
  relative_index_kills (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (e := e) (c := c) (u := u) (ram := ram)
theorem check_tame_vertical_dvr [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (e : ℕ) (tame : IsUnit (e:W)) (c : Kˣ) (u : Wˣ)
    (ram : algebraMap K F (c:K) = (u:W)*(π:F)^e) :
    logarithmic (K:=K) W = ordinary W :=
  tame_vertical_dvr (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (e := e) (tame := tame) (c := c) (u := u) (ram := ram)
theorem check_unit_torsion_tensor_image (g : RelativeGamma (K:=K) W)
    (n : ℕ) (a : W) (hn : n • g = 0) (unit : IsUnit (n:W)) :
    valueSurjection (K:=K) W (a ⊗ₜ[ℤ] g) = 0 :=
  unit_torsion_tensor_image (K := K) (F := F) (W := W) (g := g) (n := n) (a := a) (hn := hn) (unit := unit)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95.Arch
open MeasureTheory
open scoped ENNReal TensorProduct
universe u v
variable (S : System.{u,v})
theorem check_iterated_mixed (q : ℝ) (hq : 0 < q) (n : ℕ) (v : (power S n).V) :
    J S q ^ (n+1) * ‖(power S n).ev v‖ₑ^q ≤ iteratedMass S q n v :=
  iterated_mixed (S := S) (q := q) (hq := hq) (n := n) (v := v)
theorem check_iterated_mass_smul (q : ℝ) (hq : 0 ≤ q) (a : ℂ) (n : ℕ) (v : (power S n).V) :
    iteratedMass S q n (a • v) = ‖a‖ₑ^q * iteratedMass S q n v :=
  iterated_mass_smul (S := S) (q := q) (hq := hq) (a := a) (n := n) (v := v)
theorem check_iterated_pure (q : ℝ) (hq : 0 ≤ q) (n : ℕ) (v : S.V) :
    iteratedMass S q n (purePower S v n) = (mass S q v)^(n+1) :=
  iterated_pure (S := S) (q := q) (hq := hq) (n := n) (v := v)
theorem check_iterated_tensorization (q : ℝ) (hq : 0 < q) (n : ℕ) :
    (⨅ v : {v : (power S n).V // (power S n).ev v=1}, iteratedMass S q n v) = (J S q)^(n+1) :=
  iterated_tensorization (S := S) (q := q) (hq := hq) (n := n)
theorem check_iterated_eq_product [SFinite S.μ] (q : ℝ) (n : ℕ) (v : (power S n).V) :
    iteratedMass S q n v = mass (power S n) q v :=
  iterated_eq_product (S := S) (q := q) (n := n) (v := v)
end Wave17.M95.Arch
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}
variable (P : ProductChart K F (Fin 2 ⊕ Fin n)) (W : ValuationSubring F)
theorem check_pole_chart_budget [CharP (IsLocalRing.ResidueField W) 2]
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
        (depth P W (.inl 0))^2 * (depth P W (.inl 1))^2 * W.valuation (Matrix.of (fun i j : (Fin 2 ⊕ Fin n) => P.D j (f i) / (f i:F))).det :=
  pole_chart_budget (K := K) (F := F) (n := n) (P := P) (W := W) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (poles := poles) (order₁ := order₁) (order₂ := order₂) (distinct := distinct) (slope := slope)
theorem check_pole_chart_cover (hn : 4 ≤ n) [CharP (IsLocalRing.ResidueField W) 2]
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
      1 ≤ W.valuation (Matrix.of (fun i j : (Fin 2 ⊕ Fin n) => P.D j (f i) / (f i:F))).det :=
  pole_chart_cover (K := K) (F := F) (n := n) (P := P) (W := W) (hn := hn) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (poles := poles) (order₁ := order₁) (order₂ := order₂) (distinct := distinct) (slope := slope)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
variable {A : Type*} [CommRing A]
theorem check_moving_covariance (a₁ a₂ a₃ a₄ u q l c r h m R X Y : A) :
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
    (u^3*Y+u^2*l*X+c)-h₀-m₀*((u^2*X+q)-r₀)=u^3*(Y-h-m*(X-r)) :=
  moving_covariance (A := A) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (u := u) (q := q) (l := l) (c := c) (r := r) (h := h) (m := m) (R := R) (X := X) (Y := Y)
theorem check_psiThree_derivative {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a₁ a₂ a₃ a₄ a₆ x y : F)
    (constant : D a₁=0 ∧ D a₂=0 ∧ D a₃=0 ∧ D a₄=0 ∧ D a₆=0)
    (eq : y^2+(a₁*x+a₃)*y=x^3+(a₂*x^2+a₄*x+a₆)) (dx : D x=2*y+a₁*x+a₃) :
    D (psiThree a₁ a₂ a₃ a₄ a₆ x)=3*(2*y+a₁*x+a₃)^3 :=
  psiThree_derivative (K := K) (F := F) (D := D) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (x := x) (y := y) (constant := constant) (eq := eq) (dx := dx)
theorem check_psiThree_covariance (a₁ a₂ a₃ a₄ a₆ u q l c x : A) :
    let A₁ := u*a₁-2*l
    let A₂ := u^2*a₂-3*q+A₁*l+l^2
    let A₃ := u^3*a₃-A₁*q-2*c
    let A₄ := u^4*a₄-2*q*A₂-3*q^2+l*A₃+(c+q*l)*A₁+2*l*c
    let A₆ := u^6*a₆-q*A₄-q^2*A₂-q^3+c*A₃+q*c*A₁+c^2
    psiThree A₁ A₂ A₃ A₄ A₆ (u^2*x+q)=u^8*psiThree a₁ a₂ a₃ a₄ a₆ x :=
  psiThree_covariance (A := A) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (u := u) (q := q) (l := l) (c := c) (x := x)
theorem check_affine_witness {K F : Type} [Field K] [Field F] [Algebra K F]
    (W : ValuationSubring F) [CharP (IsLocalRing.ResidueField W) 2] (D : Derivation K F F)
    (a₁ a₂ a₃ a₄ a₆ x y : W) (red₁ : IsLocalRing.residue W a₁=0)
    (red₃ : IsLocalRing.residue W a₃≠0)
    (constant : D (a₁:F)=0 ∧ D (a₂:F)=0 ∧ D (a₃:F)=0 ∧ D (a₄:F)=0 ∧ D (a₆:F)=0)
    (eq : (y:F)^2+(a₁*x+a₃)*(y:F)=(x:F)^3+((a₂:F)*(x:F)^2+a₄*x+a₆))
    (dx : D (x:F)=2*(y:F)+a₁*x+a₃) :
    let f : F := psiThree (a₁:F) a₂ a₃ a₄ a₆ x
    f ≠ 0 ∧ 1 ≤ W.valuation (D f / f) :=
  affine_witness (K := K) (F := F) (W := W) (D := D) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (x := x) (y := y) (red₁ := red₁) (red₃ := red₃) (constant := constant) (eq := eq) (dx := dx)
end Wave17.M95.Frame
namespace Wave17.M95
open LangSilvermanConjecture.Arithmetic.AbelianHeights
open KaehlerDifferential Wedge
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_archive_scaled (d : ℕ) (c : F) (ω : ⋀[F]^d Ω[F⁄K]) :
    InLogLattice W c ω ↔ ∃ v ∈ image (wedgeMap (K:=K) W d) (logarithmic W), ω=c • v :=
  archive_scaled (K := K) (F := F) (W := W) (d := d) (c := c) (ω := ω)
theorem check_component_determinants [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π)
    (p : K) (base : (π:F)=algebraMap K F p) {d : ℕ} (D : Fin d → Derivation K F F)
    (regular : ∀ i (v : W), D i v ∈ W) (u : Fin d → Fˣ) : (logJacobian D u).det ∈ W :=
  component_determinants (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (p := p) (base := base) (d := d) (D := D) (regular := regular) (u := u)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}
theorem check_indexed_archive {ι : Type} [Fintype ι] [DecidableEq ι] (W : ValuationSubring F)
    [FiniteDimensional F Ω[F⁄K]] {d : ℕ} (e : Fin d ≃ ι)
    (hd : Module.finrank F Ω[F⁄K]=d) (D : ι → Derivation K F F)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate (D ∘ e) ω=1) (a : F) :
    InLogLattice W 1 (a • ω) ↔ ∃ u : ι → Fˣ, W.valuation a ≤
      W.valuation (Matrix.of (fun i j => D j (u i)/(u i:F))).det :=
  indexed_archive (K := K) (F := F) (ι := ι) (W := W) (d := d) (e := e) (hd := hd) (D := D) (ω := ω) (frame := frame) (a := a)
theorem check_replace_large_secant {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation F Γ) (a₁ a₂ a₃ a₄ a₆ x y X m Y' : F) (t : Γ)
    (ht : 1 ≤ t) (a1 : w a₁≤1) (a2 : w a₂≤1) (a3 : w a₃≤1) (a4 : w a₄≤1) (a6 : w a₆≤1)
    (x1 : w x ≤ t^2) (y1 : w y ≤ t^3) (x2 : w X ≤ t^2) (large : t < w m)
    (curve : let x' := m^2+a₁*m-a₂-x-X
      Y'^2+(a₁*x'+a₃)*Y'=x'^3+(a₂*x'^2+a₄*x'+a₆)) :
    let x' := m^2+a₁*m-a₂-x-X
    w x'=(w m)^2 ∧ w Y'=(w m)^3 ∧ w ((Y'-y)/(x'-x))=w m :=
  replace_large_secant (F := F) (Γ := Γ) (w := w) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (x := x) (y := y) (X := X) (m := m) (Y' := Y') (t := t) (ht := ht) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a6 := a6) (x1 := x1) (y1 := y1) (x2 := x2) (large := large) (curve := curve)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart Polynomial
open scoped IntermediateField Polynomial
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]
theorem check_critical_pair_field (D₁ D₂ : Derivation Q₂ F F) (x₁ y₁ x₂ y₂ : F)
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
      w b ≤ g^14 ∧ w (jac D₁ D₂ (z x₁ y₁) r / (z x₁ y₁*r))=g^20 :=
  critical_pair_field (F := F) (D₁ := D₁) (D₂ := D₂) (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) (tr₁ := tr₁) (tr₂ := tr₂) (curve₁ := curve₁) (curve₂ := curve₂) (dx₁ := dx₁) (dy₁ := dy₁) (dx₂ := dx₂) (cx₁ := cx₁) (cy₁ := cy₁)
theorem check_critical_pair (P : Square F) :
    let r := P.x₂-P.x₁
    let k := (z P.x₂ P.y₂-z P.x₁ P.y₁)/r
    let b := (j P.x₁ P.y₁-2*P.y₁*k)/r
    ∃ (O : ValuationSubring (AlgebraicClosure F)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap F (AlgebraicClosure F))
      0 < g ∧ g < 1 ∧ w 2=g^16 ∧ (∀ c : Q₂, w (algebraMap Q₂ F c)≤1 ↔ ‖c‖≤1) ∧
      w (h P.x₁)=g^28 ∧ w (d P.x₁)=g^8 ∧ w (z P.x₁ P.y₁)=g^18 ∧
      w P.y₁=g^8 ∧ w P.y₂=g^8 ∧ w r=g^14 ∧ w k=g^4 ∧
      w b ≤ g^14 ∧ w (jac P.D₁ P.D₂ (z P.x₁ P.y₁) r / (z P.x₁ P.y₁*r))=g^20 :=
  critical_pair (F := F) (P := P)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Polynomial
open scoped Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem check_gauss_prolongation (V : ValuationSubring K) (u : F) (tr : Transcendental K u) :
    ∃ W : ValuationSubring F, W.comap (algebraMap K F)=V ∧
      ∀ p : V[X], p.map (IsLocalRing.residue V) ≠ 0 →
        W.valuation (aeval u (p.map V.subtype))=1 :=
  gauss_prolongation (K := K) (F := F) (V := V) (u := u) (tr := tr)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Polynomial Wave16.M93.ValuedChart
open scoped Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem check_critical_prolongation_primitive (V : ValuationSubring K) (e : ℕ) (he : 0<e) (ρ r m y : K) (B : V)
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
        W.valuation Q^e=g^28 ∧ W.valuation (Q/Z)^e=g^7 :=
  critical_prolongation_primitive (K := K) (F := F) (V := V) (e := e) (he := he) (ρ := ρ) (r := r) (m := m) (y := y) (B := B) (gpos := gpos) (gsmall := gsmall) (two := two) (vr := vr) (vy := vy) (vm := vm) (U := U) (Z := Z) (tr := tr) (curve := curve)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Polynomial Wave16.M93.ValuedChart Wave17.M94.Surface
open scoped Polynomial IntermediateField
variable {K F Γ : Type} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
theorem check_primitive_gauss_bound {k : Type} [Field k] [Algebra k F] (w : Valuation F Γ)
    (u : F) (h : PrimitiveGauss (K:=K) w u) (A : Derivation k F F) (s : Γ)
    (base : ∀ a : K, bounded w A s (algebraMap K F a)) (du : bounded w A s u) :
    ∀ f ∈ (K⟮u⟯).toSubfield, bounded w A s f :=
  primitive_gauss_bound (K := K) (F := F) (Γ := Γ) (k := k) (w := w) (u := u) (h := h) (A := A) (s := s) (base := base) (du := du)
theorem check_secant_field_bound {k : Type} [Field k] [Algebra k F] (w : Valuation F Γ)
    (U Z c : F) (gauss : PrimitiveGauss (K:=K) w U) (r b : K)
    (hb : w (algebraMap K F b)≤1) (two : w 2<1)
    (T : Derivation K F F) (dU : T U=1) (memc : c ∈ K⟮U⟯)
    (rel : Z^2+c*Z=(algebraMap K F r)^3*(U*(U-1)*(U-algebraMap K F b)))
    (lin : w c^2 < w (algebraMap K F r)^3)
    (A : Derivation k F F) (s : Γ) (base : ∀ a : K, bounded w A s (algebraMap K F a))
    (au : bounded w A s U) (az : bounded w A s Z) :
    ∀ f ∈ ((K⟮U⟯).toSubfield⟮Z⟯).toSubfield, bounded w A s f :=
  secant_field_bound (K := K) (F := F) (Γ := Γ) (k := k) (w := w) (U := U) (Z := Z) (c := c) (gauss := gauss) (r := r) (b := b) (hb := hb) (two := two) (T := T) (dU := dU) (memc := memc) (rel := rel) (lin := lin) (A := A) (s := s) (base := base) (au := au) (az := az)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.ValuedChart Wave17.M94 Polynomial
open scoped Polynomial IntermediateField
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem check_critical_field_prolongation (V : ValuationSubring K) (ρ r m y : K) (B : V)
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
        bounded w A rate U → bounded w A rate Z → ∀ f∈S, bounded w A rate f :=
  critical_field_prolongation (K := K) (F := F) (V := V) (ρ := ρ) (r := r) (m := m) (y := y) (B := B) (e := e) (he := he) (gpos := gpos) (gsmall := gsmall) (two := two) (vr := vr) (vy := vy) (vm := vm) (U := U) (Z := Z) (D := D) (tr := tr) (curve := curve) (dr := dr) (dz := dz)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.Native
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]
theorem check_equivalent_powers {k G H : Type*} [Field k] [LinearOrderedCommGroupWithZero G]
    [LinearOrderedCommGroupWithZero H] {v : Valuation k G} {w : Valuation k H} (eq : v.IsEquiv w)
    (a b : k) (i j : ℕ) (ha : v a^i=v b^j) : w a^i=w b^j :=
  equivalent_powers (k := k) (G := G) (H := H) (v := v) (w := w) (eq := eq) (a := a) (b := b) (i := i) (j := j) (ha := ha)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.Native Wave16.M93.ValuedChart Wave17.M94.Surface
open scoped IntermediateField
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]
theorem check_extend_rows (W : ValuationSubring F) (S : Subfield F) (r y m b R Z : F)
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
        ∀ f∈T, bounded (positivePower V.valuation 16 (by decide)) A v f :=
  extend_rows (F := F) (W := W) (S := S) (r := r) (y := y) (m := m) (b := b) (R := R) (Z := Z) (rN := rN) (coeff := coeff) (D := D) (fixed := fixed) (ind := ind) (curve := curve) (dr := dr) (dz := dz) (h₂ := h₂) (vr := vr) (vy := vy) (vm := vm) (vb := vb)
theorem check_joint_rows {n : ℕ} (B : Subfield F) (W₀ : ValuationSubring F)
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
        ∀ f∈stages B R Z Finset.univ, W.valuation (D i f/f)^16 ≤ W.valuation 2^7 :=
  joint_rows (F := F) (n := n) (B := B) (W₀ := W₀) (r := r) (y := y) (m := m) (b := b) (rN := rN) (coeff := coeff) (D := D) (R := R) (Z := Z) (fixed := fixed) (off := off) (ind := ind) (curve := curve) (dr := dr) (dz := dz) (h₂ := h₂) (vr := vr) (vy := vy) (vm := vm) (vb := vb)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94.Surface Wave16.M93.Native
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F] {n : ℕ}
open scoped IntermediateField
theorem check_attained_all_partials (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : P.curve=curve)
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
        W.valuation (P.D (.inr k) g/g)^16≤W.valuation 2^7 :=
  attained_all_partials (F := F) (n := n) (P := P) (eqE := eqE) (yn := yn)
theorem check_attained_power (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : P.curve=curve)
    (yn : ∀ i, P.y i≠0) :
    let x := P.x (.inl 0)
    let y := P.y (.inl 0)
    let r := P.x (.inl 1)-x
    let m := (P.y (.inl 1)-y)/r
    let f := Sum.elim (![z x y,r] : Fin 2 → F) (fun i => P.y (.inr i)-y-m*(P.x (.inr i)-x))
    ∃ W : ValuationSubring F, (∀ c : Q₂, algebraMap Q₂ F c ∈ W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      (∀ i, f i≠0) ∧ W.valuation (Matrix.of (fun i j => P.D j (f i)/f i)).det^16 =
        W.valuation 2^(20+7*n) :=
  attained_power (F := F) (n := n) (P := P) (eqE := eqE) (yn := yn)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]
theorem check_five_six_witnesses {G : Type} [Field G] [CharZero G] [Algebra Q₂ G] (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin 3))
    (Q : Frame.ProductChart Q₂ G (Fin 2 ⊕ Fin 4)) (pE : P.curve=curve) (qE : Q.curve=curve)
    (py : ∀ i, P.y i≠0) (qy : ∀ i, Q.y i≠0) :
    (∃ (W : ValuationSubring F) (u : (Fin 2 ⊕ Fin 3) → Fˣ),
      (∀ c : Q₂, algebraMap Q₂ F c∈W ↔ ‖c‖≤1) ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:F))).det
      W.valuation J^16=W.valuation 2^41 ∧ W.valuation J^2<W.valuation ((2:F)^5)) ∧
    (∃ (W : ValuationSubring G) (u : (Fin 2 ⊕ Fin 4) → Gˣ),
      (∀ c : Q₂, algebraMap Q₂ G c∈W ↔ ‖c‖≤1) ∧
      W.valuation (Matrix.of (fun i j => Q.D j (u i)/(u i:G))).det = W.valuation ((2:G)^3)) :=
  five_six_witnesses (F := F) (G := G) (P := P) (Q := Q) (pE := pE) (qE := qE) (py := py) (qy := qy)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.Wedge
variable {R E H : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup H] [Module R H]
variable {n : ℕ}
theorem check_first_slot (A : E [⋀^Fin (n+1)]→ₗ[R] H) (M : Submodule R E) (l : E) :
    inserted A M l = image (A.curryLeft l) M :=
  first_slot (R := R) (E := E) (H := H) (n := n) (A := A) (M := M) (l := l)
end Wave17.M95.Wedge
namespace Wave17.M95
open Wedge KaehlerDifferential
variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)
theorem check_dvr_wedge_left [IsDiscreteValuationRing W] (π : W) (hπ : Irreducible π) (n : ℕ) :
    image (wedgeMap (K:=K) W (n+1)) (logarithmic W) =
      image (wedgeMap (K:=K) W (n+1)) (ordinary W) ⊔
      (image (wedgeMap (K:=K) W n) (ordinary W)).map (wedgeLeft W n (dlog (uniformizerUnit W π hπ))) :=
  dvr_wedge_left (K := K) (F := F) (W := W) (π := π) (hπ := hπ) (n := n)
end Wave17.M95
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93 Wave16.M93.Native
open scoped LaurentSeries IntermediateField
section
variable {L : Type} [Field L] [CharZero L] [Algebra Q₂ L]
end
variable {ι : Type} [DecidableEq ι] (P : Factors ι)
theorem check_rational_generation : generated (rationalFactors P) = ⊤ :=
  rational_generation (ι := ι) (P := P)
theorem check_power_generation (n : ℕ) : generated (powerFactors n) = ⊤ :=
  power_generation (n := n)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Factors ι)
omit [Fintype ι] in
theorem check_partial_invariant (i j : ι) :
    (P.D j).liftKaehlerDifferential (invariantForm P i) = if i=j then 1 else 0 :=
  partial_invariant (ι := ι) (P := P) (i := i) (j := j)
omit [Fintype ι] in
theorem check_volume_coordinate {d : ℕ} (e : Fin d ≃ ι) :
    determinantCoordinate (P.D ∘ e) (exteriorPower.ιMulti P.K d (invariantForm P ∘ e))=1 :=
  volume_coordinate (ι := ι) (P := P) (d := d) (e := e)
theorem check_rational_dimension (gen : generated P=⊤) :
    FiniteDimensional P.K Ω[P.K⁄Q₂] ∧ Module.finrank P.K Ω[P.K⁄Q₂]=Fintype.card ι :=
  rational_dimension (ι := ι) (P := P) (gen := gen)
theorem check_attained_in_archive (n : ℕ) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ (W : ValuationSubring P.K) (u : (Fin 2 ⊕ Fin n) → P.Kˣ),
      (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:P.K))).det
      W.valuation J^16=W.valuation 2^(20+7*n) ∧ InLogLattice W 1 (J • ω) :=
  attained_in_archive (n := n)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open LangSilvermanConjecture.Arithmetic.AbelianHeights
theorem check_attained_direction (n : ℕ) (k : Fin n) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ (W : ValuationSubring P.K) (u : (Fin 2 ⊕ Fin n) → P.Kˣ),
      (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      (∀ f : P.K, W.valuation (P.D (.inr k) f/f)^16≤W.valuation 2^7) ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:P.K))).det
      W.valuation J^16=W.valuation 2^(20+7*n) ∧ InLogLattice W 1 (J • ω) :=
  attained_direction (n := n) (k := k)
theorem check_fivefold_cyclic_obstruction :
    let P := powerFactors 3
    ∃ (W : ValuationSubring P.K) (u : (Fin 2 ⊕ Fin 3) → P.Kˣ),
      (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      let J := (Matrix.of (fun i j => P.D j (u i)/(u i:P.K))).det
      W.valuation J^16=W.valuation 2^41 ∧ ¬ ∃ a : W, (2:P.K)^5=(a:P.K)*J^2 :=
  fivefold_cyclic_obstruction
theorem check_local_power_scalar (n k : ℕ) (bound : 20+7*n≤k*16) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      InLogLattice W 1 ((2:P.K)^k • ω) :=
  local_power_scalar (n := n) (k := k) (bound := bound)
theorem check_sixfold_eight_in_archive :
    let P := powerFactors 4
    let e := (finSumFinEquiv (m:=2) (n:=4)).symm
    let ω := exteriorPower.ιMulti P.K 6 (invariantForm P ∘ e)
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      InLogLattice W 1 ((2:P.K)^3 • ω) :=
  sixfold_eight_in_archive
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94.Surface LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {F G : Type} [Field F] [LinearOrderedCommGroupWithZero G]
theorem check_determinant_bound {ι : Type} [Fintype ι] [DecidableEq ι] (w : Valuation F G)
    (M : Matrix ι ι F) (c : ι → G) (h : ∀ i j, w (M i j)≤c j) :
    w M.det ≤ ∏ i, c i :=
  determinant_bound (F := F) (G := G) (ι := ι) (w := w) (M := M) (c := c) (h := h)
variable {n : ℕ}
theorem check_fixed_pair_optimum (n : ℕ) :
    let P := powerFactors n
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧ W.valuation 2<1 ∧
      IsGreatest (Set.range fun v : Fin n → P.Kˣ => W.valuation (fixedPairDet P v)^16)
        (W.valuation 2^(20+7*n)) ∧
      (∀ i (f : P.K), W.valuation (P.D (.inr i) f/f)^16 ≤ W.valuation 2^7) :=
  fixed_pair_optimum (n := n)
theorem check_fivefold_fixed_pair_exclusion :
    let P := powerFactors 3
    ∃ W : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈W ↔ ‖c‖≤1) ∧
      (2:P.K)^5 ∉ Submodule.span W
        (Set.range fun v : Fin 2 → Fin 3 → P.Kˣ => fixedPairDet P (v 0)*fixedPairDet P (v 1)) :=
  fivefold_fixed_pair_exclusion
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι] [DecidableEq ι]
variable (P : ProductChart K F ι) (W : ValuationSubring F)
theorem check_affine_chart_cover [CharP (IsLocalRing.ResidueField W) 2] (k : ι) (anchor : P.x k∈W)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:F)=algebraMap K F P.curve.a₁ ∧ (a₂:F)=algebraMap K F P.curve.a₂ ∧
      (a₃:F)=algebraMap K F P.curve.a₃ ∧ (a₄:F)=algebraMap K F P.curve.a₄ ∧ (a₆:F)=algebraMap K F P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0) :
    let m := (P.D k (P.y k))/(P.D k (P.x k))
    ∃ f : ι → Fˣ, (∀ i, (P.x i∈W → (f i:F)=psiThree (a₁:F) a₂ a₃ a₄ a₆ (P.x i)) ∧
      (P.x i∉W → (f i:F)=P.y i-P.y k-m*(P.x i-P.x k))) ∧
      1 ≤ W.valuation (Matrix.of (fun i j => P.D j (f i)/(f i:F))).det :=
  affine_chart_cover (K := K) (F := F) (ι := ι) (P := P) (W := W) (k := k) (anchor := anchor) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]
theorem check_descend_witness (φ : F →+* E) (W : ValuationSubring E) (u : Lˣ)
    (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*T j (φ x))
    {d : ℕ} (index : Fin d ≃ ι) [FiniteDimensional F Ω[F⁄K]] (dim : Module.finrank F Ω[F⁄K]=d)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate (D ∘ index) ω=1)
    (g : ι → Eˣ) (lifted : ∀ i, ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(g i:E))
    (det : 1≤W.valuation (Matrix.of (fun i j => T j (g i)/(g i:E))).det)
    (a : F) (scalar : W.valuation (φ a) ≤ W.valuation (algebraMap L E (u:L))^d) :
    InLogLattice (W.comap φ) 1 (a • ω) :=
  descend_witness (K := K) (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (W := W) (u := u) (D := D) (T := T) (compatible := compatible) (d := d) (index := index) (dim := dim) (ω := ω) (frame := frame) (g := g) (lifted := lifted) (det := det) (a := a) (scalar := scalar)
variable {n : ℕ}
theorem check_pole_pool_descends (φ : F →+* E) (P : ProductChart L E (Fin 2 ⊕ Fin n))
    (u : Lˣ) (q l c : E) (X Y : (Fin 2 ⊕ Fin n) → F)
    (xmap : ∀ i, φ (X i)=(algebraMap L E (u:L))^2*P.x i+q)
    (ymap : ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*P.y i+(algebraMap L E (u:L))^2*l*P.x i+c)
    (A₁ A₂ A₃ A₄ : F)
    (c₁ : φ A₁=algebraMap L E (u:L)*algebraMap L E P.curve.a₁-2*l)
    (c₂ : φ A₂=(algebraMap L E (u:L))^2*algebraMap L E P.curve.a₂-3*q+φ A₁*l+l^2)
    (c₃ : φ A₃=(algebraMap L E (u:L))^3*algebraMap L E P.curve.a₃-φ A₁*q-2*c)
    (c₄ : φ A₄=(algebraMap L E (u:L))^4*algebraMap L E P.curve.a₄-2*q*φ A₂-3*q^2+l*φ A₃+(c+q*l)*φ A₁+2*l*c)
    (dist : P.x (.inl 1)≠P.x (.inl 0)) (i j : Fin 5) (k : Fin 2 ⊕ Fin n) :
    ∃ (x : F) (w : Lˣ), φ x=algebraMap L E (w:L)*poleWitness P i j k :=
  pole_pool_descends (F := F) (L := L) (E := E) (n := n) (φ := φ) (P := P) (u := u) (q := q) (l := l) (c := c) (X := X) (Y := Y) (xmap := xmap) (ymap := ymap) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (dist := dist) (i := i) (j := j) (k := k)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]
variable {n : ℕ}
theorem check_prepared_pole_archive (φ : F →+* E) (P : ProductChart L E (Fin 2 ⊕ Fin n))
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
    InLogLattice (W.comap φ) 1 (a • ω) :=
  prepared_pole_archive (K := K) (F := F) (L := L) (E := E) (n := n) (φ := φ) (P := P) (u := u) (q := q) (l := l) (c := c) (X := X) (Y := Y) (xmap := xmap) (ymap := ymap) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (dist := dist) (W := W) (hn := hn) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (poles := poles) (order₁ := order₁) (order₂ := order₂) (slope := slope) (D := D) (compatible := compatible) (dim := dim) (ω := ω) (frame := frame) (a := a) (scalar := scalar)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Node
open AlgebraicGeometry CategoryTheory NumberField
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting (Node nodeSum)
theorem check_nodeSum_single {E : Type} [Field E] [NumberField E] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (𝓞 E))) (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (q : Node f P.asIdeal) (m : ℕ) (thickness : q.1.2=m)
    (one : ∀ z : Node f P.asIdeal, z=q)
    (away : ∀ Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Q≠P → IsEmpty (Node f Q.asIdeal)) :
    nodeSum f = (m:ℝ)*Real.log (Ideal.absNorm P.asIdeal) :=
  nodeSum_single (E := E) (X := X) (f := f) (P := P) (q := q) (m := m) (thickness := thickness) (one := one) (away := away)
end Wave17.M95.Node
end

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]
theorem check_affine_chart_archive (φ : F →+* E) (P : ProductChart L E ι)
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
    InLogLattice (W.comap φ) 1 (a • ω) :=
  affine_chart_archive (K := K) (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (P := P) (u := u) (q := q) (l := l) (c := c) (X := X) (Y := Y) (xmap := xmap) (ymap := ymap) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (A₆ := A₆) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₆ := c₆) (W := W) (k := k) (anchor := anchor) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (D := D) (compatible := compatible) (d := d) (index := index) (dim := dim) (ω := ω) (frame := frame) (a := a) (scalar := scalar)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
variable {F : Type} [Field F]
theorem check_chord_differentials {K : Type} [Field K] [Algebra K F]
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
    D z=(c+e)*(2*b+a₁*z+a₃) ∧ D b=(c+e)*(3*z^2+2*a₂*z+a₄-a₁*b) :=
  chord_differentials (F := F) (K := K) (D := D) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (x := x) (y := y) (X := X) (Y := Y) (c := c) (e := e) (diff := diff) (P := P) (Q := Q) (fix := fix) (dx := dx) (dy := dy) (dX := dX) (dY := dY)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι] [DecidableEq ι]
theorem check_shear_determinant (D : ι → Derivation K F F) (k : ι) (S : Finset ι) (f : ι → F) :
    (Matrix.of fun i j => shear D k S j (f i)/f i).det =
      (Matrix.of fun i j => D j (f i)/f i).det :=
  shear_determinant (K := K) (F := F) (ι := ι) (D := D) (k := k) (S := S) (f := f)
variable (P : ProductChart K F ι)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {n : ℕ} (P : ProductChart K F (Fin 2 ⊕ Fin n)) (W : ValuationSubring F)
theorem check_prepare_poles (inj : Function.Injective P.x)
    (integral : ∀ a∈({P.curve.a₁,P.curve.a₂,P.curve.a₃,P.curve.a₄,P.curve.a₆} : Set K), algebraMap K F a∈W)
    (poles : ∀ i, 1<W.valuation (P.x i)) :
    ∃ (k : Fin 2 ⊕ Fin n) (S : Finset (Fin 2 ⊕ Fin n)) (nk : k∉S) (sep : ∀ i∈S,P.x i≠P.x k)
      (e : Equiv.Perm (Fin 2 ⊕ Fin n)),
      let Q := (translateFactors P k S nk sep).reindex e
      (∀ i, 1<W.valuation (Q.x i)) ∧ depth Q W (.inl 0) ≤ depth Q W (.inl 1) ∧
      (∀ i : Fin n, depth Q W (.inl 1) ≤ depth Q W (.inr i)) ∧ Q.x (.inl 1)≠Q.x (.inl 0) ∧
      W.valuation (secant Q)≤depth Q W (.inl 1) :=
  prepare_poles (K := K) (F := F) (n := n) (P := P) (W := W) (inj := inj) (integral := integral) (poles := poles)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]
variable {φ : F →+* E} {P : ProductChart L E ι} {u : Lˣ}
theorem check_RawModel.shifted_coordinates (B : RawModel φ P u) (k : ι) (S : Finset ι)
    (nk : k∉S) (sep : ∀ i∈S,P.x i≠P.x k) :
    let Q := translateFactors P k S nk sep
    ∃ (X Y : ι → F), (∀ i, φ (X i)=(algebraMap L E (u:L))^2*Q.x i+B.q) ∧
      ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*Q.y i+(algebraMap L E (u:L))^2*B.l*Q.x i+B.c :=
  RawModel.shifted_coordinates (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (P := P) (u := u) (B := B) (k := k) (S := S) (nk := nk) (sep := sep)
variable {n : ℕ}
theorem check_dyadic_stabilization (φ : F →+* E) (P : ProductChart L E (Fin 2 ⊕ Fin n))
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
    InLogLattice (W.comap φ) 1 (a • ω) :=
  dyadic_stabilization (K := K) (F := F) (L := L) (E := E) (n := n) (φ := φ) (P := P) (u := u) (B := B) (W := W) (hn := hn) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (D := D) (compatible := compatible) (dim := dim) (ω := ω) (frame := frame) (a := a) (scalar := scalar)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.E1
variable {F E : Type} [Field F] [Field E]
theorem check_prolong_ring (φ : F →+* E) (V : ValuationSubring F) :
    ∃ W : ValuationSubring E, W.comap φ=V :=
  prolong_ring (F := F) (E := E) (φ := φ) (V := V)
theorem check_finite_flex (F : Type) [Field F] [CharZero F] :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      ∃ u r b : E, u^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ b^2=r^3-r :=
  finite_flex (F := F)
theorem check_good_chart {ι : Type} [Fintype ι] [DecidableEq ι] (P : Factors ι)
    {E : Type} [Field E] [CharZero E] [Algebra P.K E] [FiniteDimensional P.K E]
    (U R B : E) (hu : U^2=2) (hr : 3*R^4-6*R^2-1=0) (hb : B^2=R^3-R) :
    ∃ (C : Subfield E) (u : Cˣ) (r b : C) (Q : Frame.ProductChart C E ι),
      (u:C)^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ b^2=r^3-r ∧
      Q.curve=Wave16.M93.Quartic.good (u:C) r b ∧
      Nonempty (Frame.RawModel (algebraMap P.K E) Q u) ∧
      (∀ i, algebraMap P.K E (P.x i)=((u:C):E)^2*Q.x i+(r:E)) ∧
      (∀ i, algebraMap P.K E (P.y i)=((u:C):E)^3*Q.y i+((u:C):E)^2*((3*(r:E)^2-1)/(2*(b:E)))*Q.x i+(b:E)) ∧
      (∀ c : Q₂, algebraMap P.K E (algebraMap Q₂ P.K c)∈C) ∧
      ∀ j x, algebraMap P.K E (P.D j x)=(algebraMap C E (u:C))*Q.D j (algebraMap P.K E x) :=
  good_chart (ι := ι) (P := P) (E := E) (U := U) (R := R) (B := B) (hu := hu) (hr := hr) (hb := hb)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
theorem check_stabilized_power (n : ℕ) (hn : 4≤n) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∀ (V : ValuationSubring P.K), V.valuation 2<1 → ∀ a : P.K,
      V.valuation a^2≤V.valuation 2^(2+n) → InLogLattice V 1 (a • ω) :=
  stabilized_power (n := n) (hn := hn)
theorem check_sixfold_all_valuations :
    let P := powerFactors 4
    let e := (finSumFinEquiv (m:=2) (n:=4)).symm
    let ω := exteriorPower.ιMulti P.K 6 (invariantForm P ∘ e)
    ∀ V : ValuationSubring P.K, V.valuation 2<1 → InLogLattice V 1 ((8:P.K) • ω) :=
  sixfold_all_valuations
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.ValuedChart
open scoped IntermediateField Polynomial
variable {E ι : Type} [Field E] (C : Subfield E)
variable [Fintype ι] [DecidableEq ι]
theorem check_component_place [CharZero E] (P : Frame.ProductChart C E ι) (O : ValuationSubring E)
    (two : O.valuation 2<1) (c₁ : O.valuation (P.curve.a₁:E)<1) (c₃ : O.valuation (P.curve.a₃:E)=1)
    (c₂ : P.curve.a₂=0) (c₄ : P.curve.a₄=0) (c₆ : P.curve.a₆=0) (ind : ∀ i, P.D i (P.x i)≠0) :
    ∃ W : ValuationSubring E, (O.valuation.comap C.subtype).IsEquiv (W.valuation.comap C.subtype) ∧
      ∀ j f, f∈coordField C P.x P.y Finset.univ → W.valuation (P.D j f)≤W.valuation f :=
  component_place (E := E) (ι := ι) (C := C) (P := P) (O := O) (two := two) (c₁ := c₁) (c₃ := c₃) (c₂ := c₂) (c₄ := c₄) (c₆ := c₆) (ind := ind)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
theorem check_component_lower (n : ℕ) :
    let P := powerFactors n
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ f : (Fin 2 ⊕ Fin n) → P.Kˣ,
        V.valuation (Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det ^ 2 ≤ V.valuation 2^(2+n) :=
  component_lower (n := n)
theorem check_stabilized_exact (n : ℕ) (hn : 4≤n) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ a : P.K, InLogLattice V 1 (a • ω) ↔ V.valuation a^2≤V.valuation 2^(2+n) :=
  stabilized_exact (n := n) (hn := hn)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.Consumer
open MeasureTheory
open scoped ENNReal TensorProduct ComplexConjugate

/-- A product of two rank-one vectors has determinant zero on the four corners. -/
private abbrev twoSites : Arch.System where
  X := Fin 2
  V := Fin 2 → ℂ
  μ := Measure.count
  ev := LinearMap.proj 0
  sectionAt i := LinearMap.proj i
  measurable_section _ := measurable_of_finite _

private def diagonalTensor : (Arch.prod twoSites twoSites).V :=
  (![1,0] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![1,0] : Fin 2 → ℂ) +
  (![0,1] : Fin 2 → ℂ) ⊗ₜ[ℂ] (![0,1] : Fin 2 → ℂ)

theorem truly_mixed :
    ¬ ∃ a b : Fin 2 → ℂ, diagonalTensor = a ⊗ₜ[ℂ] b := by
  rintro ⟨a,b,eq⟩
  let V := Arch.prod twoSites twoSites
  have pos (i j : Fin 2) := congrArg (V.sectionAt (i,j)) eq
  have p := pos 0 0
  have q := pos 0 1
  have s := pos 1 1
  simp [V,diagonalTensor,Arch.prod,twoSites,Arch.slice,smul_eq_mul] at p q s
  rcases q with h | h
  · simp [h] at p
  · simp [h] at s

theorem mixed_half_power :
    (Arch.prod twoSites twoSites).ev diagonalTensor = 1 ∧
    Arch.J twoSites (1/2) ^ 2 * ‖(Arch.prod twoSites twoSites).ev diagonalTensor‖ₑ ^ (1/2:ℝ)
      ≤ Arch.mass (Arch.prod twoSites twoSites) (1/2) diagonalTensor := by
  constructor
  · simp [diagonalTensor,Arch.prod,twoSites,Arch.slice]
  · exact Arch.mixed_power twoSites _ (by norm_num) 1 _

theorem asymmetric_real_fails :
    Arch.J Arch.asymmetric 2 = 0 ∧
    (⨅ v : {v : ℂ × ℂ // Arch.asymmetric.ev v = 1 ∧ v.2 = conj v.1},
      Arch.mass Arch.asymmetric 2 v.val) = 1 :=
  ⟨Arch.asymmetric_complex _ (by norm_num),Arch.asymmetric_real_two⟩

theorem unrestricted_product_fails :
    ∃ μ : Measure ℝ, Arch.J (Arch.power (Arch.atomSystem μ) 1) 1 ≠ (Arch.J (Arch.atomSystem μ) 1)^2 :=
  Arch.arbitrary_measure_counterexample

theorem node_three :
    Module.length (Node.Ring ((2:ℤ_[2])^3)) (Node.Coker ((2:ℤ_[2])^3)) = 3 ∧
    Module.length (Node.Ring ((2:ℤ_[2])^3)) (Node.Coker ((2:ℤ_[2])^3)) ≠ 1 := by
  have h := (Node.split_length (2:ℤ_[2]) (PadicInt.irreducible_p (p:=2)) 3).1
  exact ⟨h,by rw [h]; decide⟩

theorem actual_square :
    Wave17.M94.Surface.scalarTest Wave17.M94.Surface.square 2 8 ∧
    ¬ Wave17.M94.Surface.scalarTest Wave17.M94.Surface.square 2 4 := by
  constructor
  · exact (Wave17.M94.Surface.scalar_lattice _ _ _).2 ⟨1,by norm_num [Wave17.M94.Surface.order]⟩
  · rw [Wave17.M94.Surface.exact]
    rw [show (4 : E1.Q₂)=2^2 by norm_num,norm_pow,show ‖(2:E1.Q₂)‖=2⁻¹ from Padic.norm_p]
    norm_num

theorem curve_step :
    Wave16.M93.Native.logTest Wave17.M94.Isogeny.x Wave17.M94.Isogeny.y 8 (2^7)
      (NormedField.toAbsoluteValue E1.Q₂) ∧
    ¬ Wave16.M93.Native.logTest Wave17.M94.Isogeny.x Wave17.M94.Isogeny.y 8 (2^6)
      (NormedField.toAbsoluteValue E1.Q₂) :=
  ⟨(E1.curve_anchor 8 7).2 (by decide), mt (E1.curve_anchor 8 6).1 (by decide)⟩

theorem determinant_sign_integral :
    (Frame.jacobian (0:ℤ) 0 1 0).det = 3 ∧ (Frame.jacobian (0:ℤ) 0 1 0).det ≠ -1 := by
  norm_num [Frame.determinant]

theorem ramp_has_extremizer :
    IsGreatest {z : ℝ | ∃ t : ℝ, 0 ≤ t ∧ z = min (4*t) (1/4) - (5-2)*t} (1/16) := by
  convert E1.optimized_excess 5 (by decide) (by decide) using 1; norm_num

theorem length_one_realized :
    Module.length ℤ_[2] (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) = 1 := by
  have h := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal ℤ_[2] 1
  rw [pow_one] at h; exact h

/-- Deleting the diagonal conditions gives the wrong determinant even on a two-row matrix. -/
theorem omitted_off_diagonal_fails :
    (Matrix.det !![(1:ℤ),1;1,1]) ≠ (1:ℤ)*1 := by norm_num [Matrix.det_fin_two]

/-- The same place on the sixfold accepts eight and rejects four, even when
all logarithmic witnesses and all integral linear combinations are allowed. -/
theorem actual_sixfold_cut :
    let P := E1.powerFactors 4
    let e := (finSumFinEquiv (m:=2) (n:=4)).symm
    let ω := exteriorPower.ιMulti P.K 6 (E1.invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K,
      LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice V 1 ((8:P.K) • ω) ∧
      ¬ LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice V 1 ((4:P.K) • ω) := by
  obtain ⟨V,_,small,test⟩ := E1.stabilized_exact 4 (by decide)
  refine ⟨V,E1.sixfold_all_valuations V small,fun mem => ?_⟩
  have bad := (test 4).mp mem
  rw [show (4:(E1.powerFactors 4).K)=2^2 by norm_num,map_pow,←pow_mul] at bad
  exact (pow_lt_pow_right_of_lt_one₀ (V.valuation.pos_iff.mpr (by norm_num : (2:(E1.powerFactors 4).K)≠0)) small (by decide : 2*2<2+4)).not_ge bad

end Wave17.M95.Consumer
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let controls := #[`AbcInequalityRationals.statement, `BogomolovMiyaokaYau.statement,
    `BombieriLangHeights.statement, `HeightConjecture.statement, `LangSilvermanConjecture.statement,
    `SharpMordellConjecture.statement, `SzpiroConjecture.statement, `SzpiroConjectureSharp.statement]
  for n in controls do
    unless (env.getModuleIdxFor? n == env.getModuleIdx? n.getPrefix) && (← Lean.collectAxioms n).contains `sorryAx do
      throwError "archive positive control failed at {n}"

/-! ## Additional signature checks and the exact fivefold boundary -/

noncomputable section
namespace Wave17.M95.Frame
variable {A : Type*} [CommRing A]
theorem check_determinant_mod_maximal [IsLocalRing A] [CharP (IsLocalRing.ResidueField A) 2]
    (a₁ a₂ a₃ a₄ : A) (h₁ : a₁∈IsLocalRing.maximalIdeal A) (h₃ : IsUnit a₃) :
    (jacobian a₁ a₂ a₃ a₄).det+a₃^2∈IsLocalRing.maximalIdeal A ∧ IsUnit (jacobian a₁ a₂ a₃ a₄).det :=
  determinant_mod_maximal (A := A) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (h₁ := h₁) (h₃ := h₃)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}
variable (P : ProductChart K F (Fin 2 ⊕ Fin n)) (W : ValuationSubring F)
theorem check_pole_chart_estimates [CharP (IsLocalRing.ResidueField W) 2]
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
      ∀ k : Fin n, depth P W (.inr k) ≤ W.valuation (P.D (.inr k) (f (.inr k)) / (f (.inr k):F)) :=
  pole_chart_estimates (K := K) (F := F) (n := n) (P := P) (W := W) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (poles := poles) (order₁ := order₁) (order₂ := order₂) (distinct := distinct) (slope := slope)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart Polynomial
open scoped IntermediateField Polynomial
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]
theorem check_critical_pair_chart (D₁ D₂ : Derivation Q₂ F F) (x₁ y₁ x₂ y₂ : F)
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
          ∃ tDeriv : Derivation (Q₂⟮r*z x₁ y₁/4⟯) F F, tDeriv ((h x₁)^4/128)=1 :=
  critical_pair_chart (F := F) (D₁ := D₁) (D₂ := D₂) (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) (tr₁ := tr₁) (tr₂ := tr₂) (curve₁ := curve₁) (curve₂ := curve₂) (dx₁ := dx₁) (dy₁ := dy₁) (dx₂ := dx₂) (cx₁ := cx₁) (cy₁ := cy₁)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.ValuedChart Wave17.M94 Polynomial
open scoped Polynomial IntermediateField
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem check_critical_field_prolongation_data (V : ValuationSubring K) (ρ r m y : K) (B : V)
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
        bounded w A rate U → bounded w A rate Z → ∀ f∈S, bounded w A rate f :=
  critical_field_prolongation_data (K := K) (F := F) (V := V) (ρ := ρ) (r := r) (m := m) (y := y) (B := B) (e := e) (he := he) (gpos := gpos) (gsmall := gsmall) (two := two) (vr := vr) (vy := vy) (vm := vm) (U := U) (Z := Z) (D := D) (tr := tr) (curve := curve) (dr := dr) (dz := dz)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave16.M93.Native Wave16.M93.ValuedChart Wave17.M94.Surface
open scoped IntermediateField
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F]
theorem check_extend_rows_data (W : ValuationSubring F) (S : Subfield F) (r y m b R Z : F)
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
        ∀ f∈T, bounded (positivePower V.valuation 16 (by decide)) A v f :=
  extend_rows_data (F := F) (W := W) (S := S) (r := r) (y := y) (m := m) (b := b) (R := R) (Z := Z) (rN := rN) (coeff := coeff) (D := D) (fixed := fixed) (ind := ind) (curve := curve) (dr := dr) (dz := dz) (h₂ := h₂) (vr := vr) (vy := vy) (vm := vm) (vb := vb)
theorem check_joint_rows_data {n : ℕ} (B : Subfield F) (W₀ : ValuationSubring F)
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
        ∀ f∈stages B R Z Finset.univ, W.valuation (D i f/f)^16 ≤ W.valuation 2^7 :=
  joint_rows_data (F := F) (n := n) (B := B) (W₀ := W₀) (r := r) (y := y) (m := m) (b := b) (rN := rN) (coeff := coeff) (D := D) (R := R) (Z := Z) (fixed := fixed) (off := off) (ind := ind) (curve := curve) (dr := dr) (dz := dz) (h₂ := h₂) (vr := vr) (vy := vy) (vm := vm) (vb := vb)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
theorem check_quadratic_residue_square (w : Valuation F Γ) (two : w 2<1) (S : Subfield F)
    (X d : F) (uX : w X=1) (dS : d∈S) (square : Residue.Near w (X^2) d)
    (outside : ∀ a:S, ¬w (X-a)<1) (P : S[X]) (pm : P.Monic) (pd : P.natDegree=2) (pr : aeval X P=0)
    (f : F) (hf : f∈(S⟮X⟯).toSubfield) (fu : w f=1) :
    ∃ c : S, Residue.Near w (f^2) (c:F) :=
  quadratic_residue_square (F := F) (Γ := Γ) (w := w) (two := two) (S := S) (X := X) (d := d) (uX := uX) (dS := dS) (square := square) (outside := outside) (P := P) (pm := pm) (pd := pd) (pr := pr) (f := f) (hf := hf) (fu := fu)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]
theorem check_critical_residues (w : Valuation F Γ) (g : Γ) (gp : 0<g) (gl : g<1) (two : w 2=g^16)
    (x y X Y : F) (c₁ : y^2=x^3-x) (c₂ : Y^2=X^3-X)
    (vh : w (h x)=g^28) (vd : w (d x)=g^8) (vz : w (z x y)=g^18) (vy : w y=g^8)
    (vr : w (X-x)=g^14) (vk : w ((z X Y-z x y)/(X-x))=g^4) :
    let T := (h x)^4/128
    let A := 8*d x/(h x)^2
    let k := (z X Y-z x y)/(X-x)
    let B := 4*k/(d x*h x)
    w T=1 ∧ w A=1 ∧ w B=1 ∧ Residue.Near w (A^2) T⁻¹ ∧ Residue.Near w (B^2) A :=
  critical_residues (F := F) (Γ := Γ) (w := w) (g := g) (gp := gp) (gl := gl) (two := two) (x := x) (y := y) (X := X) (Y := Y) (c₁ := c₁) (c₂ := c₂) (vh := vh) (vd := vd) (vz := vz) (vy := vy) (vr := vr) (vk := vk)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F Γ : Type} [Field F] [CharZero F] [Algebra Q₂ F] [LinearOrderedCommGroupWithZero Γ]
theorem check_anchor_field_bound (w : Valuation F Γ) (g : Γ) (gp : 0<g) (gl : g<1) (two : w 2=g^16)
    (x y X Y : F) (c₁ : y^2=x^3-x) (c₂ : Y^2=X^3-X)
    (vh : w (h x)=g^28) (vd : w (d x)=g^8) (vz : w (z x y)=g^18) (vy : w y=g^8)
    (vr : w (X-x)=g^14) (vk : w ((z X Y-z x y)/(X-x))=g^4)
    (vB : AbsoluteValue (Q₂⟮(X-x)*z x y/4⟯) ℝ) (naB : IsNonarchimedean vB)
    (HB : gaussAt w (NormedField.toAbsoluteValue Q₂) ((X-x)*z x y/4))
    (HT : gaussAt w vB ((h x)^4/128))
    (dt : Derivation (Q₂⟮(X-x)*z x y/4⟯) F F) (dtT : dt ((h x)^4/128)=1)
    (δ : Derivation Q₂ F F) (rate : Γ) (dH : bounded w δ rate (h x)) (dd : bounded w δ rate (d x))
    (dz : bounded w δ rate (z x y)) (dr : bounded w δ rate (X-x)) (ds : bounded w δ rate (z X Y-z x y)) :
    ∀ f∈productField Q₂ x y X Y, bounded w δ rate f :=
  anchor_field_bound (F := F) (Γ := Γ) (w := w) (g := g) (gp := gp) (gl := gl) (two := two) (x := x) (y := y) (X := X) (Y := Y) (c₁ := c₁) (c₂ := c₂) (vh := vh) (vd := vd) (vz := vz) (vy := vy) (vr := vr) (vk := vk) (vB := vB) (naB := naB) (HB := HB) (HT := HT) (dt := dt) (dtT := dtT) (δ := δ) (rate := rate) (dH := dH) (dd := dd) (dz := dz) (dr := dr) (ds := ds)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94 Wave17.M94.Surface Wave16.M93.ValuedChart
open scoped IntermediateField
variable {F Γ : Type} [Field F] [CharZero F] [Algebra Q₂ F] [LinearOrderedCommGroupWithZero Γ]
theorem check_anchor_rates (w : Valuation F Γ) (g : Γ) (gp : 0<g) (gl : g<1) (two : w 2=g^16)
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
      w (D x)≤g^24 ∧ w (D y-m*D x)≤g^28 ∧ w (D m)≤g^14 :=
  anchor_rates (F := F) (Γ := Γ) (w := w) (g := g) (gp := gp) (gl := gl) (two := two) (x := x) (y := y) (X := X) (Y := Y) (c₁ := c₁) (c₂ := c₂) (vh := vh) (vd := vd) (vz := vz) (vy := vy) (vY := vY) (vr := vr) (vk := vk) (vB := vB) (naB := naB) (HB := HB) (HT := HT) (dt := dt) (dtT := dtT) (D := D) (c := c) (C := C) (vc := vc) (vC := vC) (dx := dx) (dy := dy) (dX := dX) (dY := dY)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94.Surface
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F] {n : ℕ}
omit [CharZero F] in
theorem check_corrected_det (A : Fin 2 → Derivation Q₂ F F) (D : Fin n → Derivation Q₂ F F) (Z : Fin n → F)
    (f : Fin 2 ⊕ Fin n → F) :
    (Matrix.of fun i j => Sum.elim (fun a => corrected (A a) D Z) D j (f i)/f i).det =
    (Matrix.of fun i j => Sum.elim A D j (f i)/f i).det :=
  corrected_det (F := F) (n := n) (A := A) (D := D) (Z := Z) (f := f)
theorem check_corrected_bound (W : ValuationSubring F) (B : Subfield F) (R Z : Fin n → F)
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
    ∀ f∈stages B R Z Finset.univ, sizeAt W 10 (corrected A D Z f/f) :=
  corrected_bound (F := F) (n := n) (W := W) (B := B) (R := R) (Z := Z) (D := D) (A := A) (t := t) (q := q) (l := l) (norms := norms) (fixed := fixed) (off := off) (old := old) (base := base) (mt := mt) (mq := mq) (ml := ml) (atR := atR) (atZ := atZ) (localD := localD) (hr := hr) (hdz := hdz) (hdr := hdr) (ht := ht) (hq := hq) (hl := hl)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M94.Surface Wave16.M93.Native
open scoped IntermediateField
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F] {n : ℕ}
theorem check_sharp_chart (P : Frame.ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : P.curve=curve)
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
        W.valuation (P.D (.inr k) g/g)^16≤W.valuation 2^7 :=
  sharp_chart (F := F) (n := n) (P := P) (eqE := eqE) (yn := yn)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]
theorem check_descended_determinant (φ : F →+* E) (u : Lˣ)
    (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*T j (φ x))
    (g : ι → Eˣ) (lifted : ∀ i, ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(g i:E))
    : ∃ f : ι → Fˣ, φ (Matrix.of (fun i j => D j (f i)/(f i:F))).det =
      (algebraMap L E (u:L))^(Fintype.card ι)*(Matrix.of (fun i j => T j (g i)/(g i:E))).det :=
  descended_determinant (K := K) (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (u := u) (D := D) (T := T) (compatible := compatible) (g := g) (lifted := lifted)
theorem check_descend_at_cost (φ : F →+* E) (W : ValuationSubring E) (u : Lˣ)
    (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=algebraMap L E (u:L)*T j (φ x))
    {d : ℕ} (index : Fin d ≃ ι) [FiniteDimensional F Ω[F⁄K]] (dim : Module.finrank F Ω[F⁄K]=d)
    (ω : ⋀[F]^d Ω[F⁄K]) (frame : determinantCoordinate (D ∘ index) ω=1)
    (g : ι → Eˣ) (lifted : ∀ i, ∃ (x : F) (c : Lˣ), φ x=algebraMap L E (c:L)*(g i:E))
    (a : F) (cost : W.valuation (φ a) ≤ W.valuation (algebraMap L E (u:L))^d *
      W.valuation (Matrix.of (fun i j => T j (g i)/(g i:E))).det) :
    InLogLattice (W.comap φ) 1 (a • ω) :=
  descend_at_cost (K := K) (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (W := W) (u := u) (D := D) (T := T) (compatible := compatible) (d := d) (index := index) (dim := dim) (ω := ω) (frame := frame) (g := g) (lifted := lifted) (a := a) (cost := cost)
theorem check_affine_lifted_cover (φ : F →+* E) (P : ProductChart L E ι)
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
      ∀ i, ∃ (x:F) (c:Lˣ), φ x=algebraMap L E (c:L)*(g i:E) :=
  affine_lifted_cover (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (P := P) (u := u) (q := q) (l := l) (c := c) (X := X) (Y := Y) (xmap := xmap) (ymap := ymap) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) (A₆ := A₆) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₆ := c₆) (W := W) (k := k) (anchor := anchor) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.Frame
open LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]
variable {φ : F →+* E} {P : ProductChart L E ι} {u : Lˣ}
theorem check_RawModel.shifted_explicit (B : RawModel φ P u) (k : ι) (S : Finset ι)
    (nk : k∉S) (sep : ∀ i∈S,P.x i≠P.x k) :
    let Q := translateFactors P k S nk sep
    let M (i : ι) := (B.Y i-B.Y k)/(B.X i-B.X k)
    let X (i : ι) := if i∈S then chordX B.A.a₁ B.A.a₂ (B.X k) (B.X i) (M i) else B.X i
    let Y (i : ι) := if i∈S then chordY B.A.a₁ B.A.a₃ (B.X k) (B.Y k) (M i) (X i) else B.Y i
    (∀ i, φ (X i)=(algebraMap L E (u:L))^2*Q.x i+B.q) ∧
      ∀ i, φ (Y i)=(algebraMap L E (u:L))^3*Q.y i+(algebraMap L E (u:L))^2*B.l*Q.x i+B.c :=
  RawModel.shifted_explicit (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (P := P) (u := u) (B := B) (k := k) (S := S) (nk := nk) (sep := sep)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.E1
variable {F E : Type} [Field F] [Field E]
theorem check_good_chart_coordinates {ι : Type} [Fintype ι] [DecidableEq ι] (P : Factors ι)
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
      ∀ j x, algebraMap P.K E (P.D j x)=(algebraMap C E (u:C))*Q.D j (algebraMap P.K E x) :=
  good_chart_coordinates (ι := ι) (P := P) (E := E) (U := U) (R := R) (B := B) (hu := hu) (hr := hr) (hb := hb)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M95.Frame Wave17.M94.Surface Wave16.M93.Native
variable {F : Type} [Field F] [CharZero F] [Algebra Q₂ F] {n : ℕ}
theorem check_square_anchors (R : ProductChart Q₂ F (Fin 2 ⊕ Fin n)) (eqE : R.curve=curve)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) (small : w 2<1) :
    ∃ f : Fin 2 → Fˣ, (∀ i k, R.D (.inr k) (f i)=0) ∧
      w 2^5≤w (Matrix.of (fun i j : Fin 2 => R.D (.inl j) (f i)/(f i:F))).det^4 :=
  square_anchors (F := F) (n := n) (R := R) (eqE := eqE) (Γ := Γ) (w := w) (small := small)
theorem check_interpolate_values {G : Type*} [LinearOrderedCommGroupWithZero G] (b t M : G)
    (n : ℕ) (hn : n≤4) (ht : 0<t) (first : t^n≤t^4*M) (second : b*t^(4*n)≤M^4) :
    b^(4-n)≤M^16 :=
  interpolate_values (G := G) (b := b) (t := t) (M := M) (n := n) (hn := hn) (ht := ht) (first := first) (second := second)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M95.Frame
variable {F L E : Type} [Field F] [CharZero F] [Algebra Q₂ F] [Field L] [Field E] [CharZero E] [Algebra L E]
variable {n : ℕ}
theorem check_short_pole_cover (hn : n≤4) (φ : F →+* E) (u : Lˣ)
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
      W.valuation 2^(4-n) ≤ W.valuation (Matrix.of (fun i j => Q.D j (g i)/(g i:E))).det^16 :=
  short_pole_cover (F := F) (L := L) (E := E) (n := n) (hn := hn) (φ := φ) (u := u) (Q := Q) (R := R) (eqE := eqE) (B := B) (compatible := compatible) (W := W) (hu := hu) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (poles := poles) (o₁ := o₁) (o₂ := o₂) (distinct := distinct) (slope := slope)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.Frame
variable {K F L E ι : Type} [Field K] [Field F] [Algebra K F] [Field L] [Field E] [Algebra L E]
    [Fintype ι] [DecidableEq ι]
theorem check_shear_compatible (φ : F →+* E) (t : E) (D : ι → Derivation K F F) (T : ι → Derivation L E E)
    (compatible : ∀ j x, φ (D j x)=t*T j (φ x)) (k : ι) (S : Finset ι) (j : ι) (x : F) :
    φ (shear D k S j x)=t*shear T k S j (φ x) :=
  shear_compatible (K := K) (F := F) (L := L) (E := E) (ι := ι) (φ := φ) (t := t) (D := D) (T := T) (compatible := compatible) (k := k) (S := S) (j := j) (x := x)
end Wave17.M95.Frame
end

noncomputable section
namespace Wave17.M95.E1
open Wave17.M95.Frame LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {F L E : Type} [Field F] [CharZero F] [Algebra Q₂ F] [Field L] [Field E] [CharZero E] [Algebra L E]
    {n : ℕ}
theorem check_power_chart_cover (φ : F →+* E) (u : Lˣ)
    (P : ProductChart L E (Fin 2 ⊕ Fin n)) (R : ProductChart Q₂ F (Fin 2 ⊕ Fin n))
    (eqE : R.curve=curve) (B : RawModel φ P u) (BX : B.X=R.x) (BY : B.Y=R.y) (BA : B.A=R.curve.baseChange F)
    (compatible : ∀ j x, φ (R.D j x)=(algebraMap L E (u:L))*P.D j (φ x))
    (W : ValuationSubring E) [CharP (IsLocalRing.ResidueField W) 2]
    (hu : W.valuation (algebraMap L E (u:L))^2=W.valuation 2)
    (a₁ a₂ a₃ a₄ a₆ : W)
    (coeff : (a₁:E)=algebraMap L E P.curve.a₁ ∧ (a₂:E)=algebraMap L E P.curve.a₂ ∧
      (a₃:E)=algebraMap L E P.curve.a₃ ∧ (a₄:E)=algebraMap L E P.curve.a₄ ∧ (a₆:E)=algebraMap L E P.curve.a₆)
    (red₁ : IsLocalRing.residue W a₁=0) (red₃ : IsLocalRing.residue W a₃≠0)
    : ∃ f : (Fin 2 ⊕ Fin n) → Fˣ, W.valuation 2^(8*(2+n)+(4-n)) ≤ W.valuation (φ (logDet R.D f))^16 :=
  power_chart_cover (F := F) (L := L) (E := E) (n := n) (φ := φ) (u := u) (P := P) (R := R) (eqE := eqE) (B := B) (BX := BX) (BY := BY) (BA := BA) (compatible := compatible) (W := W) (hu := hu) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃)
theorem check_short_chart_archive (hn : n≤4) (φ : F →+* E) (u : Lˣ)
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
    InLogLattice (W.comap φ) 1 (a • ω) :=
  short_chart_archive (F := F) (L := L) (E := E) (n := n) (hn := hn) (φ := φ) (u := u) (P := P) (R := R) (eqE := eqE) (B := B) (BX := BX) (BY := BY) (BA := BA) (compatible := compatible) (W := W) (hu := hu) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₆ := a₆) (coeff := coeff) (red₁ := red₁) (red₃ := red₃) (dim := dim) (ω := ω) (frame := frame) (a := a) (cost := cost)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
theorem check_power_cover (n : ℕ) :
    let P := powerFactors n
    ∀ V : ValuationSubring P.K, V.valuation 2<1 → ∃ f : (Fin 2 ⊕ Fin n) → P.Kˣ,
      V.valuation 2^(8*(2+n)+(4-n)) ≤ V.valuation (Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det^16 :=
  power_cover (n := n)
theorem check_short_power_upper (n : ℕ) (hn : n≤4) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∀ (V : ValuationSubring P.K), V.valuation 2<1 → ∀ a : P.K,
      V.valuation a^16≤V.valuation 2^(20+7*n) → InLogLattice V 1 (a • ω) :=
  short_power_upper (n := n) (hn := hn)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open LangSilvermanConjecture.Arithmetic.AbelianHeights
theorem check_component_necessary (n : ℕ) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ a : P.K, InLogLattice V 1 (a • ω) → V.valuation a^2≤V.valuation 2^(2+n) :=
  component_necessary (n := n)
theorem check_fivefold_integral_cut (k : ℕ) :
    let P := powerFactors 3
    let e := (finSumFinEquiv (m:=2) (n:=3)).symm
    let ω := exteriorPower.ιMulti P.K 5 (invariantForm P ∘ e)
    (∀ W : ValuationSubring P.K, W.valuation 2<1 → InLogLattice W 1 ((2:P.K)^k • ω)) ↔ 41≤16*k :=
  fivefold_integral_cut (k := k)
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.E1
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
theorem check_sharp_divisor (n : ℕ) :
    let P := powerFactors n
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ f : (Fin 2 ⊕ Fin n) → P.Kˣ, V.valuation (Matrix.of fun i j => P.D j (f i)/(f i:P.K)).det^16
        ≤ V.valuation 2^(8*(2+n)+(4-n)) :=
  sharp_divisor (n := n)
theorem check_sharp_archive_place (n : ℕ) :
    let P := powerFactors n
    let e := (finSumFinEquiv (m:=2) (n:=n)).symm
    let ω := exteriorPower.ιMulti P.K (2+n) (invariantForm P ∘ e)
    ∃ V : ValuationSubring P.K, (∀ c : Q₂, algebraMap Q₂ P.K c∈V ↔ ‖c‖≤1) ∧ V.valuation 2<1 ∧
      ∀ a : P.K, InLogLattice V 1 (a • ω) ↔ V.valuation a^16≤V.valuation 2^(8*(2+n)+(4-n)) :=
  sharp_archive_place (n := n)
theorem check_power_scalar_exact (n m k : ℕ) :
    dyadicTest (n+2) m k ↔ (8*(2+n)+(4-n))*m≤16*k :=
  power_scalar_exact (n := n) (m := m) (k := k)
theorem check_one_cost : fixedFieldCost 1=7/8 :=
  one_cost
theorem check_power_cost (n : ℕ) : fixedFieldCost (n+2)=(8*(2+n)+(4-n):ℕ)/ (16:ℝ) :=
  power_cost (n := n)
theorem check_sharp_profile :
    defect 1=3/8 ∧ defect 2=1/4 ∧ defect 3=3/16 ∧ defect 4=1/8 ∧
    defect 5=1/16 ∧ defect 6=0 ∧ fixedFieldCost 5=41/16 ∧ fixedFieldCost 6=3 :=
  sharp_profile
theorem check_exact_defect_ramp (d : ℕ) (h₂ : 2 ≤ d) (h₆ : d ≤ 6) :
    defect d = ((6-(d:ℝ))/4)*defect 2 :=
  exact_defect_ramp (d := d) (h₂ := h₂) (h₆ := h₆)
theorem check_stabilization_is_least : IsLeast {a : ℕ | ∀ d, a≤d → 1≤d → defect d=0} 6 :=
  stabilization_is_least
end Wave17.M95.E1
end

noncomputable section
namespace Wave17.M95.Consumer
open E1

/-- At tensor degree sixteen the half-slope alternative differs by one
power of two. The twofold tensor power already separates the two thresholds. -/
theorem fivefold_scalar_cut :
    dyadicTest 5 16 41 ∧ ¬dyadicTest 5 16 40 ∧ dyadicTest 5 2 6 ∧ ¬dyadicTest 5 2 5 := by
  constructor
  · exact (power_scalar_exact 3 16 41).2 (by decide)
  refine ⟨mt (power_scalar_exact 3 16 40).1 (by decide),
    (power_scalar_exact 3 2 6).2 (by decide),mt (power_scalar_exact 3 2 5).1 (by decide)⟩

theorem five_fails_six_attains :
    fixedFieldCost 5 > (5:ℝ)/2 ∧ fixedFieldCost 6 = 6*(1/2:ℝ) ∧
      IsLeast {a : ℕ | ∀ d, a≤d → 1≤d → defect d=0} 6 := by
  have f := power_cost 3
  have s := power_cost 4
  norm_num at f s
  exact ⟨by rw [f]; norm_num,by rw [s]; norm_num,stabilization_is_least⟩
end Wave17.M95.Consumer
end
