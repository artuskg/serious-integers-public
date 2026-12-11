import Wave16_M93_Universal78_RootStack_QuarticSI04b_And_BuiumMedian

/-! # Module 93 · Importing theorem signatures and arithmetic controls -/

set_option warningAsError true
set_option autoImplicit false

section
noncomputable section
set_option maxHeartbeats 1800000
open Polynomial
open scoped Polynomial
namespace Wave16.M93.RootStack
example (q r : ℕ) (hr : r < 8) :
    (2:Z₂)^Wave16.LaneA.wildOrder (8*q+r) = 2^(7*q+r) :=
  graded_degree (q := q) (r := r) (hr := hr)

example :
    (Ideal.span {(2:Z₂)^Wave16.LaneA.wildOrder 1} : Ideal Z₂)^8 <
      Ideal.span {(2:Z₂)^Wave16.LaneA.wildOrder 8} :=
  eighth_image_strict

example : A^8 = 2*C₈ :=
  relation

example : π^8 = 2 :=
  ramification

example :
    realization A = C π * X ∧ realization C₈ = X^8 :=
  realization_generators

example (r : R) : (invariantEquiv r : O'[X]) = realization r :=
  invariantEquiv_apply (r := r)

example : ¬ ∃ φ : R →+* R, ∀ x, (2:R) ∣ φ x - x^2 :=
  no_frobenius_lift

example (d : Z₂[X]) :
    2*d = expand Z₂ 2 (X^8-2) - (X^8-2)^2 ↔ d = 2*X^8-3 :=
  bk_delta (d := d)

example :
    IsUnit (2*(PowerSeries.X : PowerSeries Z₂)^8-3) ∧
    (2*(X:Z₂[X])^8-3).map (PadicInt.toZMod (p:=2)) = 1 :=
  bk_unit_and_residue

example : gradedMap A=C 2*X ∧ gradedMap C₈=C ((2:Z₂)^7)*X^8 :=
  graded_generators

example (f : Z₂[X]) :
    f∈gradedMap.range ↔ ∀ m, (2:Z₂)^Wave16.LaneA.wildOrder m ∣ f.coeff m :=
  graded_membership (f := f)

example (z : R) : (gradedEquiv z : Z₂[X])=gradedMap z :=
  gradedEquiv_apply (z := z)

example :
    ¬ ∃ δ : R → R, δ 0=0 ∧ δ 1=0 ∧
      (∀ x y,δ (x+y)=δ x+δ y-x*y) ∧
      (∀ x y,δ (x*y)=x^2*δ y+y^2*δ x+2*δ x*δ y) :=
  no_two_derivation

end Wave16.M93.RootStack
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open Polynomial
open scoped Polynomial IntermediateField LaurentSeries NNReal nonZeroDivisors
namespace Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
variable (w : Valuation L Γ) (D : Derivation F L L) (s : Γ)
example {x y : L} (hx : bounded w D s x) (hy : bounded w D s y) :
    bounded w D s (x*y) :=
  bounded_mul (x := x) (y := y) (hx := hx) (hy := hy)

example {x y : L} (hx : bounded w D s x) (hy : bounded w D s y) :
    bounded w D s (x/y) :=
  bounded_div (x := x) (y := y) (hx := hx) (hy := hy)

example {ι : Type*} (I : Finset ι) (f : ι → L)
    (good : ∀ i ∈ I, bounded w D s (f i))
    (sep : ∀ i ∈ I, ∀ j ∈ I, f i ≠ 0 → f j ≠ 0 → w (f i)=w (f j) → i=j) :
    bounded w D s (∑ i ∈ I, f i) ∧ ((∑ i ∈ I, f i) ≠ 0 →
      ∃ i ∈ I, f i ≠ 0 ∧ w (∑ j ∈ I, f j)=w (f i)) :=
  orthogonal_sum (ι := ι) (I := I) (f := f) (good := good) (sep := sep)

example (q : Γ) (qp : 0<q) (ql : q<1) (S : Subfield L)
    (d : ℕ) (step next weight : ℤ)
    (old : layer w D s q step S) (x : L) (gx : bounded w D s x) (wx : w x=q^weight)
    (P : S[X]) (hm : P.Monic) (deg : P.natDegree=d) (dn : 0<d) (rel : aeval x P=0)
    (classes : ∀ i < d, ∀ j < d, ∀ u v : ℤ, step*u+(i:ℤ)*weight=step*v+(j:ℤ)*weight → i=j)
    (grid : ∀ (i : ℕ) (u : ℤ), ∃ k : ℤ, step*u+(i:ℤ)*weight=next*k) :
    layer w D s q next (IntermediateField.adjoin S {x}).toSubfield :=
  adjoin_layer (q := q) (qp := qp) (ql := ql) (S := S) (d := d) (step := step) (next := next) (weight := weight) (old := old) (x := x) (gx := gx) (wx := wx) (P := P) (hm := hm) (deg := deg) (dn := dn) (rel := rel) (classes := classes) (grid := grid)

example {K M G : Type} [Field K] [Field M] [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) (j : K →+* M) :
    ∃ O : ValuationSubring M, v.IsEquiv (O.valuation.comap j) :=
  extend_place (K := K) (M := M) (G := G) (v := v) (j := j)

example (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (z : L)
    (tr : Transcendental F z) :
    ∃ O : ValuationSubring L, gaussAt O.valuation v z :=
  gauss_exists (v := v) (na := na) (z := z) (tr := tr)

example {v : AbsoluteValue F ℝ} {z : L} (H : gaussAt w v z) (a b : F) :
    w (algebraMap F L a) ≤ w (algebraMap F L b) ↔ v a ≤ v b :=
  gauss_constants (v := v) (z := z) (H := H) (a := a) (b := b)

example {v : AbsoluteValue F ℝ} {z : L} (H : gaussAt w v z) : w z = 1 :=
  gauss_unit (v := v) (z := z) (H := H)

example {v : AbsoluteValue F ℝ} {z : L} (na : IsNonarchimedean v) (H : gaussAt w v z)
    (q : Γ) (qp : q ≠ 0) (step : ℤ)
    (coeffs : ∀ a : F, a ≠ 0 → ∃ k : ℤ, w (algebraMap F L a)=q^(step*k))
    (dz : w (D z) ≤ s) : layer w D s q step (F⟮z⟯).toSubfield :=
  gauss_layer (v := v) (z := z) (na := na) (H := H) (q := q) (qp := qp) (step := step) (coeffs := coeffs) (dz := dz)

example (a b t : L) (r : Γ) (rpos : 0<r)
    (rel : t^2+a*t=b) (small : w a < r) (rhs : w b=r^2) : w t=r :=
  quadratic_weight (a := a) (b := b) (t := t) (r := r) (rpos := rpos) (rel := rel) (small := small) (rhs := rhs)

end Wave16.M93.ValuedChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open SharpMordellConjecture.Arithmetic
open scoped LaurentSeries
namespace Wave16.M93.Quartic
example :
    ¬ MilnorWood.IsIntegralForm 4 Wave10Certification.E0.A
      (8*Wave10Certification.E0.w^4) (Rat.AbsoluteValue.padic 2) :=
  rational_rejection

variable {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
example (t x y : K) (ht : t^4 = 2) :
    ((t^3*y)^2 = (t^2*x)^3-2*(t^2*x) ↔ y^2=x^3-x) ∧
      ∀ ω : K, 8*(ω/t)^4=4*ω^4 :=
  rescale (t := t) (x := x) (y := y) (ht := ht)

example (t x y : K) (ht : t^4=2) (he : y^2=x^3-x) :
    (Y t x y)^2+2*(slope t*d t x+d₀ t)*Y t x y =
      d t x*(P t x-4*t*d₀ t)/3 - 2*c t*t*(d t x)^2 :=
  quadratic (t := t) (x := x) (y := y) (ht := ht) (he := he)

example (D : Derivation k K K) (t x y : K) (ht : t^4=2) (hd : D t=0)
    (hx : D x=2*y) (hy : D y=3*x^2-1) :
    D (d t x)=2*y ∧ D (P t x)=12*d t x*y ∧ D (Y t x y)=P t x-4*c t*t*d t x-2*slope t*Y t x y :=
  differentials (D := D) (t := t) (x := x) (y := y) (ht := ht) (hd := hd) (hx := hx) (hy := hy)

example (r l : K) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r) :
    l ≠ 0 ∧ ((3*r^2-1)/(2*l))^2=3*r ∧ (r^2-1)^2=4/3 :=
  flex_data (r := r) (l := l) (hr := hr) (hl := hl)

example (u r l : K) (hu : u^2=2) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r) :
    let s := (3*r^2-1)/(2*l)
    (good u r l).Δ=1 ∧
    (∀ X Z : K, (l+s*u^2*X+u^3*Z)^2=(r+u^2*X)^3-(r+u^2*X) ↔
      Z^2+(2*s/u)*X*Z+(2*l/u^3)*Z=X^3) ∧
    ∀ ω : K, 4*(ω/u)^4=ω^4 :=
  good_model (u := u) (r := r) (l := l) (hu := hu) (hr := hr) (hl := hl)

example [IsAlgClosed K] :
    ∃ u r l : K, u^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ l^2=r^3-r ∧ (good u r l).Δ=1 :=
  exists_good_model

end Wave16.M93.Quartic
namespace Wave16.M93.EvenChart
variable {k K : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
example (D : Derivation k K K) (B C a x y e : K) (ha : D a=0) (he : D e=0)
    (curve : y^2=x^3+B*x+C) (dx : D x=2*y) (dy : D y=3*x^2+B) (hne : x-a ≠ 0) :
    let q := x-a
    let t := y/q
    let s := 2*q+3*a-t^2
    let E := a^3+B*a+C
    s^2=t^4-6*a*t^2-3*a^2-4*B-4*E/q ∧
    D t=s-E/q^2 ∧ D (h e t)=(6*t+2-2*e)*D t ∧
    D (z e t s) = -2*h e t-6*a*t-2*(t+1)*z e t s+2*E*(1+2*t)/q^2 :=
  chart (D := D) (B := B) (C := C) (a := a) (x := x) (y := y) (e := e) (ha := ha) (he := he) (curve := curve) (dx := dx) (dy := dy) (hne := hne)

example (B C : ℚ) (hb : B≠0) :
    (-C/B)^3+B*(-C/B)+C = -(C^3/B^3) :=
  rational_center (B := B) (C := C) (hb := hb)

example (n k t s : K)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*(-1+8*k)) :
    let H := h 1 t
    let Z := z 1 t s
    Z^2+(2*H/3+4*t-8/3)*Z+
      (H*(8*n+4*t/3)-16*t/3+32*k+16*n*(3*n+1))=0 :=
  plus_quadratic (n := n) (k := k) (t := t) (s := s) (hs := hs)

example (n k t s : K)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*(3+8*k)) :
    let H := h (-1) t
    let Z := z (-1) t s
    Z^2+(2*H/3+4*t/3+8/3)*Z+
      (H*(8*n+4*t/3+8/9)+16*(1-18*n)*t/9+32*k+16*n*(3*n-1)+128/9)=0 :=
  minus_quadratic (n := n) (k := k) (t := t) (s := s) (hs := hs)

example (n k : ℤ_[2]) :
    (32:ℤ_[2]) ∣ 32*k+16*n*(3*n+1) ∧
    (32:ℤ_[2]) ∣ 9*(32*k+16*n*(3*n-1))+128 :=
  parity_defects (n := n) (k := k)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Stratum
open WeierstrassCurve Polynomial SzpiroConjecture.Corollaries.ConductorCount
open scoped Polynomial
example {R : Type*} [CommRing R] (B C : R) :
    (short B C).Δ = -16*(4*B^3+27*C^2) ∧ (short B C).c₄ = -48*B :=
  short_invariants (R := R) (B := B) (C := C)

example (B C : Z₂) (hb : (4:Z₂) ∣ B-3) (hc : (4:Z₂) ∣ C) :
    IsTateForm (translated B C) .typeIII ∧
    (short B C).Δ.valuation = 6 ∧
    5 ∈ oggValues ((short B C).baseChange Q₂) :=
  tate_and_ogg (B := B) (C := C) (hb := hb) (hc := hc)

example (B C : Z₂) (hb : (4:Z₂) ∣ B-3) (hc : (4:Z₂) ∣ C) :
    let E := short (B:Q₂) (C:Q₂)
    ∃ _ : E.IsElliptic, Padic.addValuation (p:=2) (E.j-1728) =
      2 • Padic.addValuation (p:=2) (C:Q₂) + 4 ∧
      8 ≤ Padic.addValuation (p:=2) (E.j-1728) :=
  j_distance (B := B) (C := C) (hb := hb) (hc := hc)

example (B C : Z₂) (hb : (4:Z₂) ∣ B-3) (hc : (4:Z₂) ∣ C) :
    ∃! a : Z₂, (4:Z₂) ∣ a ∧ a^3+B*a+C=0 :=
  even_root (B := B) (C := C) (hb := hb) (hc := hc)

end Wave16.M93.Stratum
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Stratum
open WeierstrassCurve SzpiroConjecture.Corollaries.ConductorCount
example (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) :
    conductorExponent ((short B C).baseChange Q₂)=5 :=
  conductor_five (B := B) (C := C) (hb := hb) (hc := hc)

example (W : WeierstrassCurve Z₂) (tate : IsTateForm W .typeIII)
    (ord : W.Δ.valuation=6) :
    ∃ (B C : Z₂) (T : VariableChange Z₂), T.u=1 ∧ T • W=short B C ∧
      (4:Z₂)∣B-3 ∧ (4:Z₂)∣C :=
  short_normal_form (W := W) (tate := tate) (ord := ord)

example (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) :
    let f := conductorExponent ((short B C).baseChange Q₂)
    f=5 ∧ f-2=3 :=
  conductor_and_wild (B := B) (C := C) (hb := hb) (hc := hc)

end Wave16.M93.Stratum
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open scoped Polynomial IntermediateField NNReal
open Polynomial
namespace Wave16.M93.Quartic
open ValuedChart
example : τ^4=2 :=
  fourth_power

example (a : Field₄) (hn : a ≠ 0) :
    ∃ k : ℤ, place a=(place τ)^k :=
  place_discrete (a := a) (hn := hn)

example : localRoot^4=2 :=
  local_fourth_power

example (a : LocalField₄) (hn : a≠0) :
    ∃ k : ℤ, localPlace a=(localPlace localRoot)^k :=
  local_place_discrete (a := a) (hn := hn)

example : place 2 = (2:ℝ)⁻¹ :=
  place_two

end Wave16.M93.Quartic
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Quartic
open ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation L Γ) (D : Derivation F L L) (t x y : L) (g : Γ)
    (gp : 0<g) (gl : g<1) (v2 : w 2=g^16) (v3 : w 3=1) (ht : t^4=2)
    (curve : y^2=x^3-x) (vw : w (P t x)=g^32)
    (dt : D t=0) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    w (d t x)=g^14 ∧ w (Y t x y)=g^23 ∧ w y=g^8 ∧
    w (D (d t x))=g^24 ∧ w (D (P t x))=g^54 ∧ w (D (Y t x y))=g^32 :=
  chart_weights (w := w) (D := D) (t := t) (x := x) (y := y) (g := g) (gp := gp) (gl := gl) (v2 := v2) (v3 := v3) (ht := ht) (curve := curve) (vw := vw) (dt := dt) (dx := dx) (dy := dy)

example (w : Valuation L Γ) (D : Derivation F L L) (T : F) (t x y : L)
    (ht0 : algebraMap F L T=t) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^16) (v3 : w 3=1) (ht : t^4=2) (curve : y^2=x^3-x)
    (vF : AbsoluteValue F ℝ) (na : IsNonarchimedean vF) (H : gaussAt w vF (P t x/4))
    (co : ∀ a : F, a≠0 → ∃ k : ℤ, w (algebraMap F L a)=g^(4*k))
    (dx : D x=2*y) (dy : D y=3*x^2-1) :
    ∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f) ≤ g^9 :=
  chart_all_functions (w := w) (D := D) (T := T) (t := t) (x := x) (y := y) (ht0 := ht0) (g := g) (gp := gp) (gl := gl) (v2 := v2) (v3 := v3) (ht := ht) (curve := curve) (vF := vF) (na := na) (H := H) (co := co) (dx := dx) (dy := dy)

end Wave16.M93.Quartic
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open Polynomial SharpMordellConjecture.Arithmetic KaehlerDifferential
open scoped Polynomial LaurentSeries IntermediateField TensorProduct
namespace Wave16.M93.Native
open ValuedChart
variable {F L : Type} [Field F] [Field L] [Algebra F L]
example (x y : F⸨X⸩) :
    (field x y).toSubfield = Subfield.closure (ring x y : Set F⸨X⸩) :=
  field_eq (x := x) (y := y)

example (x y : F⸨X⸩) (m n : ℕ) (v : AbsoluteValue F ℝ)
    (h : SmoothCurve.IsLogarithmic ((n : field x y) • SmoothCurve.power F m (omega x y)) v) :
    MilnorWood.IsIntegralForm m (ring x y) ((n:F⸨X⸩)*differential x y^m) v :=
  integral_of_logarithmic (x := x) (y := y) (m := m) (n := n) (v := v) (h := h)

example (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (z : L)
    (tr : Transcendental F z) (π : F) (np : π ≠ 0) (sm : v π < 1) (n : ℕ) (hn : 0<n) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w (algebraMap F L π)=g^n ∧ gaussAt w v z :=
  scaled_gauss (v := v) (na := na) (z := z) (tr := tr) (π := π) (np := np) (sm := sm) (n := n) (hn := hn)

example {x : F⸨X⸩} (hx : x.order < 0) : Transcendental F x :=
  negative_order_transcendental (x := x) (hx := hx)

example [CharZero F] (D : Derivation F L L) {u : L}
    (ne : D u ≠ 0) : Transcendental F u :=
  transcendental_of_deriv (D := D) (u := u) (ne := ne)

example [CharZero F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (x y : F⸨X⸩) (m n : ℕ) (v : AbsoluteValue F ℝ) (w : Valuation F⸨X⸩ Γ)
    (base : ∀ a : F, w (algebraMap F F⸨X⸩ a) ≤ 1 ↔ v a ≤ 1)
    (frame : differential x y ≠ 0) (s : Γ)
    (rates : ∀ f ∈ field x y, w ((scaleD (differential x y)⁻¹ (seriesD F)) f / f) ≤ s)
    (cut : s^m < w (n:F⸨X⸩)) :
    ¬ MilnorWood.IsIntegralForm m (ring x y) ((n:F⸨X⸩)*differential x y^m) v :=
  reject (Γ := Γ) (x := x) (y := y) (m := m) (n := n) (v := v) (w := w) (base := base) (frame := frame) (s := s) (rates := rates) (cut := cut)

end Wave16.M93.Native
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Quartic
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation K Γ) (dyadic : w 2<1)
    (u r l : K) (hu : u^2=2) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r) :
    let E := good u r l
    w E.a₁<1 ∧ w E.a₃=1 ∧ E.Δ=1 :=
  good_integral (w := w) (dyadic := dyadic) (u := u) (r := r) (l := l) (hu := hu) (hr := hr) (hl := hl)

end Wave16.M93.Quartic
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Stratum
open scoped LaurentSeries PowerSeries
variable {F : Type} [Field F] [CharZero F]
example (B C : F) : branch B C^2=1+radicand B C :=
  branch_square (B := B) (C := C)

example (B C : F) :
    (chartY B C)^2=(chartX F)^3+algebraMap F F⸨X⸩ B*chartX F+algebraMap F F⸨X⸩ C ∧
    chartY B C≠0 ∧ Native.seriesD F (chartX F)≠0 :=
  laurent_model (B := B) (C := C)

end Wave16.M93.Stratum
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open scoped LaurentSeries IntermediateField Polynomial
open SharpMordellConjecture.Arithmetic Polynomial
namespace Wave16.M93.Quartic
open ValuedChart Native
variable {L : Type} [Field L] [CharZero L]
example : IsNonarchimedean place :=
  place_nonarchimedean

example {F : Type} [Field F] [CharZero F] (T : F) (v : AbsoluteValue F ℝ)
    (t4 : T^4=2) (v2 : v 2=(2:ℝ)⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a : F, a≠0 → ∃ k : ℤ, v a=(v T)^k) [Algebra F L]
    (D : Derivation F L L) (x y : L) (curve : y^2=x^3-x)
    (yn : y≠0) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^16 ∧ w (algebraMap F L T)=g^4 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f) ≤ g^9) :=
  quartic_place_over (F := F) (T := T) (v := v) (t4 := t4) (v2 := v2) (na := na) (grid := grid) (D := D) (x := x) (y := y) (curve := curve) (yn := yn) (dx := dx) (dy := dy)

example [Algebra Field₄ L] (D : Derivation Field₄ L L) (x y : L) (curve : y^2=x^3-x)
    (yn : y≠0) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^16 ∧ w (algebraMap Field₄ L τ)=g^4 ∧
      (∀ a, w (algebraMap Field₄ L a)≤1 ↔ place a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin Field₄ {x,y}, w (D f/f) ≤ g^9) :=
  quartic_place (D := D) (x := x) (y := y) (curve := curve) (yn := yn) (dx := dx) (dy := dy)

open Wave10Certification.E0 in
example :
    ¬ logTest x y 4 8
      (Rat.AbsoluteValue.padic 2) :=
  rational_log_rejection

local instance : CharZero Series := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=Field₄)).injective
example : y₀^2=x₀^3-2*x₀ :=
  catalan_equation

variable {F : Type} [Field F] [CharZero F]
local instance consumerQuarticSeriesCharZero : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective
example (T : F) (v : AbsoluteValue F ℝ)
    (t4 : T^4=2) (v2 : v 2=(2:ℝ)⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a : F, a≠0 → ∃ k : ℤ, v a=(v T)^k)
    (x₀ y₀ : F⸨X⸩) (equation : y₀^2=x₀^3-2*x₀)
    (yn : y₀≠0) (deriv : seriesD F x₀≠0) :
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x₀ y₀) (8*differential x₀ y₀^4) v ∧
    ¬ logTest x₀ y₀ 4 8 v :=
  quartic_rejection_over (T := T) (v := v) (t4 := t4) (v2 := v2) (na := na) (grid := grid) (x₀ := x₀) (y₀ := y₀) (equation := equation) (yn := yn) (deriv := deriv)

example :
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x₀ y₀) (8*differential x₀ y₀^4) place ∧
    ¬ logTest x₀ y₀ 4 8 place :=
  quartic_rejection

example :
    let x := Stratum.chartX LocalField₄
    let y := Stratum.chartY (-2:LocalField₄) 0
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*differential x y^4) localPlace ∧
    ¬ logTest x y 4 8 localPlace :=
  complete_quartic_rejection

end Wave16.M93.Quartic
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open Polynomial
open scoped Polynomial IntermediateField LaurentSeries
open SharpMordellConjecture.Arithmetic
namespace Wave16.M93.Quartic
example : Module.finrank ℚ Field₄=4 ∧ Module.finrank ℚ_[2] LocalField₄=4 :=
  quartic_degrees

example :
    let x := Stratum.chartX Field₄
    let y := Stratum.chartY (-2:Field₄) 0
    ¬ MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*Native.differential x y^4) place ∧
    ¬ Native.logTest x y 4 8 place :=
  quartic_standard_rejection

end Wave16.M93.Quartic
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.EvenChart
open Polynomial ValuedChart
open scoped Polynomial IntermediateField
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation L Γ) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^8) (U p b k m j c e a r t : L)
    (vU : w U=1) (vp : w p≤1) (vb : w b≤1) (vk : w k≤1) (vm : w m≤1)
    (vj : w j≤1) (vc : w c=1) (ve : w e=1) (va : w a≤g^16)
    (rel : numerator U p b k m r + denominator U j c r*t=0)
    (quad : 3*t^2+a*t=2*e+4*r) :
    w r=g ∧ w t=g^4 ∧ w (denominator U j c r)=1 :=
  uniformizer (w := w) (g := g) (gp := gp) (gl := gl) (v2 := v2) (U := U) (p := p) (b := b) (k := k) (m := m) (j := j) (c := c) (e := e) (a := a) (r := r) (t := t) (vU := vU) (vp := vp) (vb := vb) (vk := vk) (vm := vm) (vj := vj) (vc := vc) (ve := ve) (va := va) (rel := rel) (quad := quad)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.EvenChart
open ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1)
    (S : Subfield L) (U p b k m j c e a : S) (r t : L)
    (un : U≠0) (vR : w r=g) (dR : bounded w D (g^7) r) (old : layer w D (g^7) g 8 S)
    (rel : numerator (U:L) p b k m r + denominator (U:L) j c r*t=0)
    (quad : 3*t^2+(a:L)*t=2*(e:L)+4*r) :
    layer w D (g^7) g 1 (S⟮r⟯).toSubfield :=
  octic_layer (w := w) (D := D) (g := g) (gp := gp) (gl := gl) (S := S) (U := U) (p := p) (b := b) (k := k) (m := m) (j := j) (c := c) (e := e) (a := a) (r := r) (t := t) (un := un) (vR := vR) (dR := dR) (old := old) (rel := rel) (quad := quad)

example (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^8) (e a t s H Z U r : L) (ve : w e=1) (va : w a≤g^16)
    (sign : e=1 ∨ e= -1) (vU : w U=1) (vR : w r=g) (vt : w t=g^4)
    (hH : H=h e t) (hZ : Z=z e t s) (hr : H=4*r) (hz : Z=4*U*r^2)
    (dh : D H=(6*t+2-2*e)*s)
    (dz : D Z= -2*H-6*a*t-2*(t+1)*Z) :
    w (D H)=g^24 ∧ w (D Z)=g^25 ∧ bounded w D (g^7) r ∧ w (D U)≤g^7 :=
  lower_rates (w := w) (D := D) (g := g) (gp := gp) (gl := gl) (v2 := v2) (e := e) (a := a) (t := t) (s := s) (H := H) (Z := Z) (U := U) (r := r) (ve := ve) (va := va) (sign := sign) (vU := vU) (vR := vR) (vt := vt) (hH := hH) (hZ := hZ) (hr := hr) (hz := hz) (dh := dh) (dz := dz)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.EvenChart
open ValuedChart
variable {L : Type} [Field L] [CharZero L]
omit [CharZero L] in
example (p : Bool) (n k m t s E : L) (hm : 2*m=constantTerm p n k)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*shortB p k-4*E) :
    let H := h (sign p L) t
    let Z := z (sign p L) t s
    9*Z^2+(6*H+8*(-3*sign p L)+4*lin p L*t)*Z+
      (8*shift p n*H+32*m+12*H*t+16*last p n*t)+36*E=0 :=
  chart_polynomial (p := p) (n := n) (k := k) (m := m) (t := t) (s := s) (E := E) (hm := hm) (hs := hs)

example (p : Bool) (n k m t s U r : L) (hm : 2*m=constantTerm p n k)
    (hs : s^2=t^4-6*(4*n)*t^2-3*(4*n)^2-4*shortB p k)
    (hH : h (sign p L) t=4*r) (hZ : z (sign p L) t s=4*U*r^2) :
    numerator U 3 (-3*sign p L) (shift p n) m r + denominator U (lin p L) (last p n) r*t=0 :=
  octic_relation (p := p) (n := n) (k := k) (m := m) (t := t) (s := s) (U := U) (r := r) (hm := hm) (hs := hs) (hH := hH) (hZ := hZ)

example (p : Bool) (n k : ℤ_[2]) : ∃ m : ℤ_[2], 2*m=constantTerm p n k :=
  integral_parameters (p := p) (n := n) (k := k)

example (B : ℤ_[2]) (hb : (4:ℤ_[2])∣B-3) :
    ∃ (p : Bool) (k : ℤ_[2]), B=shortB p k :=
  choose_parity (B := B) (hb := hb)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.EvenChart
open ValuedChart
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]
omit [CharZero L] in
example (w : Valuation L Γ) (g : Γ) (gp : 0<g) (gl : g<1) (v2 : w 2=g^8)
    (e a t s H Z A B err dH dZ : L) (sign : e=1 ∨ e= -1) (va : w a≤g^16)
    (vt : w t=g^4) (hH : H=h e t) (hZ : Z=z e t s)
    (eq : Z^2+A*Z=B)
    (ha : w A≤ max (g^8*w H) (g^20)) (hb : w B≤ max (w H*g^20) (g^36))
    (herr : w err≤g^48)
    (dh : dH=(6*t+2-2*e)*(s-err))
    (dz : dZ= -2*H-6*a*t-2*(t+1)*Z+2*err*(1+2*t)) :
    (Z≠0 ∧ g^7≤w (dZ/Z)) ∨ (H≠0 ∧ g^7≤w (dH/H)) ∨ (Z=0 ∧ dZ≠0) ∨ (H=0 ∧ dH≠0) :=
  critical_cover (w := w) (g := g) (gp := gp) (gl := gl) (v2 := v2) (e := e) (a := a) (t := t) (s := s) (H := H) (Z := Z) (A := A) (B := B) (err := err) (dH := dH) (dZ := dZ) (sign := sign) (va := va) (vt := vt) (hH := hH) (hZ := hZ) (eq := eq) (ha := ha) (hb := hb) (herr := herr) (dh := dh) (dz := dz)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.EvenChart
open ValuedChart Polynomial
open scoped Polynomial IntermediateField
variable {F L : Type} [Field F] [Field L] [CharZero L] [Algebra F L]
variable {L : Type} [Field L] [CharZero L] [Algebra Q₂ L]
example (B C : Z₂) (bmod : (4:Z₂)∣B-3) (cmod : (4:Z₂)∣C)
    (D : Derivation Q₂ L L) (x y : L) (tx : Transcendental Q₂ x)
    (eq : y^2=x^3+algebraMap Q₂ L (B:Q₂)*x+algebraMap Q₂ L (C:Q₂))
    (dx : D x=2*y) (dy : D y=3*x^2+algebraMap Q₂ L (B:Q₂)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧
      (∀ a, w (algebraMap Q₂ L a)≤1 ↔ abs₂ a≤1) ∧
      ∀ f ∈ IntermediateField.adjoin Q₂ {x,y}, w (D f/f)≤g^7 :=
  local_lower (B := B) (C := C) (bmod := bmod) (cmod := cmod) (D := D) (x := x) (y := y) (tx := tx) (eq := eq) (dx := dx) (dy := dy)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.EvenChart
open ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1)
    (v2 : w 2=g^8) (p : Bool) (n k m B C a x y : L)
    (beq : B=shortB p k) (aeq : a=4*n) (hm : 2*m=constantTerm p n k)
    (vb : w B=1) (vc : w C≤g^16) (vn : w n≤1) (vm : w m≤1)
    (err : w (a^3+B*a+C)≤g^48) (cf : a∈(⊥ : IntermediateField F L))
    (curve : y^2=x^3+B*x+C) (yn : y≠0) (qn : x-a≠0) (dx : D x=2*y) (dy : D y=3*x^2+B) :
    ∃ f ∈ IntermediateField.adjoin F {x,y}, g^7≤w (D f/f) :=
  upper_witness (w := w) (D := D) (g := g) (gp := gp) (gl := gl) (v2 := v2) (p := p) (n := n) (k := k) (m := m) (B := B) (C := C) (a := a) (x := x) (y := y) (beq := beq) (aeq := aeq) (hm := hm) (vb := vb) (vc := vc) (vn := vn) (vm := vm) (err := err) (cf := cf) (curve := curve) (yn := yn) (qn := qn) (dx := dx) (dy := dy)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.EvenChart
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (j : F →+* ℚ_[2]) (B C : F) (b c : ℤ_[2]) (jb : j B=(b:ℚ_[2])) (jc : j C=(c:ℚ_[2]))
    (bmod : (4:ℤ_[2])∣b-3) (cmod : (4:ℤ_[2])∣c)
    (w : Valuation L Γ) (D : Derivation F L L) (g : Γ) (gp : 0<g) (gl : g<1) (v2 : w 2=g^8)
    (base : ∀ a, w (algebraMap F L a)≤1 ↔ ‖j a‖≤1)
    (x y : L) (tx : Transcendental F x) (yn : y≠0)
    (curve : y^2=x^3+algebraMap F L B*x+algebraMap F L C) (dx : D x=2*y) (dy : D y=3*x^2+algebraMap F L B) :
    ∃ f ∈ IntermediateField.adjoin F {x,y}, g^7≤w (D f/f) :=
  global_upper (j := j) (B := B) (C := C) (b := b) (c := c) (jb := jb) (jc := jc) (bmod := bmod) (cmod := cmod) (w := w) (D := D) (g := g) (gp := gp) (gl := gl) (v2 := v2) (base := base) (x := x) (y := y) (tx := tx) (yn := yn) (curve := curve) (dx := dx) (dy := dy)

end Wave16.M93.EvenChart
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Native
open scoped LaurentSeries IntermediateField TensorProduct
open KaehlerDifferential SharpMordellConjecture.Arithmetic
variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective
example (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) :
    let D := scaleD (differential x y)⁻¹ (seriesD F)
    differential x y ≠0 ∧ D x=2*y ∧ D y=3*x^2+algebraMap F F⸨X⸩ B :=
  normalized (B := B) (C := C) (x := x) (y := y) (curve := curve) (yn := yn) (dxn := dxn)

example (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) (u : field x y) :
    ∃ c : field x y, D F (field x y) u=c • omega x y ∧ seriesD F (u:F⸨X⸩)=(c:F⸨X⸩)*differential x y :=
  frame_coefficients (B := B) (C := C) (x := x) (y := y) (curve := curve) (yn := yn) (dxn := dxn) (u := u)

example (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) (m n : ℕ) (v : AbsoluteValue F ℝ)
    (h : MilnorWood.IsIntegralForm m (ring x y) ((n:F⸨X⸩)*differential x y^m) v) : logTest x y m n v :=
  logarithmic_of_integral (B := B) (C := C) (x := x) (y := y) (curve := curve) (yn := yn) (dxn := dxn) (m := m) (n := n) (v := v) (h := h)

end Wave16.M93.Native
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Stratum
open scoped LaurentSeries IntermediateField
open SharpMordellConjecture.Arithmetic Native ValuedChart
variable {F : Type} [Field F] [CharZero F]
local instance (K : Type) [Field K] [CharZero K] : CharZero K⸨X⸩ :=
  charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=K)).injective
example (j : F →+* Q₂) (v : AbsoluteValue F ℝ) (agree : ∀ a,v a=‖j a‖)
    (B C : F) (b c : Z₂) (jb : j B=b) (jc : j C=c) (hb : (4:Z₂)∣b-3) (hc : (4:Z₂)∣c)
    (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (xn : seriesD F x≠0) (m k : ℕ) :
    (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:F⸨X⸩)^k*differential x y^m) v ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) v ↔ 7*m≤8*k) :=
  universal_threshold (j := j) (v := v) (agree := agree) (B := B) (C := C) (b := b) (c := c) (jb := jb) (jc := jc) (hb := hb) (hc := hc) (x := x) (y := y) (curve := curve) (yn := yn) (xn := xn) (m := m) (k := k)

end Wave16.M93.Stratum
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open SharpMordellConjecture.Arithmetic
open scoped LaurentSeries
namespace Wave16.M93.Stratum
open Native
example (B C : ℤ) (hb : (4:ℤ)∣B-3) (hc : (4:ℤ)∣C) (m k : ℕ) :
    let x := chartX ℚ
    let y := chartY (B:ℚ) (C:ℚ)
    (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:ℚ⸨X⸩)^k*differential x y^m) (Rat.AbsoluteValue.padic 2) ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) (Rat.AbsoluteValue.padic 2) ↔ 7*m≤8*k) :=
  rational_stratum (B := B) (C := C) (hb := hb) (hc := hc) (m := m) (k := k)

example (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) (m k : ℕ) :
    let x := chartX Q₂
    let y := chartY (B:Q₂) (C:Q₂)
    (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) EvenChart.abs₂ ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) EvenChart.abs₂ ↔ 7*m≤8*k) :=
  local_stratum (B := B) (C := C) (hb := hb) (hc := hc) (m := m) (k := k)

example (B C : ℤ) (hb : (4:ℤ)∣B-3) (hc : (4:ℤ)∣C) : fourthTests B C :=
  fourth_threshold (B := B) (C := C) (hb := hb) (hc := hc)

example : fourthTests (-1) 4 ∧ fourthTests (-1) 256 ∧ fourthTests 3 8 :=
  benchmark_curves

end Wave16.M93.Stratum
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
open scoped LaurentSeries TensorProduct
open KaehlerDifferential
open SharpMordellConjecture.Arithmetic
namespace Wave16.M93.Stratum
open Native
example (B C a : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) (m : ℕ) :
    let x := chartX Q₂
    let y := chartY (B:Q₂) (C:Q₂)
    let K := Native.field x y
    (MilnorWood.IsIntegralForm m (Native.ring x y)
      (algebraMap Q₂ Q₂⸨X⸩ (a:Q₂)*differential x y^m) EvenChart.abs₂ ↔
      (2:Z₂)^Wave16.LaneA.wildOrder m∣a) ∧
    (SmoothCurve.IsLogarithmic (algebraMap Q₂ K (a:Q₂) • SmoothCurve.power Q₂ m (omega x y)) EvenChart.abs₂ ↔
      (2:Z₂)^Wave16.LaneA.wildOrder m∣a) :=
  local_coefficient_lattice (B := B) (C := C) (a := a) (hb := hb) (hc := hc) (m := m)

end Wave16.M93.Stratum
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Stratum
open Polynomial Native WeierstrassCurve SzpiroConjecture.Corollaries.ConductorCount
open scoped Polynomial LaurentSeries
open SharpMordellConjecture.Arithmetic
example (B C : Z₂) (hb : (4:Z₂)∣B-3) (hc : (4:Z₂)∣C) (f : Z₂[X]) :
    let x := chartX Q₂
    let y := chartY (B:Q₂) (C:Q₂)
    let K := Native.field x y
    (f ∈ RootStack.gradedMap.range ↔ ∀ m, MilnorWood.IsIntegralForm m (Native.ring x y)
        (algebraMap Q₂ Q₂⸨X⸩ ((f.coeff m:Z₂):Q₂)*differential x y^m) EvenChart.abs₂) ∧
    (f ∈ RootStack.gradedMap.range ↔ ∀ m, SmoothCurve.IsLogarithmic
        (algebraMap Q₂ K ((f.coeff m:Z₂):Q₂) • SmoothCurve.power Q₂ m (omega x y)) EvenChart.abs₂) :=
  native_graded_ring (B := B) (C := C) (hb := hb) (hc := hc) (f := f)

example (W : WeierstrassCurve Z₂) (h : IsTateForm W .typeIII) (vd : W.Δ.valuation=6) :
    ∃ (B C : Z₂) (T : VariableChange Z₂), T.u=1 ∧ T • W=short B C ∧
      (4:Z₂)∣B-3 ∧ (4:Z₂)∣C ∧ ∀ m k : ℕ,
      let x := chartX Q₂
      let y := chartY (B:Q₂) (C:Q₂)
      (MilnorWood.IsIntegralForm m (Native.ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) EvenChart.abs₂ ↔ 7*m≤8*k) ∧
      (logTest x y m (2^k) EvenChart.abs₂ ↔ 7*m≤8*k) :=
  tate_stratum (W := W) (h := h) (vd := vd)

end Wave16.M93.Stratum
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Quartic
open Native SharpMordellConjecture.Arithmetic
open scoped LaurentSeries IntermediateField
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
omit [CharZero K] in
example (w : Valuation K Γ) (v2 : w 2<1) (a b X Z : K) (va : w a<1) (vb : w b=1)
    (eq : Z^2+a*X*Z+b*Z=X^3) (xn : X≠0) :
    1≤w ((2*Z+a*X+b)/X) ∨ 1≤w ((3*X^2-a*Z)/Z) :=
  good_cover (w := w) (v2 := v2) (a := a) (b := b) (X := X) (Z := Z) (va := va) (vb := vb) (eq := eq) (xn := xn)

variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective
example (v : AbsoluteValue F ℝ) (v2 : v 2<1) (t u r l : F)
    (ht : t^4=2) (hu : u^2=2) (hr : 3*r^4-6*r^2-1=0) (hl : l^2=r^3-r)
    (x y : F⸨X⸩) (curve : y^2=x^3-2*x) (yn : y≠0) (dxn : seriesD F x≠0) :
    MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*differential x y^4) v ∧ logTest x y 4 8 v :=
  good_reduction_accepts (v := v) (v2 := v2) (t := t) (u := u) (r := r) (l := l) (ht := ht) (hu := hu) (hr := hr) (hl := hl) (x := x) (y := y) (curve := curve) (yn := yn) (dxn := dxn)

end Wave16.M93.Quartic
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Quartic
open Native SharpMordellConjecture.Arithmetic
open scoped LaurentSeries IntermediateField
example {K : Type} [Field K] [CharZero K] (t u r l X Z dX : K)
    (ht : t^4=2) (hu : u^2=2) :
    let s := (3*r^2-1)/(2*l)
    8*((t^2*u^2*dX)/(2*t^3*(l+s*u^2*X+u^3*Z)))^4 =
      (dX/(2*Z+(2*s/u)*X+(2*l/u^3)))^4 :=
  fourth_pullback (K := K) (t := t) (u := u) (r := r) (l := l) (X := X) (Z := Z) (dX := dX) (ht := ht) (hu := hu)

example :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra Field₄ E)
      (v : AbsoluteValue E ℝ) (u r l : E),
      (∀ a : Field₄,v (algebraMap Field₄ E a)=place a) ∧
      u^2=2 ∧ 3*r^4-6*r^2-1=0 ∧ l^2=r^3-r ∧ (good u r l).Δ=1 ∧
      let x := Stratum.chartX E
      let y := Stratum.chartY (-2:E) 0
      MilnorWood.IsIntegralForm 4 (Native.ring x y) (8*differential x y^4) v ∧ logTest x y 4 8 v :=
  finite_good_control

end Wave16.M93.Quartic
end
end

section
noncomputable section
set_option maxHeartbeats 1800000
namespace Wave16.M93.Buium
example {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (p : ℤ) * delta p a = a - a ^ p :=
  delta_exact (p := p) (hp := hp) (a := a)

example {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    (p : ℤ) * W p a b = a*b*(a^(p-1)-b^(p-1)) :=
  wronskian_exact (p := p) (hp := hp) (a := a) (b := b)

example {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {a b c : ℤ}
    (sum : a+b=c) (cop : IsCoprime a b) (hit : (p:ℤ) ∣ a*b*c) :
    ord p (W p a b) = ord p (a*b*c)-1 ∧
    ord p (W p a c) = ord p (a*b*c)-1 ∧ ord p (W p b c) = ord p (a*b*c)-1 :=
  odd_orders (p := p) (hp := hp) (ho := ho) (a := a) (b := b) (c := c) (sum := sum) (cop := cop) (hit := hit)

example {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {a b c : ℤ}
    (sum : a+b=c) (away : ¬ (p:ℤ) ∣ a*b*c) : a*b*c ∣ W p a b :=
  away_divides (p := p) (hp := hp) (ho := ho) (a := a) (b := b) (c := c) (sum := sum) (away := away)

example {a b c : ℤ} (sum : a+b=c) :
    W 2 a b = a*b*(a-b)/2 ∧ W 2 a c = -(a*b*c)/2 ∧ W 2 b c = -(a*b*c)/2 :=
  dyadic_values (a := a) (b := b) (c := c) (sum := sum)

example {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (sum : a+b=c) (cop : IsCoprime a b) (hit : (p:ℤ) ∣ a*b*c) :
    median (ord p (W p a b)) (ord p (W p a c)) (ord p (W p b c)) = ord p (a*b*c)-1 :=
  median_order (p := p) (hp := hp) (a := a) (b := b) (c := c) (sum := sum) (cop := cop) (hit := hit)

example {a b c : ℤ} (sum : a+b=c) (cop : IsCoprime a b) (nz : a*b*c≠0) :
    AbcInequalityRationals.AbcStatement.naturalRadical (a*b*c).natAbs =
      ∏ p ∈ (a*b*c).natAbs.primeFactors,
        p ^ (ord p (a*b*c) - median (ord p (W p a b)) (ord p (W p a c)) (ord p (W p b c))).toNat :=
  archive_radical (a := a) (b := b) (c := c) (sum := sum) (cop := cop) (nz := nz)

end Wave16.M93.Buium
end
end

section
noncomputable section
open Wave16.M93 Wave16.M93.RootStack Polynomial
open scoped Polynomial LaurentSeries

example : R ≃+* invariants := invariantEquiv
example : R ≃+* gradedMap.range := gradedEquiv
example : (2:Z₂)^Wave16.LaneA.wildOrder 9 = 2^8 :=
  graded_degree 1 1 (by decide)
example : ¬(2:Z₂)^Wave16.LaneA.wildOrder 4 ∣ (8:Z₂) := by
  have e : Wave16.LaneA.wildOrder 4=4 := by norm_num [Wave16.LaneA.wildOrder]
  rw [e]
  rintro ⟨b,h⟩
  have H := congrArg (PadicInt.toZModPow (p:=2) 4) h
  simp only [map_ofNat,map_mul,map_pow] at H
  change (8:ZMod 16)=2^4*_ at H
  rw [show (2:ZMod 16)^4=0 by decide,zero_mul] at H
  exact (by decide : (8:ZMod 16)≠0) H

example : (2:ℚ) < 4*(9/16:ℚ) ∧ (3:ℚ)<4*(13/16:ℚ) := by norm_num

example : Stratum.fourthTests 3 0 := Stratum.fourth_threshold _ _ (by decide) (by decide)
example : (∃ _ : (Stratum.short (-1:Stratum.Q₂) 0).IsElliptic,
    Padic.addValuation (p:=2) ((Stratum.short (-1:Stratum.Q₂) 0).j-1728)=⊤) := by
  obtain ⟨h,e,_⟩ := Stratum.j_distance (-1) 0 ⟨-1,by norm_num⟩ (dvd_zero _)
  exact ⟨h,e.trans (by simp [two_nsmul])⟩

open Buium

example : W 2 1 1=0 ∧ ord 2 (W 2 1 1)=⊤ ∧ W 2 1 2= -1 ∧
    median (ord 2 (W 2 1 1)) (ord 2 (W 2 1 2)) (ord 2 (W 2 1 2))=0 := by
  have h := median_order Nat.prime_two (a:=1) (b:=1) (c:=2) (by decide) isCoprime_one_left (by decide)
  have e : ord 2 (1*1*2)=1 := by
    change emultiplicity (2:ℤ) _=1
    norm_num only [one_mul]
    exact (Int.finiteMultiplicity_iff.mpr (by decide : (2:ℤ).natAbs≠1 ∧ (2:ℤ)≠0)).emultiplicity_self
  exact ⟨by decide,by simp [W,ord],by decide,by simpa only [e,tsub_self] using h⟩

example : W 3 1 8= -168 ∧ W 3 1 9= -240 ∧ W 3 8 9= -408 := by decide
example : W 5 1 3= -48 ∧ (12:ℤ)∣W 5 1 3 := by decide
example : W 2 (-3) 4=42 ∧ W 2 (-3) 1=6 ∧ W 2 4 1=6 := by decide
example : AbcInequalityRationals.AbcStatement.naturalRadical 72=6 := by
  unfold AbcInequalityRationals.AbcStatement.naturalRadical
  rw [show (72:ℕ)=2^3*3^2 by decide,Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,Nat.primeFactors_prime_pow (by decide) Nat.prime_three]
  decide
end
end
