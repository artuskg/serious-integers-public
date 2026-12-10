# W11-02 · Reduce ERH to an explicit sequence of splitting fields

Use live Lean 4.34.1 and Mathlib v4.34.1 (`d13f23b7`). Verify the 41-member attachment `statements_only.tar` against SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. Compile the original source modules byte-for-byte. All inputs for the new theorem are here. The only imports are `Mathlib`, `DedekindConjecture` and `ExtendedRiemannHypothesis`.

## Locked result

Export these theorems with their exact types, in addition to the seed. Identifiers after `W11Zeta.` belong to your output namespace.

    theorem W11Zeta.box_reduction (q : DedekindConjecture.Quotient) :
      ExtendedRiemannHypothesis.Statement ↔ W11Zeta.CriticalBoxes
    theorem W11Zeta.archive_box_reduction (h : DedekindConjecture.Statement) :
      ExtendedRiemannHypothesis.Statement ↔ W11Zeta.CriticalBoxes

Use `CriticalBoxes` exactly as defined below. The entire regularization and zero condition are tested only on the splitting fields of `boxPoly m`, one for each natural `m`. This replaces the universal type/field quantifier by a prescribed sequence. The first box embeds into ℚ, so the rational regularization required by the intermediate `BoxTest` also follows from the tests. Discharge cofinality, splitting and the rational anchor internally.

`DedekindConjecture.lean` lines 10–13 quantify over both number fields and their algebra and provide an **entire** quotient agreeing with the zeta quotient in multiplied form on `1<Re s`. Lines 15–22 add the compositum clause. The first projection suffices. `ExtendedRiemannHypothesis.lean` lines 8–12 ask for a differentiable `Z` for *each* number field, agreeing with `(s−1)ζ_F` only on `1<Re s`, and force `Re s=1/2` at every zero with `0<Re s`. Retain these two different strict half-planes. The archive's `dedekindZeta` is defined by a Dirichlet series. Continue *entire witnesses* by uniqueness. Never divide by an unknown zeta value.

The seed proves upward regularization and downward inheritance of criticality, hence the equivalence with testing all finite Galois extensions, using a normal closure. It also proves that the fixed sequence suffices if it contains a multiple of every positive-degree monic rational polynomial and the selected products are nonzero. The new work is to **prove this last assertion for the literal product**, eliminating the premise entirely. The seed also recovers rational regularization from box zero. The remaining cofinality proof is essential.

## Cofinality proof

1. For each `m`, the product defining `boxPoly m` runs over `0≤j≤m` and all coefficient tuples `a : Fin j → Fin (2*m+1) × Fin (m+1)`. Its factor is `X^j+Σ_{i<j} C((aᵢ.first−m)/(aᵢ.second+1)) X^i` over ℚ. The subtraction is in ℚ. The nullary factor is 1. Entries include repetitions and zero coefficients. Prove every factor is monic, then every product is monic and nonzero. Multiplicities have no effect on splitting.
2. Given monic `p` of positive degree `j` choose `m` at least `j`, every `(p.coeff i).num.natAbs` and every `(p.coeff i).den` for `i<j`. Encode coefficient `v/d` in lowest terms by `(v+m, d−1)`. Prove both `Fin` bounds, including the negative-numerator boundary and `d=1`. Extensionality on coefficients, or the monic leading-term expansion, identifies the selected factor with `p`. Apply divisibility by a factor in each of the two finite products. In fact this works for **every** larger `m`. Suitable controls are `p=X²−2` at `m=2` and `p=X³−(3/2)X+1/5` at `m=5`. Avoid expanding the box numerically.
3. Apply `cover_of_divisors`, then `box_reduction_of_cover`. Use `anchor_of_first_box` to pass from `CriticalBoxes` to `BoxTest` and `.2` for the reverse projection. Apply `h.1` for the archive corollary. The seed uses a power basis, a root of its minimal polynomial and `PowerBasis.lift` to produce the embedding **from** the arbitrary field **into** the test field. Its upward step uses rational regularization before descending criticality. Reversing either map changes the assertion.
4. If time permits after the locked results, strengthen step 2 to eventually all `m` and prove the same equivalence when successful critical box tests occur on any unbounded subset of ℕ, including index zero in the tests or retaining the separate rational regularization. Supply the theorem for that actual quantifier.

The whole Dedekind statement supplies no critical-line control for the test fields. Even the identity of entire functions `w=u·z` allows `u=1` and `w=z=s−3/4`, a counterexample to a zeros-from-factorization argument for arbitrary analytic data. A separate zero theorem would be needed to remove `CriticalBoxes`. The promised result is the conditional equivalence above.

## Compiled starter

```lean
import Mathlib
import DedekindConjecture
import ExtendedRiemannHypothesis

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace W11Zeta
open NumberField Filter
open scoped Topology

def Regularizes (F : Type) [Field F] [NumberField F] (z : ℂ → ℂ) : Prop :=
  Differentiable ℂ z ∧ ∀ s : ℂ, 1 < s.re → z s = (s - 1) * dedekindZeta F s

def Critical (z : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → z s = 0 → s.re = 1 / 2

theorem unique_from_right {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (z₀ := (2 : ℂ))
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
  exact h s hs

theorem extend_up (q : DedekindConjecture.Quotient)
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {z : ℂ → ℂ} (hz : Regularizes F z) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ Regularizes L (fun s => u s * z s) := by
  obtain ⟨u, hu, hEuler⟩ := q F L
  refine ⟨u, hu, hu.mul hz.1, ?_⟩
  intro s hs
  change u s * z s = _
  rw [hz.2 s hs, ← hEuler s hs]
  ring

theorem critical_descends (q : DedekindConjecture.Quotient)
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {z w : ℂ → ℂ} (hz : Regularizes F z) (hw : Regularizes L w) (hcrit : Critical w) :
    Critical z := by
  obtain ⟨u, _, hprod⟩ := extend_up q F L hz
  have he := unique_from_right hprod.1 hw.1 (fun s hs => (hprod.2 s hs).trans (hw.2 s hs).symm)
  intro s hs hzero
  apply hcrit s hs
  rw [← he]
  simp [hzero]

theorem regularization_of_erh (h : ExtendedRiemannHypothesis.Statement)
    (F : Type) [Field F] [NumberField F] : ∃ z, Regularizes F z ∧ Critical z := by
  obtain ⟨z, hd, he, hc⟩ := h F
  exact ⟨z, ⟨hd, he⟩, hc⟩

open Polynomial in
noncomputable def boxPoly (m : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range (m+1), ∏ a : Fin j → Fin (2*m+1) × Fin (m+1),
    (X^j + ∑ i : Fin j, C ((((a i).1.val : ℚ) - m) / ((a i).2.val + 1)) * X^i.val)

instance boxNumberField (m : ℕ) : NumberField (boxPoly m).SplittingField := {}

def BoxTest : Prop :=
  (∃ z, Regularizes ℚ z) ∧ ∀ m : ℕ,
    ∃ z, Regularizes (boxPoly m).SplittingField z ∧ Critical z

theorem box_forward (h : ExtendedRiemannHypothesis.Statement) : BoxTest := by
  obtain ⟨z, hz, _⟩ := regularization_of_erh h ℚ
  exact ⟨⟨z, hz⟩, fun m => regularization_of_erh h (boxPoly m).SplittingField⟩

end W11Zeta
#print axioms W11Zeta.unique_from_right
#print axioms W11Zeta.extend_up
#print axioms W11Zeta.critical_descends
#print axioms W11Zeta.regularization_of_erh
#print axioms W11Zeta.box_forward

namespace W11Zeta
open NumberField

theorem galois_reduction (q : DedekindConjecture.Quotient) :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
        ∃ z, Regularizes L z ∧ Critical z := by
  constructor
  · intro h L _ _ _
    exact regularization_of_erh h L
  · intro h F _ _
    obtain ⟨z, hz, _⟩ := h ℚ
    obtain ⟨u, _, hu⟩ := extend_up q ℚ F hz
    let L := IntermediateField.normalClosure ℚ F (AlgebraicClosure F)
    let : NumberField L := {}
    let : IsAlgClosure ℚ (AlgebraicClosure F) :=
      ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)⟩
    let : IsGalois ℚ L := IsGalois.normalClosure ℚ F (AlgebraicClosure F)
    obtain ⟨w, hw, hcrit⟩ := h L
    exact ⟨_, hu.1, hu.2, critical_descends q F L hu hw hcrit⟩

end W11Zeta

namespace W11Zeta
open NumberField

theorem box_reduction_of_cover (q : DedekindConjecture.Quotient)
    (cover : ∀ (F : Type) [Field F] [NumberField F], ∃ m : ℕ,
      Nonempty (F →ₐ[ℚ] (boxPoly m).SplittingField)) :
    ExtendedRiemannHypothesis.Statement ↔ BoxTest := by
  refine ⟨box_forward, ?_⟩
  rintro ⟨⟨z, hz⟩, hbox⟩ F _ _
  obtain ⟨m, ⟨i⟩⟩ := cover F
  let : Algebra F (boxPoly m).SplittingField := i.toRingHom.toAlgebra
  obtain ⟨_, _, hv⟩ := extend_up q ℚ F hz
  obtain ⟨w, hw, hc⟩ := hbox m
  exact ⟨_, hv.1, hv.2, critical_descends q F (boxPoly m).SplittingField hv hw hc⟩

end W11Zeta
#print axioms W11Zeta.galois_reduction
#print axioms W11Zeta.box_reduction_of_cover

namespace W11Zeta
open NumberField Polynomial

theorem cover_of_divisors
    (divs : ∀ p : Polynomial ℚ, p.Monic → 0 < p.natDegree →
      ∃ m : ℕ, boxPoly m ≠ 0 ∧ p ∣ boxPoly m) (F : Type) [Field F] [NumberField F] :
    ∃ m : ℕ, Nonempty (F →ₐ[ℚ] (boxPoly m).SplittingField) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  let p := minpoly ℚ b.gen
  have hp : 0 < p.natDegree := minpoly.natDegree_pos b.isIntegral_gen
  obtain ⟨m, hm, hd⟩ := divs p (minpoly.monic b.isIntegral_gen) hp
  let L := (boxPoly m).SplittingField
  let i := algebraMap ℚ L
  have hsplit : (p.map i).Splits :=
    (Polynomial.SplittingField.splits (boxPoly m)).of_dvd
      ((Polynomial.map_ne_zero_iff i.injective).mpr hm) (Polynomial.map_dvd i hd)
  have hdeg : (p.map i).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt ((Polynomial.natDegree_pos_iff_degree_pos).mp hp)
  obtain ⟨y, hy⟩ := hsplit.exists_eval_eq_zero hdeg
  exact ⟨m, ⟨b.lift y (by simpa [Polynomial.aeval_def, Polynomial.eval_map, i, p] using hy)⟩⟩

end W11Zeta
#print axioms W11Zeta.cover_of_divisors

namespace W11Zeta
open NumberField Polynomial

def CriticalBoxes : Prop :=
  ∀ m : ℕ, ∃ z, Regularizes (boxPoly m).SplittingField z ∧ Critical z

theorem box_zero : boxPoly 0 = 1 := by
  classical
  simp [boxPoly]

theorem anchor_of_first_box (q : DedekindConjecture.Quotient)
    (h : CriticalBoxes) : BoxTest := by
  obtain ⟨z, hz, _⟩ := h 0
  have hs : ((boxPoly 0).map (algebraMap ℚ ℚ)).Splits := by simp [box_zero]
  let i : (boxPoly 0).SplittingField →ₐ[ℚ] ℚ := Polynomial.SplittingField.lift (boxPoly 0) hs
  let : Algebra (boxPoly 0).SplittingField ℚ := i.toRingHom.toAlgebra
  obtain ⟨_, _, hr⟩ := extend_up q (boxPoly 0).SplittingField ℚ hz
  exact ⟨⟨_, hr⟩, h⟩

end W11Zeta
#print axioms W11Zeta.box_zero
#print axioms W11Zeta.anchor_of_first_box
```

## Return

Compile your complete single module with the installed `lean` and replay it by name with `leanchecker -v`. Require zero warnings and errors, positive `maxHeartbeats≤1600000`, and `#print axioms` for every exported theorem. The transitive axiom set of each candidate declaration must be a subset of `{propext, Classical.choice, Quot.sound}`. Exclude admissions, custom axioms, unsafe code and dependencies on either lowercase archive `statement`. Put the live compilation and replay receipt in a short Lean comment. Deliver the entire source in exactly one closed Markdown fence tagged `lean` with no surrounding text. Report any remaining obligation inside the comment if a new result stops short of the locked target.
