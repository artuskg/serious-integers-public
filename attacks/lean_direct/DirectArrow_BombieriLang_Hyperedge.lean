import BombieriLangHeights
import BombieriLangConjecture
import BombieriLangHypersurface

/-!
# W5-04: partial namespace transport and source projections

UNCOMPILED SOURCE DRAFT.  The requested Lean 4.34.1 toolchain and Mathlib
are unavailable in this environment.  This file contains candidate structural
transport proofs and source-hypothesis projections only.  It does not claim the locked joint implication
or any of its four substantive intermediate implications.

The archive modules are imported without modification.  The transport proofs use definitional equality or structure elimination.
The final source fragments use only projections and these transports.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace W5_04_Transport

open MvPolynomial

namespace ConjectureHypersurface

theorem bounded_iff (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded g P ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded g P :=
  Iff.rfl

theorem exceptional_iff (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional e t ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional e t :=
  Iff.rfl

theorem algOfSize_iff (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g y x ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g y x :=
  Iff.rfl

theorem quotOfSize_iff (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w x ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w x :=
  Iff.rfl

section Forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

theorem wedgeD_eq (n : ℕ) (z : Fin n → K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD k n z =
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD k n z :=
  rfl

theorem pluriForm_eq (n m : ℕ) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m =
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m :=
  rfl

theorem isRegularOn_iff (n m : ℕ) (S : Set K)
    (ω : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn k n m S ω ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn k n m S ω :=
  Iff.rfl

theorem hasTrdeg_iff (n : ℕ) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg k K n ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg k K n :=
  Iff.rfl

theorem isDivisorial_iff (n : ℕ) (O : ValuationSubring K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial k n O ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial k n O :=
  Iff.rfl

theorem independentRatios_iff (n m : ℕ)
    (ω : Fin (n + 1) →
      BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios k n m ω ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios k n m ω :=
  Iff.rfl

theorem isGeneralType_iff (n : ℕ) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n :=
  Iff.rfl

theorem bigDivisorial_iff (m : ℕ) {n : ℕ} (t : Fin n → K) (f : Fin (n + 1) → K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial k m t f ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial k m t f :=
  Iff.rfl

end Forms

end ConjectureHypersurface

namespace HeightsHypersurface

theorem bounded_iff (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) :
    BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded g P ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded g P :=
  Iff.rfl

theorem exceptional_iff (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) :
    BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional e t ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional e t :=
  Iff.rfl

theorem algOfSize_iff (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) :
    BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g y x ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g y x :=
  Iff.rfl

theorem quotOfSize_iff (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) :
    BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w x ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w x :=
  Iff.rfl

section Forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

theorem wedgeD_eq (n : ℕ) (z : Fin n → K) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD k n z =
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD k n z :=
  rfl

theorem pluriForm_eq (n m : ℕ) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m =
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m :=
  rfl

theorem isRegularOn_iff (n m : ℕ) (S : Set K)
    (ω : BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn k n m S ω ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn k n m S ω :=
  Iff.rfl

theorem hasTrdeg_iff (n : ℕ) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg k K n ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg k K n :=
  Iff.rfl

theorem isDivisorial_iff (n : ℕ) (O : ValuationSubring K) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial k n O ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial k n O :=
  Iff.rfl

theorem independentRatios_iff (n m : ℕ)
    (ω : Fin (n + 1) →
      BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios k n m ω ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios k n m ω :=
  Iff.rfl

theorem isGeneralType_iff (n : ℕ) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n :=
  Iff.rfl

end Forms

end HeightsHypersurface

def toHypersurface {k : Type} [Field k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def toConjecture {k : Type} [Field k]
    (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem conjecture_roundtrip {k : Type} [Field k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) :
    toConjecture (toHypersurface V) = V := by
  cases V
  rfl

theorem hypersurface_roundtrip {k : Type} [Field k]
    (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) :
    toHypersurface (toConjecture V) = V := by
  cases V
  rfl

section FromConjecture

variable {k : Type} [Field k]
variable (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)

theorem toHypersurface_fracField :
    (toHypersurface V).FracField = V.FracField :=
  rfl

theorem toHypersurface_coord (i : Fin (V.M + 1)) :
    (toHypersurface V).coord i = V.coord i :=
  rfl

theorem toHypersurface_functionField :
    (toHypersurface V).functionField = V.functionField :=
  rfl

theorem toHypersurface_isPoint_iff {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) :
    (toHypersurface V).IsPoint x ↔ V.IsPoint x :=
  Iff.rfl

theorem toHypersurface_indeterminateValues (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues
        (toHypersurface V) θ hb =
      BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb :=
  rfl

end FromConjecture

section FromHypersurface

variable {k : Type} [Field k]
variable (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)

theorem toConjecture_fracField :
    (toConjecture V).FracField = V.FracField :=
  rfl

theorem toConjecture_coord (i : Fin (V.M + 1)) :
    (toConjecture V).coord i = V.coord i :=
  rfl

theorem toConjecture_functionField :
    (toConjecture V).functionField = V.functionField :=
  rfl

theorem toConjecture_isPoint_iff {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) :
    (toConjecture V).IsPoint x ↔ V.IsPoint x :=
  Iff.rfl

theorem toConjecture_indeterminateValues (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues
        (toConjecture V) θ hb =
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb :=
  rfl

end FromHypersurface

end W5_04_Transport

#print axioms W5_04_Transport.ConjectureHypersurface.isGeneralType_iff
#print axioms W5_04_Transport.ConjectureHypersurface.bigDivisorial_iff
#print axioms W5_04_Transport.HeightsHypersurface.isGeneralType_iff
#print axioms W5_04_Transport.conjecture_roundtrip
#print axioms W5_04_Transport.hypersurface_roundtrip
#print axioms W5_04_Transport.toHypersurface_functionField
#print axioms W5_04_Transport.toHypersurface_indeterminateValues
#print axioms W5_04_Transport.toConjecture_functionField
#print axioms W5_04_Transport.toConjecture_indeterminateValues


namespace W5_04_SourceFragments

open MvPolynomial NumberField Module
open BombieriLangHypersurface.Arithmetic.VojtaInequality
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm
open BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting

/-- Extract the actual projective general-height hypothesis from the source. -/
theorem heights_general_source :
    BombieriLangHeights.Statement →
      BombieriLangHeights.Arithmetic.ProjectiveHeights.General :=
  fun h => h.2.1.2.1

/-- Extract the actual effective pointwise hypothesis from the source. -/
theorem conjecture_with_source :
    BombieriLangConjecture.Statement →
      BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith
        (fun g => ack 17 (g + 5)) :=
  fun h => h.1.2

/-- Transport the source pointwise bound to the target variety namespace.
This is still a pointwise disjunction, not the required single hypersurface. -/
theorem conjecture_pointwise_transport :
    BombieriLangConjecture.Statement →
    ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k)
      (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
      (n m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionField),
      let w := indeterminateValues V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ →
      V.M + m ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → (∀ i, QuotOfSize g w (f i)) →
      BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
        (x : Fin (V.M + 1) → F), V.IsPoint x → x b ≠ 0 →
        (Exceptional (ack 17 (g + 5)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤
            ack 17 (g + finrank ℚ F + 5) *
              (1 + Real.log |(discr F : ℝ)|) :=
  fun h g k _ _ θ V b hb n m T f hθ hg hAI hAlg hQuot hBig
      F _ _ _ x hx hxb =>
    (conjecture_with_source h) g k θ (W5_04_Transport.toConjecture V)
      b hb n m T f hθ hg hAI hAlg hQuot hBig F x hx hxb

end W5_04_SourceFragments

#print axioms W5_04_SourceFragments.heights_general_source
#print axioms W5_04_SourceFragments.conjecture_with_source
#print axioms W5_04_SourceFragments.conjecture_pointwise_transport
