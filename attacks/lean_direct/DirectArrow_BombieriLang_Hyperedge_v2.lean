import BombieriLangHeights
import BombieriLangConjecture
import BombieriLangHypersurface

/-!
# W5-04: transport and construction lemmas

PARTIAL RESULT.  The first 38 theorem declarations were reported by the user
as compiled unchanged on Lean 4.34.1 / Mathlib d13f23b7, with no warnings or
nonstandard axioms.  Their declarations and proof bodies are preserved.

The Turn-2 additions below are source proofs prepared for host checking.
They establish auxiliary size, coordinate, field-generation, and finite-product
results.  They do not complete any of the five locked target theorems.
No local compiler command was run for these additions.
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

/-!
Elementary size-certificate lemmas for W5-04.

These are complete source proofs for the final finite-size bookkeeping step.
They do not establish that the required algebraic or rational certificates
exist, nor do they establish SizedDataExist.  This addition has not been run
through the compiler in the current environment.
-/


namespace W5_04_Sizing

open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n hn =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := by positivity
      omega

theorem bounded_mono {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ}
    (hgh : g ≤ h) (hP : Bounded g P) : Bounded h P := by
  refine ⟨hP.1.trans hgh, ?_⟩
  have hpow : (2 : ℕ) ^ g ≤ 2 ^ h := by gcongr
  exact hP.2.trans hpow

theorem exceptional_mono {σ F : Type} [CommRing F] {g h : ℕ} {t : σ → F}
    (hgh : g ≤ h) (ht : Exceptional g t) : Exceptional h t := by
  rcases ht with ⟨P, hP, hB, hzero⟩
  exact ⟨P, hP, bounded_mono hgh hB, hzero⟩

theorem algOfSize_mono {τ K : Type} [CommRing K] {g h : ℕ}
    {y : τ → K} {x : K} (hgh : g ≤ h) (hx : AlgOfSize g y x) :
    AlgOfSize h y x :=
  exceptional_mono hgh hx

theorem quotOfSize_mono {τ K : Type} [CommRing K] {g h : ℕ}
    {w : τ → K} {x : K} (hgh : g ≤ h) (hx : QuotOfSize g w x) :
    QuotOfSize h w x := by
  rcases hx with ⟨a, b, ha, hb, hne, heq⟩
  exact ⟨a, b, bounded_mono hgh ha, bounded_mono hgh hb, hne, heq⟩

theorem bounded_exists {σ : Type} (P : MvPolynomial σ ℤ) :
    ∃ g : ℕ, Bounded g P := by
  let c : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
  refine ⟨P.totalDegree + c, ?_⟩
  constructor
  · omega
  · change c ≤ 2 ^ (P.totalDegree + c)
    exact (by omega : c ≤ P.totalDegree + c).trans
      (nat_le_two_pow (P.totalDegree + c))

theorem bounded_eventually {σ : Type} (P : MvPolynomial σ ℤ) :
    ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g → Bounded g P := by
  rcases bounded_exists P with ⟨g₀, h₀⟩
  exact ⟨g₀, fun g hg => bounded_mono hg h₀⟩

theorem bounded_finiteFamily {ι σ : Type} [Fintype ι]
    (P : ι → MvPolynomial σ ℤ) :
    ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g → ∀ i : ι, Bounded g (P i) := by
  classical
  have h : ∀ i : ι, ∃ g : ℕ, Bounded g (P i) :=
    fun i => bounded_exists (P i)
  choose bound hbound using h
  refine ⟨∑ i, bound i, ?_⟩
  intro g hg i
  have hi : bound i ≤ ∑ j, bound j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (bound j)) (Finset.mem_univ i)
  exact bounded_mono (hi.trans hg) (hbound i)

theorem exceptional_exists_iff {σ F : Type} [CommRing F] (t : σ → F) :
    (∃ g : ℕ, Exceptional g t) ↔
      ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ aeval t P = 0 := by
  constructor
  · rintro ⟨g, P, hP, _, hzero⟩
    exact ⟨P, hP, hzero⟩
  · rintro ⟨P, hP, hzero⟩
    rcases bounded_exists P with ⟨g, hB⟩
    exact ⟨g, P, hP, hB, hzero⟩

theorem algOfSize_exists_iff {τ K : Type} [CommRing K] (y : τ → K) (x : K) :
    (∃ g : ℕ, AlgOfSize g y x) ↔
      ∃ P : MvPolynomial (Option τ) ℤ,
        P ≠ 0 ∧ aeval (fun o : Option τ => o.elim x y) P = 0 :=
  exceptional_exists_iff (fun o : Option τ => o.elim x y)

theorem quotOfSize_exists_iff {τ K : Type} [CommRing K] (w : τ → K) (x : K) :
    (∃ g : ℕ, QuotOfSize g w x) ↔
      ∃ a b : MvPolynomial τ ℤ,
        aeval w b ≠ 0 ∧ aeval w b * x = aeval w a := by
  constructor
  · rintro ⟨g, a, b, _, _, hne, heq⟩
    exact ⟨a, b, hne, heq⟩
  · rintro ⟨a, b, hne, heq⟩
    rcases bounded_exists a with ⟨ga, ha⟩
    rcases bounded_exists b with ⟨gb, hb⟩
    refine ⟨ga + gb, a, b, ?_, ?_, hne, heq⟩
    · exact bounded_mono (by omega : ga ≤ ga + gb) ha
    · exact bounded_mono (by omega : gb ≤ ga + gb) hb

theorem algOfSize_finiteFamily {ι τ K : Type} [Fintype ι] [CommRing K]
    (y : τ → K) (x : ι → K)
    (hcert : ∀ i : ι, ∃ P : MvPolynomial (Option τ) ℤ,
      P ≠ 0 ∧ aeval (fun o : Option τ => o.elim (x i) y) P = 0) :
    ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g → ∀ i : ι, AlgOfSize g y (x i) := by
  classical
  have h : ∀ i : ι, ∃ g : ℕ, AlgOfSize g y (x i) :=
    fun i => (algOfSize_exists_iff y (x i)).2 (hcert i)
  choose bound hbound using h
  refine ⟨∑ i, bound i, ?_⟩
  intro g hg i
  have hi : bound i ≤ ∑ j, bound j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (bound j)) (Finset.mem_univ i)
  exact algOfSize_mono (hi.trans hg) (hbound i)

theorem quotOfSize_finiteFamily {ι τ K : Type} [Fintype ι] [CommRing K]
    (w : τ → K) (x : ι → K)
    (hcert : ∀ i : ι, ∃ a b : MvPolynomial τ ℤ,
      aeval w b ≠ 0 ∧ aeval w b * x i = aeval w a) :
    ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g → ∀ i : ι, QuotOfSize g w (x i) := by
  classical
  have h : ∀ i : ι, ∃ g : ℕ, QuotOfSize g w (x i) :=
    fun i => (quotOfSize_exists_iff w (x i)).2 (hcert i)
  choose bound hbound using h
  refine ⟨∑ i, bound i, ?_⟩
  intro g hg i
  have hi : bound i ≤ ∑ j, bound j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (bound j)) (Finset.mem_univ i)
  exact quotOfSize_mono (hi.trans hg) (hbound i)

end W5_04_Sizing

#print axioms W5_04_Sizing.bounded_mono
#print axioms W5_04_Sizing.exceptional_mono
#print axioms W5_04_Sizing.algOfSize_mono
#print axioms W5_04_Sizing.quotOfSize_mono
#print axioms W5_04_Sizing.bounded_exists
#print axioms W5_04_Sizing.bounded_eventually
#print axioms W5_04_Sizing.bounded_finiteFamily
#print axioms W5_04_Sizing.exceptional_exists_iff
#print axioms W5_04_Sizing.algOfSize_exists_iff
#print axioms W5_04_Sizing.quotOfSize_exists_iff
#print axioms W5_04_Sizing.algOfSize_finiteFamily
#print axioms W5_04_Sizing.quotOfSize_finiteFamily

namespace W5_04_ChartNormalization

open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting

theorem coord_ne_zero {k : Type} [Field k] (V : ProjVariety k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) : V.coord b ≠ 0 := by
  intro h
  have hq : Ideal.Quotient.mk V.ideal (X b) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField
    simpa [ProjVariety.coord] using h
  exact hb (Ideal.Quotient.eq_zero_iff_mem.mp hq)

theorem indeterminateValues_chart {k : Type} [Field k] (V : ProjVariety k)
    (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    indeterminateValues V θ hb (some b) = 1 := by
  apply Subtype.ext
  change V.coord b / V.coord b = 1
  exact div_self (coord_ne_zero V hb)

end W5_04_ChartNormalization

namespace W5_04_ChartNormalization

open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting

theorem fixedChart_eq_functionField {k : Type} [Field k]
    (V : ProjVariety k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k
      (Set.range fun i : Fin (V.M + 1) => V.coord i / V.coord b) =
      V.functionField := by
  let L : IntermediateField k V.FracField :=
    IntermediateField.adjoin k
      (Set.range fun i : Fin (V.M + 1) => V.coord i / V.coord b)
  change L = V.functionField
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨i, b, hb, rfl⟩
  · unfold ProjVariety.functionField
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, j, hj, rfl⟩
    have hi : V.coord i / V.coord b ∈ L :=
      IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
    have hj' : V.coord j / V.coord b ∈ L :=
      IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
    have hdiv := L.div_mem hi hj'
    have hbnz : V.coord b ≠ 0 := coord_ne_zero V hb
    have hjnz : V.coord j ≠ 0 := coord_ne_zero V hj
    have heq : (V.coord i / V.coord b) / (V.coord j / V.coord b) =
        V.coord i / V.coord j := by
      field_simp [hbnz, hjnz] <;> ring
    rw [heq] at hdiv
    exact hdiv

end W5_04_ChartNormalization

/-!
Auxiliary declarations for the enlarged-coordinate construction.
These declarations do not assert Site existence or the requested GeneralOver implication.
The coordinate size lemma preserves the original size bound exactly.
-/


namespace W5_04_AugmentedCoordinates

open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm

/-- Swap the chart coordinate to index zero and append the primitive element last. -/
def source {M : ℕ} (b : Fin (M + 1)) :
    Fin ((M + 1) + 1) → Option (Fin (M + 1)) :=
  Fin.lastCases none (fun i => some (Equiv.swap (0 : Fin (M + 1)) b i))

/-- The new position of an old projective coordinate. -/
def originalIndex {M : ℕ} (b i : Fin (M + 1)) : Fin ((M + 1) + 1) :=
  (Equiv.swap (0 : Fin (M + 1)) b i).castSucc

/-- The vector consists of the original chart coordinates and the primitive element. -/
def coordinates {M : ℕ} {K : Type} (b : Fin (M + 1))
    (w : Option (Fin (M + 1)) → K) : Fin ((M + 1) + 1) → K :=
  fun i => w (source b i)

@[simp] theorem source_zero {M : ℕ} (b : Fin (M + 1)) :
    source b 0 = some b := by
  have h0 : (0 : Fin ((M + 1) + 1)) = (0 : Fin (M + 1)).castSucc := rfl
  rw [h0]
  unfold source
  rw [Fin.lastCases_castSucc]
  simp

@[simp] theorem source_parameter {M : ℕ} (b : Fin (M + 1)) :
    source b (Fin.last (M + 1)) = none := by
  simp [source]

@[simp] theorem source_originalIndex {M : ℕ} (b i : Fin (M + 1)) :
    source b (originalIndex b i) = some i := by
  simp [originalIndex, source]

@[simp] theorem coordinates_zero {M : ℕ} {K : Type} (b : Fin (M + 1))
    (w : Option (Fin (M + 1)) → K) : coordinates b w 0 = w (some b) := by
  simp [coordinates]

@[simp] theorem coordinates_parameter {M : ℕ} {K : Type} (b : Fin (M + 1))
    (w : Option (Fin (M + 1)) → K) : coordinates b w (Fin.last (M + 1)) = w none := by
  simp [coordinates]

@[simp] theorem coordinates_originalIndex {M : ℕ} {K : Type} (b i : Fin (M + 1))
    (w : Option (Fin (M + 1)) → K) :
    coordinates b w (originalIndex b i) = w (some i) := by
  simp [coordinates]

theorem source_surjective {M : ℕ} (b : Fin (M + 1)) :
    Function.Surjective (source b) := by
  intro o
  cases o with
  | none => exact ⟨Fin.last (M + 1), source_parameter b⟩
  | some i => exact ⟨originalIndex b i, source_originalIndex b i⟩

theorem range_coordinates {M : ℕ} {K : Type} (b : Fin (M + 1))
    (w : Option (Fin (M + 1)) → K) :
    Set.range (coordinates b w) = Set.range w := by
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨source b j, rfl⟩
  · rintro ⟨o, rfl⟩
    obtain ⟨j, hj⟩ := source_surjective b o
    exact ⟨j, by simp [coordinates, hj]⟩

theorem selected_coordinates {M n : ℕ} {K : Type} (b : Fin (M + 1))
    (w : Option (Fin (M + 1)) → K) (T : Fin n → Fin (M + 1)) :
    coordinates b w ∘ (originalIndex b ∘ T) = (fun l => w (some (T l))) := by
  funext l
  simp [Function.comp_def]

theorem normalized_coordinates {M : ℕ} {K : Type} [One K] (b : Fin (M + 1))
    (w : Option (Fin (M + 1)) → K) (hb : w (some b) = 1) :
    coordinates b w 0 = 1 := by
  simpa using hb

theorem coordinates_size {M n g : ℕ} {K : Type} [CommRing K]
    (b : Fin (M + 1)) (w : Option (Fin (M + 1)) → K)
    (T : Fin n → Fin (M + 1))
    (hAlg : ∀ o, AlgOfSize g (fun l => w (some (T l))) (w o)) :
    ∀ j, AlgOfSize g
      (coordinates b w ∘ (originalIndex b ∘ T)) (coordinates b w j) := by
  intro j
  rw [selected_coordinates]
  exact hAlg (source b j)

theorem adjoin_coordinates {M : ℕ} {K : Type} [Field K] [CharZero K]
    (b : Fin (M + 1)) (w : Option (Fin (M + 1)) → K) :
    IntermediateField.adjoin ℚ (Set.range (coordinates b w)) =
      IntermediateField.adjoin ℚ (Set.range w) := by
  rw [range_coordinates]

theorem ack_shift (g : ℕ) : ack 19 ((g + 1) + 5) = ack 19 (g + 6) := rfl

end W5_04_AugmentedCoordinates

/-!
This proves integer rational-expression certificate existence from field
generation, using an explicit subfield of represented elements.
This addition has not been compiler tested in the current environment.
-/

namespace W5_04_Generation

open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm

theorem integer_quotient_certificate {τ K : Type} [Field K] [CharZero K]
    (w : τ → K) (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (x : K) :
    ∃ a b : MvPolynomial τ ℤ,
      aeval w b ≠ 0 ∧ aeval w b * x = aeval w a := by
  classical
  let S : Subfield K :=
    { carrier := {z | ∃ a b : MvPolynomial τ ℤ,
          aeval w b ≠ 0 ∧ aeval w b * z = aeval w a}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro u v ⟨a, b, hb, hu⟩ ⟨c, d, hd, hv⟩
        refine ⟨a * d + c * b, b * d, ?_, ?_⟩
        · simpa only [map_mul] using mul_ne_zero hb hd
        · simp only [map_add, map_mul]
          calc
            (aeval w b * aeval w d) * (u + v) =
                (aeval w b * u) * aeval w d + (aeval w d * v) * aeval w b := by ring
            _ = aeval w a * aeval w d + aeval w c * aeval w b := by rw [hu, hv]
      neg_mem' := by
        rintro u ⟨a, b, hb, hu⟩
        refine ⟨-a, b, hb, ?_⟩
        simpa only [map_neg, mul_neg] using congrArg Neg.neg hu
      mul_mem' := by
        rintro u v ⟨a, b, hb, hu⟩ ⟨c, d, hd, hv⟩
        refine ⟨a * c, b * d, ?_, ?_⟩
        · simpa only [map_mul] using mul_ne_zero hb hd
        · simp only [map_mul]
          calc
            (aeval w b * aeval w d) * (u * v) =
                (aeval w b * u) * (aeval w d * v) := by ring
            _ = aeval w a * aeval w c := by rw [hu, hv]
      inv_mem' := by
        rintro u ⟨a, b, hb, hu⟩
        by_cases hz : u = 0
        · subst u
          exact ⟨0, 1, by simp, by simp⟩
        · have ha : aeval w a ≠ 0 := by
            rw [← hu]
            exact mul_ne_zero hb hz
          refine ⟨b, a, ha, ?_⟩
          rw [← hu]
          simp [mul_assoc, hz] }
  let E : IntermediateField ℚ K :=
    { S with
      algebraMap_mem' := by
        intro q
        change ∃ a b : MvPolynomial τ ℤ,
          aeval w b ≠ 0 ∧ aeval w b * algebraMap ℚ K q = aeval w a
        have hden : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
        refine ⟨C q.num, C (q.den : ℤ), ?_, ?_⟩
        · simpa using hden
        · have hq : (q.den : K) * (q : K) = (q.num : K) := by
            rw [Rat.cast_def]
            field_simp [hden] <;> ring
          simpa using hq }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  have hx : x ∈ E := hle (by simp [hw])
  exact hx

theorem quotOfSize_eventually_of_generation {τ K : Type} [Field K] [CharZero K]
    (w : τ → K) (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (x : K) :
    ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g → QuotOfSize g w x := by
  rcases (W5_04_Sizing.quotOfSize_exists_iff w x).2
    (integer_quotient_certificate w hw x) with ⟨g₀, h₀⟩
  exact ⟨g₀, fun g hg => W5_04_Sizing.quotOfSize_mono hg h₀⟩

end W5_04_Generation

#print axioms W5_04_Generation.integer_quotient_certificate
#print axioms W5_04_Generation.quotOfSize_eventually_of_generation

/-!
Elementary finite-product lemmas for W5-04.

These lemmas supply algebraic operations used in a hypersurface construction.
They do not assert that the necessary finite family or its quantitative bounds
has been constructed.  This addition has not been compiled locally.
-/


universe u v w

namespace W5_04_FiniteProducts

/-- A ring homomorphism kills a finite product if it kills one member factor. -/
theorem hom_prod_eq_zero_of_factor
    {ι : Type u} {R : Type v} {S : Type w}
    [CommRing R] [CommRing S]
    (φ : R →+* S) (s : Finset ι) (p : ι → R)
    {i : ι} (hi : i ∈ s) (hzero : φ (p i) = 0) :
    φ (s.prod p) = 0 := by
  classical
  revert hi
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      intro hi
      rcases Finset.mem_insert.mp hi with hia | his
      · rw [Finset.prod_insert ha, map_mul, ← hia, hzero, zero_mul]
      · rw [Finset.prod_insert ha, map_mul, ih his, mul_zero]

/-- A finite product stays nonzero under a homomorphism into a domain when
all of its factors stay nonzero. -/
theorem hom_prod_ne_zero
    {ι : Type u} {R : Type v} {S : Type w}
    [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (s : Finset ι) (p : ι → R)
    (h : ∀ i ∈ s, φ (p i) ≠ 0) :
    φ (s.prod p) ≠ 0 := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp
  | @insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha, map_mul]
      apply mul_ne_zero
      · exact h a (Finset.mem_insert_self a s)
      · apply ih
        intro i hi
        exact h i (Finset.mem_insert_of_mem hi)

/-- A finite product stays outside a prime ideal if each factor stays outside. -/
theorem prod_not_mem_prime
    {ι : Type u} {R : Type v} [CommRing R]
    (I : Ideal R) [I.IsPrime] (s : Finset ι) (p : ι → R)
    (h : ∀ i ∈ s, p i ∉ I) :
    s.prod p ∉ I := by
  have hfactor : ∀ i ∈ s, Ideal.Quotient.mk I (p i) ≠ 0 := by
    intro i hi hz
    exact h i hi (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hprod := hom_prod_ne_zero (Ideal.Quotient.mk I) s p hfactor
  intro hm
  exact hprod (Ideal.Quotient.eq_zero_iff_mem.mpr hm)

/-- The preceding prime-ideal lemma is compatible with coefficient maps and
other ring homomorphisms. -/
theorem hom_prod_not_mem_prime
    {ι : Type u} {R : Type v} {S : Type w}
    [CommRing R] [CommRing S]
    (I : Ideal S) [I.IsPrime] (φ : R →+* S)
    (s : Finset ι) (p : ι → R)
    (h : ∀ i ∈ s, φ (p i) ∉ I) :
    φ (s.prod p) ∉ I := by
  rw [map_prod]
  exact prod_not_mem_prime I s (fun i => φ (p i)) h

/-- Specialization to evaluation of integer multivariate polynomials. -/
theorem aeval_prod_eq_zero_of_factor
    {ι : Type u} {σ : Type v} {F : Type w} [CommRing F]
    (x : σ → F) (s : Finset ι) (p : ι → MvPolynomial σ ℤ)
    {i : ι} (hi : i ∈ s) (hzero : MvPolynomial.aeval x (p i) = 0) :
    MvPolynomial.aeval x (s.prod p) = 0 :=
  hom_prod_eq_zero_of_factor
    (MvPolynomial.aeval x : MvPolynomial σ ℤ →ₐ[ℤ] F).toRingHom
    s p hi hzero

/-- Finitely many allowed monomials and coefficients give finitely many
integer polynomials.  The coefficient restriction is imposed on the specified
monomial set, so no assumption that zero is among the allowed coefficients is
needed. -/
theorem finite_polynomials_of_support_and_coefficients
    {σ : Type u} (s : Finset (σ →₀ ℕ)) (c : Finset ℤ) :
    {P : MvPolynomial σ ℤ |
      P.support ⊆ s ∧ ∀ a ∈ s, P.coeff a ∈ c}.Finite := by
  classical
  let encode :
      {P : MvPolynomial σ ℤ //
        P.support ⊆ s ∧ ∀ a ∈ s, P.coeff a ∈ c} →
      (↥s → ↥c) :=
    fun P a => ⟨P.1.coeff a.1, P.2.2 a.1 a.2⟩
  have hinj : Function.Injective encode := by
    intro P Q heq
    apply Subtype.ext
    apply MvPolynomial.ext
    intro a
    by_cases ha : a ∈ s
    · exact congrArg Subtype.val (congrFun heq ⟨a, ha⟩)
    · have hp : P.1.coeff a = 0 := by
        by_contra hne
        exact ha (P.2.1 (MvPolynomial.mem_support_iff.mpr hne))
      have hq : Q.1.coeff a = 0 := by
        by_contra hne
        exact ha (Q.2.1 (MvPolynomial.mem_support_iff.mpr hne))
      exact hp.trans hq.symm
  exact Set.finite_coe_iff.mp (Finite.of_injective encode hinj)

end W5_04_FiniteProducts

#print axioms W5_04_FiniteProducts.hom_prod_eq_zero_of_factor
#print axioms W5_04_FiniteProducts.hom_prod_ne_zero
#print axioms W5_04_FiniteProducts.prod_not_mem_prime
#print axioms W5_04_FiniteProducts.hom_prod_not_mem_prime
#print axioms W5_04_FiniteProducts.aeval_prod_eq_zero_of_factor
#print axioms W5_04_FiniteProducts.finite_polynomials_of_support_and_coefficients

#print axioms W5_04_ChartNormalization.coord_ne_zero
#print axioms W5_04_ChartNormalization.indeterminateValues_chart
#print axioms W5_04_ChartNormalization.fixedChart_eq_functionField
#print axioms W5_04_AugmentedCoordinates.source_surjective
#print axioms W5_04_AugmentedCoordinates.range_coordinates
#print axioms W5_04_AugmentedCoordinates.selected_coordinates
#print axioms W5_04_AugmentedCoordinates.normalized_coordinates
#print axioms W5_04_AugmentedCoordinates.coordinates_size
#print axioms W5_04_AugmentedCoordinates.adjoin_coordinates
#print axioms W5_04_AugmentedCoordinates.ack_shift
