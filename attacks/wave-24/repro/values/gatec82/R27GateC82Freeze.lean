import R27Height77Apply
import R27Fibre77Apply

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace OAI.NumberTheory.Vojta

-- Use the same instance for scheme morphisms as the solution.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable {X Y : Scheme.{0}} {k : Type} [Field k]

abbrev check82sp (R : Type) [CommRing R] := Spec (.of R)
abbrev check82spMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom h)

attribute [local instance] MvPolynomial.gradedAlgebra

def check82Projective (π : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

def check82IsLine (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over L U ≅ SheafOfModules.unit _)

abbrev check82O (x : X) := (X.presheaf.stalk x : Type)
abbrev check82stalk (L : X.Modules) (x : X) := (L.presheaf.stalk x : Type)
abbrev check82germ (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : stalk L x :=
  L.presheaf.germ U x hx s

abbrev check82presheaf (L : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := L.val

def check82Generates (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : Prop :=
  Submodule.span (O x) {germ L s x hx} = ⊤

abbrev check82pb (f : Y ⟶ X) (L : X.Modules) := (Scheme.Modules.pullback f).obj L

open MonoidalCategory in
def check82tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf L ⊗ presheaf M :)

def check82tensorPow (L : X.Modules) (n : ℕ) : X.Modules :=
  (fun M => tensor M L)^[n] (.unit X.ringCatSheaf)

def check82Ample (L : X.Modules) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (_ : 0 < n), let M := tensorPow L n
    ∃ (s : Γ(M, ⊤)) (U : X.affineOpens), x ∈ U.1 ∧ (∀ y, y ∈ U.1 ↔ Generates M s y trivial)

abbrev check82globals (π : X ⟶ sp k) (L : X.Modules) : Module k Γ(L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

def check82dimensionOfSections (π : X ⟶ sp k) (L : X.Modules) :=
  letI := globals π L
  Module.finrank k Γ(L, ⊤)

def check82Big (π : X ⟶ sp k) (L : X.Modules) : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * dimensionOfSections π (tensorPow L n)

def check82vanishing (D : Set X) : X.IdealSheafData :=
  .vanishingIdeal (.closure D)

attribute [local instance high] ConditionallyCompletePartialOrderSup.toSupSet in
def check82idealAt (I : X.IdealSheafData) (x : X) : Ideal (O x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U x hx).hom

def check82Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
    Function.Injective z ∧
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

def check82HasSimpleNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, Crossing (idealAt D x)

def check82HasNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)

def check82IsEffectiveCartier (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
    a ∈ (Γ(X, U))⁰ ∧ D.ideal U = Ideal.span {a}

def check82LineOf (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  IsLine L ∧ ∃ s : Γ(L, ⊤), ∀ x, ∃ e : stalk L x ≃ₗ[O x] O x,
    let a := e (germ L s x trivial)
    idealAt D x = Ideal.span {a} ∧ a ∈ (O x)⁰

def check82IsLocallyFreeOfRank (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (O y) (stalk M y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

theorem eta82Alt (M P : X.Modules) (n : ℕ) (z82 : Alt M P n) :
    let app : ∀ (U : X.Opens), Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U) := z82.app
    let natural : ∀ {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)), P.presheaf.map i.op (app U v) = app V (fun j => M.presheaf.map i.op (v j)) := z82.natural
    z82 = ⟨app, natural⟩ := rfl

def check82IsExteriorPower (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

def check82IsKaehlerDifferentialSheaf {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

def check82Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules),
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def check82IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def check82logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

abbrev check82supp {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : X :=
  x (IsLocalRing.closedPoint R)

abbrev check82Pt (π : X ⟶ sp k) (F : Type) [Field F] [Algebra k F] :=
  {x : sp F ⟶ X // x ≫ π = spMap (algebraMap k F)}
abbrev check82AlgPt (π : X ⟶ sp k) := Pt π (AlgebraicClosure k)

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

omit [NumberField k] in
theorem eta82FieldOfDefinition (x : AlgPt π) (z82 : FieldOfDefinition x) :
    let F : IntermediateField k (AlgebraicClosure k) := z82.F
    let num : NumberField F := z82.num
    let finite : Module.Finite k F := z82.finite
    let desc : Pt π F := z82.desc
    let extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val := z82.extends_eq
    let minimal : ∀ (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E), spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E := z82.minimal
    z82 = ⟨F, num, finite, desc, extends_eq, minimal⟩ := rfl

attribute [local instance] FieldOfDefinition.num

def check82normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

abbrev check82Primes (F : Type) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)

abbrev check82integers (S : Finset (Primes k)) := Set.integer (S : Set (Primes k)) k

theorem eta82CountingModel (π : X ⟶ sp k) (z82 : CountingModel π) :
    let S₀ : Finset (Primes k) := z82.S₀
    let Y : Scheme.{0} := z82.Y
    let model : Y ⟶ sp (integers S₀) := z82.model
    let proper : IsProper model := z82.proper
    let j : X ⟶ Y := z82.j
    let genericFibre : IsPullback j π model (spMap (integers S₀).val.toRingHom) := z82.genericFibre
    z82 = ⟨S₀, Y, model, proper, j, genericFibre⟩ := rfl

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

def check82Good (M : CountingModel π) (w : Primes F) : Prop :=
  ∀ v ∈ M.S₀, w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 F)) ≠ v.asIdeal

abbrev check82dvr (w : Primes F) := (w.valuation F).valuationSubring

def check82Hit (M : CountingModel π) (D : Set X) (x : Pt π F) (w : Primes F) : Prop :=
  Good M w ∧ ∃ y : sp (dvr w) ⟶ M.Y,
    spMap (dvr w).subtype ≫ y = x.val ≫ M.j ∧ supp y ∈ closure (M.j '' D)

def check82logAbsoluteNorm (w : Primes F) := Real.log w.asIdeal.absNorm

def check82count (M : CountingModel π) (D : Set X) (x : Pt π F) : ℝ :=
  (∑ᶠ w, if Hit M D x w then logAbsoluteNorm w else 0) / Module.finrank ℚ F

omit [NumberField k] in
theorem eta82Model (π : X ⟶ sp k) (L : X.Modules) (z82 : Model π L) :
    let Y : Scheme.{0} := z82.Y
    let base : Y ⟶ sp (𝓞 k) := z82.base
    let proper : IsProper base := z82.proper
    let j : X ⟶ Y := z82.j
    let genericFibre : IsPullback j π base (spMap (algebraMap (𝓞 k) k)) := z82.genericFibre
    let ext : Y.Modules := z82.ext
    let line : IsLine ext := z82.line
    let ident : pb j ext ≅ L := z82.ident
    z82 = ⟨Y, base, proper, j, genericFibre, ext, line, ident⟩ := rfl

abbrev check82StalkCoordinates (L : X.Modules) := ∀ x, stalk L x ≃ₗ[O x] O x

def check82value {E : Type} [CommRing E] [IsLocalRing E] (b : StalkCoordinates L) {U : X.Opens}
    (s : Γ(L, U)) (x : sp E ⟶ X) (hx : supp x ∈ U) : E :=
  Scheme.stalkClosedPointTo x (b _ (germ L s _ hx))

attribute [local instance high] NormedField.toNormedCommRing ValuationRing.isLocalRing in

omit [NumberField k] in
theorem eta82Hermitian (π : X ⟶ sp k) (b : StalkCoordinates L) (z82 : Hermitian π b) :
    let scale : (sp ℂ ⟶ X) → ℝ := z82.scale
    let pos : ∀ x, 0 < scale x := z82.pos
    let conj : ∀ x, scale (spMap (starRingEnd ℂ) ≫ x) = scale x := z82.conj
    let continuous : ∀ (U : X.Opens) (s : Γ(L, U)) (_frame : ∀ x hx, Generates L s x hx) (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i y ∈ U) (σ : sp ℂ ⟶ sp k), letI : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance; ContinuousOn (fun p : R →+* ℂ => let x := spMap p ≫ i; scale x * ‖value b s x (hi _)‖) {p | (spMap p ≫ i) ≫ π = σ} := z82.continuous
    z82 = ⟨scale, pos, conj, continuous⟩ := rfl

abbrev check82Kv (w : Primes F) := w.adicCompletion F
abbrev check82valV (w : Primes F) : Valuation (Kv w) (WithZero (Multiplicative ℤ)) := Valued.v
abbrev check82Ov (w : Primes F) := (valV w).valuationSubring

def check82restrictSection (m : Model π L) {U : m.Y.Opens} (s : Γ(m.ext, U)) :
    Γ(L, m.j ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom).app U s

def check82Extends (m : Model π L) (x : Pt π F) (w : Primes F) (y : sp (Ov w) ⟶ m.Y) : Prop :=
  spMap (Ov w).subtype ≫ y = spMap (algebraMap F (Kv w)) ≫ x.val ≫ m.j

def check82IsOrder (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
    (w : Primes F) (a : F) (n : ℤ) : Prop :=
  ∀ y, Extends m x w y →
    ∀ (U : m.Y.Opens) (_ : supp y ∈ U) (s : Γ(m.ext, U))
      (_ : ∀ z hz, Generates m.ext s z hz),
    ∃ hx, valV w (algebraMap F (Kv w) (a / value b (restrictSection m s) x.val hx)) =
      WithZero.exp (-n)

def check82ord (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) (w : Primes F) (a : F) :=
  Classical.epsilon (IsOrder m b x w a)

def check82formula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (x : Pt π F) (a : F) : ℝ :=
  ((∑ᶠ w, logAbsoluteNorm w * ord m b x w a) -
    (∑ w : InfinitePlace F, w.mult *
      Real.log (H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖))) /
    Module.finrank ℚ F

def check82Weil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
  ∃ (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (C : ℝ),
    ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |h x - formula m b H P.desc 1| ≤ C

attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
/-- The truncated Vojta inequality holds in bounded degree off a proper closed set. -/
def comparator82 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

end Arithmetic

theorem rfl82sp : @check82sp = @sp := rfl
theorem rfl82spMap : @check82spMap = @spMap := rfl
theorem rfl82Projective : @check82Projective = @Projective := rfl
theorem rfl82IsLine : @check82IsLine = @IsLine := rfl
theorem rfl82O : @check82O = @O := rfl
theorem rfl82stalk : @check82stalk = @stalk := rfl
theorem rfl82germ : @check82germ = @germ := rfl
theorem rfl82presheaf : @check82presheaf = @presheaf := rfl
theorem rfl82Generates : @check82Generates = @Generates := rfl
theorem rfl82pb : @check82pb = @pb := rfl
theorem rfl82tensor : @check82tensor = @tensor := rfl
theorem rfl82tensorPow : @check82tensorPow = @tensorPow := rfl
theorem rfl82Ample : @check82Ample = @Ample := rfl
theorem rfl82globals : @check82globals = @globals := rfl
theorem rfl82dimensionOfSections : @check82dimensionOfSections = @dimensionOfSections := rfl
theorem rfl82Big : @check82Big = @Big := rfl
theorem rfl82vanishing : @check82vanishing = @vanishing := rfl
theorem rfl82idealAt : @check82idealAt = @idealAt := rfl
theorem rfl82Crossing : @check82Crossing = @Crossing := rfl
theorem rfl82HasSimpleNormalCrossings : @check82HasSimpleNormalCrossings = @HasSimpleNormalCrossings := rfl
theorem rfl82HasNormalCrossings : @check82HasNormalCrossings = @HasNormalCrossings := rfl
theorem rfl82IsEffectiveCartier : @check82IsEffectiveCartier = @IsEffectiveCartier := rfl
theorem rfl82LineOf : @check82LineOf = @LineOf := rfl
theorem rfl82IsLocallyFreeOfRank : @check82IsLocallyFreeOfRank = @IsLocallyFreeOfRank := rfl
theorem rfl82IsExteriorPower : @check82IsExteriorPower = @IsExteriorPower := rfl
theorem rfl82IsKaehlerDifferentialSheaf : @check82IsKaehlerDifferentialSheaf = @IsKaehlerDifferentialSheaf := rfl
theorem rfl82Canonical : @check82Canonical = @Canonical := rfl
theorem rfl82IsLogCanonicalBundle : @check82IsLogCanonicalBundle = @IsLogCanonicalBundle := rfl
theorem rfl82logCanonicalBundle : @check82logCanonicalBundle = @logCanonicalBundle := rfl
theorem rfl82supp : @check82supp = @supp := rfl
theorem rfl82Pt : @check82Pt = @Pt := rfl
theorem rfl82AlgPt : @check82AlgPt = @AlgPt := rfl
theorem rfl82normalizedLogDiscriminant : @check82normalizedLogDiscriminant = @normalizedLogDiscriminant := rfl
theorem rfl82Primes : @check82Primes = @Primes := rfl
theorem rfl82integers : @check82integers = @integers := rfl
theorem rfl82Good : @check82Good = @Good := rfl
theorem rfl82dvr : @check82dvr = @dvr := rfl
theorem rfl82Hit : @check82Hit = @Hit := rfl
theorem rfl82logAbsoluteNorm : @check82logAbsoluteNorm = @logAbsoluteNorm := rfl
theorem rfl82count : @check82count = @count := rfl
theorem rfl82StalkCoordinates : @check82StalkCoordinates = @StalkCoordinates := rfl
theorem rfl82value : @check82value = @value := rfl
theorem rfl82Kv : @check82Kv = @Kv := rfl
theorem rfl82valV : @check82valV = @valV := rfl
theorem rfl82Ov : @check82Ov = @Ov := rfl
theorem rfl82restrictSection : @check82restrictSection = @restrictSection := rfl
theorem rfl82Extends : @check82Extends = @Extends := rfl
theorem rfl82IsOrder : @check82IsOrder = @IsOrder := rfl
theorem rfl82ord : @check82ord = @ord := rfl
theorem rfl82formula : @check82formula = @formula := rfl
theorem rfl82Weil : @check82Weil = @Weil := rfl

theorem comparatorRow82 : comparator82 = Row27.TVSpec := rfl
theorem comparatorCommon82 : comparator82 = TruncatedHeightInequality := rfl
end OAI.NumberTheory.Vojta

namespace R27GateC82Freeze
open OAI.NumberTheory.Vojta

def Height : Prop := Row27.TVOne → PolynomialValues.Statement
def Fibre : Prop := Row27.TVSpec → PolynomialValues.Statement
theorem frozenHeight : Height := R27Height77Apply.direct
theorem frozenFibre : Fibre := R27Fibre77Apply.original
theorem one (t : comparator82) : Row27.TVOne := by
  intro K _ _ X π _ _ _ D hD A hA big M ε hε
  exact t (K := K) X π D hD A hA big M 1 le_rfl ε hε
theorem heightAdapter (t : comparator82) : PolynomialValues.Statement :=
  frozenHeight (Row27.fixedTV t)
theorem fibreAdapter (t : comparator82) : PolynomialValues.Statement :=
  frozenFibre t
theorem shape : PolynomialValues.Statement =
    (PolynomialValues.FewValues ∧ PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo ∧
      PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking) := rfl

-- Two discrete points. The metric pair indexes an additive bound.
def Legal (D Z : Set Bool) : Prop := IsClosed Z ∧ Z ≠ Set.univ ∧ D ⊆ Z

theorem singletonLegal (b : Bool) : Legal {b} {b} := by
  refine ⟨isClosed_singleton, ?_, Set.Subset.rfl⟩
  intro h
  have h' : (!b) ∈ ({b} : Set Bool) := by rw [h]; exact Set.mem_univ _
  cases b <;> simp at h'

theorem fixed : ∃ Z : Set Bool, Legal {false} Z ∧ true ∉ Z ∧
    ∀ a b : Bool, ∃ c : ℕ, ∀ x : Bool, x ∉ Z → x = true ∧ a.toNat + b.toNat ≤ c := by
  refine ⟨{false}, singletonLegal false, by decide, fun a b => ⟨a.toNat + b.toNat, ?_⟩⟩
  intro x hx
  cases x with
  | false => exact (hx (Set.mem_singleton false)).elim
  | true => exact ⟨rfl, le_rfl⟩

theorem wholeExcluded : ¬ Legal {false} Set.univ := fun h => h.2.1 rfl
theorem supportExcluded : ¬ Legal {false} {true} := by
  intro h
  have hm : false ∈ ({true} : Set Bool) := h.2.2 (Set.mem_singleton false)
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp hm)

def Near (m : Bool) (Z : Set Bool) : Prop := ∀ x : Bool, x ∉ Z → x ≠ m
theorem late : ∀ m : Bool, ∃ Z : Set Bool, Legal ∅ Z ∧ Near m Z := by
  intro m
  obtain ⟨hc, hp, _⟩ := singletonLegal m
  refine ⟨{m}, ⟨hc, hp, Set.empty_subset _⟩, ?_⟩
  intro x hx he
  exact hx (Set.mem_singleton_iff.mpr he)
theorem earlyExcluded : ¬ ∃ Z : Set Bool, Legal ∅ Z ∧ ∀ m : Bool, Near m Z := by
  rintro ⟨Z, hZ, hall⟩
  apply hZ.2.1
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  exact hall x x hx rfl

theorem degreeOne : (1 : ℕ) ≤ 1 := le_rfl
theorem degreeTwoExcluded : ¬ (2 : ℕ) ≤ 1 := by decide
theorem twoAtTwo : (2 : ℕ) ≤ 2 := le_rfl
theorem zeroRankExcluded : ¬ (1 : ℕ) ≤ 0 := by decide
theorem epsilonPositive : (0 : ℝ) < 1 := zero_lt_one
theorem epsilonZeroExcluded : ¬ (0 : ℝ) < 0 := lt_irrefl _
end R27GateC82Freeze

#print axioms OAI.NumberTheory.Vojta.eta82Alt
#print axioms OAI.NumberTheory.Vojta.eta82FieldOfDefinition
#print axioms OAI.NumberTheory.Vojta.eta82CountingModel
#print axioms OAI.NumberTheory.Vojta.eta82Model
#print axioms OAI.NumberTheory.Vojta.eta82Hermitian
#print axioms OAI.NumberTheory.Vojta.rfl82sp
#print axioms OAI.NumberTheory.Vojta.rfl82spMap
#print axioms OAI.NumberTheory.Vojta.rfl82Projective
#print axioms OAI.NumberTheory.Vojta.rfl82IsLine
#print axioms OAI.NumberTheory.Vojta.rfl82O
#print axioms OAI.NumberTheory.Vojta.rfl82stalk
#print axioms OAI.NumberTheory.Vojta.rfl82germ
#print axioms OAI.NumberTheory.Vojta.rfl82presheaf
#print axioms OAI.NumberTheory.Vojta.rfl82Generates
#print axioms OAI.NumberTheory.Vojta.rfl82pb
#print axioms OAI.NumberTheory.Vojta.rfl82tensor
#print axioms OAI.NumberTheory.Vojta.rfl82tensorPow
#print axioms OAI.NumberTheory.Vojta.rfl82Ample
#print axioms OAI.NumberTheory.Vojta.rfl82globals
#print axioms OAI.NumberTheory.Vojta.rfl82dimensionOfSections
#print axioms OAI.NumberTheory.Vojta.rfl82Big
#print axioms OAI.NumberTheory.Vojta.rfl82vanishing
#print axioms OAI.NumberTheory.Vojta.rfl82idealAt
#print axioms OAI.NumberTheory.Vojta.rfl82Crossing
#print axioms OAI.NumberTheory.Vojta.rfl82HasSimpleNormalCrossings
#print axioms OAI.NumberTheory.Vojta.rfl82HasNormalCrossings
#print axioms OAI.NumberTheory.Vojta.rfl82IsEffectiveCartier
#print axioms OAI.NumberTheory.Vojta.rfl82LineOf
#print axioms OAI.NumberTheory.Vojta.rfl82IsLocallyFreeOfRank
#print axioms OAI.NumberTheory.Vojta.rfl82IsExteriorPower
#print axioms OAI.NumberTheory.Vojta.rfl82IsKaehlerDifferentialSheaf
#print axioms OAI.NumberTheory.Vojta.rfl82Canonical
#print axioms OAI.NumberTheory.Vojta.rfl82IsLogCanonicalBundle
#print axioms OAI.NumberTheory.Vojta.rfl82logCanonicalBundle
#print axioms OAI.NumberTheory.Vojta.rfl82supp
#print axioms OAI.NumberTheory.Vojta.rfl82Pt
#print axioms OAI.NumberTheory.Vojta.rfl82AlgPt
#print axioms OAI.NumberTheory.Vojta.rfl82normalizedLogDiscriminant
#print axioms OAI.NumberTheory.Vojta.rfl82Primes
#print axioms OAI.NumberTheory.Vojta.rfl82integers
#print axioms OAI.NumberTheory.Vojta.rfl82Good
#print axioms OAI.NumberTheory.Vojta.rfl82dvr
#print axioms OAI.NumberTheory.Vojta.rfl82Hit
#print axioms OAI.NumberTheory.Vojta.rfl82logAbsoluteNorm
#print axioms OAI.NumberTheory.Vojta.rfl82count
#print axioms OAI.NumberTheory.Vojta.rfl82StalkCoordinates
#print axioms OAI.NumberTheory.Vojta.rfl82value
#print axioms OAI.NumberTheory.Vojta.rfl82Kv
#print axioms OAI.NumberTheory.Vojta.rfl82valV
#print axioms OAI.NumberTheory.Vojta.rfl82Ov
#print axioms OAI.NumberTheory.Vojta.rfl82restrictSection
#print axioms OAI.NumberTheory.Vojta.rfl82Extends
#print axioms OAI.NumberTheory.Vojta.rfl82IsOrder
#print axioms OAI.NumberTheory.Vojta.rfl82ord
#print axioms OAI.NumberTheory.Vojta.rfl82formula
#print axioms OAI.NumberTheory.Vojta.rfl82Weil
#print axioms OAI.NumberTheory.Vojta.comparator82
#print axioms OAI.NumberTheory.Vojta.comparatorRow82
#print axioms OAI.NumberTheory.Vojta.comparatorCommon82
#print axioms R27GateC82Freeze.Height
#print axioms R27GateC82Freeze.Fibre
#print axioms R27GateC82Freeze.frozenHeight
#print axioms R27GateC82Freeze.frozenFibre
#print axioms R27GateC82Freeze.one
#print axioms R27GateC82Freeze.heightAdapter
#print axioms R27GateC82Freeze.fibreAdapter
#print axioms R27GateC82Freeze.shape
#print axioms R27GateC82Freeze.Legal
#print axioms R27GateC82Freeze.singletonLegal
#print axioms R27GateC82Freeze.fixed
#print axioms R27GateC82Freeze.wholeExcluded
#print axioms R27GateC82Freeze.supportExcluded
#print axioms R27GateC82Freeze.Near
#print axioms R27GateC82Freeze.late
#print axioms R27GateC82Freeze.earlyExcluded
#print axioms R27GateC82Freeze.degreeOne
#print axioms R27GateC82Freeze.degreeTwoExcluded
#print axioms R27GateC82Freeze.twoAtTwo
#print axioms R27GateC82Freeze.zeroRankExcluded
#print axioms R27GateC82Freeze.epsilonPositive
#print axioms R27GateC82Freeze.epsilonZeroExcluded
