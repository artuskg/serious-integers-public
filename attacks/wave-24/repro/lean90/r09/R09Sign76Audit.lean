import R09Sign76Freeze
import R09Sign76
import R09Sign76Apply


namespace Sign76

theorem certified : Target := comparison

#check (comparison : Target)
#check (signedProof : SignedTarget)
#check (ordinaryProof : OrdinaryTarget)
#check (Fixture.pair_test : ∀ i j : Fixture.F, SamePair Fixture.w i j ↔ i.2 = j.2)
#check (Fixture.legal.2.2.1 : Projective Fixture.roster Fixture.q)
#check (Fixture.near.2.1 : ¬ Projective Fixture.bad (MonoidHom.id ℚˣ))
#check (fieldMajorant : ∀ (G : Type) [CommGroup G] [Finite G] (c : ℕ) (B : ℝ),
    (∀ w : Chars G, w ≠ 1 → Supply w c B) →
    (Nat.card (Two G) : ℝ) ≤ max 1 (c * B))
#check (ordinaryMajorant : ∀ (G : Type) [CommGroup G] [Finite G] (cap : ℕ) (B : ℝ),
    (∀ w : Chars G, w ≠ 1 → OrdinarySupply w cap B) →
    (Nat.card (Two G) : ℝ) ≤ max 1 (((2 ^ (5 + cap) : ℕ) : ℝ) * B))
#check (charCard : ∀ (G : Type) [CommGroup G] [Finite G],
    Nat.card (Chars G) = Nat.card (Two G))

section
variable {P C L G E F : Type} [CommGroup C] [CommGroup L] [CommGroup G] [Finite G]
  [Field E] [Field F] {S : Finset P} {r₁ r₂ : ℕ}

example [CharZero F] [Finite C] (w : Chars G) (ne : w ≠ 1)
    (R : Roster (Chars G) Eˣ Fˣ w) (ρ : F →+* ℝ) (sep : Projective R (rational F))
    (T : Presentation Fˣ P C C ∅ r₁ r₂) (d : Divisors (∅ : Finset P))
    (m : Chars G → ℚˣ) (pos : ∀ i, 0 < (m i : ℚ))
    (ok : Corrected T.arithmetic (Adjusted R (rational F) m) d) :
    Nat.card (Two G) ≤ 2 ^ (r₁ + r₂) * Nat.card (Two C) ∧
    (r₁ + r₂ = 4 → Nat.card (Two G) ≤ 16 * Nat.card (Two C)) ∧
    (r₁ + r₂ = 3 → Nat.card (Two G) ≤ 8 * Nat.card (Two C)) :=
  fieldApplication w ne R ρ sep T d m pos ok

example [Finite C] [Finite L] (w : Chars G) (ne : w ≠ 1)
    (R : Roster (Chars G) Eˣ Fˣ w) (sep : Ordinary R)
    (T : Presentation Fˣ P C L S r₁ r₂) (d : Divisors S)
    (ok : Corrected T.arithmetic R.θ d) (sig : r₁ + r₂ ≤ 4) :
    Nat.card (Two G) ≤ 2 ^ (1 + r₁ + r₂ + S.card) * Nat.card (Two C) ∧
    Nat.card (Two G) ≤ 2 ^ (5 + S.card) * Nat.card (Two C) ∧
    (S.card ≤ 8 → Nat.card (Two G) ≤ 2 ^ 13 * Nat.card (Two C)) ∧
    (S.card ≤ 4 → Nat.card (Two G) ≤ 2 ^ 9 * Nat.card (Two C)) ∧
    (∀ ν : ℕ, S.card ≤ 4 * (1 + ν) →
      Nat.card (Two G) ≤ 2 ^ (9 + 4 * ν) * Nat.card (Two C)) :=
  ordinaryApplication w ne R sep T d ok sig
end

end Sign76

set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
#check @Sign76.square
#print Sign76.square
#print axioms Sign76.square
#check @Sign76.Two
#print Sign76.Two
#print axioms Sign76.Two
#check @Sign76.Bit
#print Sign76.Bit
#print axioms Sign76.Bit
#check @Sign76.UnitBits
#print Sign76.UnitBits
#print axioms Sign76.UnitBits
#check @Sign76.Arithmetic
#print Sign76.Arithmetic
#print axioms Sign76.Arithmetic
#check @Sign76.Roster
#print Sign76.Roster
#print axioms Sign76.Roster
#check @Sign76.Roster.θ
#print Sign76.Roster.θ
#print axioms Sign76.Roster.θ
#check @Sign76.SamePair
#print Sign76.SamePair
#print axioms Sign76.SamePair
#check @Sign76.Ordinary
#print Sign76.Ordinary
#print axioms Sign76.Ordinary
#check @Sign76.Projective
#print Sign76.Projective
#print axioms Sign76.Projective
#check @Sign76.Adjusted
#print Sign76.Adjusted
#print axioms Sign76.Adjusted
#check @Sign76.Corrected
#print Sign76.Corrected
#print axioms Sign76.Corrected
#check @Sign76.SignedTarget
#print Sign76.SignedTarget
#print axioms Sign76.SignedTarget
#check @Sign76.OrdinaryTarget
#print Sign76.OrdinaryTarget
#print axioms Sign76.OrdinaryTarget
#check @Sign76.Target
#print Sign76.Target
#print axioms Sign76.Target
#check @Sign76.consume
#print Sign76.consume
#print axioms Sign76.consume
#check @Sign76.consumeOrdinary
#print Sign76.consumeOrdinary
#print axioms Sign76.consumeOrdinary
#check @Sign76.majorant
#print Sign76.majorant
#print axioms Sign76.majorant
#check @Sign76.Fixture.roster
#print Sign76.Fixture.roster
#print axioms Sign76.Fixture.roster
#check @Sign76.Fixture.pair_test
#print Sign76.Fixture.pair_test
#print axioms Sign76.Fixture.pair_test
#check @Sign76.Fixture.legal
#print Sign76.Fixture.legal
#print axioms Sign76.Fixture.legal
#check @Sign76.Fixture.signTest
#print Sign76.Fixture.signTest
#print axioms Sign76.Fixture.signTest
#check @Sign76.Fixture.boundary
#print Sign76.Fixture.boundary
#print axioms Sign76.Fixture.boundary
#check @Sign76.Fixture.bad
#print Sign76.Fixture.bad
#print axioms Sign76.Fixture.bad
#check @Sign76.Fixture.near
#print Sign76.Fixture.near
#print axioms Sign76.Fixture.near
#check @Sign76.pairGroup
#print Sign76.pairGroup
#print axioms Sign76.pairGroup
#check @Sign76.pairCard
#print Sign76.pairCard
#print axioms Sign76.pairCard
#check @Sign76.pairQuot
#print Sign76.pairQuot
#print axioms Sign76.pairQuot
#check @Sign76.rep
#print Sign76.rep
#print axioms Sign76.rep
#check @Sign76.takeReps
#print Sign76.takeReps
#print axioms Sign76.takeReps
#check @Sign76.pairBound
#print Sign76.pairBound
#print axioms Sign76.pairBound
#check @Sign76.twoCard
#print Sign76.twoCard
#print axioms Sign76.twoCard
#check @Sign76.modSquares
#print Sign76.modSquares
#print axioms Sign76.modSquares
#check @Sign76.localBound
#print Sign76.localBound
#print axioms Sign76.localBound
#check @Sign76.Arithmetic.evenGroup
#print Sign76.Arithmetic.evenGroup
#print axioms Sign76.Arithmetic.evenGroup
#check @Sign76.Arithmetic.squares
#print Sign76.Arithmetic.squares
#print axioms Sign76.Arithmetic.squares
#check @Sign76.Arithmetic.V
#print Sign76.Arithmetic.V
#print axioms Sign76.Arithmetic.V
#check @Sign76.Arithmetic.project
#print Sign76.Arithmetic.project
#print axioms Sign76.Arithmetic.project
#check @Sign76.Arithmetic.project_one
#print Sign76.Arithmetic.project_one
#print axioms Sign76.Arithmetic.project_one
#check @Sign76.Arithmetic.hasHalf
#print Sign76.Arithmetic.hasHalf
#print axioms Sign76.Arithmetic.hasHalf
#check @Sign76.Arithmetic.half
#print Sign76.Arithmetic.half
#print axioms Sign76.Arithmetic.half
#check @Sign76.Arithmetic.half_sq
#print Sign76.Arithmetic.half_sq
#print axioms Sign76.Arithmetic.half_sq
#check @Sign76.Arithmetic.principal_one
#print Sign76.Arithmetic.principal_one
#print axioms Sign76.Arithmetic.principal_one
#check @Sign76.Arithmetic.halfClass
#print Sign76.Arithmetic.halfClass
#print axioms Sign76.Arithmetic.halfClass
#check @Sign76.Arithmetic.toClass
#print Sign76.Arithmetic.toClass
#print axioms Sign76.Arithmetic.toClass
#check @Sign76.Arithmetic.toClass_apply
#print Sign76.Arithmetic.toClass_apply
#print axioms Sign76.Arithmetic.toClass_apply
#check @Sign76.Arithmetic.toClass_surjective
#print Sign76.Arithmetic.toClass_surjective
#print axioms Sign76.Arithmetic.toClass_surjective
#check @Sign76.Arithmetic.unitLift
#print Sign76.Arithmetic.unitLift
#print axioms Sign76.Arithmetic.unitLift
#check @Sign76.Arithmetic.fromUnit
#print Sign76.Arithmetic.fromUnit
#print axioms Sign76.Arithmetic.fromUnit
#check @Sign76.Arithmetic.unit_kernel
#print Sign76.Arithmetic.unit_kernel
#print axioms Sign76.Arithmetic.unit_kernel
#check @Sign76.Arithmetic.bit_kernel
#print Sign76.Arithmetic.bit_kernel
#print axioms Sign76.Arithmetic.bit_kernel
#check @Sign76.Arithmetic.middle
#print Sign76.Arithmetic.middle
#print axioms Sign76.Arithmetic.middle
#check @Sign76.Arithmetic.Ubar
#print Sign76.Arithmetic.Ubar
#print axioms Sign76.Arithmetic.Ubar
#check @Sign76.Arithmetic.unitCoordinates
#print Sign76.Arithmetic.unitCoordinates
#print axioms Sign76.Arithmetic.unitCoordinates
#check @Sign76.Arithmetic.kernelEquiv
#print Sign76.Arithmetic.kernelEquiv
#print axioms Sign76.Arithmetic.kernelEquiv
#check @Sign76.Arithmetic.left
#print Sign76.Arithmetic.left
#print axioms Sign76.Arithmetic.left
#check @Sign76.Arithmetic.left_inj
#print Sign76.Arithmetic.left_inj
#print axioms Sign76.Arithmetic.left_inj
#check @Sign76.Arithmetic.exactSequence
#print Sign76.Arithmetic.exactSequence
#print axioms Sign76.Arithmetic.exactSequence
#check @Sign76.Arithmetic.size
#print Sign76.Arithmetic.size
#print axioms Sign76.Arithmetic.size
#check @Sign76.Arithmetic.finiteV
#print Sign76.Arithmetic.finiteV
#print axioms Sign76.Arithmetic.finiteV
#check @Sign76.Arithmetic.upper
#print Sign76.Arithmetic.upper
#print axioms Sign76.Arithmetic.upper
#check @Sign76.Arithmetic.ratio
#print Sign76.Arithmetic.ratio
#print axioms Sign76.Arithmetic.ratio
#check @Sign76.Arithmetic.imageOf
#print Sign76.Arithmetic.imageOf
#print axioms Sign76.Arithmetic.imageOf
#check @Sign76.Arithmetic.collision
#print Sign76.Arithmetic.collision
#print axioms Sign76.Arithmetic.collision
#check @Sign76.Arithmetic.minus
#print Sign76.Arithmetic.minus
#print axioms Sign76.Arithmetic.minus
#check @Sign76.Arithmetic.signClass
#print Sign76.Arithmetic.signClass
#print axioms Sign76.Arithmetic.signClass
#check @Sign76.Arithmetic.sign_sq
#print Sign76.Arithmetic.sign_sq
#print axioms Sign76.Arithmetic.sign_sq
#check @Sign76.Arithmetic.sign_ne
#print Sign76.Arithmetic.sign_ne
#print axioms Sign76.Arithmetic.sign_ne
#check @Sign76.Arithmetic.sign_free
#print Sign76.Arithmetic.sign_free
#print axioms Sign76.Arithmetic.sign_free
#check @Sign76.Arithmetic.Signed
#print Sign76.Arithmetic.Signed
#print axioms Sign76.Arithmetic.Signed
#check @Sign76.Arithmetic.signedImage
#print Sign76.Arithmetic.signedImage
#print axioms Sign76.Arithmetic.signedImage
#check @Sign76.Arithmetic.signedCollision
#print Sign76.Arithmetic.signedCollision
#print axioms Sign76.Arithmetic.signedCollision
#check @Sign76.rescale
#print Sign76.rescale
#print axioms Sign76.rescale
#check @Sign76.signedInjective
#print Sign76.signedInjective
#print axioms Sign76.signedInjective
#check @Sign76.ordinaryProof
#print Sign76.ordinaryProof
#print axioms Sign76.ordinaryProof
#check @Sign76.signedGeneral
#print Sign76.signedGeneral
#print axioms Sign76.signedGeneral
#check @Sign76.signedProof
#print Sign76.signedProof
#print axioms Sign76.signedProof
#check @Sign76.comparison
#print Sign76.comparison
#print axioms Sign76.comparison
#check @Sign76.Outside
#print Sign76.Outside
#print axioms Sign76.Outside
#check @Sign76.Divisors
#print Sign76.Divisors
#print axioms Sign76.Divisors
#check @Sign76.valuation
#print Sign76.valuation
#print axioms Sign76.valuation
#check @Sign76.valuation_apply
#print Sign76.valuation_apply
#print axioms Sign76.valuation_apply
#check @Sign76.valuationHalves
#print Sign76.valuationHalves
#print axioms Sign76.valuationHalves
#check @Sign76.valuationUnique
#print Sign76.valuationUnique
#print axioms Sign76.valuationUnique
#check @Sign76.UnitsModel
#print Sign76.UnitsModel
#print axioms Sign76.UnitsModel
#check @Sign76.parity
#print Sign76.parity
#print axioms Sign76.parity
#check @Sign76.torsionBit
#print Sign76.torsionBit
#print axioms Sign76.torsionBit
#check @Sign76.reduceUnits
#print Sign76.reduceUnits
#print axioms Sign76.reduceUnits
#check @Sign76.bitCases
#print Sign76.bitCases
#print axioms Sign76.bitCases
#check @Sign76.reduceOnto
#print Sign76.reduceOnto
#print axioms Sign76.reduceOnto
#check @Sign76.parityRoot
#print Sign76.parityRoot
#print axioms Sign76.parityRoot
#check @Sign76.reduceKernel
#print Sign76.reduceKernel
#print axioms Sign76.reduceKernel
#check @Sign76.Presentation
#print Sign76.Presentation
#print axioms Sign76.Presentation
#check @Sign76.Presentation.arithmetic
#print Sign76.Presentation.arithmetic
#print axioms Sign76.Presentation.arithmetic
#check @Sign76.halfRoster
#print Sign76.halfRoster
#print axioms Sign76.halfRoster
#check @Sign76.Chars
#print Sign76.Chars
#print axioms Sign76.Chars
#check @Sign76.char_sq
#print Sign76.char_sq
#print axioms Sign76.char_sq
#check @Sign76.charCard
#print Sign76.charCard
#print axioms Sign76.charCard
#check @Sign76.rational
#print Sign76.rational
#print axioms Sign76.rational
#check @Sign76.realMap
#print Sign76.realMap
#print axioms Sign76.realMap
#check @Sign76.real_neg
#print Sign76.real_neg
#print axioms Sign76.real_neg
#check @Sign76.fieldApplication
#print Sign76.fieldApplication
#print axioms Sign76.fieldApplication
#check @Sign76.ordinaryApplication
#print Sign76.ordinaryApplication
#print axioms Sign76.ordinaryApplication
#check @Sign76.Supply
#print Sign76.Supply
#print axioms Sign76.Supply
#check @Sign76.noTwist
#print Sign76.noTwist
#print axioms Sign76.noTwist
#check @Sign76.existsTwist
#print Sign76.existsTwist
#print axioms Sign76.existsTwist
#check @Sign76.fieldMajorant
#print Sign76.fieldMajorant
#print axioms Sign76.fieldMajorant
#check @Sign76.OrdinarySupply
#print Sign76.OrdinarySupply
#print axioms Sign76.OrdinarySupply
#check @Sign76.ordinaryMajorant
#print Sign76.ordinaryMajorant
#print axioms Sign76.ordinaryMajorant

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let expected : List Name := [`R09Sign76Freeze, `R09Sign76, `R09Sign76Apply]
  let required : List Name := [`R09Sign76Freeze, `R09Sign76, `R09Sign76Apply]
  let heads : List (Name × Name) := [
    (`R09Sign76Freeze, `Sign76.square),
    (`R09Sign76Freeze, `Sign76.Two),
    (`R09Sign76Freeze, `Sign76.Bit),
    (`R09Sign76Freeze, `Sign76.UnitBits),
    (`R09Sign76Freeze, `Sign76.Arithmetic),
    (`R09Sign76Freeze, `Sign76.Roster),
    (`R09Sign76Freeze, `Sign76.Roster.θ),
    (`R09Sign76Freeze, `Sign76.SamePair),
    (`R09Sign76Freeze, `Sign76.Ordinary),
    (`R09Sign76Freeze, `Sign76.Projective),
    (`R09Sign76Freeze, `Sign76.Adjusted),
    (`R09Sign76Freeze, `Sign76.Corrected),
    (`R09Sign76Freeze, `Sign76.SignedTarget),
    (`R09Sign76Freeze, `Sign76.OrdinaryTarget),
    (`R09Sign76Freeze, `Sign76.Target),
    (`R09Sign76Freeze, `Sign76.consume),
    (`R09Sign76Freeze, `Sign76.consumeOrdinary),
    (`R09Sign76Freeze, `Sign76.majorant),
    (`R09Sign76Freeze, `Sign76.Fixture.roster),
    (`R09Sign76Freeze, `Sign76.Fixture.pair_test),
    (`R09Sign76Freeze, `Sign76.Fixture.legal),
    (`R09Sign76Freeze, `Sign76.Fixture.signTest),
    (`R09Sign76Freeze, `Sign76.Fixture.boundary),
    (`R09Sign76Freeze, `Sign76.Fixture.bad),
    (`R09Sign76Freeze, `Sign76.Fixture.near),
    (`R09Sign76, `Sign76.pairGroup),
    (`R09Sign76, `Sign76.pairCard),
    (`R09Sign76, `Sign76.pairQuot),
    (`R09Sign76, `Sign76.rep),
    (`R09Sign76, `Sign76.takeReps),
    (`R09Sign76, `Sign76.pairBound),
    (`R09Sign76, `Sign76.twoCard),
    (`R09Sign76, `Sign76.modSquares),
    (`R09Sign76, `Sign76.localBound),
    (`R09Sign76, `Sign76.Arithmetic.evenGroup),
    (`R09Sign76, `Sign76.Arithmetic.squares),
    (`R09Sign76, `Sign76.Arithmetic.V),
    (`R09Sign76, `Sign76.Arithmetic.project),
    (`R09Sign76, `Sign76.Arithmetic.project_one),
    (`R09Sign76, `Sign76.Arithmetic.hasHalf),
    (`R09Sign76, `Sign76.Arithmetic.half),
    (`R09Sign76, `Sign76.Arithmetic.half_sq),
    (`R09Sign76, `Sign76.Arithmetic.principal_one),
    (`R09Sign76, `Sign76.Arithmetic.halfClass),
    (`R09Sign76, `Sign76.Arithmetic.toClass),
    (`R09Sign76, `Sign76.Arithmetic.toClass_apply),
    (`R09Sign76, `Sign76.Arithmetic.toClass_surjective),
    (`R09Sign76, `Sign76.Arithmetic.unitLift),
    (`R09Sign76, `Sign76.Arithmetic.fromUnit),
    (`R09Sign76, `Sign76.Arithmetic.unit_kernel),
    (`R09Sign76, `Sign76.Arithmetic.bit_kernel),
    (`R09Sign76, `Sign76.Arithmetic.middle),
    (`R09Sign76, `Sign76.Arithmetic.Ubar),
    (`R09Sign76, `Sign76.Arithmetic.unitCoordinates),
    (`R09Sign76, `Sign76.Arithmetic.kernelEquiv),
    (`R09Sign76, `Sign76.Arithmetic.left),
    (`R09Sign76, `Sign76.Arithmetic.left_inj),
    (`R09Sign76, `Sign76.Arithmetic.exactSequence),
    (`R09Sign76, `Sign76.Arithmetic.size),
    (`R09Sign76, `Sign76.Arithmetic.finiteV),
    (`R09Sign76, `Sign76.Arithmetic.upper),
    (`R09Sign76, `Sign76.Arithmetic.ratio),
    (`R09Sign76, `Sign76.Arithmetic.imageOf),
    (`R09Sign76, `Sign76.Arithmetic.collision),
    (`R09Sign76, `Sign76.Arithmetic.minus),
    (`R09Sign76, `Sign76.Arithmetic.signClass),
    (`R09Sign76, `Sign76.Arithmetic.sign_sq),
    (`R09Sign76, `Sign76.Arithmetic.sign_ne),
    (`R09Sign76, `Sign76.Arithmetic.sign_free),
    (`R09Sign76, `Sign76.Arithmetic.Signed),
    (`R09Sign76, `Sign76.Arithmetic.signedImage),
    (`R09Sign76, `Sign76.Arithmetic.signedCollision),
    (`R09Sign76, `Sign76.rescale),
    (`R09Sign76, `Sign76.signedInjective),
    (`R09Sign76, `Sign76.ordinaryProof),
    (`R09Sign76, `Sign76.signedGeneral),
    (`R09Sign76, `Sign76.signedProof),
    (`R09Sign76, `Sign76.comparison),
    (`R09Sign76Apply, `Sign76.Outside),
    (`R09Sign76Apply, `Sign76.Divisors),
    (`R09Sign76Apply, `Sign76.valuation),
    (`R09Sign76Apply, `Sign76.valuation_apply),
    (`R09Sign76Apply, `Sign76.valuationHalves),
    (`R09Sign76Apply, `Sign76.valuationUnique),
    (`R09Sign76Apply, `Sign76.UnitsModel),
    (`R09Sign76Apply, `Sign76.parity),
    (`R09Sign76Apply, `Sign76.torsionBit),
    (`R09Sign76Apply, `Sign76.reduceUnits),
    (`R09Sign76Apply, `Sign76.bitCases),
    (`R09Sign76Apply, `Sign76.reduceOnto),
    (`R09Sign76Apply, `Sign76.parityRoot),
    (`R09Sign76Apply, `Sign76.reduceKernel),
    (`R09Sign76Apply, `Sign76.Presentation),
    (`R09Sign76Apply, `Sign76.Presentation.arithmetic),
    (`R09Sign76Apply, `Sign76.halfRoster),
    (`R09Sign76Apply, `Sign76.Chars),
    (`R09Sign76Apply, `Sign76.char_sq),
    (`R09Sign76Apply, `Sign76.charCard),
    (`R09Sign76Apply, `Sign76.rational),
    (`R09Sign76Apply, `Sign76.realMap),
    (`R09Sign76Apply, `Sign76.real_neg),
    (`R09Sign76Apply, `Sign76.fieldApplication),
    (`R09Sign76Apply, `Sign76.ordinaryApplication),
    (`R09Sign76Apply, `Sign76.Supply),
    (`R09Sign76Apply, `Sign76.noTwist),
    (`R09Sign76Apply, `Sign76.existsTwist),
    (`R09Sign76Apply, `Sign76.fieldMajorant),
    (`R09Sign76Apply, `Sign76.OrdinarySupply),
    (`R09Sign76Apply, `Sign76.ordinaryMajorant)]
  unless expected.eraseDups == expected && expected == required do
    throwError "DUPLICATE_OR_OMITTED_MODULE"
  unless (heads.map Prod.snd).eraseDups == heads.map Prod.snd do
    throwError "DUPLICATE_HEADLINE"
  IO.println s!"ALLOWED_AXIOMS={allowed}"
  let some rt := env.getModuleIdx? `Mathlib | throwError "MISSING_RUNTIME"
  IO.println s!"RUNTIME Mathlib INDEX={rt}"
  for m in env.header.moduleNames do
    if m.toString.startsWith "R09Sign76" && !expected.contains m then
      throwError s!"UNLISTED_MODULE {m}"
  let mut total := 0
  for m in expected do
    let some idx := env.getModuleIdx? m | throwError s!"MISSING_MODULE {m}"
    let owned := heads.filter (fun e => e.1 == m)
    if owned.isEmpty then throwError s!"NO_HEADLINES {m}"
    for (_, h) in owned do
      unless env.contains h && env.getModuleIdxFor? h == some idx do
        throwError s!"HEADLINE_OWNERSHIP {m} {h}"
      IO.println s!"HEAD {h} {← Lean.collectAxioms h}"
    let mut count := 0
    for name in env.header.moduleData[idx.toNat]!.constNames do
      unless env.contains name && env.getModuleIdxFor? name == some idx do
        throwError s!"UNRESOLVED_DECLARATION {name}"
      let axs ← Lean.collectAxioms name
      IO.println s!"BASE {m} {name} {axs}"
      for ax in axs do
        unless allowed.contains ax do throwError s!"BAD_AXIOM {name} {ax}"
      count := count + 1
    if count == 0 then throwError s!"EMPTY_MODULE {m}"
    total := total + count
    IO.println s!"MODULE {m} INDEX={idx} DECLS={count} HEADS={owned.length}"
  for (m, h) in heads do
    unless expected.contains m do throwError s!"UNEXPECTED_OWNER {m} {h}"
  IO.println s!"RESOLVED_CORE=0/0 RESOLVED_NEW={expected.length}/{required.length} BASES={total} BAD_AXIOMS=0"
