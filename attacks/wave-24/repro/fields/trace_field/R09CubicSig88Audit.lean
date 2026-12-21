import R09CubicSig88Apply

open scoped NumberField Classical
open NumberField R09Trace80
namespace R09CubicSig88

theorem exactTarget :
    ∀ (F : Type) [Field F] [NumberField F], Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3 →
      ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 →
        (∀ σ : F, FiniteUnramified σ → Shape δ σ) ∧
        Transport δ I ∧ PairwiseUnique F ∧
        (FiniteUnramified (1 : F) ∧ S (1 : F) = ∅) ∧
        (EmptyFamily F ∨ Fixed δ) ∧ Branches δ I := result

theorem exactDegree :
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ 3 →
      ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 → Conclusion δ I :=
  byDegree

theorem exactShapes :
    (∀ (F : Type) [Field F] [NumberField F], Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3 →
      ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 →
        ∀ σ : F, FiniteUnramified σ → Shape δ σ) ∧
    (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ 3 →
      ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 →
        ∀ σ : F, FiniteUnramified σ → Shape δ σ) := ⟨atReal, atDegree⟩

theorem exactFamily :
    ∀ (F : Type) [Field F] [NumberField F], Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3 →
      ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 →
        Transport δ I ∧ PairwiseUnique F ∧
        (FiniteUnramified (1 : F) ∧ S (1 : F) = ∅) ∧ (EmptyFamily F ∨ Fixed δ) :=
  fun F _ _ hc δ I hd hi =>
    ⟨atAdjustment F hc δ I hd hi,atFamily F hc δ I hd hi⟩

theorem exactBranches :
    ∀ (F : Type) [Field F] [NumberField F], Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3 →
      ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 → Branches δ I := by
  intro F _ _ hc δ I hd hi
  exact ⟨atLive F hc δ I hd hi,atEmpty F hc δ I hd hi,
    fun he h3 hp => atPatterns F h3 δ I hd hi he hp,
    simultaneous F hc δ I hd hi,whenEmptyPatterns F hc δ I hd hi⟩

theorem exactSimultaneous :
    ∀ (F : Type) [Field F] [NumberField F], Fintype.card (F →ₐ[ℚ] ℝ) ≤ 3 →
      ∀ (δ : F) (I : FI F), δ ≠ 0 → principal δ * delta F = I^2 →
        ((∀ τ : F, FiniteUnramified τ → S τ = ∅) →
          ∃ (z : F) (B : FI F), z ≠ 0 ∧ principal z = B^2 ∧ Mixed (δ*z)) →
        ∃ (z : F) (B : FI F), z ≠ 0 ∧ principal z = B^2 ∧
          ∃ (δ' : F) (J : FI F), δ' = δ*z ∧ J = I*B ∧ δ' ≠ 0 ∧
            principal δ' * delta F = J^2 ∧ Mixed δ' ∧
            ∀ τ : F, FiniteUnramified τ → Mixed (δ'*τ) := simultaneous

theorem exactRational :
    Conclusion (1 : ℚ) 1 ∧ EmptyFamily ℚ ∧ ¬ Supply (1 : ℚ) ∧ ¬ Adjusted (1 : ℚ) 1 :=
  ⟨atRational.1,rationalBoundary⟩

end R09CubicSig88

set_option pp.explicit true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 4000000
#check @R09CubicSig88.exactTarget
#print R09CubicSig88.exactTarget
#print axioms R09CubicSig88.exactTarget
#check @R09CubicSig88.exactDegree
#print R09CubicSig88.exactDegree
#print axioms R09CubicSig88.exactDegree
#check @R09CubicSig88.exactShapes
#print R09CubicSig88.exactShapes
#print axioms R09CubicSig88.exactShapes
#check @R09CubicSig88.exactFamily
#print R09CubicSig88.exactFamily
#print axioms R09CubicSig88.exactFamily
#check @R09CubicSig88.exactBranches
#print R09CubicSig88.exactBranches
#print axioms R09CubicSig88.exactBranches
#check @R09CubicSig88.exactSimultaneous
#print R09CubicSig88.exactSimultaneous
#print axioms R09CubicSig88.exactSimultaneous
#check @R09CubicSig88.exactRational
#print R09CubicSig88.exactRational
#print axioms R09CubicSig88.exactRational
#check @R09CubicSig88.b3
#print R09CubicSig88.b3
#print axioms R09CubicSig88.b3
#check @R09CubicSig88.m110
#print R09CubicSig88.m110
#print axioms R09CubicSig88.m110
#check @R09CubicSig88.m011
#print R09CubicSig88.m011
#print axioms R09CubicSig88.m011
#check @R09CubicSig88.empty3
#print R09CubicSig88.empty3
#print axioms R09CubicSig88.empty3
#check @R09CubicSig88.firstFalsifier
#print R09CubicSig88.firstFalsifier
#print axioms R09CubicSig88.firstFalsifier
#check @R09CubicSig88.oneBaseFails
#print R09CubicSig88.oneBaseFails
#print axioms R09CubicSig88.oneBaseFails
#check @R09CubicSig88.positiveFamily
#print R09CubicSig88.positiveFamily
#print axioms R09CubicSig88.positiveFamily
#check @R09CubicSig88.singletonExcluded
#print R09CubicSig88.singletonExcluded
#print axioms R09CubicSig88.singletonExcluded
#check @R09CubicSig88.noMixedIdentity
#print R09CubicSig88.noMixedIdentity
#print axioms R09CubicSig88.noMixedIdentity
#check @R09CubicSig88.b4
#print R09CubicSig88.b4
#print axioms R09CubicSig88.b4
#check @R09CubicSig88.m4
#print R09CubicSig88.m4
#print axioms R09CubicSig88.m4
#check @R09CubicSig88.fourTests
#print R09CubicSig88.fourTests
#print axioms R09CubicSig88.fourTests
#check @R09CubicSig88.RealPlace
#print R09CubicSig88.RealPlace
#print axioms R09CubicSig88.RealPlace
#check @R09CubicSig88.S
#print R09CubicSig88.S
#print axioms R09CubicSig88.S
#check @R09CubicSig88.Opp
#print R09CubicSig88.Opp
#print axioms R09CubicSig88.Opp
#check @R09CubicSig88.Mixed
#print R09CubicSig88.Mixed
#print axioms R09CubicSig88.Mixed
#check @R09CubicSig88.Shape
#print R09CubicSig88.Shape
#print axioms R09CubicSig88.Shape
#check @R09CubicSig88.EmptyFamily
#print R09CubicSig88.EmptyFamily
#print axioms R09CubicSig88.EmptyFamily
#check @R09CubicSig88.Live
#print R09CubicSig88.Live
#print axioms R09CubicSig88.Live
#check @R09CubicSig88.Stable
#print R09CubicSig88.Stable
#print axioms R09CubicSig88.Stable
#check @R09CubicSig88.Fixed
#print R09CubicSig88.Fixed
#print axioms R09CubicSig88.Fixed
#check @R09CubicSig88.Transport
#print R09CubicSig88.Transport
#print axioms R09CubicSig88.Transport
#check @R09CubicSig88.PairwiseUnique
#print R09CubicSig88.PairwiseUnique
#print axioms R09CubicSig88.PairwiseUnique
#check @R09CubicSig88.Supply
#print R09CubicSig88.Supply
#print axioms R09CubicSig88.Supply
#check @R09CubicSig88.Patterns
#print R09CubicSig88.Patterns
#print axioms R09CubicSig88.Patterns
#check @R09CubicSig88.Works
#print R09CubicSig88.Works
#print axioms R09CubicSig88.Works
#check @R09CubicSig88.Adjusted
#print R09CubicSig88.Adjusted
#print axioms R09CubicSig88.Adjusted
#check @R09CubicSig88.Branches
#print R09CubicSig88.Branches
#print axioms R09CubicSig88.Branches
#check @R09CubicSig88.Conclusion
#print R09CubicSig88.Conclusion
#print axioms R09CubicSig88.Conclusion
#check @R09CubicSig88.Target
#print R09CubicSig88.Target
#print axioms R09CubicSig88.Target
#check @R09CubicSig88.DegreeTarget
#print R09CubicSig88.DegreeTarget
#print axioms R09CubicSig88.DegreeTarget
#check @R09CubicSig88.consumeBranches
#print R09CubicSig88.consumeBranches
#print axioms R09CubicSig88.consumeBranches
#check @R09CubicSig88.consumeOne
#print R09CubicSig88.consumeOne
#print axioms R09CubicSig88.consumeOne
#check @R09CubicSig88.ratControl
#print R09CubicSig88.ratControl
#print axioms R09CubicSig88.ratControl
#check @R09CubicSig88.zeroExcluded
#print R09CubicSig88.zeroExcluded
#print axioms R09CubicSig88.zeroExcluded
#check @R09CubicSig88.ratConsumer
#print R09CubicSig88.ratConsumer
#print axioms R09CubicSig88.ratConsumer
#check @R09CubicSig88.memS
#print R09CubicSig88.memS
#print axioms R09CubicSig88.memS
#check @R09CubicSig88.oppositeBits
#print R09CubicSig88.oppositeBits
#print axioms R09CubicSig88.oppositeBits
#check @R09CubicSig88.signedMask
#print R09CubicSig88.signedMask
#print axioms R09CubicSig88.signedMask
#check @R09CubicSig88.maskCard
#print R09CubicSig88.maskCard
#print axioms R09CubicSig88.maskCard
#check @R09CubicSig88.oppositePair
#print R09CubicSig88.oppositePair
#print axioms R09CubicSig88.oppositePair
#check @R09CubicSig88.classify
#print R09CubicSig88.classify
#print axioms R09CubicSig88.classify
#check @R09CubicSig88.scaledSquare
#print R09CubicSig88.scaledSquare
#print axioms R09CubicSig88.scaledSquare
#check @R09CubicSig88.equalFlips
#print R09CubicSig88.equalFlips
#print axioms R09CubicSig88.equalFlips
#check @R09CubicSig88.transportAll
#print R09CubicSig88.transportAll
#print axioms R09CubicSig88.transportAll
#check @R09CubicSig88.pairwiseMasks
#print R09CubicSig88.pairwiseMasks
#print axioms R09CubicSig88.pairwiseMasks
#check @R09CubicSig88.oneEmpty
#print R09CubicSig88.oneEmpty
#print axioms R09CubicSig88.oneEmpty
#check @R09CubicSig88.fixedPair
#print R09CubicSig88.fixedPair
#print axioms R09CubicSig88.fixedPair
#check @R09CubicSig88.liveWorks
#print R09CubicSig88.liveWorks
#print axioms R09CubicSig88.liveWorks
#check @R09CubicSig88.emptyWorks
#print R09CubicSig88.emptyWorks
#print axioms R09CubicSig88.emptyWorks
#check @R09CubicSig88.patternSupply
#print R09CubicSig88.patternSupply
#print axioms R09CubicSig88.patternSupply
#check @R09CubicSig88.result
#print R09CubicSig88.result
#print axioms R09CubicSig88.result
#check @R09CubicSig88.byDegree
#print R09CubicSig88.byDegree
#print axioms R09CubicSig88.byDegree
#check @R09CubicSig88.atReal
#print R09CubicSig88.atReal
#print axioms R09CubicSig88.atReal
#check @R09CubicSig88.atDegree
#print R09CubicSig88.atDegree
#print axioms R09CubicSig88.atDegree
#check @R09CubicSig88.atAdjustment
#print R09CubicSig88.atAdjustment
#print axioms R09CubicSig88.atAdjustment
#check @R09CubicSig88.atFamily
#print R09CubicSig88.atFamily
#print axioms R09CubicSig88.atFamily
#check @R09CubicSig88.atLive
#print R09CubicSig88.atLive
#print axioms R09CubicSig88.atLive
#check @R09CubicSig88.atEmpty
#print R09CubicSig88.atEmpty
#print axioms R09CubicSig88.atEmpty
#check @R09CubicSig88.atPatterns
#print R09CubicSig88.atPatterns
#print axioms R09CubicSig88.atPatterns
#check @R09CubicSig88.simultaneous
#print R09CubicSig88.simultaneous
#print axioms R09CubicSig88.simultaneous
#check @R09CubicSig88.whenEmptyPatterns
#print R09CubicSig88.whenEmptyPatterns
#print axioms R09CubicSig88.whenEmptyPatterns
#check @R09CubicSig88.atRational
#print R09CubicSig88.atRational
#print axioms R09CubicSig88.atRational
#check @R09CubicSig88.rationalBoundary
#print R09CubicSig88.rationalBoundary
#print axioms R09CubicSig88.rationalBoundary
