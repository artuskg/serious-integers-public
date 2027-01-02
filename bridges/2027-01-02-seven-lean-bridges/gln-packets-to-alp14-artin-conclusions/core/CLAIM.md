# R9 · From a marked GLN cover to the two ALP14 conclusions

Source: an internal claim record in an internal research report, §§2, 4, 7.1–7.2 and the result card at lines 421–427. This is a Gate 1 specification. The implication in `Frozen.Statement` still requires a proof.

## Statement

For every GLN model `L : Lin` with `World`, `Sheaves`, `Places` and `Integers.Large`, every `Θ : Integers.Theta L` and every cover `N` of Θ for `Flow.prod GalQ`, assume `ArithmeticPackets N` as described below. Write Z for `ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf`. Given the two implications

* Z → `ArtinLSeries.NumberFieldIsGaloisCondition_32`,
* Z → `ArtinLSeries.NumberFieldDifferentiableCondition_3`,

conclude **both** `ArtinLSeries.RegularizedArtinGRH` and `ArtinLSeries.NumberFieldDifferentiableCondition_3`. Z itself and a right-half-plane Artin product for arbitrary number fields are proof obligations. Neither is a premise.

The adapter takes the large model, Θ, N and `TrueFrobenius N` together from `Fields.exists_trueFrobenius`. It specializes the universal clause of `Integers.fieldOfIntegers` at that very L and Θ. The lemma `commonPacket` obtains the quotient data on this N and projects only the product, holomorphy and zero-location fields of GLN's L-functions. The adapter supplies the two implications with `ArtinLSeries.Classical.cardGalDeduction` and `ArtinLSeries.Classical.deductionInProof_7`, respectively. Thus `Frozen.Consumer` is the pair of original ALP14 propositions with no extra premise.

## Arithmetic packets

Choose **one** extension φ into a model L′ with World, Sheaves and Places and one prime divisor family D there. Require preservation of slopes, swaps for the neutral class and equality of D's divisors with the φ-images of Θ's prime divisors. For every position-preserving continuous surjective group homomorphism q from the product flow to a flow Y satisfying GLN's no-small-subgroups predicate `Y.Lie`, take one quotient cover M with `Restricts N M q`, generators A, code θ, natural cutoff k and sequence Fr from the naturals into Y. The following data must hold together.

* M's field is the subfield of N fixed by ker q, with the induced action. A generates M's field, with action by right translation. The code on Θ's primes is full and codes A, and A has finite height. A curve over L′ has generators φ(A), contains the images of neutral objects in its class and satisfies `ClosedOrbits` for D, k and Fr.
* On the original Θ-prime fibres the measure of places at which no M-period is conjugate to Fr(p) tends to zero along the cofinite prime filter.
* `Hyp q k Fr` requires position log p for **all** natural p. For every natural d and every continuous monoid homomorphism π from the position kernel of Y into d by d complex matrices, take r to be the complex dimension of the intersection of the kernels of π(x) − I over all x. There exists F holomorphic on Re s > 0, with every zero there on Re s = 1/2. For Re s > 1 the inverse determinants det(I − p^(−s) π(phase(Fr(p))))⁻¹ over primes p ≥ k have product F(s)/(s−1)^r in the sense of `HasProd`.
* For each group H of type `Type` and homomorphisms a from GalQ and b from Y into H, suppose ker a is a neighbourhood of 1 and b(q(u)) = a(snd(u)) for every u. For cofinitely many primes p there is an arithmetic Frobenius σ at p with b(Fr(p)) conjugate to a(σ). The finite exceptional set may depend on the projection. The exponent in the defining residue congruence is p.

The cutoff and sequence precede all representations and compatible projections. No completion, growth bound, prime-sum estimate or positivity assumption occurs in this transfer. GLN supplies stronger data upstream. The statement makes no assertion about independence of the upstream proofs.

## Outputs and reduction

Z asks for a holomorphic, nowhere-zero continuation of (s−1)ζ_K(s) to Re s > 1/2 for every number field K of type `Type`, agreeing on Re s > 1. The second conclusion asks for an **entire** Z_K agreeing there, with every zero in Re s > 0 on Re s = 1/2.

The first conclusion ranges over all number fields K and L of type `Type`, every K-algebra structure on L with L/K Galois, every finite-dimensional complex representation ρ of Gal(L/K) on a space V of type `Type` and **every** family P satisfying `IsEulerFactor ρ v (P v)` at each height-one prime v of the integers of K. Each Pᵥ(z) is det(I − zA) for the action A of arithmetic Frobenius on the inertia invariants at a prime over v. For r = dim ℂ ρ.invariants there must exist an entire F whose zeros in Re s > 0 lie on Re s = 1/2 and such that, for Re s > 1,

    HasProd (v ↦ Pᵥ((Norm v)^(−s))⁻¹) (F(s)/(s−1)^r).

The intended reduction takes Z from §4 and the right-half-plane numerator F⁺ for the same ρ, P and r from §7.1, including the finite corrections at small and ramified primes. Apply both deductions to that Z. The first gives entire f and g with the same product equal to f(s)/(g(s)(s−1)^r) on Re s > 1. Every zero of g in ℂ has real part 1/2. The same holds for zeros of f in Re s > 0. Also g is nonzero somewhere and is identically 1 if dim ℂ V = 1. Section 7.2 compares the products on Re s > 1 and extends f = F⁺g throughout Re s > 0. Use F⁺ there, including at common zeros, and f/g where g is nonzero. The second deduction gives the zeta conclusion directly. The type fixes the interfaces. Proof of these transfers and gluing belongs to the next phase.

## Controls

* `satisfier` chooses a genuine packet for the projection to `Flow.line` using the marked cover. Its sequence has Fr(2) ≠ 1 because log 2 > 0. This tests a nonzero position, with a trivial position kernel on this quotient.
* `excluded` rejects the constant identity sequence for the same projection and cutoff. Position at 2 rules it out even if the cutoff exceeds 2.
* `boundary` specializes this packet to the continuous representation on zero by zero matrices. Its common fixed space has dimension zero and the right product has exponent zero.

## Pins and consumer source check

Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, mode `bridge`. The repaired reference is the `Frozen.lean` of an earlier internal attempt at SHA-256 `01d8242afcd4b9c40f9e8cfd589376907e16376df1df645f3b5fc17b678036d4`.

* GLN `9924a353b78b2920c20fdf585ae0e302d6206451`, relative to `GaussianModel/Foundations/`. See `Integers/Main.lean:40–42`, `Statement/FieldOfIntegers.lean:20–36,65–66`, `Motives/NumberFields/Main.lean:21–26`, `Motives/NumberFields/Statement.lean:10–12`, `Motives/GaloisCurves/Covers.lean:12–14,50–58,83–95`, `Integers/PrimeIntervals.lean:79–80,92–93` and `Zeros/Statement.lean:13–25`.
* ALP14 `d4095ece07abc1a29b3b774a14932f72dc158b13`, relative to `projects/14-l-function-zeros/src/P/`. Z is defined in `ClassFieldTheory/RiemannHypothesisReductions/HasZeroFreeRegularizedZetaContinuation.lean:11–17`. Under `ArtinLFunctions/`, `ArtinHolomorphy/ArtinConjecture.lean:7–11` passes Z to the classical deductions in `GaloisRepresentations/ExtendedRiemannHypothesis.lean:35–73`. The exact quotient and target types are in `GaloisRepresentations/RegularizedArtinGRH.lean:13–38` and the local factor in `GaloisRepresentations/IsFrobeniusAt.lean:25–38`. The Artin conclusion feeds the product step in `GaloisRepresentations/ArtinConjecture.lean:59–62,69–71`. A downstream consumer of the zeta conclusion is `ArtinHolomorphy/ArtinLSeries.lean:8–9`, checked as source only.
* The prescribed `external/.index/consumers.tsv` has SHA-256 `5a38f3aa77e3cacee76e38f355ac120d61af1ff12fd5744ac8d6b8371a985dae`. It indexes GLN alone. The ALP14 import is therefore labelled `UNCOVERED` by the advisory census. The source checks above identify the actual use. No archive identity or whole-project verification is claimed.
