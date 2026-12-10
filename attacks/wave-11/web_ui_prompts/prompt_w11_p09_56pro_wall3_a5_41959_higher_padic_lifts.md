# W11-P09 · Can higher local precision add information to the oriented A₅ factor?

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin a1f8204efc9bc85090e2a433366e53f8a6cf302a.
TAR SHA-256 fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8.
Archive lines refer to statements_only.tar, extracted under statements_only/statements_only/.
Wiki v14 covers B01–B244. Gate-B audits #21 and #22 bring the module census to 72/72.
Wiki v14 evidence at wiki/pages/10-verified-building-blocks.md:419, 1013–1023, 1131–1137 and 1372–1374.

Take f(T)=T⁵−T⁴−18T³−15T²+13T+3 and K=ℚ[T]/f. Its Galois closure has group A₅. Compute
Frobenius lifts at two successive precisions, compare local Artin invariants, and decide which
part of an oriented integral or overconvergent realization could escape the polynomiality
obstruction.

## What is known before lifting

ArtinHolomorphy.lean:27–40 defines IsEulerFactor as det(1−zρ(σ)) on inertia invariants.
ArtinHolomorphy.lean:42–51 asks for an entire continuation for every allowed product. The
quintic is totally real, disc(f)=41959². The target is the pair of conjugate three-dimensional
characters χ,χ′, with (χ−χ′)(σ)=±√5 on the two five-cycle classes and zero elsewhere.

B159, B214 and B228 fix orientation. For a five-cycle let r=T mod f and rᵢ=φᶦ(r), i=0,…,4.
V(φ)=Π_{i<j}(rᵢ−rⱼ). Use V/41959=+1 for 5A, −1 for 5B. Changing the starting root by a cyclic
shift preserves the product. Replacing φ by φ² interchanges its sign. For a finite étale
unramified algebra, the canonical Frobenius lift already has V=±41959 exactly.

At p=2 the sign requires mod 4. At 5,7,11 the signs are −,+,− and V mod p² is 16,15,28. The
abstract unramified quintic local field and its slopes agree for 5A and 5B. The fixed
orientation and root generator carry information which an abstract local algebra can forget.

## Implement compatible lifts

Use Aₚ,ₑ=(ℤ/pᵉ)[T]/f and arithmetic Frobenius on its residue algebra. For e=2,3 calculate φ(T)
as the unique root of f congruent to Tᵖ mod p. Take powers by substitution for φᶦ. Newton
correction uses f′(φ(T))⁻¹ in Aₚ,₁. Verify invertibility even for a split residue algebra.

Check f(φ(T))=0, φ mod p is Frobenius on the basis, φ at e=3 reduces to the e=2 matrix, and its
order on the components agrees with the factorization of f mod p. For a five-cycle compute V
in the full quotient ring. All nonconstant coefficients must vanish. Compare with the scalar
signs by reducing ±41959 modulo p³, independently of your lift routine.

Include 2,5,7,11 and every unramified prime through 200. Aggregate by class and report all
exceptions. Test replacing φ with φ² and conjugating an oriented basis by an odd permutation.
Report the extra invariant, if any, measured by the p³ digits AFTER the known sign is
supplied.

```python
import sympy as S
T = S.symbols("T")
f = S.Poly(T**5-T**4-18*T**3-15*T**2+13*T+3,T)
assert f.discriminant() == 41959**2 and f.count_roots() == 5
assert [(p,sg*41959 % p**3) for p,sg in [(2,-1),(5,-1),(7,1),(11,-1)]] == [
    (2,1),(5,41),(7,113),(11,633)]
q = 41959
G = S.Poly((T+12190)*(T+16862)*(T+4302)**3,T,modulus=q)
assert G == f.set_modulus(q)
```

The character identity χ₃=Ind(C₅,λ)−Ind(A₄,1)−Ind(D₅,1)+2·1 uses a suitable λ.
Price the global numerator and denominator orders separately if proposing a holomorphy test.

## Ramification and root numbers

At 41959 the decomposition and inertia groups are C₃. Establish the local index at the triple
factor before reading inertia from a polynomial factorization. The two other roots are simple.
For both χ,χ′ compute dim(Vᴵ), det(1−Tφ | Vᴵ), the Artin conductor exponent and its Swan part.

Fix the standard local additive character of conductor ℤₚ and a self-dual measure for
ε-factors. Use the precise normalization for the local root number (phase of ε). Include each
archimedean factor. Give tame character or finite Gauss-sum proofs when needed. Handle
unramified primes separately.

Check whether ε, conductor, Newton polygon or filtered Frobenius distinguishes the orientation
under the same forgetful operation. Specify coefficient prime and comparison when saying
“crystalline”.

## Fixed precision versus polynomiality

B158 and B179–B180 concern a separate control, a genus-29 A₅-cover in characteristic 11.
Its genuine factors are L₀=1+√5 T+11T² and L₁=1−√5 T+11T². For m≥1 let
φ₀=(1+√5)/2, φ₁=(1−√5)/2, Qᵢ=1−11ᵐφᵢT^(2m)+11^(2m)T^(4m). The counterfeit factors are
L₀Q₀/Q₁ and L₁Q₁/Q₀. They preserve the product and each genuine series modulo 11ᵐ.
Each has 4m uncancelled simple poles.

Compute the coprimality, common-radius identity with u=11ᵐT^(2m), and pole count for m=1,2,3.
Explain which extra finite-rank, pure or cohomological hypothesis actually forces
polynomiality. Higher precision in the number-field fibre alone does not impose this
hypothesis on a global family.

For one Witt/crystalline/overconvergent proposal write the integral module, action and
orientation, then identify its image under the forgetful map to the abstract unramified
algebra. The scalar determinant of either three-dimensional A₅ representation is 1.
Recover the full polynomials det(1−Tφ | Vᴵ) for χ and χ′. Verify their difference on the
five-cycles and their equality at 41959 with the same realization.

Return the lift table, bad-prime ε-data, one explicit counterfeit test and a theorem or
obstruction for the proposed realization. State the further positivity or continuation
implication still needed.

## Return contract

Pure-Mathematical Filter Rule. Reject a route only by a contradiction, counterexample
or proved obstruction with stated hypotheses. A timeout or missing library leaves it OPEN.
DO NOT write uncompiled Lean. Give mathematical proofs and executable Python/SymPy only.
Use PROVED / COMPUTED / REFUTED / OPEN for each conclusion. State hypotheses for PROVED,
the exact domain and replay for COMPUTED, a witness for REFUTED, and the first gap for OPEN.
Label unexecuted code as such. Include the input, checks and exact output of executed work.
