# Scope and independent checks

Read with [the paper](quadratic_and_support.md). The conclusions below received two distinct paper readings under the listed assumptions. The second reading was source-directed and included an independent first pass before the overlapping notes were opened. It was not a fully anonymous review. The projective-height hypotheses and their exact effective instances have no formal discharge here.

## What survives

* **V and Y.** Use ordinary ideal classes. In V the representative from a reduced form uses the boundary convention. At discriminant −23 the two inverse classes give 9/32, so a factor two can be needed. In Y the box at equality follows by compactness applied to slightly larger boxes. Pass to a primitive ideal and divide its generator by the same scaling to the power ℓ. Both real embeddings then satisfy the bound at once. At a split 2, parity after division by four rules out a trace divisible by 2. The quotient in the fibre argument can be rational or rational times √d. In either case the fractional ideal is invariant, and being killed by 2 and an odd ℓ makes its class trivial.
* **Y0 and Y3.** A triple may repeat one point, but a constant triple makes W vanish. All the finite-place gains are nonnegative in the same homogeneous coordinates. In a relative bin the archimedean gain pays log K, including the case K=1. Charge primes of 6m just once across all blocks. At j=4, ℓ=5 and g=2 the coefficient 196+14·12 equals 364. This is a sufficient price on an abstract grid, with no upper bound supplied. The cubic-generator population is a different, restricted population.
* **W and X.** For reflection exclude the cyclotomic overlap d=ℓ. The Hilbert extension and cyclotomic compositum are disjoint over the quadratic field by coprime degrees. The character ωχ is odd and distinct from ω. Its unit component vanishes, so the Kummer classes inject into the mirror class group. In X use the inverted part, local content ideals and the full different including wild powers. Choosing 2 as generator for all primes would already fail at ℓ=7. At the point's smaller defining field the extra normalized contact is supported above the base discriminant. In W the sharp joint loss is at most log(5)/2. An unspecified positive solver intercept does not supply an arbitrary negative constant.
* **D.** The proof with free constants counts continuous homomorphisms. An empty resolvent family has maximum zero by convention. Restriction to the stabilizer bounds an invariant dimension through an exact sequence, without a splitting assumption. In the nonabelian step the centralizer intersects the minimal normal subgroup trivially. A faithful irreducible constituent of the monolithic quotient recovers its kernel field. For a solvable closure only the abelian steps are needed. Conversely the cyclic extensions used in the torsion count still have solvable normal closures in that case.
* **F.** Keep the two collision types separate even when they occur on the same pair. The units are ±1 and the positive y convention leaves two signs of x. The reduction threshold is strict. Orthogonality gives an undivided identity, with the conjugate pairs counted twice. Divide only for M>0. At discriminant −23 and Z=2 the split prime gives equality for ℓ=3. At discriminant −8 and Z=2 the only candidate ramifies.

## Boundaries and counterexamples

The numerical refinement using real K and the elementary abelian quotient in the final two remarks have a shared source. Their arithmetic and representation arguments were examined, but the second reading shares the original idea. This also affects the auxiliary count of four fields with full dihedral closure of order eight. Of the five involutions, the central involution has nontrivial core. The base index-two result and the coefficient 364 are separate. The sufficient condition 1+240 b₃≤c(15,2) is provisional. Its numerical bound uses 4+12(log 2+360/(7e))<240. No bound on b₃, ordering with b₄ or implication from finiteness is asserted.

Two tempting converses fail. The assertion that every non-nilpotent group pays a class group in B fails for the simple group A₅. Its sole chief factor is nonabelian. The assertion that at most three measured values fit in every relative bin fails at d=27113, ℓ=11, j=30. The five values in the accompanying check have K=1 and strictly positive relative slack. This places no such cap on the relative-bin theorem.

A direct product of fixed estimates may overspend its coefficient. That argument cannot exclude a different treatment of the small range. Similarly, a lower bound for the coarse single-twist upper estimate in terms of max(1/Z,2BZ^(ℓ−2)/√D) bounds what that substitution proves. It gives neither an actual lower bound for torsion nor a universal method barrier. The additional analytic collision estimate requires a separate uniform explicit formula and the relevant zero hypothesis.

## Reproduction

The displayed proofs are mathematical. Run `python3 -B check_quadratic.py` in this directory with Python 3.10 or later and assertions enabled. Compare with [the transcript](quadratic.expected.txt). The script checks two coefficients, five generator identities, reduced fractions, a positive relative slack and an adverse fineness, using only integers and fractions. It does not certify the ideal class census, the full relative-bin implication or any effective upper bound on a grid. Larger numerical surveys are outside this evidence set. The theoretical results do not depend on those surveys.

## Scope of the results

### LOAD-BEARING conclusions

The core bin proof uses a simultaneous box and a two-class fibre bound. The fifth-torsion coefficient is 364 times one plus the fourth grid size.

### UNRESOLVED questions

The coefficient still contains an unknown grid size. The finite example does not certify a census.

### HUNCHES

None.

### NEGATIVE REGISTER

Five distinct projections fit a single permitted bin.

### DO-NOT-REDO

Do not divide by a possibly empty split-prime count.

```yaml
completion_record:
  version: 2
  proved: "The core bin proof uses a simultaneous box and a two-class fibre bound. The fifth-torsion coefficient is 364 times one plus the fourth grid size."
  open_assumptions: "The coefficient still contains an unknown grid size. The finite example does not certify a census."
  hunches: "none"
  refuted: "Five distinct projections fit a single permitted bin."
  do_not_redo: "Do not divide by a possibly empty split-prime count."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The core bin proof uses a simultaneous box and a two-class fibre bound. The fifth-torsion coefficient is 364 times one plus the fourth grid size."
  audit_needed: "The coefficient still contains an unknown grid size. The finite example does not certify a census."
  next_attack: "Price the set of projections of actual classes."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/fields/quadratic.expected.txt dec56b0b616d2ae1be961b502556c884f0fedf2541cbfba88dd840fc43ecd0d6"
```
