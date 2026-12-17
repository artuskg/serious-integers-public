# Scope and independent checks

Read with [the paper](quadratic_and_support.md). The conclusions below received at least two distinct paper readings under the listed assumptions. The second reading was source-directed and included an independent first pass before the overlapping notes were opened. It was not a fully anonymous review. The projective-height hypotheses and their exact effective instances have no formal discharge here.

## What survives

* **V and Y.** Use ordinary ideal classes. In V the representative from a reduced form uses the boundary convention. At discriminant −23 the two inverse classes give 9/32, so a factor two can be needed. In Y the box at equality follows by compactness applied to slightly larger boxes. Pass to a primitive ideal and divide its generator by the same scaling to the power ℓ. Both real embeddings then satisfy the bound at once. At a split 2, parity after division by four rules out a trace divisible by 2. The quotient in the fibre argument can be rational or rational times √d. In either case the fractional ideal is invariant, and being killed by 2 and an odd ℓ makes its class trivial.
* **Y0 and Y3.** A triple may repeat one point, but a constant triple makes W vanish. All the finite-place gains are nonnegative in the same homogeneous coordinates. In a relative bin the archimedean gain pays log K, including the case K=1. Charge primes of 6m just once across all blocks. At j=4, ℓ=5 and g=2 the coefficient 196+14·12 equals 364. This is a sufficient price on an abstract grid, with no upper bound supplied. The cubic-generator population is a different, restricted population.
* **W and X.** For reflection exclude the cyclotomic overlap d=ℓ. The Hilbert extension and cyclotomic compositum are disjoint over the quadratic field by coprime degrees. The character ωχ is odd and distinct from ω. Its unit component vanishes, so the Kummer classes inject into the mirror class group. In X use the inverted part, local content ideals and the full different including wild powers. Choosing 2 as generator for all primes would already fail at ℓ=7. At the point's smaller defining field the extra normalized contact is supported above the base discriminant. In W the sharp joint loss is at most log(5)/2. An unspecified positive solver intercept does not supply an arbitrary negative constant.
* **D.** The proof with free constants counts continuous homomorphisms. An empty resolvent family has maximum zero by convention. Restriction to the stabilizer bounds an invariant dimension through an exact sequence, without a splitting assumption. In the nonabelian step the centralizer intersects the minimal normal subgroup trivially. A faithful irreducible constituent of the monolithic quotient recovers its kernel field. For a solvable closure only the abelian steps are needed. Conversely the cyclic extensions used in the torsion count still have solvable normal closures in that case.
* **F.** Keep the two collision types separate even when they occur on the same pair. The units are ±1 and the positive y convention leaves two signs of x. The reduction threshold is strict. Orthogonality gives an undivided identity, with the conjugate pairs counted twice. Divide only for M>0. At discriminant −23 and Z=2 the split prime gives equality for ℓ=3. At discriminant −8 and Z=2 the only candidate ramifies.

## Boundaries and counterexamples

A separate blind reading confirmed the absolute and relative bin arguments, V, Y and the character estimate B1. These three results now have three paper lineages. For B1 the kernel of local restriction factors through the ordinary class group modulo places above S. The finite places cost at most 2ns+n local dimensions, including the wild terms over ℓ, and real signs cost at most n. This covers ℓ=2 and empty S. The degree-two sign can occur at a real place even when there is no finite ramification allowed outside S. A character ramified at a finite place outside S is excluded. The optional improvement after Y1 applies to R/H only in general. Keep the denominator 4r for H.

The smaller index in (v) and the group extension in (vi) each have two independent paper lineages. The original development and overlapping review count once. With K=d^(41/144) the remaining gap to 1/3 is 7/144. The coefficient uses 4+12(log 2+360/(7e))<240. The imaginary case also follows directly from V. This proves the sufficient implication from 1+240 b₃≤c(15,2). No upper bound for b₃, ordering with b₄ or numerical price follows. The earlier coefficient 364 uses b₄.

For (vi), assume every bⱼ finite. In a chief series through the nilpotent normal subgroup, a minimal normal layer in its image meets the centre and hence lies in it. The quotient acts through commuting involutions. In odd characteristic these split simultaneously. In characteristic two the odd number of nonzero vectors gives a fixed nonzero vector, so irreducibility gives the trivial line. Functional orbits therefore have size at most two. Over a fixed marked lower field distinct lifts have distinct kernels. Composition with a nonzero functional is injective by irreducibility and restriction costs the H² factor. B1 includes real signs. Over a quadratic resolvent use |disc|≤4m_S, genus theory for 2 and the quadratic torsion bounds for odd primes. Split the exponent budget over the fixed number of layers and absorb A^|S| by splitting primes at A^(2/η). This gives a free constant depending on G and η. The example D₅ × D₅ has an elementary abelian quotient of order four, yet every index-two subgroup contains both 5-factors and acts by inversion on at least one. The separate count of four full-closure fields for the group of order eight still needs independent review. No other support converse or effective constant receives additional credit.

Two tempting converses fail. The assertion that every non-nilpotent group pays a class group in B fails for the simple group A₅. Its sole chief factor is nonabelian. The assertion that at most three measured values fit in every relative bin fails at d=27113, ℓ=11, j=30. The five values in the accompanying check have K=1 and strictly positive relative slack. This places no such cap on the relative-bin theorem.

A direct product of fixed estimates may overspend its coefficient. That argument cannot exclude a different treatment of the small range. Similarly, a lower bound for the coarse single-twist upper estimate in terms of max(1/Z,2BZ^(ℓ−2)/√D) bounds what that substitution proves. It gives neither an actual lower bound for torsion nor a universal method barrier. The additional analytic collision estimate requires a separate uniform explicit formula and the relevant zero hypothesis.

## Reproduction

The displayed proofs are mathematical. Run `python3 -B check_quadratic.py` in this directory with Python 3.10 or later and assertions enabled. Compare with [the transcript](quadratic.expected.txt). The script checks two coefficients, five generator identities, reduced fractions, a positive relative slack and an adverse fineness, using only integers and fractions. It does not certify the ideal class census, the full relative-bin implication or any effective upper bound on a grid. Larger numerical surveys are outside this evidence set. The theoretical results do not depend on those surveys.

## Scope of the results

### LOAD-BEARING conclusions

The core bin proof uses a simultaneous box and a two-class fibre bound. The two sufficient fifth-torsion coefficients are 364(1+b₄) and 1+240b₃.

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
  proved: "The core bin proof uses a simultaneous box and a two-class fibre bound. The two sufficient fifth-torsion coefficients are 364(1+b₄) and 1+240b₃."
  open_assumptions: "The coefficient still contains an unknown grid size. The finite example does not certify a census."
  hunches: "none"
  refuted: "Five distinct projections fit a single permitted bin."
  do_not_redo: "Do not divide by a possibly empty split-prime count."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The core bin proof uses a simultaneous box and a two-class fibre bound. The two sufficient fifth-torsion coefficients are 364(1+b₄) and 1+240b₃."
  audit_needed: "The coefficient still contains an unknown grid size. The finite example does not certify a census."
  next_attack: "Price the set of projections of actual classes."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/fields/quadratic.expected.txt dec56b0b616d2ae1be961b502556c884f0fedf2541cbfba88dd840fc43ecd0d6"
```
