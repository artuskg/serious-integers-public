# Polynomial values on the integer lattice

**Source only.** The [original statement](../../../../statements_only/statements_only/PolynomialValues.lean) must resolve as module `PolynomialValues`. [Pencil](Pencil.lean) imports an additional Vojta statement interface that is absent from this distribution. [The inventory](../modules.json) gives its exact module and hash. The local source is readable but a clean public build of this group is unavailable.

The [reduction](R27.lean) originally required a fixed-curve resolution premise. [Split55](Split55.lean) discharges that premise. Its prior fresh check reported 481 declarations, 134 in the module and no disallowed axioms. The independent specification review accepted the unconditional resolution and the remaining conditional theorem. The final statement still needs TVSpec, Geometry and RemainingCounts. An unconditional resolution lemma does not discharge those three premises.

Fresh kernel checks covered 461 declarations for the cusp collection (114 local) and 443 for the cover collection (96 local). Both reported zero disallowed axioms. The receipt and review arrays in the inventory list cusp first, then cover. Independent specification review was qualified because several imported definitions and the full axiom policy were absent from the review materials. [R27Cusp56](R27Cusp56.lean) treats the distinct levels of $(x^2-y^3)^2+y$, with bound $20\cdot2^{56}N^{7/8}$ for $N\ge8^{64}$. [R27Cover56](R27Cover56.lean) repairs the exceptional equation in the cover argument under its typed prerequisites. A surface, the required integral reduction and normalized height estimates remain to be constructed.

## Uniform moving curves

**Independent paper review.** The estimate below applies to any simultaneous choice satisfying its hypotheses. The review checked order additivity with repeated factors, the line estimate, cell and translate bounds, singularities and the saving exponent. It gives no general method for finding the witnesses or the equation. The argument uses elementary interpolation, unique factorization, the real implicit function theorem and projective Bézout with intersection multiplicities. It is separate from the Lean reductions above.

Let f in Q[x,y] have degree m, with D≥1 an integer such that Df has integral coefficients. Assume f is nonnegative on the full integer lattice. Take one lattice witness for each of finitely many different rational values in [0,N], N≥1. Let a nonzero complex polynomial H of degree at most d, d≥1, vanish at each selected point with local order at least μ≥1. The polynomial may depend on N and the selection. Factor over C. For each nonlinear irreducible component suppose its contributing witnesses are in a translated axis-parallel square of side 2X, X≥1, possibly different translates per component. No bound is needed on witnesses charged only to lines.

Claim the number of selected levels is at most
  [3d(m+1)√(DN) + 60 d^(4/3) X^(2/3) + 60 d²] / μ.

A line with at most one lattice point costs one. Otherwise parameterize it by a lattice base and a primitive integral direction. Df on that line is an integral univariate polynomial. A constant contributes only one level. A nonconstant restriction has degree ℓ≥2, since it is nonnegative on all integers. Among q chosen parameters take ℓ+1 at gaps at least h=floor((q−1)/ℓ) if h≥1. Interpolating shows its leading coefficient has magnitude at most DN·2^ℓ/(ℓ! h^ℓ) and at least 1. Thus q≤ℓ(h+1)≤3ℓ√(DN), with the bound also sufficient for h=0.

For a nonlinear absolutely irreducible component Q of degree a≥2 subdivide the plane into cells of side R=max(1,(X/a)^(1/3)). At most 8a(2X/R+3)+a² cells are needed. Indeed use all grid lines bordering cells that meet the square. There are at most 2(2X/R+3) lines. Each meets Q in at most a points, each incident to at most four cells. If a cell has no boundary intersection but contains a real zero, use the leftmost point of the compact zero set in the cell. For Q real up to scale it satisfies Q_y=0. There are at most a(a−1) such points because Q_y is nonzero of lower degree. In the nonreal case all real points lie on Q and its distinct conjugate, at most a². Assign boundary points to just one cell.

Use an anchor in every occupied cell. Each extra selected point differs from its anchor by one of at most 9R² nonzero integer displacements. A fixed displacement allows at most a² such points by intersection with a translate. Coincidence would force equality by the leading term and thus invariance by a nonzero translation, giving a polynomial in a transverse linear form, impossible for this irreducible degree in characteristic zero. Excess local order costs at most a(a−1) more by intersection with Q_y because a point of order b≥2 contributes at least b−1. Consequently a component costs at most
  8a(2X/R+3) + a² + 9a²R² + a(a−1) ≤ 60(a^(4/3) X^(2/3)+a²).
Multiply by the multiplicities of the factors and use the total degree budget. Local orders add and their sum is at least μ times the number of levels.

If for all large N and every finite set of distinct represented values in [0,N], all but B N^(1−η) of them have such witnesses with d≤A N^α, X≤C N^β, A,C≥1, B≥0, η>0, α,β≥0, take μ=1. The whole set has size at most
  [B+3A(m+1)√D+60A^(4/3)C^(2/3)+60A²] N^(1−δ)
when δ=min(η, 1/2−α, 1−4α/3−2β/3, 1−2α)>0. In particular α=1/8 and β=1 give δ=min(η,1/6). This is conditional on the simultaneous incidence and exception estimates, with no claim to produce them.

**Boundary checks.** With $f=x^2$, $N=1$, witnesses $(0,0),(1,0)$ and equation $y^2$, both levels have order two on the repeated line. For $f=x$ on the same line, the unrestricted nonnegativity assumption fails and integer levels through $N$ grow linearly. Thus the line argument cannot be transferred to a one-sided domain. A nonzero equation through chosen representatives does not bound all representatives.

<details>
<summary>Scope and verification record</summary>

### LOAD-BEARING conclusions

The independent check accepts the resolution of the fixed-curve premise and the conditional implication.

### UNRESOLVED questions

The height grant, the geometric model and the remaining counts are still required. The two later sources still need an independent comparison with all imported definitions and the named axiom list.

### HUNCHES

None.

### NEGATIVE REGISTER

The isolated double cusp cannot settle the count for every polynomial.

### DO-NOT-REDO

Retain the fixed exceptional equation in the cover. Separate distinct levels from the number of preimages.

```yaml
completion_record:
  proved: "The independent check accepts the resolution of the fixed-curve premise and the conditional implication."
  open_assumptions: "The height grant, the geometric model and the remaining counts are still required. The two later sources still need an independent comparison with all imported definitions and the named axiom list."
  hunches: "none"
  refuted: "No new refutations"
  do_not_redo: "Retain the fixed exceptional equation in the cover. Separate distinct levels from the number of preimages."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Source verification for values/findings.md"
  audit_needed: "The height grant, the geometric model and the remaining counts are still required. The two later sources still need an independent comparison with all imported definitions and the named axiom list."
  next_attack: "Construct the surface and height comparison needed for the exceptional set."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/values/Split55.lean 191152d0a9f3038a8ac2f26e0c4e05c8dd213c1b6163ded8fccac0e47d332a30"
```

</details>
