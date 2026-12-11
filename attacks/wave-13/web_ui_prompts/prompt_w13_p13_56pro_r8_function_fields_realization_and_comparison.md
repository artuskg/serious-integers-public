# W13-P13 · Close the two function-field obligations in R8

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Use `MordellPlaneCurves.lean:38-47` and `MordellPlaneCurves.lean:57-68` for the premise. Read `EffectiveMordell.lean:24-37`, `EffectiveMordell.lean:47-52`, `EffectiveMordell.lean:62-91` and `EffectiveMordell.lean:101-111` for the divisor spaces, the scheme model, the genus threshold and the receiving statement.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Work over $k=\overline{\mathbb Q}$. A place of $K/k$ is a surjective valuation $K\to\mathbb Z^{\rm mult}_0$ trivial on $k^\times$ with the specified normalization. Write $\mathcal G(K,g)$ for the existence of an integer $N$ such that every finitely supported signed divisor $D$ on these places of degree at least $N$ satisfies $\dim_k\operatorname{span}_k\{f:v(f)\le\exp(D(v))\ \forall v\}+g=\deg D+1$. The scheme model $C/k$ is smooth of relative dimension 1, proper and geometrically integral. Its genus is the dimension of the intersection, over **all** scheme points, of the $k$-spans of $a\,db$ for $a,b$ in the image of that point's local ring in $k(C)$.

Module 75 has already proved that the archive's entire plane-genus equivalence is equivalent to the conjunction of the following two assertions. Its final theorem retains the arithmetic antecedent when expressing the literal arrow. Present a proof of the geometric assertions, then apply that theorem.

* Realization. For every field $K/k$ and $t\in K$ transcendental with $[K:k(t)]<\infty$, for every $g\ge2$ satisfying $\mathcal G(K,g)$, exhibit such a $C/k$ and a $k$-algebra equivalence $K\simeq k(C)$. No identification of the genus is required at this step.
* Comparison. For every such model $C$ and $t\in k(C)$ transcendental with $[k(C):k(t)]<\infty$, prove $(\exists g\ge2,\mathcal G(k(C),g))\Longleftrightarrow 2\le\operatorname{genus}(C)$. Work out both implications.

The following are the two factors of the right-hand side of `W11R8.planeGenus_iff_realization_and_comparison`, with local names for use in your answer.

```lean
open EffectiveMordell.Arithmetic EffectiveMordell.Arithmetic.PlaneModel IntermediateField

abbrev Realization13 : Prop :=
  ∀ (K : Type) [Field K] [Algebra AlgebraicNumbers K] (t : K),
    Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ K →
    ∀ g : ℕ, 2 ≤ g → Genus K g →
    ∃ C : SmoothCurve AlgebraicNumbers, Nonempty (K ≃ₐ[AlgebraicNumbers] C.field)

abbrev Comparison13 : Prop :=
  ∀ (C : SmoothCurve AlgebraicNumbers) (t : C.field),
    Transcendental AlgebraicNumbers t → FiniteDimensional AlgebraicNumbers⟮t⟯ C.field →
    ((∃ g : ℕ, 2 ≤ g ∧ Genus C.field g) ↔ 2 ≤ C.genus)
```

Construct the normalization of $\mathbb P^1_k$ in the finite extension. Prove finiteness on a pair of affine charts, smoothness/properness/geometric integrality, relative dimension and compatibility of the constants map. Relate closed points to the exact **normalized** places including infinity, and justify equality of the local-ring span with the regular differential stalk inside $\Omega_{K/k}$. Account for the generic point and for valuation divisors with negative coefficients. Derive the printed eventual formula for all high-degree divisors by Riemann–Roch and duality. Recover uniqueness of the numerical genus using high multiples of a genuine place. Handle $g=0,1$ as negative controls for the large-genus predicate.

Map the proof to Lean 4.34.1 with Mathlib v4.34.1. Give precisely typed new lemmas for unimplemented steps and concrete compositions at the two obligations. Use an exact endpoint if you can execute it. An unchecked proof script or an unverified library name is a roadmap item. Do not discharge a claim via the target's `statement`, its `sorry`, an added axiom, or a wrapper assuming one of the two conclusions.

## Python 3.12 + SymPy starter

```python
from sympy import Poly, symbols, gcd

x = symbols("x")
f = Poly(x**5-x+1,x)
assert gcd(f,f.diff()).degree() == 0
# Unique point at infinity on y^2=f(x), semigroup <2,5>.
for n in range(3,13):
    poles = [2*j for j in range(n//2+1)]
    poles += [5+2*j for j in range(max(0,(n-5)//2+1))]
    assert len(poles)+2 == n+1
# On P^1, D=n[infinity]-2[0]. Polynomial basis x^2,...,x^n.
for n in range(2,9):
    assert len(range(2,n+1)) == (n-2)+1
print("genus-two non-gaps through 12", sorted(poles), "rational signed-divisor test passed")
```

## Return

Return the two geometric proofs and the native consequence `MordellPlaneCurves.Statement → EffectiveMordell.Statement`, preserving the printed constants. Label the mathematical verdict and actual Lean execution status independently. The working graph already uses the paper R8 edge. A kernel closure would improve its evidence, with no automatic generator saving.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
