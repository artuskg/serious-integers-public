# W15-P06 · Point, coset and good-reduction witnesses on a single integral plane cubic

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Work over the rational subfield of an algebraic closure of ℚ. Take the cubic E defined by Y²Z=X³−2XZ², with O=[0:1:0] and P=[2:2:1]. Construct explicit positive-dimensional abelian-variety data in the two distinct archive namespaces, with its group-over-Spec structure, properness, geometric integrality and the projective coordinate charts. A singleton on E is a closed testing subset. E itself supplies a positive-dimensional coset. Read EffectiveFaltings.lean:14-56, EffectiveFaltings.lean:78-112 and EffectiveFaltings.lean:116-120. The law sends (P,Q) to P·Q⁻¹. Both arguments range over all geometric representatives admitted by the definition.

1. For X={P} try the equations X₀−2X₂, X₁−2X₂ and the single constant output [0:1:0]. Prove these cut out exactly X among nonzero projective tuples and satisfy IsLawOn for every pair in X. Verify the cover, affine generators and ratio identities over every test ring. Read the exact inputs g,m,n,r, the total degrees, coefficient-height sums, logHeight of P, discriminant and the two branches of OffCosetsWith. Justify why no infinite subgroup translates into this singleton. Give numerical or symbolic values for each side and a nontrivial explicit choice of test constants. A choice of constants here proves one quantified instance. On X=E give a genuine infinite subgroup, charts on O as well as the affine part, and complete difference laws or an explicit local obstruction to one proposed set of laws.
2. In the second namespace prove the bounded-degree equations for the subgroup and its translate in the coset branch, or verify the singleton height branch for OffCutCosetsWith. Make the transport between the two structures explicit. Evaluate comparisonConstant(1,1,1) exactly by a factored integer and a reproducible residue, and give the diagonal input for k=2. Identify where this numerical function enters the succeeding bound constructors and where the geometric data enter the height predicates. Give a separate verdict for the stronger uniform and list clauses. Read EffectiveFaltingsCosets.lean:38-56, EffectiveFaltingsCosets.lean:248-260, EffectiveFaltingsCosets.lean:270-283, EffectiveFaltingsCosets.lean:293-317, EffectiveFaltingsCosets.lean:322-355 and EffectiveFaltingsCosets.lean:392-429.
3. For the same cubic as a ternary homogeneous form show smooth reduction at every odd prime over every residue extension by the partial derivatives, with scale and GL₃ change equal to the identity. Treat the point at infinity and the fibre at 2 explicitly. Compute cond({2}) and bound the normalized coefficient heights in the Szpiro instance. A singular chosen special fibre alone does not test all changes of variables permitted by GoodReduction. Distinguish the separate finite list Count and the General predicate for projective varieties, whose models and birational hypotheses are additional. Read ShafarevichVarieties.lean:15-19, ShafarevichVarieties.lean:31-34, ShafarevichVarieties.lean:46-57, ShafarevichVarieties.lean:155-169 and ShafarevichVarieties.lean:218-241.

## Python 3.12 + SymPy starter

```python
import sympy as s
x,y,z = s.symbols("x y z")
F = y*y*z-x**3+2*x*z*z
assert F.subs({x:2,y:2,z:1}) == 0
assert -16*4*(-2)**3 == 512
def compare(b,n,k):
    E = 100*(b+1)*k*(10**4*b*b*(2*b)**b*k+1)
    A = 4*n*(5+(b+2)*E+2*b)
    H = (3**(25+b)*E**(b+2))**(8*n*n)
    Y = 7*n*H*b*E**3*A**2
    return 100*b*n*E**3*A*Y**(2*b)+100
C = compare(1,1,1)
assert C.bit_length() == 2050 and C % 1000003 == 644401
print("bit length and residue mod 1000003", C.bit_length(), C % 1000003)
print("gradient at O", [s.diff(F,t).subs({x:0,y:1,z:0}) for t in (x,y,z)])
```

Return a witness table keyed by the actual predicates and a complete worked height and conductor calculation. For any Lean 4.34.1 proof identify its imports, finite data, kernel replay and axiom dependencies. The three full statements have universal quantifiers beyond these examples.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
