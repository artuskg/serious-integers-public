# W13-P16 · Joint implications among torsion, Galois images and effective models

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Read `TorsionConjecture.lean:43-45`, `TorsionConjecture.lean:59-75` and `TorsionConjecture.lean:81-86`. For Galois images read `SerreUniformityQuestion.lean:25-36`, `SerreUniformityQuestion.lean:47-57`, `SerreUniformityQuestion.lean:67-78` and `SerreUniformityQuestion.lean:101-109`. For small models read `EffectiveShafarevich.lean:25-30`, `EffectiveShafarevich.lean:71-81` and `EffectiveShafarevich.lean:93-100`. Additional premises or targets are `ShafarevichVarieties.lean:49-57`, `ShafarevichVarieties.lean:218-241`, `LangSilvermanConjecture.lean:350-377`, `ZilberPinkConjecture.lean:237-243`, `ZilberPinkConjecture.lean:299-311` and `ZilberPinkHeights.lean:380-393`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Try both directions between the three main statements. Hunt a genuinely new joint arrow by adding the listed variety, canonical-height or period-domain statements. A finite count of fixed torsion points, realization of an entire $\mathrm{SL}_2$ or $\mathrm{GL}_2$ action and a bounded plane equation for a curve are three specific outputs. Write a map producing each one used. No target or a consequence already equivalent to it may be assumed as an independent premise.

1. The torsion source covers every abelian variety of dimension at most $g$ and every ground field of degree at most $d$, with $(\operatorname{ack}(6,g+9)d)^{\operatorname{ack}(6,g+9)}$. It bounds rational torsion and the finite-order geometric points fixed by all $K$-automorphisms fixing each algebraic number with a single simultaneously conjugate element over **all** complex embeddings. The Serre source uses non-CM elliptic curves, $p$-torsion, specified large-prime thresholds and $p\nmid\mathrm{disc}(F)$ for fullness. Account for prime powers, small primes, CM, determinant, and $g>1$. Test proper subgroups with full determinant and no nonzero fixed vector. Distinguish a group-theoretic obstruction from realization by elliptic curves satisfying all hypotheses.
2. Effective Shafarevich requires a small plane equation over $F$ for every genus-$g\ge2$ curve good outside $S$, with degree $\le8g-8$, a sum of coefficient heights, and the exact conductor/discriminant normalization. Construct a curve from a torsion or level datum, quantify its genus and field of definition, bound ALL bad primes, and pull a height or image estimate back through its moduli map. Conversely test the Jacobian or level covers of an arbitrary smooth curve and track the cost of descending the equation. Try an explicit genus-two test and the modular curves $X_1(p),X(p)$ with cusp/level fields specified. A bounded collection over an extension and an equation over $F$ are different endpoints.
3. Use the precise domain of each extra input. In particular test whether a height lower bound for a point generating its variety helps on torsion, and whether pure/mixed finiteness or integer cutout bounds provide bounds on the field of definition. Give a counterexample to each proposed shortcut where one exists. Partial fixed-vector or bounded-generator statements should retain their explicit constants and quantifiers.

For a claimed saving, take the 41 archive filenames as vertices. Use the following working rules, including their existing paper-level geometric arrows.

```text
AbcInequalityRelative → AbcInequalityFields
EffectiveMordell ⇄ MordellPlaneCurves
SzpiroConjectureSharp → SzpiroConjecture
EffectiveFaltingsCosets → EffectiveFaltings
UniformMordellCountSharp → UniformMordellCount
ArtinHolomorphy → DedekindConjecture
EffectiveSubspace → EffectiveRidout
EffectiveSubspace → FueterPolyaExplicit
UniformBombieriLang → UniformMordellCount
BombieriLangHeights + BombieriLangConjecture → BombieriLangHypersurface
AbcInequalityFields + AbcInequalityRationals → SzpiroConjectureSharp
```

The minimum is 31 with these Horn rules. Count unary SCCs separately from minimum generators. If testing a further conditional 30, say which independent new arrow was assumed.

Use the test curve $y^2+(x^3+x^2+x+1)y=-x^2-x$ over $\mathbb Q$. Its genus is two and it has good reduction outside 277. The discriminant of the completed-square sextic is $2^{12}\cdot277$. The displayed plane equation has total degree four and coefficient heights zero. Explain which `SmallModel` requirements this example checks and which comparison to its Jacobian's torsion or a level representation would be needed for an arrow in either direction.

## Python 3.12 + SymPy starter

```python
from itertools import product
from sympy import Matrix

p = 5  # 2 is a nonsquare; matrices are multiplication on F_25.
group = [Matrix([[a,2*b],[b,a]]) for a,b in product(range(p), repeat=2)
         if (a*a-2*b*b)%p]
det = {int(M.det())%p for M in group}
fixed = [v for v in product(range(p),repeat=2)
         if all(all(int(x)%p == 0 for x in M*Matrix(v)-Matrix(v)) for M in group)]
assert len(group) == 24 and det == {1,2,3,4} and fixed == [(0,0)]
print("Cartan, SL2, GL2", len(group), p*(p*p-1), (p*p-1)*(p*p-p))
print("fixed vectors", fixed, "determinants", sorted(det))
```

## Return

Return a directional matrix with each of the six primary directions, then the strongest joint route using the four named companion files. For a new whole-file arrow give the origin of every conjunct and the exact before/after closure. Otherwise give the most informative proved partial statement and the missing comparison. Report 29 or 28 only if independent mathematical arrows and the generating-set calculation actually reach them.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
