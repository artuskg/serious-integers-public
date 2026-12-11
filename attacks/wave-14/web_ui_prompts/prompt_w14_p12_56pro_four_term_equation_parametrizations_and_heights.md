# W14-P12 · What a low-degree geometric census implies about the four-term height inequality

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Read the following archive target verbatim. The exponent is $N$, the first input to `HeightLe` is fixed to 29, and $c^{-1}$ is coordinatewise. `FourTermEquation.lean:14-15` and `FourTermEquation.lean:22-35`.

```lean
def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

end Arithmetic.PlaneOctic

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines

def Statement : Prop :=
  Bound
```

Work in characteristic zero with $X_N:\sum X_i^N=0$ and its diagonal twists $X_{N,c}$. Module 83 and its geometric exhaustion give 147 lines, 343 smooth plane quartics of genus three, no integral curves of degrees 2,3,5, and in degree six 147 plane-pencil classes $H-L$ and 1,029 smooth space sextics of genus four on $X_7$. Negative square can give uniqueness of an integral representative; a pencil needs analysis of individual singular members. The $d=7,8$ investigations give partial exclusions. The exception $N=8$ in the printed statement does not remove degree-eight curves from $X_7$.

1. State a function-field proposition with four homogeneous binary forms of a common degree $D$ with no common factor/basepoint, constants $c_i\ne0$, the four-term identity and all six pairwise noncancellations generically. Show that $D=e\,d$ with $e$ the map degree onto its integral image. Remove diagonally cancelling lines over the correct extension adjoining coefficient roots. Use the census and Riemann–Hurwitz to obtain a precise exclusion for $D\le5$, then for nonplanar images with $D\le6$. Resolve the plane-sextic pencils by factoring the pencil or bounding their normalization genera; isolate any exceptional members. State what the partial $d=7,8$ results actually add. A pair of terms identically cancelling is different from cancellation at finitely many parameter values.
2. For constant $c_i$ over a fixed number field give the specialization and projective-height growth lemma needed to turn a nonconstant off-line rational family into violations of the printed inequality. Account for base points, denominators, splitting extension, fixed bad coefficient places and the discriminant. Conversely, determine whether eliminating such bounded-degree families proves the inequality for **any explicitly quantified nonempty arithmetic subcase**. Isolated points and maps of higher degree evade that deduction. Do not silently substitute a function field for the quantified number field. For any proposed transfer to $N\ge7$ test divisibility of exponents and degree multiplication under coordinate power maps, and handle $N=8$ explicitly.
3. Supply a positive arithmetic control independent of the census. For a positive integer $v$ take $c=(1,1,1,-3v^N)$ and $x=(v,v,v,1)$ over ℚ. Check the six inequalities and compute both projective heights exactly. Contrast varying coefficients here with a fixed-coefficient family; a contribution of `logHeight c⁻¹` can absorb all growth. Give the strongest restricted **literal** theorem you can prove using the classification, naming any first extra height input needed for a nonvacuous implication.

## Python 3.12 + SymPy starter

```python
from itertools import combinations
from math import gcd
from sympy import Poly, Symbol
t = Symbol("t")
for N in (7,8,9,14):
    c = [1,1,1,-3*t**N]
    xs = [t,t,t,1]
    terms = [b*x**N for b,x in zip(c,xs)]
    assert sum(terms)==0 and all(not Poly(a+b,t).is_zero for a,b in combinations(terms,2))
    v = 3
    # Primitive integer coordinates of c inverse and of x at t=v.
    inv = [3*v**N]*3+[-1]
    assert gcd(*inv)==1 and max(map(abs,inv)) == 3*max(v,1)**N
    print("exponent, admitted exponent, height comparison base",N,N>=7 and N!=8,max(map(abs,inv)))
```

Return three separate statements: the proved geometric restriction, a conditional specialization implication with fixed data, and a verified archive-typed arithmetic subcase. For each say exactly where Module 83 is used.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
