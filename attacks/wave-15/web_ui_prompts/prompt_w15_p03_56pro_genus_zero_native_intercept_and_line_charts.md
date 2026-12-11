# W15-P03 · Genus-zero line charts and the absolute-degree factor in the native intercept

Read the attached statements-only TAR at `3cc066b`. Member citations use basenames. The 41-member TAR has SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Work over every number field F with d=[F:ℚ]≤s and every reduced degree-n divisor off a rational point on a genus-zero curve, with 3≤n≤s. Its rational point identifies the curve with ℙ¹. Descend a coordinate u with simple pole there and a monic squarefree defining polynomial f over F. For a supplied split E/F, write the roots αᵢ in E and use the projective log height of all αᵢ−αⱼ. Include a nonsplit divisor over F. All changes of u and of the split must be justified. Read SharpMordellConjecture.lean:25-27, SharpMordellConjecture.lean:346-350, SharpMordellConjecture.lean:369-373, SharpMordellConjecture.lean:391-393, SharpMordellConjecture.lean:542-555, SharpMordellConjecture.lean:582-594, SharpMordellConjecture.lean:616-621, SharpMordellConjecture.lean:638-642, SharpMordellConjecture.lean:667-678 and SharpMordellConjecture.lean:759-769.

Pair 6 starts from LineHeightWith at ack 16 (s+5). Pair 1 in its native form starts from Least and SharpMordellDisc at G=nestedBound 24. Both receive DivisorFormsAt 0, with +4s. Here are the two precise extra predicates and the conclusions in Module 88.

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4834-4839`

```lean
def HasLineChart {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} {P : Pair F} (s : P.Split E n) : Prop :=
  ∃ (u : P.C.field) (f : F[X]) (α : Fin n → E) (o : Fin n),
    P.IsPolynomial u f ∧ f.map (algebraMap F E) = ∏ i, (Polynomial.X-Polynomial.C (α i)) ∧
    Function.Injective α ∧ ∃ χ : Fin n → extend (lineRing E) E →ₐ[E] E,
      SamePoints (fun i => lineValue (α i-α o)) χ ∧ SectionChart s.x (s.p ⁻¹' P.Δ) χ
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:4951-4955`

```lean
theorem pair6_of_lineCharts (s n : ℕ) (hn : 2≤n) (_ : n ≤ s)
    (L : LineHeightWith n s (1+1/(s+1)) (1+1/(s+1)) (ack 16 (s+5)))
    (charts : ForSplits 0 n s fun z _ => HasLineChart z) :
    DivisorFormsAt 0 n s (1/(s+1)) (ack 16 (s+5)+4*s) :=
  divisor_genus_zero_of_chart hn _ _ L charts
```

Verbatim from `DirectArrow_W12_AllDiscToForms_RemainingPairs.lean:5091-5101`

```lean
def NormalizedLineIntercept (s n : ℕ) : Prop :=
  ForSplits 0 n s fun {F _E} _ _ _ _ _ {P} _ _ => 2 < n → 1 < finrank ℚ F →
    discHeight F P ≤ (1+1/(s+1)) * P.conductor + nestedBound 24 s / finrank ℚ F

/-- Row 1 from its native GLB disc clause. The two-point case has zero height;
over a degree-one base the native intercept already has the required units. -/
theorem pair1_of_native_disc (s n : ℕ) (hn : 2 ≤ n) (hns : n ≤ s)
    (D : SharpMordellDisc (nestedBound 24)) (L : SharpMordellConjecture.Least)
    (normalization : NormalizedLineIntercept s n) (charts : ForSplits 0 n s fun z _ => HasLineChart z) :
    DivisorFormsAt 0 n s (1/(s+1)) (nestedBound 24 s+4*s) := by
  apply divisor_genus_zero_of_diameters hn _ _ _ charts
```

Prove HasLineChart from the literal split, including evaluation of the translated roots, the scheme local-ring chart, a single pole-clearing exponent and the exact mass transfer for arbitrary m. Give a direct proof using rational logarithmic tensors on ℙ¹ if simpler. Keep pairwise-difference scaling place dependent while the translated coordinate and the tangent factor are algebraic. Check n=2 (diameter height zero) separately and return the n≥3 theorem.

For a stable split the native GLB supplies h_diff/[E:ℚ] ≤ (1+ε)P.conductor+G(s). Multiplying by d gives d·G(s) in the units h_diff/[E:F] used by LineHeightWith. Bounds on bad primes pay for d times the conductor. Decide whether the stipulated native premises, possibly exploited at smaller genus/degree parameters, really bound the intercept by G(s) with the printed coefficient. Test a quadratic base and an extension where the degree bound s is attained. Exhibit either an exact arithmetic gain or a sharp obstruction to that inference. A numerical countermodel to an inequality on free real variables only rules out the scalar inference. Keep apart the existing stronger-premise route DiscMordell(ack 19 (s+5)) and the proved s·ack 19 (s+5)≤nestedBound 24 s. This route still needs the geometric charts. State precisely which premise each achieved row uses.

## Python 3.12 + SymPy starter

```python
import sympy as s
roots = [s.Integer(0), s.Integer(1), s.sqrt(5), -s.sqrt(5)]
x = s.symbols("x")
f = s.Poly(s.prod(x-r for r in roots).expand(), x)
assert f == s.Poly(x*(x-1)*(x*x-5), x) and f.discriminant() != 0
D = s.Matrix([[a-b for b in roots] for a in roots])
moved = [3*r+7 for r in roots]
assert s.Matrix([[a-b for b in moved] for a in moved]) == 3*D
for d, e, G in [(1, 2, 11), (2, 2, 11), (4, 1, 11)]:
    H = s.Integer(d*e*G)
    assert H/(d*e) == G and H/e == d*G
    print("base and relative degrees", d, e, "two intercepts", H/(d*e), H/e)
values = [0,1,11]
diffs = [a-b for a in values for b in values]
assert s.gcd_list(diffs) == 1 and max(map(abs,diffs)) == 11
print("absolute difference height on this rational tuple",s.log(11))
```

Give the two native Lean 4.34.1 signatures in full and a proof or isolated mathematical gap for each. A loss obtained by changing the coefficient, inserting d in the target, shrinking the divisor domain or switching premises must appear under its own theorem.

Use PROVED for a theorem with its hypotheses and proof, COMPUTED for a reproducible finite calculation with its exact domain, REFUTED for a specified assertion with a counterexample or contradiction, and OPEN for a question whose decisive step remains unjustified.
