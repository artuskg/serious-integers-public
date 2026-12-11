# W14-P15 · Eliminate the signed pairing problem's even-corner Newton polygons

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Read Module 86 `DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean:30-52` and `DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean:267-296` verbatim. Its reduction quantifies over **every** integer shear, including zero. Here is its interface.

```lean
def shear (t : ℤ) (f : BinaryPolynomial) : BinaryPolynomial :=
  aeval ![X (0 : Fin 2) + C (t : ℚ) * X 1, X 1] f

abbrev TargetCollision : Prop :=
  ∀ f : BinaryPolynomial, f.degreeOf 0 ≤ 1 ∨ f.degreeOf 1 ≤ 1 ∨ f.totalDegree ≤ 2 →
    ∃ p q : ℤ × ℤ, p ≠ q ∧ integerEvaluation f p = integerEvaluation f q

abbrev TargetShears : Prop :=
  ∀ f : BinaryPolynomial,
    Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)) →
    ∀ t : ℤ, 2 ≤ (shear t f).degreeOf 0 ∧ 2 ≤ (shear t f).degreeOf 1 ∧
      3 ≤ (shear t f).totalDegree

abbrev TargetFile : Prop :=
  FueterPolyaConjecture.Statement ↔
    (PairingUnique ∧ NotOntoNat ∧
      ∀ f : BinaryPolynomial,
        (∀ t : ℤ, 2 ≤ (shear t f).degreeOf 0 ∧ 2 ≤ (shear t f).degreeOf 1 ∧
          3 ≤ (shear t f).totalDegree) →
        ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))) ∧
    FueterPolyaConjecture.RationalCase
```

The target is a bijection of $\mathbb Z^2$ onto exactly the embedded $\mathbb Z\subset\mathbb Q$ by a rational polynomial. Prior work has a degree-two exclusion, a paper collision argument for cubics and a concrete injective quartic missing all negatives. Take the cubic argument only as a proposed lemma unless proved or precisely cited. The new target is an all-degree Newton-polygon theorem for the exact post-shear residual, starting with a complete $(2,2)$ quartic case. See `FueterPolyaConjecture.lean:15-27` and `FueterPolyaConjecture.lean:267-280`.

1. Prove the following obstruction or produce a counterexample. If some primitive affine lattice line restricts an integer-valued $f\in\mathbb Q[X,Y]$ to a polynomial of degree at most one, then $f$ cannot be injective. For a nonconstant affine restriction, use its image progression, a common denominator $D$ and a translate by a multiple of $D$ times the slope off that line. Show explicitly how the congruence produces **equality with a point on the line**. Clearing a denominator for congruences changes a surjectivity target to $D\mathbb Z$.
2. Suppose after an integral affine unimodular transformation the support is in $[0,m]\times[0,n]$, with a nonzero $X^mY^n$ coefficient and both $m,n>0$ even. Give an explicit $R$ from the coefficient ratios such that outside $|x|\le R$ and $|y|\le R$ the sign equals that of the corner coefficient. Precisely, this means the region where **both** coordinates exceed $R$ in absolute value. On the two finite unions of lattice lines bound the count on the opposite side of zero up to size $B$ by $O_f(\sqrt B)$ unless step 1 applies. Compare it to the exact signed count demanded by bijectivity. Deduce the scope for $(2,2)$ and every even-even corner. Test robustness under rational translations that do not preserve the integer lattice.
3. Attack the residual polygons: missing rectangular corner, opposite signs on different sectors, repeated real slopes or genuinely thin branches at infinity. Select at least one additional nonproper family (for example a quartic with leading form $(X^2-dY^2)^2$ and an unbounded-below lower-weight perturbation). Classify its integer or near-Pell branches by explicit congruences, valuations or quantitative bounds and exhibit a collision, a missing signed progression, or an exact unresolved counting term. Address the four signed quadrants, rational denominators, bounded-support exceptions and contributions outside a finite box. Do not infer integer collision from a floating or modular coincidence. For any use of Lew–Rosenberg or Vsemirnov identify their domain, cone, degree and counting hypotheses, and prove the bridge to the signed setting.
4. Give an exact Lean 4.34.1 interface for step 1 and the even-corner theorem. Distinguish `NoIntPairing` from the weaker subclass result. Only a proof covering all residuals, plus the four previously derived leaves from `PolynomialValues.lean:17-22`, `BombieriLangConjecture.lean:95-110` and `EffectiveSubspace.lean:61-73` (via `FueterPolyaExplicit.lean:11-17`), supplies the candidate full hyperedge. The working graph generates 41 files from 31 inputs; removal of the pairing input saves one only if the whole target is recovered.

## Python 3.12 + SymPy starter

```python
from sympy import Poly, expand, symbols
x,y = symbols("x y")
f = x*(x-1)*(y*y-4)/2 + 3*x + y
def ev(a,b):
    return f.subs({x:a,y:b})
assert expand(f.subs(y,2)) == 3*x+2
assert ev(0,8) == ev(2,2) == 8
g = Poly((x*x-2)*(y*y-3)+x+y,x,y)
corner = g.coeff_monomial(x*x*y*y)
bound = 2+sum(abs(c/corner) for e,c in g.terms() if e!=(2,2))
assert g.degree(x) == g.degree(y) == 2 and bound == 15
for a,b in ((16,17),(-16,19),(21,-19),(-20,-23)):
    assert g.eval({x:a,y:b}) > 0
print("affine-row collision",(0,8),(2,2),"corner cutoff",bound)
```

Return a proved support-class theorem or its counterexample, a list of affine-equivalence classes still unresolved and the precise conditional graph consequence. Supply the proof for any new class you remove.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
