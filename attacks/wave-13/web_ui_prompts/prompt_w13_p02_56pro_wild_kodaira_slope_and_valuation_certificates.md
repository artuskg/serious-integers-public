# W13-P02 · Which wild invariants determine the pluriform slope at 2 and 3?

Use the attached statements-only TAR at `c338301`. Source ranges below are inclusive and use member basenames.

Use `SharpMordellConjecture.lean:88-94` for the lattice and `SzpiroConjecture.lean:95-123`, `SzpiroConjecture.lean:135-155` for the Tate-form and Ogg conventions. The tame surrogate in `SzpiroConjecture.lean:48-63` is a different invariant.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples, and proved obstructions count against a construction. Mathlib coverage and formalization timelines have no bearing on the mathematical verdict.

Fix a minimal Weierstrass equation over $\mathbb Q$ at $p$, the origin at infinity, pointed affine algebra in the $t=-x/y$ expansion, and its Néron differential $\omega$. Let $k_m$ be the least integer $k$ such that $p^k\omega^m$ satisfies the archive's finite `IsIntegralForm` predicate for $|\cdot|_p$ (forms are Laurent coefficients relative to $(dt)^m$). Give hypotheses for finiteness and existence of $\alpha_p=\lim k_m/m$. Establish a valuative formula, including what happens when a best local logarithmic derivative exists only as an infimum. If using rank-one real valuations or only component valuations, prove reduction from **all** valuation subrings of the full Laurent field.

Two base-field controls are settled. At 2, $y^2=x^3-x$ has $k_m=\lceil7m/8\rceil$ and $y^2=x^3-2x$ has $k_m=\lceil5m/4\rceil$. Both have type III. Their minimal discriminant orders are 6 and 9, their Ogg conductor exponents are 5 and 8, and after acquiring good reduction the slopes measured in the original differential and $v(2)=1$ are $1/2,3/4$. The two different base slopes already disprove indexing by symbol alone. Both have good reduction at 3.

Build a refined two-prime table with separate rows for $I_0,I_n$ ($n>0$), II, III, IV, $I_0^*,I_n^*$ ($n>0$), IV*, III*, II*. Treat multiplicative reduction as a control. For each refined family give a minimal equation or parameter range, discriminant, component count, wild part of conductor, normalized differential, lower witness, upper bound, and whether the exact slope or just an interval follows. Start the new wild calculation with $y^2=x^3+3$ at 3 (type II, $v_3(\Delta)=5$). Include a non-$1728$ invariant as well as the CM controls. Exhibit a pair with the same conductor and different slopes or prove a uniform law for a specified stratum. Test $(f_p+2)/8$ with an explicit domain of validity. A good or tame example alone cannot settle a conjecture restricted to wild additive reduction.

With $df=(\delta f)\omega$, a sharp lower certificate at a normalized valuation must bound $w(\delta u/u)$ **below for every admissible nonzero $u$ with nonzero derivative**. Compute a monomial or augmented valuation on a model, justify extension to the Laurent test and cancellation in its associated graded ring. An upper certificate must supply a valid $u$ for each valuation. Check twists, residue extensions, normalization under ramification, and whether rounding to $\lceil m\alpha_p\rceil$ is justified.

A second type-II test at 3 is $y^2=x^3+3x+3$. Here $j=6912/13$ is nonintegral, so the curve has no CM. Compare these two type-II germs after the first blow-up at the cusp. Give a new exact slope or a pair of strict bounds excluding one of the predicted values before trying to fill the other symbols. For the infinite $I_n$ and $I_n^*$ rows, state the dependence on $n$ explicitly.

## Python 3.12 + SymPy starter

```python
from sympy import Rational, factorint, ceiling

for a, shift, slope in [(1, 1, Rational(7,8)), (2, 0, Rational(5,4))]:
    # x = X+shift; a1=a3=0, the double tangent is allowed at the origin.
    a2, a4, a6 = 3*shift, 3*shift**2-a, shift**3-a*shift
    b8 = 4*a2*a6-a4*a4
    assert a4 % 2 == a6 % 2 == (4*a2) % 2 == 0
    assert a6 % 4 == 0 and b8 % 8 != 0
    vd = factorint(64*a**3)[2]
    conductor = vd + 1 - 2
    assert Rational(conductor+2,8) == slope
    print(a, vd, conductor, [ceiling(m*slope) for m in range(1,9)])
delta = -432*3**2
assert factorint(abs(delta))[3] == 5 and 3 % 9 != 0
print("type II test at 3", delta, "Ogg exponent", 5+1-1)
delta2 = -16*(4*3**3+27*3**2)
assert factorint(abs(delta2))[3] == 3 and Rational((-144)**3,delta2) == Rational(6912,13)
print("second type II test", delta2, "Ogg exponent", 3+1-1)
```

## Return

Return the table, a complete valuation calculation for at least one new wild stratum if achievable, and the strongest exact statement on the conductor law. Separate a failure of the proposed classification from existence of the intrinsic fieldwise lattice.

Use PROVED for a deduction with stated hypotheses, COMPUTED for reproducible finite evidence, REFUTED for a specified claim defeated by a proof or counterexample, and OPEN for a precise remaining assertion. Give a separate verdict for each substantive claim.
