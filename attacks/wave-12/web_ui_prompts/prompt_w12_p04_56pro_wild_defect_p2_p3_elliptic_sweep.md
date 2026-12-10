# W12-P04 · Measure the wild defect at 2 and 3 on explicit elliptic models

5.6 Pro · Pure mathematics and exact Python/SymPy.
Research pin `cd5759aa4ca7cce8cb4a335256b87f9c464cb0da`.
TAR SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.
Archive citations use member basenames under `statements_only/statements_only/`.

Determine the least integer k_p(m) for which p^k ω^m is integral in the archive sense.
Use ω=dx/(2y+a₁x+a₃) on the specified minimal model and the germ t=−x/y at infinity.
The decision instance is y²=x³−x at 2. Separate slopes 3/4, 7/8 and 1 by an actual
valuation obstruction and a matching all-valuations upper bound, not a regression fit.

## Inputs and controls

`SharpMordellConjecture.lean:88–105` supplies the two local tests and FormsLe.
`SharpMordellConjecture.lean:306–310` makes HeightWith universal in E/F and in m>0.
`attacks/wave-11/fable_w11_full_hindsight_rereview.md:120–130` gives the nodal comparison
and the competing dyadic predictions. These predictions concern the slope on the base field.
For E₀: y²=x³−2x the base threshold is ⌈5m/4⌉, with stable slope 3/4 relative to v₂(2)=1.
Reproduce that control first and record the stable extension used for equality.
Use the following coefficient tuples (a₁,a₂,a₃,a₄,a₆) in the conventional long equation.
The catalogue labels are in the conductor–isogeny-class numbering used by 11a1.
The 16 labelled tuples come from ecdata, member `allcurves/allcurves.00000-09999`,
snapshot `052d21ef383c1416dd98017c9ae55158822d29ac`. All inputs are printed below.

```python
curves = {
    "x3-x": (0,0,0,-1,0), "E0": (0,0,0,-2,0),
    "11a1": (0,-1,1,-10,-20), "14a1": (1,0,1,4,-6),
    "15a1": (1,1,1,-10,-10), "17a1": (1,-1,1,-1,-14),
    "19a1": (0,1,1,-9,-15), "20a1": (0,1,0,4,4),
    "21a1": (1,0,0,-4,-1), "24a1": (0,-1,0,-4,4),
    "27a1": (0,0,1,0,-7), "32a1": (0,0,0,4,0),
    "36a1": (0,0,0,0,1), "37a1": (0,0,1,-1,0),
    "49a1": (1,-1,0,-2,-1), "64a1": (0,0,0,-4,0),
    "128a1": (0,1,0,1,1), "256a1": (0,1,0,-3,1)
}
def discriminant(a):
    a1,a2,a3,a4,a6 = a
    b2,b4,b6 = a1*a1+4*a2, a1*a3+2*a4, a3*a3+4*a6
    b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    return -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
D = {label:discriminant(a) for label,a in curves.items()}
assert len(set(curves.values())) == 18 and all(D.values())
assert (D["x3-x"], D["E0"], D["11a1"]) == (64, 512, -11**5)
```

Use all 18 inputs at both places. A good-reduction cell is a useful zero-defect control.
Verify the identification of 32a1 on its own equation; isogenous dyadic curves may differ.
For each cell record v_p(Δ_min), c₄, reduction symbol, conductor exponent and Swan term.
Give a local algorithm or exact witnesses for minimality and the reduction symbol at 2 and 3.
Track the tame conductor contribution separately from the total conductor.
For powers m=1,…,8 print lower/upper integers and the first m distinguishing each rival.
Test larger m as required to prove the slope or disprove periodic rounding.
An agreement through m=8 determines a finite table only.

## A sharp lattice, rather than a sample of u

Write δ=df/ω as the invariant derivation on functions, defined by δ(f)ω=df.
For each valuation W look at v_W(δu/u) for nonzero rational u.
Give a finite explicit chart cover or a uniform choice rule for u proving sufficiency.
For necessity produce a W on the function field, extend it to the Laurent field, and
prove a bound for every u, including sums whose leading terms cancel.
Try translated coordinates around the singular point and Gauss valuations after blow-ups.
For y²=x³−x use the three rational 2-torsion roots, the two-unit cluster and the successive
dyadic centres; do the analogous cluster calculation for the triple roots at 3.
Compute the finite absolute value of the coefficient at t=0 and show it is attained.
Use subadditivity or a semigroup argument if you pass from k_p(m) to a limiting slope.
Test k_p(m)=⌈m(v_p(Δ_min)+Sw_p)/12⌉ in its stated normalization only where proposed.
If a formula agrees, identify the geometric reason; if it fails, give an exact separating m.

## Compare base field, extensions and height

For each bad cell exhibit a place of a finite semistable extension or name its missing data.
Give e, residual degree and the change of invariant differential; normalize v_w(p)=e.
Potentially multiplicative fibres retain the nodal contribution. Good reduction after
extension is a separate case. Use the actual change-of-model discriminant in both.
Compare k_w(m)/e to k_p(m), then convert to the archive's norm-normalized logarithmic sum.
Derive the contribution to the sharp fixed-field FormsLe endpoint using the mass of ω.
Where archimedean periods remain symbolic, give that formula with an exact coefficient of log p.
State precisely what would be needed to take a supremum over all witness fields.

Return the 18-by-2 table, the dyadic decision with both inequalities, a triadic wild example
worked in full, and runnable code reproducing the local arithmetic behind each claimed value.

**Pure-Mathematical Filter Rule.** Reject a mathematical route only by contradiction,
counterexample, or proved obstruction. Library coverage and formalization time have no
bearing on the verdict. Write proofs and exact Python/SymPy only.

Use **PROVED / COMPUTED / REFUTED / OPEN** for individual claims. Give hypotheses and
quantifiers for proofs, exact inputs and bounds for computations, and the first missing
implication for each open result. Distinguish certified intervals from numerical searches.
