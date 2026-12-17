# Independent checks on polynomial values and quadratic fields

An independent reader tested two condensed arguments without their authorship, prior assessments or computing tools. Both mathematical chains survived on the hypotheses below. The longer proofs include context beyond that reading. These are two-family paper findings. The review gives no kernel or peer-review credit.

## Polynomial values

[The proof](values/Count.md) counts distinct levels of a nonnegative rational polynomial on the integer plane, uniformly over all choices of witnesses. It assumes the single-parameter and common parity covers are excluded. Its external inputs are the degree-one Capture principle of §2, the odd inert-prime sieve of §3, the saving on each fixed nonzero rational plane equation and the [double-cusp estimate](values/local_and_sheared.md). The latter allows coincident and nonreal branches. The argument gives a positive loss depending on the polynomial. It gives no numerical universal loss and makes no assertion about the sector clauses.

The independent derivation covered the following points.

1. Resolve each finite conjugacy orbit over the ground field. Use the boundary alone, the big pullback of a hyperplane, and one plane frame at every finite prime. The height has sign −log of its norm. Capture with half the specified slack yields a common cut for one list. Derivatives at poles use the logarithmic cotangent basis. Iteration preserves the same cut.
2. In the rank-two parity exclusion take A at least max(1,D₁²(1+|β|)/|c|). This also pays for n=1 at zero norm. This constant appears in §3 of the full proof.
3. The leading-face argument allows signed rates in algebraic coordinates. At a swap one needs the product of the next shear degree and multiplicity bounded by the old multiplicity. The zero-rate norm case uses the surviving Laurent coefficients.
4. At scale H the first filter invokes the nonshear classification in §5 at λ=0. This is the cross-reference used in §6. The second filter has a different scale and forces a finite cover with fixed exponents before N is chosen. Neither filter intersects infinitely many exception curves into one cut.

## Compulsory factors and the fifth-torsion cover

[The proof](fields/grid_price.md) treats collective rational grids and actual classes separately. The independent reading established the two families of compulsory equations on genuine bad grids, the product ideal formula, distinct factors, the top monomial condition and the bound from rational neighbours. The symbolic degree calculation uses positive integers a,b with a+b≤s. The power counts use a<b coprime. The second family requires b even without a coprimality restriction.

| j | Per-slot cost | Minimum exponent in one common monomial | Neighbour allowance |
|---|---:|---:|---:|
| 4 | 620,926,124 | 562,141,160 | 8,703,884 |
| 3 | 101,719,222 | 92,022,832 | 2,396,702 |

The independent hand calculation checked the even-index sums q,T and the formulas combining all five sums. The coprime sums p,S₁,S₂ were left unevaluated in that reading. The integers in the table rely on a separate exact computation. The [script](fields/check_grid_price.py) compares enumeration against Möbius inversion by a+b and checks the exponent gaps and strict intercept losses by rational arithmetic. Its [expected output](fields/grid_price.expected.txt) is reproducible with Python 3.10 or later. It checks arithmetic only.

~~~sh
python3 -IBS fields/check_grid_price.py | diff -u fields/grid_price.expected.txt -
~~~

For either quadratic signature the same inverse-pair selection supports the full weighted cover. The audit checked split and ramified primes including 2, the quotient under conjugation, repeated triples, endpoint intervals, the common support charge and the split at one half. Small and square split norms cost fewer than 13d^(1/3) classes on the tail. The remaining pair exclusions and interpolation give a sufficient occupancy test. Neither a residual degree nor that occupancy has an effective upper bound here. The exact coprime sums do not enter the weighted cover. Earlier relative-bin prices are discussed in the [quadratic review](fields/quadratic_review.md).

## Scope and limits

### LOAD-BEARING results

The independent reading checks the two conditional arguments with the stated inputs.

### CONDITIONAL inputs

No unconditional Capture, residual degree estimate or sufficient survivor price was established.

### UNEXPLORED BRIDGE

A sharper estimate on actual ideal data could bypass a collective degree bound.

### NEGATIVE REGISTER

Dropping the exceptional cut would give a false Jacobian estimate.

### DO-NOT-REDO

Do not extrapolate a finite arithmetic comparison into a proof of occupancy.

```yaml
completion_record:
  version: 2
  proved: "The independent reading checks the two conditional arguments with the stated inputs."
  open_assumptions: "No unconditional Capture, residual degree estimate or sufficient survivor price was established."
  hunches: "A sharper estimate on actual ideal data could bypass a collective degree bound."
  refuted: "Dropping the exceptional cut would give a false Jacobian estimate."
  do_not_redo: "Do not extrapolate a finite arithmetic comparison into a proof of occupancy."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "A sharper estimate on actual ideal data could bypass a collective degree bound."
  audit_needed: "Obtain independent acceptance for any added hypothesis or stronger conclusion."
  next_attack: "A sharper estimate on actual ideal data could bypass a collective degree bound."
  deliverables_sha256: {}
```
