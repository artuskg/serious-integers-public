# Five-term Wronskians and integer slack

## 1. Result and scope

`frozenCore : Frozen.Statement` proves the implication in `Frozen.lean:67–79` under `Frozen.Hyp` at lines 55–65. The source claim is an internal claim record R1, with the circuit of its definition D1 and the argument in §2 of an internal research report.

Write \(\chi=2g-2+|S|\). Every normalized Laurent series \(D_i\) is nonzero. At every point its order is at least \(m_i-6\) on \(S\) and at least zero off \(S\). One has \(d\le 6\chi\). At every non-strict mark all five lower bounds improve by at least one, and \(d+1\le 6\chi\). When \(d=6\chi\), the divisor bound is exact at every point, including exterior points, and all marked rows are permutations of \((0,0,a,b,c)\) with \(0<a<b<c\). For an omitted unit the coefficient of \(z^{-6}\) is the signed Vandermonde in the remaining column order. At equality it is nonzero.

### Geometric inputs

The Lean quantifiers cover arbitrary characteristic-zero fields and point types with the stated expansion data. Applying the result to a smooth projective integral curve still requires the following passage to those data.

* Choose a parameter and common frame at each geometric point. Use the section germs, their exact finite orders, the zero-sum relation and generation, giving at least one unit at every point. Take the full geometric zero support \(S\). Each nonzero section has zero divisor of degree \(d=\deg L>0\).
* Independence in characteristic zero gives a nonzero ordinary Wronskian \(W_4\) for the first four sections. Supply its finite orders \(w\), with support in a finite \(T\supseteq S\).
* Changes of frame and parameter give the ordinary Wronskian the bundle \(L^{\otimes4}\otimes K_C^{\otimes6}\) by triangular jet transformations. This gives \(\sum_T w=4d+6(2g-2)\). Dividing by the four sections identifies the local quotients with the coefficients of the sixth differential in the chosen frames.

These are the geometric suppliers recorded in the card. In particular, `method:wronskian-divisor` refers only to the ordinary bundle and its degree. The normalized divisor bound and its equality case are proved in Lean. The construction of the data from a curve, global gluing and existence of a saturated curve remain outside this theorem.

## 2. Proof map

1. **Common ordinary order** (`Proof.lean:3–86`). Adjoin the row \(e_i-e_4\) to the four jet rows. The vector of ones is in the kernel by the differentiated relation. Expansion along the new row gives \((-1)^iW_i=W_4\). Transport exact orders to Laurent series, prove the denominator is nonzero, and obtain \(\operatorname{ord}D_i=w-\sum_j m_j+m_i\).
2. **Coefficient and pole bound** (`Proof.lean:88–195`). Remove \(z^m\) from both \(z^k f^{(k)}\) and \(f\). The series \(z^{-m}f\) is a unit. The quotient has constant term \(m^{\underline{k}}\), including zero when \(k>m\). Scaling determinant rows by \(z^k\) for \(k=0,1,2,3\) gives \(z^6D_i\) as a power series. The monic falling factorial polynomials give the Vandermonde determinant with factors later minus earlier. The sign from the ordinary cofactor comparison never multiplies this coefficient.
3. **Strictness** (`Proof.lean:197–255,286–296`). At a mark with zero excess, omitting a unit gives order exactly \(-6\). The nonzero coefficient forces distinct remaining orders. The relation on constant terms forces a second unit. Sorting the remaining four orders and restoring the omitted label proves the list permutation with both zeros counted.
4. **Global sum** (`Proof.lean:257–284,298–346`). For every label the excess of the order over the divisor bound is the same integer
   \[
   E(p)=w(p)-\sum_j m_j(p)+6\mathbf{1}_S(p).
   \]
   At a mark omit a unit to get \(E\ge0\). Outside \(S\), \(E=w\), and outside \(T\) it vanishes. Summing gives
   \[
   \sum_T E=4d+6(2g-2)-5d+6|S|=6\chi-d.
   \]
   Each point's excess is bounded by this sum. A non-strict mark excludes zero excess. At equality every excess vanishes.

The main library steps use `ext:leanprover-community/mathlib4@d13f23b723b8a846827a245b89c10fc7d3f11612:Mathlib/RingTheory/PowerSeries/Derivative.lean` line 65 and `ext:leanprover-community/mathlib4@d13f23b723b8a846827a245b89c10fc7d3f11612:Mathlib/LinearAlgebra/Vandermonde.lean` lines 219, 233 and 280.

## 3. Consumer and controls

`Frozen.adapter` (`Frozen.lean:84–124`) keeps the same expansion hypotheses and specializes to saturation. The source uses are in a second internal research report.

* For that report's result R2, §6.3 lines 680–682 use the strict rows and \(\sum_S(a+b+c)=5d=30\chi\).
* For that report's result R3, §3 lines 183–186 identify \(\Delta=D_4\), and §4.1 lines 250–256 use the absence of exterior zeros and the unit pair. The adapter also gives logarithmic order \(m_4\) at a mark and the nonzero signed coefficient when label 4 is a unit. The further rank inequalities and toric identity are separate results.

| Control | Kernel check |
| --- | --- |
| `satisfier` (lines 127–242) | On the complex projective line the cubics \(1,3X,3X^2,X^3,-(1+X)^3\) in the affine frame give \(d=3\), \(S=\{0,-1,\infty\}\), a strict row at zero, a pure mark at \(-1\) and an exterior point. |
| `excluded` (lines 244–253) | Reversing the fifth sign preserves the orders and the first four sections but breaks the constant-term relation at zero. Lean proves \(\neg\mathrm{Hyp}\) for this input. |
| `boundary` (lines 256–324) | Three formal germs over \(\mathbb Q\) give \(d=6\chi=6\). At the first mark \(W_4=-540z^4\) and the denominator is \(z^{10}\). Both the Laurent coefficient and the signed product are \(-540\). Separate products give \(12,-12\) for the two omissions at the cubic's zero and zero for pure and two-positive ties. This equality witness tests the formal hypotheses only. |

## 4. Certification

Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The accepted cleanroom lock uses five approved Mathlib modules. The earlier umbrella-import attempt hit the memory cap before that lock. The proof imports only `Frozen`. Its incremental elaboration used the accepted Gate 1 object with automatic implicits disabled and warnings as errors.

The single official local `--lock` run used the 8,000 MB process-tree cap and `--local-safe --mode cleanroom`. Both modules replayed with `leanchecker -v --fresh`. The kernel audit checked ownership, the stored theorem and adapter types, and the axiom dependencies of all local declarations. The reported dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`. The negative control detected the admitted helper. The complete transcript is in `REPLAY.log`.

This is the kernel result for the locked statement. Independent specification review and graph promotion are separate steps.
