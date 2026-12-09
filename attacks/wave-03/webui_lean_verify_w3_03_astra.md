# W3-03 · Moving cubic evaluation in Lean 4.34.1

**The unchanged blueprint compiled with exit 0.** All 23 theorems depend only on standard Lean axioms. The proofs give the integral moving-row inequality, its necessary height bound, a cubic factorization, and a conditional lower bound of 35 on transverse order. The continued-fraction height estimate, the Subspace-to-Roth transfer and the scale-adapted ghost repair appear in the accompanying mathematical report.

## Compiler evidence

[computed] At checkout `b6d874fde4e2a6da6d415103362f312659f3110e`, the source and setup in a clean scratch project matched the tracked files byte for byte. Lean reported release 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, on arm64 macOS. Mathlib HEAD matched `d13f23b723b8a846827a245b89c10fc7d3f11612`. The search path contained the fresh object directory followed by the pinned dependency cache. The supplied setup sets `isModule` to true with empty import overrides, plugins and options. The source imports only `Mathlib`.

| Input | SHA-256 |
|---|---|
| `MovingCubicEvaluation.lean` | `6e4bb612c922261a340e04e53f49b78f20bf4df9486c8af17fde7f388291393d` |
| `MovingCubicEvaluation.setup.json` | `7da8ea564d2308b349efe09c7b565572d60944891253def8af5c22787ea31638` |

```sh
lean -j2 --setup=MovingCubicEvaluation.setup.json -o .lake/build/lib/lean/MovingCubicEvaluation.olean MovingCubicEvaluation.lean
```

[computed] The first compile emitted a fresh 64,760-byte `.olean`, zero errors and one warning. Stderr was empty. The complete stdout diagnostic was

```text
MovingCubicEvaluation.lean:112:8: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
```

## What the declarations prove

Line numbers below refer to the pinned blueprint. Section and equation numbers refer to `W3_03_Moving_Cubic_Report.md` at the same revision.

| W3-03 claim | Scope of the compiled declarations |
|---|---|
| **A1 · Integral squeeze** (§A.1) | Lines 24–112 and 125–134. A nonzero determinant and $q>0$ supply a row with $d=Bp-Aq\ne0$. For $\delta=\lvert\alpha-p/q\rvert$, residual $\lvert B\alpha-A\rvert\le1/(2q)$ and $\lvert B\rvert\le R$, Lean gives $1\le\lvert d\rvert\le Rq\delta+1/2$. The pair theorem takes both residual and height bounds as hypotheses. The strict upper inequality in A1 uses the strict residual estimate for the report’s chosen convergents. |
| **A2 and A3 · Necessary height and converse** (§A.2) | Lines 115–134 prove $1/2\le Rq\delta$. Taking $R=\lvert B\rvert$ gives A2 for $\delta>0$. Line 219 proves the determinant sign change for one recurrence step. The report selects the first $Q_j\ge2q$, bounds the residuals, and uses an assumed irrationality bound $\lvert\alpha-r/s\rvert\ge cs^{-\mu}$ to get $Q_j<c^{-1}(2q)^{\mu-1}$ (A3). This converse and the resulting equivalence are prose arguments. |
| **Conjugate accounting** (A4–A6) | Lines 137–142 prove $(A-B\alpha)(A^2+AB\alpha+B^2(\alpha^2-u))=A^3-uAB^2-vB^3$ over $\mathbb R$ from $\alpha^3=u\alpha+v$. Identifying the cofactor with the product from the two other embeddings, proving positivity and the $12B^2$ bound, and obtaining a nonzero integer field norm for the benchmark rows are steps in §A.3. |
| **EffectiveSubspace ⇒ cubic Roth** (§A.5–A.5b) | The transfer for the real roots of $T^3-2$ and $T^3-T-1$ is prose-only. The report specializes four forms over the degree-six normal closure, charges the denominator in $Y/2$, and derives a $2+1/u$ bound ($u=n+1$) from the archived Subspace statement. Its threshold keeps $u^6$ with a seventh power of the logarithmic factor. The direct Roth threshold has power five. The blueprint contains neither specialization nor a uniform $7/3$ theorem. [Subspace budget and hypothesis](../../statements_only/statements_only/EffectiveSubspace.lean#L50-L68) · [Roth budget](../../statements_only/statements_only/EffectiveRoth.lean#L12-L20) |
| **Transverse order 35 and ratio 3** (§B.1–B.4) | Lines 171–203 and 231–237. For a nonzero $R\in\mathbb Q[T]$ and a degree-three $f$, divisibility by $f^{h-k}$ gives $3(h-k)\le\deg R$, hence a ratio floor of 3 when $h>k$. Given $\deg R\le D-2k$, $k\le h$ and $2k\le D$, Lean proves $3h\le D+k$. The numerical lemma gives $k\ge35$ for $(D,h)=(112,49)$ under the displayed degree inequality. The weaker $D-k$ budget gives 18. The report derives divisibility from Taylor vanishing at the conjugates, obtains the degree ceiling by reciprocal coordinates, and constructs a first transverse coefficient $R=\pm f^{14}$ attaining equality at $k=35$ (degree 42, order 14). |
| **Mahler control** (§A.6) | Lines 145–167, 207–216 and 224–227 prove a real inequality $y^2\le H$ from $y>0$, $yE<1$ and $1\le\max(yE,H/y^2)$, the cubing identity in `ZMod 3`, the characteristic-zero integer cast and its failure at 3, and determinant $-1$ given $Aq=Bp+1$. The Laurent series, its valuations and the rows attaining quadratic height are supplied in §A.6. |
| **Scale-adapted ghost repair** (§C.1–C.3) | Prose construction with finite checks reported in §D. The blueprint has no declaration for $q_s=q_0\circ R_s$, the uniform identity $v_3(q_s(\eta+u))=120$ on $u\in3^s\mathbb Z_3[\eta]$ ($s\ge1$), its degree and coefficient costs, or preservation of the resultant $6^{240}$. |

## Axioms of all 23 theorems

[computed] A separate driver imported the fresh object and ran `#print axioms MovingCubicEvaluation.<name>` for every theorem in source order. Its final exit was 0 with zero diagnostics. A preliminary driver exited 1 on its own display option (line 3:0, unknown option `pp.width`). Removing that line from the driver produced the same 23 axiom lists. The source contains zero proof placeholders and zero custom axiom declarations. The complete transitive results contain zero `sorryAx` and zero custom axioms.

| Lean line | Theorem in `MovingCubicEvaluation` | Axioms printed |
|---:|---|---|
| 24 | `independent_rows_nonvanishing` | `[propext, Classical.choice, Quot.sound]` |
| 37 | `integer_abs_at_least_one` | `[propext, Classical.choice, Quot.sound]` |
| 48 | `row_charge` | `[propext, Classical.choice, Quot.sound]` |
| 65 | `one_le_charge` | `[propext, Classical.choice, Quot.sound]` |
| 80 | `scaled_error` | `[propext, Classical.choice, Quot.sound]` |
| 89 | `moving_evaluation_inequality` | `[propext, Classical.choice, Quot.sound]` |
| 115 | `sharp_height_obligation` | `[propext, Classical.choice, Quot.sound]` |
| 125 | `effective_bound_from_pair` | `[propext, Classical.choice, Quot.sound]` |
| 137 | `cubic_norm_identity` | `[propext, Classical.choice, Quot.sound]` |
| 145 | `mahler_quadratic_height` | `[propext, Classical.choice, Quot.sound]` |
| 158 | `integer_cubic_cross_terms` | `[propext]` |
| 162 | `characteristic_three_frobenius` | `[propext, Classical.choice, Quot.sound]` |
| 171 | `cubic_divisor_degree` | `[propext, Classical.choice, Quot.sound]` |
| 179 | `diagonal_zero` | `[propext, Classical.choice, Quot.sound]` |
| 187 | `derivative_escape_budget` | `[propext, Quot.sound]` |
| 192 | `concrete_escape_eighteen` | `[propext, Quot.sound]` |
| 197 | `transverse_escape_budget` | `[propext, Quot.sound]` |
| 202 | `concrete_transverse_escape_thirty_five` | `[propext, Quot.sound]` |
| 207 | `char_zero_integer_nonvanishing` | `[propext]` |
| 211 | `characteristic_three_integer_cast` | `[propext, Classical.choice, Quot.sound]` |
| 219 | `continued_fraction_determinant_step` | `[propext]` |
| 224 | `mahler_pair_determinant` | `[propext]` |
| 231 | `moving_diagonal_obstruction` | `[propext, Classical.choice, Quot.sound]` |

## W3-01 · Pending retrieval

[read] `Wave3_HeckeSeparators_Report.md` line 1361 claims 25 proved theorems in `HeckeSeparators_v3.lean`. The Markdown contains no embedded Lean declarations. The ZIP download was reported blocked, its policy status is unverified, and the Lean source is absent from this checkout. All 25 claims remain locally unverified pending retrieval.

## Validation

[computed] One wiki inbox entry was submitted. `validate_wiki.py --math` exited 0, including all nine attack checks, the arithmetic framework and the B13 certificate. The raw report and submission passed the privacy scan. The local public export had zero privacy leaks and zero broken relative links.
