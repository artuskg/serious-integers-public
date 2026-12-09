# Wave 3 Lean verification · W3-02 and W3-04

**Both blueprints compiled unchanged.** All 22 W3-02 and 26 W3-04 theorem declarations passed a transitive `#print axioms` audit. The proofs establish the finite convolution and fixed-vector reductions, the quartic polynomial identity, and the dyadic lower bound under explicit hypotheses. The two sharp Gram-matrix obstructions and the geometric realization appear in the supplied prose. An independent Lean proof confirms the numerical Vojta envelope mismatch.

## Compiler evidence

Source checkout `5b02bdba79e8fe4333c94bac343d677028955b16`. A fresh scratch project used the Wave 2 Mathlib objects, verified Mathlib HEAD `d13f23b723b8a846827a245b89c10fc7d3f11612` and Lean 4.34.1 release `5045d0056413266e57c625dcd7c365b10e377c52` on arm64 macOS. Each row was compiled with `lean -j2 -o` to its own fresh object. [Wave 2 toolchain record](../wave-02/webui_audit_w2_pro_astra.md#L11-L20)

| Unchanged source | SHA-256 | Exit | Compiler warnings |
|---|---|---:|---|
| `statements_only/ArtinHolomorphy.lean` | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` | 0 | One at `60:8`, “declaration uses `sorry`” |
| `StepanovTarget_v3.lean` | `f6e2288d39377840ee884d402902104bd89075af64fcbd76012c13533deda756` | 0 | 0 |
| `MarkedDeterminantGluing.lean` | `cb58c891d5c08b5ba8774a4a498d17fc6dabdf2a1ec381711a09084d9ee3f1e4` | 0 | 0 |

Both files start with `import Mathlib`. Beyond Lean's prelude, `lean --deps` resolved W3-02 to Mathlib and the freshly built archive module, and W3-04 to Mathlib alone. Neither earlier Stepanov blueprint occurs in the import chain. Both delivered sources matched their ZIP copies. The W3-02 build note and compiler log agree with the bundled source hash, version pins and exit status. Its 11 printed theorem results and W3-04's six matched the corresponding local results exactly. All 41 archived Lean files in the W3-04 bundle matched the local archive byte for byte.

### Complete axiom audit

The table gives the declaration line of **every** theorem in the unchanged sources. The independent driver imported both compiled objects and exited 0. Both sources contain zero proof placeholders and zero custom axiom declarations.

| Exact axiom set printed by Lean | W3-02 theorem lines | W3-04 theorem lines |
|---|---|---|
| `propext` | 32, 56 | — |
| `propext`, `Quot.sound` | 69 | 37, 42, 45, 48, 55, 66, 316 |
| `propext`, `Classical.choice`, `Quot.sound` | 42, 47, 93, 95, 97, 121, 126, 130, 140, 145, 161, 172, 182, 195, 200, 211, 222, 255, 274 | 81, 92, 106, 110, 117, 151, 164, 175, 209, 237, 243, 258, 273, 277, 284, 291, 295, 304, 308 |

As a positive control, `ArtinHolomorphy.statement` printed `[propext, sorryAx, Classical.choice, Quot.sound]`. Its proposition `ArtinHolomorphy.Statement`, the archived Euler-factor definitions, and W3-02's `EulerCoefficientSequence` and `UniversalArtinTarget3D` printed only the three standard axioms. The archived proof contributes to none of the 48 proofs. [Archive definitions and endpoint](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L60)

## W3-02 · Exact reduction and the two prose obstructions

**Finite operator bound.** Lines 100–151 use genuine Dirichlet convolution on `ArithmeticFunction ℂ`. The packet structure assumes $J=R*a$ and $\mu_R*R=1$, which give $\mu_R*J=a$ and its weighted divisor-sum expansion. The separate operator identity uses $J^2=PQR$. Lines 161–219 prove $\lvert\sum c_n\rvert\le\lVert\sum c_nU_n\rVert$ on a common unit fixed vector and instantiate it with the constant function on a nonempty finite permutation carrier with the sup norm. Killing that vector kills its evaluated component. The composite lower bound uses recovery and the fixed vector. The square identity and the prime second moment play no role in its proof. A scratch Lean witness inhabits all packet fields with the convolution unit. Lines 61–98 prove consequences of integer order data. Line 222 proves unconditionally that no $C\ge0$ gives $x\le Cx^2$ for every $0<x<1$.

| Claim in `Target3D_proofs.md` | What the supplied Lean proves |
|---|---|
| §§3–3.1, lines 174–234. The infimum over positive divisor-index weights is $\sum_n\lvert a_J(n)q_X(n)\rvert$. On the specified quintic this is $\ge(\tfrac12\int_1^2 w+o(1))X/\log X$ for the stated nonnegative weight. | Line 145 gives the signed cross-divisor identity. The Gram infimum, passage to prime terms and weighted Chebotarev bound are prose results. |
| §4, lines 307–323. For a normalized truncated convolution matrix, $A^*GA\preceq\alpha^2G$ with $G>0$ and $\alpha\ge0$ forces $\alpha\ge1$. The metric infimum is 1, attained only for the identity. | Line 172 supplies the common-unit-vector principle. The truncated matrices, their fixed columns in an arbitrary $G$-metric, and the equality and infimum arguments are prose results. The scalar example at line 222 concerns a different inequality. |

**Archive alignment and vacuity.** Lines 288–312 use the archive's actual inertia-invariant `IsEulerFactor` and its nontrivial irreducible representation hypotheses. For supplied factors and coefficients, `EulerCoefficientSequence` requires an absolutely summable Dirichlet series with the same sum as the Euler product on $\Re s>1$. The archive also asks for local-factor existence and an entire function. Those conclusions and a construction of the coefficient sequence remain open in this blueprint. A scratch Lean proof established $(\exists C,\ \mathrm{Target3D}(a,w,C))\iff\mathrm{LittleSqrt}(a,w)$, taking $C=0$ in the reverse direction. It also proved `UniversalArtinTarget3D (fun _ => 0)`. Thus the order-of-limits reduction at lines 244–282 is valid, and the arithmetic content requires a specified nonzero weight with the desired Mellin property and an independent estimate for it. [Archived Artin endpoint](../../statements_only/statements_only/ArtinHolomorphy.lean#L42-L51) · [One-weight criterion](../../wiki/pages/07-artin-and-converse.md#L33-L37)

## W3-04 · Detector, lower bound and integral gluing

**Detector.** Lines 31–69 prove $\tau_{\rm quartic}(r-1,-r,1)=6(r^2-r+1)^2$ over every commutative ring. The integer values at $r=2,3$ are 54 and 294. The prime-power lemma proves divisibility from $p^k\mid r^2-r+1$. Interpreting the polynomial as $\tau(L_r^4)$ uses the multinomial expansion of the marked detector. Identifying $L_r^4$ as the primitive generator of the Galois-invariant line and deriving an exact section denominator require the representation-theoretic argument in §§A2–A3 of the supplied report. [Marked detector coefficients](../wave-02/webui_audit_w2_pro_astra.md#L139-L145)

**Linear lower bound.** At lines 129–182, $h=2n\log2$ and $v$ is a natural-number field of `DyadicComparisonData`. Lean proves

$$D+E\ \ge\ h+(1+v-w)\log2-C.$$

This gives $D+E\ge h$ for $w=1,C=0$, and $D+E\ge h/2$ once $h\ge2(C+(w-1)\log2)$. The type requires the raw logarithmic index charge, the actual contraction charge, the endpoint bound, the reference bound, and $\mathrm{gap}\ge-\log2$. It leaves the construction from a global marked point and the identification $v=v_2(2n-4)$ for $n\ge3$ to arithmetic. A scratch Lean model for **every** $n,v$ has $w=1,C=D=0$, $\mathrm{gap}=-\log2$ and $E=(2n+v)\log2$. It satisfies all hypotheses with equality in the displayed bound. This certifies nonvacuity and sharpness for the numerical data type.

**Integral gluing.** Lines 81–97 construct a surjection of quotient modules and derive cardinal divisibility. A finite-index interpretation requires finiteness, since `Nat.card` is zero on infinite types. Lines 189–225 prove the elementwise annihilator criterion for an idempotent. Lines 229–319 give the matrix denominator $m$ for $m\ne0$, the $4$ versus $1$ separation, cardinality $16$ for the model $(\mathbb Z/4)^2$, and trace-Gram determinant $7^{2k}$. The final unboundedness lemma is the integer statement $\neg\forall k,\ 2k\le B$. The level-42 homology identification and the realization of the order as an endomorphism ring use further geometric input.

### Full geometric endomorphism ring

The realization is consistent over $\overline{\mathbb Q}$. Choose geometrically nonisogenous non-CM elliptic curves. For $m=7^k$, the graph of a Weil anti-isometry $\alpha:E_1[m]\to E_2[m]$ is maximal isotropic of order $m^2$. Its quotient $A$ carries a principal polarization descending from $m$ times the product polarization. The isogeny identifies $\operatorname{End}^0(A)$ with $\mathbb Q^2$. Each factor embeds because its intersection with the graph is trivial. An integral endomorphism preserves those factors and restricts to integers $(a,b)$. Such a pair descends precisely when $a\equiv b\bmod m$. Evaluation at $0,m$ identifies this **full geometric ring** with $\mathbb Z[t]/(t(t-m))$. [Franciosi–Pardini–Rollenske, Proposition 2.4](https://arxiv.org/abs/1611.06756)

A scratch Lean proof checked the scalar graph criterion on $(\mathbb Z/m)^2$. Symbolic matrix multiplication independently gave determinant 1 for the pulled-back alternating form and off-diagonal entries $\pm(a-b)/m$ for the endomorphism. The field qualification matters. For the supplied curves, $j=1/2,1/3$ exclude CM, and their different potential reduction types at 2 exclude a geometric isogeny. Exact point counts at 11 give traces $-1,-3$, distinct modulo 7. Their marked anti-isometry therefore requires an extension of $\mathbb Q$ for $k\ge1$. The reported degree divisibility concerns the **marked graph**. A degree bound for the unmarked surface or an identification with crystalline Frobenius would require additional evidence.

## W3-04 · Vojta and relative abc

The supplied 26 theorems contain no Vojta or relative-abc declaration. An **independent scratch Lean check** imported byte-identical copies of both archives, matched the fixed-degree relative-abc constants by definitional equality, and proved $C(1,0)<\mathrm{threeFold}(b,j)$ for every $b\in\mathbb N$ and $j\ge2$, including the direct specialization $(b,j)=(4,2)$. Its axiom sets contain only the three standard axioms. The archive endpoints themselves warn at Vojta `388:8` and relative abc `70:8`. [Vojta tower](../../statements_only/statements_only/VojtaConjecture.lean#L248-L264) · [Vojta inequality and its two error terms](../../statements_only/statements_only/VojtaConjecture.lean#L322-L345) · [Relative-abc inequality and constants](../../statements_only/statements_only/AbcInequalityRelative.lean#L25-L36)

At $k=F=\mathbb Q$, $r=1,n=0$, the relative additive allowance is $C(1,0)=2^{2^{4\cdot24^{160}}}$. The direct bounded-degree branch at $\varepsilon=1/2$ already includes the larger term $\mathrm{threeFold}(4,2)$. To check the comparison symbolically, put $a=2\cdot10^{15}(b+1)^5$. Then $4\cdot24^{160}<2^{802}$ and $802\le4^8\le(j+2)^{2^a}$. Applying the two outer powers of 2 gives the strict inequality. This rules out the direct comparison of the advertised error bounds. The geometric specialization, treatment of exceptional points, and any implication to the full relative-abc statement are separate from this integer certificate. [Full relative-abc statement](../../statements_only/statements_only/AbcInequalityRelative.lean#L61-L70) · [Full Vojta statement](../../statements_only/statements_only/VojtaConjecture.lean#L376-L388)
