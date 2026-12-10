# Gate-B Lean audit 13 · Wave 7, Batch 2

**Mechanical PASS for all three modules at `d1b9873be9282361d8b33af5f29c09392d7e70ed`.** All 352 stored declarations replayed and passed the axiom audit. The strongest additional result concerns W7-06. An independent Lean proof discharges its global integrability hypothesis for **every** complex Weierstrass model with nonzero discriminant. The pinned file exports the conditional theorems. The proof and a singular counterexample are reproduced in the appendix.

| Module | Gate-B decision on the pinned mathematics |
|---|---|
| W7-04 | `[lean-direct]` for the genus-zero pole clause and equivalence, the genus-one marked-witness extraction, and the collision inequalities with their explicit two-term hypotheses. `[lean-helper]` for elliptic coordinates, determinant and CM arithmetic. The positive marked algebra has a pole of every nonnegative order and fails `IsPointedCurve 1`. |
| W7-05 | `[lean-helper]` throughout. The table, the exact criterion $F(5A)=F(5B)$, the counterfeit certificates and the seven elliptic traces pass. A dependency traversal found zero references to declarations owned by `ArtinHolomorphy` from any of its 119 roots. |
| W7-06 | `[lean-direct]` for the cubic and conditional area/height bounds, the explicit two-dimensional archive datum and its computed domain, group and frame results, and the precise marked-disc reductions and collision inequalities. Full form classification, proper-cutout evasion, an optimal bound, and an elliptic marked-height estimate remain outside the pinned exports. |

The same-file witness rule applies to newly introduced predicates or structures. The candidates use concrete arithmetic functions, finite tables and instances of existing archive or Mathlib structures. The witness tests below identify precisely which hypotheses each example satisfies. No new proxy predicate carries a conjectural conclusion. [Specification and promotion rules](../../tools/spec_integrity_checklist.md#L11-L44)

## Source custody and kernel results

Each candidate matched the requested SHA-256, the pinned Git blob and the actual compiler input. The same comparisons passed after the audit. Each import matched one regular TAR member byte-for-byte, its pinned Git blob, the working source, every fresh archive build input and its SHA-256 stamp. The supplied TAR had 346,624 bytes and SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

| Pinned candidate | Lines | Bytes | Source SHA-256 before and after |
|---|---:|---:|---|
| [W7-04](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean) | 671 | 23,518 | `eeb17790a38e8c7614ec88f1fc9c502a6d12c9b07d33e58a2edb6d28d8ef1060` |
| [W7-05](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean) | 391 | 14,471 | `4ec32f50af636310627f76ebde7056577af77d50a6922123676ed4b70275d3e7` |
| [W7-06](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean) | 1,067 | 42,773 | `d03047677b6689f63eb62d835055befea5677d019983382fdad1e982d5b5d465` |

| Original TAR member | Used by | Bytes | SHA-256 |
|---|---|---:|---|
| [statements_only/SharpMordellConjecture.lean](../../statements_only/statements_only/SharpMordellConjecture.lean) | W7-04, W7-06 | 38,340 | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| [statements_only/ArtinHolomorphy.lean](../../statements_only/statements_only/ArtinHolomorphy.lean) | W7-05 | 2,507 | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` |
| [statements_only/SzpiroConjectureSharp.lean](../../statements_only/statements_only/SzpiroConjectureSharp.lean) | W7-06 | 9,400 | `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9` |
| [statements_only/ZilberPinkConjecture.lean](../../statements_only/statements_only/ZilberPinkConjecture.lean) | W7-06 | 16,798 | `5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749` |

Lean reported version **4.34.1**, release `5045d0056413266e57c625dcd7c365b10e377c52`. The corresponding Mathlib checkout was `d13f23b723b8a846827a245b89c10fc7d3f11612`. I ran these commands with isolated build and output directories. The toolkit rebuilt the archive inputs, then ran the pinned `leanchecker -v` on each candidate object. Each candidate declares `maxHeartbeats 1200000` throughout. The generated metadata scanner uses unlimited heartbeats within its 180-second process timeout. *Compile and replay* *(private archive)* · *Scanner* *(private archive)*

```sh
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean --timeout 180
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean --timeout 180
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean --timeout 180
```

| Module | CLI exit | Compile / replay / scan exits | Errors / warnings | Compile s | Replay s | Axiom s | Stored declarations | Stored theorems | Nonstandard | Placeholder deps | Positive controls |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| W7-04 | 0 | 0 / 0 / 0 | 0 / 0 | 6.256 | 5.279 | 4.697 | 139 | 121 | 0 | 0 | 1/1 |
| W7-05 | 0 | 0 / 0 / 0 | 0 / 0 | 5.605 | 5.368 | 4.783 | 119 | 80 | 0 | 0 | 1/1 |
| W7-06 | 0 | 0 / 0 / 0 | 0 / 0 | 7.313 | 4.579 | 6.243 | 94 | 86 | 0 | 0 | 3/3 |
| **Batch** | **all 0** | **all 0** | **0 / 0** | | | | **352** | **287** | **0** | **0** | **5/5** |

The declaration census uses `ModuleData.constNames`, checks it against `constants.map (·.name)` and verifies module ownership and kernel lookup. It applies `Lean.collectAxioms` to every name, including private declarations and generated theorems. A separate `#print axioms` pass matched all 352 name–axiom results. Every set was a subset of `{propext, Classical.choice, Quot.sound}`. Transitive type/body traversal reached zero imported lowercase `statement` placeholders. As a sensitivity check, each of the five module–import pairs detected `sorryAx` on the corresponding archive `statement`. Sharp Mordell supplies two of those checks. *Declaration and dependency traversal* *(private archive)*

The pin adds precisely these three files. All 43 earlier Waves 1–6 Lean blobs and all four Batch 1 blobs retain their earlier object IDs. The prior receipts cover 5,038 and 396 stored declarations respectively. With this audit the cumulative coverage is **50/50 modules, 39,248 physical lines and 5,786 stored declarations**. Audit 13 rebuilt the last three. Earlier mathematical qualifications still apply. [Waves 1–6 inventory](../../wiki/pages/08-lean-inventory.md#L125-L129) · [Batch 1 results](gateb_lean_audit_w7_batch1_astra.md#L14-L31)

## W7-04 · Disc clauses, the fifth multiple and CM

**Genus zero.** W7-04 names the requested `isDisc_zero_third_clause` result `Wave7.genus_zero_pole_window`. W7-06 exports the requested spelling. In both files the only possible $k$ is zero and $f=1=\iota(1)$ lies in the required span, has order zero and leading coefficient one, and satisfies every coefficient bound. This proof does not require a value of $\mu$. The full `isDisc_zero_iff` retains $\mu\ne0$ and the order/leading-coefficient law for **every** element of the source algebra. A scratch Lean test on the affine-line inclusion rejects the nonzero scale $\mu=2$ using the order $-1$ monomial. [Archive clauses](../../statements_only/statements_only/SharpMordellConjecture.lean#L44-L50) · [W7-04 exports](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L29-L72) · [W7-06 exports](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L789-L814)

**Genus one.** `marked_genus_one_witness` extracts the archive's finite sum for each $k=2,3,4$. The sparse bounds additionally take $c=b[1]+a[x]$, $x$ monic of order $-k$, $(\iota x)_0=0$, a normalized $f$ represented by that sum, bounded coefficients, and a bounded marked evaluation at the specified $i$. Comparison at $-k$ gives $a\mu^{-k}=1$, hence $a=\mu^k$. The coefficient at zero is $b$. Subtracting $b$ from the bounded evaluation gives
\[
 v(\mu)^k\,v(\operatorname{algebraMap}(\chi_i x))\le
 \begin{cases}1&\text{under the ultrametric inequality},\\2&\text{under the ordinary triangle inequality}.\end{cases}
\]
The archive supplies general witnesses. It leaves two-term support and the zero constant coefficient of $\iota x$ as genuine extra hypotheses. [Literal archive witness](../../statements_only/statements_only/SharpMordellConjecture.lean#L142-L147) · [Two-term normalization](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L90-L153) · [Both inequalities](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L155-L212)

**Falsifiability.** The file proves injectivity of `embed`, which sends the polynomial variable $U$ to $T^{-1}$ in $\mathbb R((T))$. On its range, evaluation at $U=1$, the inclusion and $\mu=1$ give `IsMarkedDisc 1` for one mark and every absolute value. The normalized $U^2$ witness evaluates to 1 there and to 9 at $U=3$. `negative_sparse` refutes this same witness at 3. The independent full-predicate negative in the file uses the constant algebra $\bot$, where every permitted sum has coefficient zero at $-2$ and a monic order-$-2$ witness needs coefficient one. Scratch Lean also proves that the positive affine-line algebra fails `IsPointedCurve 1` because $U^k$ realizes every pole order. An elliptic `MarkedHeightAt` application requires a pointed genus-one curve, marked reduction outside a finite set and the global height data. [Embedding](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L224-L273) · [Positive and negative controls](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L283-L388) · [Global archive target](../../statements_only/statements_only/SharpMordellConjecture.lean#L149-L163)

The committed `triangle_constant_two_is_sharp` checks scalar inequalities. An independent Lean instance attains 2 **with all marked-witness hypotheses**. Take $x=U^2+U$, $f=x-1$, $\chi(U)=1$, $\mu=a=1$, $b=-1$ and the usual real absolute value. The coefficients of $f$ are $1,1,-1$, its marked evaluation is 1, and $|\chi x|=2$. A second Lean instance attains 1 for the trivial ultrametric absolute value with $x=U^2$. For a test of the extra constant-coefficient hypothesis, use the same polynomial construction over $\mathbb Q$ with $v=|\cdot|_5$, $x=U^2+1/5$, $b=-1/5$ and $f=U^2$. Then $v(\chi x)=5$ although the coefficients of $f$ and its marked evaluation are bounded by 1. [Committed scalar sharpness test](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L656-L662) · [Sparse theorem hypotheses](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L159-L173)

**Elliptic arithmetic.** From $Q=(-1,1)$ on $y^2=x^3-2x$, independent rational chord-and-tangent iteration recovered all six stored points and reduced denominators $1,2,13,84,1525,6214$. The file checks the nonzero tangent denominator, unequal chord abscissae, both coordinate equations, positivity and coprimality on exactly the finite ranges. Its tables have default values outside those ranges. At $5Q$ the coordinates are $(-1803649/1525^2,-3693595151/1525^3)$, $1525=5^2\cdot61$, and $T=-x/y=-2048075/2750257$ has 5-adic order 2. Counting the curve modulo 5 separately gives 10 points, hence trace $-4$. The commit proves rational formulas and the value $\Delta=512$ by arithmetic. It does not export identities of Mathlib elliptic group elements or a theorem about a density of Wieferich primes. [Point tables and group-law certificates](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L394-L483) · [Parameter at the fifth point](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L531-L544)

**Determinant and CM scope.** The displayed diagonal matrix has determinant $\mu^{-(2+3+4)}=\mu^{-9}$ and the general weight sum is $3g(2g+1)$. The determinant identity allows $\mu=0$ under Lean's totalized inverse. Its interpretation as a scale change uses $\mu\ne0$. The separately evaluated triangular matrix has determinant $5408531640625/3253149715201=x(5Q)^{-2}$, of 5-adic order 8. The corresponding denominator powers $1525^4$ and $1525^9$ have orders 8 and 18. These are certificates for specified matrices and numbers. An identification with a metrized elliptic principal-parts lattice or an Arakelov degree requires additional geometry. [Determinant and window sum](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L485-L529) · [Evaluation matrix](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L540-L559)

In the file $2+i$ has norm 5 and the Frobenius candidate $-2-i$ has trace $-4$ and norm 5 with its conjugate. The kernel-polynomial factorization and numerator nonvanishing exclude cancellation at its displayed roots. Substitution of $5Q$ verifies the Gaussian denominator and its norm product. At $i=3\bmod5$ the linear coefficient $-2-i$ is 0 and the fifth-degree coefficient $32(1-i)$ is 1. Rescaling by $\mu=25$ multiplies the latter by $\mu^4$, so the displayed reduced polynomial vanishes. The depth comparison $\min(2+1,5\cdot2)=3<10$, the dimension comparison $10<260$, and the inert-prime square obstruction are exact helper certificates. A curve endomorphism reducing to Frobenius, its full formal power series, an optimal disc radius and the global slope bound all require further identifications. [CM factor and evaluation](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L561-L620) · [Reduction, depth and dimensions](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L622-L667)

## W7-05 · What distinguishes the two order-five classes

**Character algebra.** `Golden` is the concrete pair $(a,b)\in\mathbb Z^2$ representing $a+b\phi$, $\phi^2=\phi+1$. `goldenMul` implements this multiplication and `goldenEval_mul` checks it under the real embedding. The five classes and five rows are both indexed by `Fin 5`. Weighted products with class sizes $(1,15,20,12,12)$ give the full Gram matrix $60I_5$. The character entries are real, so the usual complex conjugation in the inner product acts trivially on these values. The $A_4$ and $D_5$ induction equations use centralizer sizes $(60,4,3,5,5)$ and masses $(1,3,-4,0,0)$ and $(1,-5,0,2,2)$. They yield $\chi_5$ and $\chi_3+\chi'_3=(6,-2,0,1,1)$. I independently enumerated the 60 even permutations, a point stabilizer and the normalizer of a 5-cycle subgroup to check these integer inputs. Lean verifies the class-value equations on the supplied rows. The correspondence with actual irreducible representations, induction functors and Artin Euler factors requires separate input. [Table, Gram and induction](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L12-L69) · [Real embedding](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L115-L145) · [Archive representation and Euler product](../../statements_only/statements_only/ArtinHolomorphy.lean#L27-L51)

**The correction to the prompt is necessary.** For every real row $F$ the exact pairing is $(\sqrt5/5)(F(5A)-F(5B))$. Thus equality of the two entries is both necessary and sufficient for blindness. Under this hypothesis `counterfeit_blind` identifies the pairing against $\Theta=\chi_4-\chi_3+\chi'_3$ with the one against $\chi_4$, despite $\Theta$ having multiplicity $-1$ at $\chi_3$. The rational-valued indicator of $5A$ has pairing $\sqrt5/5\ne0$. For a permutation action, $g^5=1$ gives $\mathrm{Fix}(g)=\mathrm{Fix}(g^2)$, and squaring interchanges the two classes. This explains the equality for coset permutation characters and the subfield zeta data obtained from them. The file proves the fixed-set identity and the row-level blindness. It constructs no subfields or zeta functions. [Fixed sets and counterfeit orders](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L71-L113) · [Iff and rational counterexample](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L147-L180) · [Prompt wording](web_ui_prompts/prompt_w7_05_6pro_a5_5a5b_fnfield_control_and_11a1_landau.md#L53-L59)

**Orders and integrality.** With $n_3+n'_3=m$ and $n_5\ge0$, the four orders are nonnegative iff $|n_3-n'_3|\le m$ and $n_4\ge0$. The extra $m\ge0$ in the export is redundant, as a scratch Lean proof confirms. The rows $(1,2)$ and $(-1,1)$ test the successful and failing alternatives. In `Golden` an element $(a,b)$ is an **integer** multiple of $\sqrt5=(-1,2)$ exactly when $b=-2a$. Conjugating the recurrence $S_0=2,\ S_1=t,\ S_{r+2}=tS_{r+1}-qS_r$ gives $(S_r(t)-S_r(t'))/\sqrt5\in\mathbb Z$ for every $r$. For a single pair the first two moment conditions force $5k^2=2q$, excluding $5\nmid q$. The general `all_r_sqrtFive_integrality_iff` is the coefficient test at each $r$. It assumes a sequence of Golden pairs. It supplies no positivity or analytic realization of that sequence. [Order witnesses and obstruction](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L184-L230) · [Recurrence and coefficient test](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L232-L289)

**Genus 29 over $\mathbb F_{11}$.** The two genuine rows are literal data in `q11GenuineCounts`. Lean computes the shifted rows, tests nonnegativity for `i : Fin 2`, and proves preservation of every equal-five trace under a shift of *any* size. For $(N_A,N_B)\mapsto(N_A-k,N_B+k)$ the exact positivity interval is $-N_B\le k\le N_A$. The balanced trace pair $t=\phi,\ t'=1-\phi$ at $q=11$ gives $k_1=k_2=1$. The new-pole virtual order row is $(0,-1,1,0,0)$, distinct from the earlier $\Theta$ row $(0,-1,1,1,0)$. All-degree recurrence integrality, first-two-degree nonnegativity and negative virtual multiplicity are separate Lean conclusions. The cover, closed-place counts in every degree and a spectral realization are outside these declarations. [Genuine input, shift and blindness](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L273-L326) · [New-pole orders](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L367-L387)

| Extension degree | Unramified base points by class $(1,2,3,5A,5B)$, independently counted | Shifted row in Lean | Points on the covering curve |
|---:|---|---|---:|
| 1 | $(0,3,5,2,0)$ | $(0,3,5,1,1)$ | 24 |
| 2 | $(3,24,35,28,28)$ | $(3,24,35,27,29)$ | 244 |

**Independent reproduction of the genuine inputs.** Put $F=x^{11}-x$, $H=x^{20}+3x^{15}+10x^{10}+8x^5+1$ and $J=x^{30}+5x^{25}+5x^{20}+5x^{10}+6x^5+1$. Direct polynomial arithmetic checked $J^2=H^3+F^5$ and that $D=H^3+2F^5$ has degree 60 and $\gcd(D,D')=1$. Thus $y^2=D$ has genus 29, with two rational points above $x=\infty$. The generators $r=\left(\begin{smallmatrix}5&0\\0&9\end{smallmatrix}\right)$ and $s=\left(\begin{smallmatrix}1&2\\10&10\end{smallmatrix}\right)$ preserve the three forms homogenized in degrees $12,20,30$. Their projective closure has order 60 and $s,r,sr^2$ have orders $2,5,3$. The induced faithful $(2,3,5)$ action gives $A_5$. With $v=y/J$, the fibre polynomial has generic degree 60, as required for the quotient.

For $Q=11,121$, use $\mathbb F_{121}=\mathbb F_{11}[w]/(w^2-2)$. For each finite $v$ with $v^2\notin\{1,2\}$, form $P_v=(v^2-1)H^3+(v^2-2)F^5$. For each representative $g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ in $(1,s,sr^2,r,r^2)$, compute $\deg\gcd(P_v,x^Q(cx+d)-(ax+b))$. This counts solutions of $\mathrm{Frob}_Q(x)=g(x)$ on that fibre, where $y=vJ(x)$. Exactly one degree was positive on every fibre, equal to that representative's centralizer size. I labelled $r:x\mapsto3x$ as $5A$. Above $v=\infty$ the direct count at $J=0$ gave 0 points over $\mathbb F_{11}$ and 60 over $\mathbb F_{121}$, adding a class-2 and a class-1 base point respectively. Direct enumeration of $y^2=D(x)$ also gave the covering-curve totals in the table. These are independent finite-field calculations. The Lean file imports the resulting two rows as constants. [Pinned point-count data](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L291-L308)

**`11a1`.** Completing the square gives $(2y+1)^2=4x^3-4x^2-40x-79$. For the seven odd good primes in order $3,5,7,13,17,19,23$, the finite Legendre sums are $(1,-1,2,-4,2,0,1)$, the Frobenius traces are their negatives, and the projective counts are $(5,5,10,10,20,20,25)$. I reproduced the sums by Euler's criterion and the counts by enumerating affine pairs and adding the point at infinity. Lean checks primality, both excluded primes, the sign convention and the actual affine counts. An estimate of the aggregate Landau sum or an analytic continuation theorem would require information beyond these seven identities. [Definitions and both certificates](../lean_direct/Wave7_Wall3_A5_5A5B_And_Landau_Formal.lean#L330-L365)

## W7-06 · Three direct archive interfaces

### Szpiro area and height

`twoCubic_depressed_eq` uses the actual $c_4=b_2^2-24b_4$ and $c_6=-b_2^3+36b_2b_4-216b_6$. At $z=x+b_2/12$ the cubic is $4z^3-(c_4/12)z-c_6/216$. For $X>0$, $\|c_4\|^3,\|c_6\|^2\le X$, on $\|z\|\le X^{1/6}$ the norm is at most $(883/216)X^{1/2}<5X^{1/2}$. These statements include singular models. The finite root set follows from leading coefficient 4. Its measure is zero, which justifies inverting the norm inequality almost everywhere despite Lean's $0^{-1}=0$. [Archive area and height](../../statements_only/statements_only/SzpiroConjectureSharp.lean#L89-L95) · [Translation, bound and root set](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L29-L124)

The closed disc has area $\pi X^{1/3}$. Comparison there and nonnegativity outside give $\mathrm{curveArea}(W)\ge(2\pi/5)X^{-1/6}>X^{-1/6}$. The factor 2 comes from the archive definition. The global `Integrable (fun x : ℂ => ‖twoCubic W x‖⁻¹)` appears explicitly in **both** area exports and on the complex base change in `faltingsHeightInt_le_elementary_of_integrable`. Local integrability of $1/\|z\|$ on a ball alone cannot justify the Bochner comparison. The integer theorem takes $X=\max(1,\|c_4\|^3,\|c_6\|^2)$ and yields $(1/12)\log X$ via the monotonicity of the logarithm and the negative factor in the height. [Local lemma](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L126-L147) · [Global hypothesis and disc integral](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L149-L201) · [Strict area and integral-model height](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L203-L240)

**Non-vacuity proved in scratch Lean.** The two-torsion cubic has discriminant $16\Delta$. Over $\mathbb C$ its three roots are distinct if $\Delta\ne0$. Near any root, the inverse norms of the other two factors are continuous. The remaining translated kernel $1/\|z-a\|$ is locally integrable in real dimension two. Outside a sufficiently large ball, each inverse factor is bounded by $4/(1+\|z\|)$, so their product is dominated by $64(1+\|z\|)^{-3}$, which is integrable there. The resulting Lean theorem `Audit13.nonsingular_integrable` discharges the exact premise for all nonsingular models. It gives the pinned area and height consequences directly. For $y^2=x^3-2x$ it gives $\mathrm{faltingsHeightInt}\le\log(884736)/12$, with $\Delta=512$. As a negative control, the cusp $y^2=x^3$ has cubic $4z^3$ and radial integral proportional to $\int_0^1 r^{-2}\,dr$. Lean proves nonintegrability and hence archive `curveArea = 0` under the Bochner undefined-integral convention. This refutes the area bound with both integrability and nonsingularity omitted, already at $X=1$. The appendix contains the exact separately compiled and replayed proof. [Requested nonsingular theorem](web_ui_prompts/prompt_w7_06_6pro_direct_archive_area_mixed_zp_and_isdisc_lean.md#L50-L65) · [Reproducible integrability probe](#reproducible-integrability-probe)

### Mixed Shimura datum

The constructed object has the literal type `PureShimura.LieLattice 2` with $[H,Z]=2Z$. The adjoint of $(u,v)$ is $\left(\begin{smallmatrix}0&0\\-2v&2u\end{smallmatrix}\right)$ and the Killing matrix is $\mathrm{diag}(4,0)$. For the archive `MixedShimura.Datum 2`, $w=(1,0)$ and $u=\bot$. The weight operator is $\mathrm{diag}(0,2)$, so its grading polynomial vanishes. A grade-zero vector orthogonal to $w$ has both coordinates zero, giving `cen`, and the inclusion `low` follows from $u=\bot$. `solvable2_small` proves `Small D 2`, including the rational height of $w$. The dimension condition rules out `Small D 1` in scratch Lean. [Archive lattice and datum](../../statements_only/statements_only/ZilberPinkConjecture.lean#L168-L189) · [Bracket, Killing matrix, datum and size](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L245-L317)

`solvable2_pure_zero` proves purity at zero. `solvable2_pure_iff` proves uniqueness using the grade-two vector $Z$. The grade-one space vanishes, while grade two is a line even though the chosen submodule $u$ is zero. Putting $J=v=0,\ s=(0,z)$ in the archive formula gives $\mu(z)=(-1/2,z)$. Every period point is of this form, its continuous range is preconnected, and `solvable2_hermitianDomain_eq` identifies the whole line as the connected component at **any** $\mu(z)$. At the stated base point $\mu(0)$, $\operatorname{ad}(\mu(0))+1=\mathrm{diag}(1,0)$ has rank 1 and `complexDimension` is $2-1=1$. The period set is uncountable because the real part of the second coordinate surjects onto $\mathbb R$. [Archive period points and dimension](../../statements_only/statements_only/ZilberPinkConjecture.lean#L191-L205) · [Purity and affine line](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L319-L444) · [Component and dimension](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L446-L486) · [Uncountability](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L636-L649)

At $\mu(z)$ the column $B(z,b)=(2zb,b)^t$ is an archive frame for $b\ne0$, and every frame satisfies the corresponding row relation. The zero column fails the rank test in scratch Lean. For an actual `IsForm` with rational character $\chi$, weight $k$, group $\Gamma$ and $b\ne0$, the pinned restriction is
\[
 f(B(z,b))=\exp(-2\pi i\,\chi_1 z)\,f(B(0,b)).
\]
The minus sign arises from $s=(0,-z)$ in the transpose action. The proof uses the archive's `index` field. It gives a necessary restriction on frames. A scratch Lean instance of the **nonzero** constant form with $k=0,\chi=0$ satisfies all five archive fields for every $\Gamma$. For the full integral shear group computed below, the unit shear sends $B(z,b)$ under transpose to $B(z+1/2,b)$. Combining invariance with the restriction shows on paper that a nonzero $f(B(0,b))$ requires $\exp(-\pi i\chi_1)=1$, hence $\chi_1\in2\mathbb Z$. The pinned export alone gives no converse or classification of bounded cutouts. [Archive form fields](../../statements_only/statements_only/ZilberPinkConjecture.lean#L217-L229) · [Frames and exponential restriction](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L488-L568)

`solvable2_isAut_iff` computes all **real** automorphism matrices $T(q)=\left(\begin{smallmatrix}1&0\\q&1\end{smallmatrix}\right)$. They fix grade two pointwise and send $\mu(z)$ to $\mu(z-q/2)$. For example $\mathrm{diag}(1,-1)$ fails the archive test, as verified in scratch. `solvable2Gamma` is exactly the subgroup of the integral $T(q)$. Equality with all integral automorphisms lets $\{1\}$ witness `Arithmetic` and `Index D μ₀ Γ s` for every $s\ge1$. The index condition fails at $s=0$ since the identity must have a representative. [Archive automorphisms and finite-index condition](../../statements_only/statements_only/ZilberPinkConjecture.lean#L207-L213) · [Real classification](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L570-L634) · [Integral group and index](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L651-L741)

Finally, `formsLe` only compares zero sets on frames. It admits the zero function with empty frequency support for every $\delta$. Its membership is unchanged under replacement by a function having the same zero set on the domain. Thus the subset avoiding the zeros of **every** member is empty, even on this uncountable domain. Avoidance for an explicitly countable family of proper rational-coefficient cutouts would require defining and bounding that family. `HeightAtMost` bounds rational frequencies, with no rationality condition on complex form values. The file supplies neither the proposed $1+s\delta$ bound on isolated zeros nor `OptimalBound`, `Special`-locus bounds or the archived Zilber–Pink conjecture. [Zero-set results and empty evasion](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L743-L779) · [Height, cutouts and optimality](../../statements_only/statements_only/ZilberPinkConjecture.lean#L279-L306)

### Sharp Mordell discs and marked evaluation

At genus zero `isDisc_zero_third_clause` uses $1$. `isMarkedDisc_zero_third_clause` uses $c=[1]$ with coefficient 1 and $f=1$. `isMarkedDisc_zero_eval_bound` computes each evaluation norm as 1. Both full predicates reduce to exactly the nonzero scale and universal leading-data clauses. Thus `IsMarkedDisc 0 ↔ IsDisc 0` for every marking. `isDisc_zero_subtype` and `isMarkedDisc_zero_subtype` give positive instances for inclusion and unit scale, while zero scale fails in every genus. Forgetting the evaluations gives `IsMarkedDisc g → IsDisc g` in every genus by membership of the finite sum in the span. [Archive definitions](../../statements_only/statements_only/SharpMordellConjecture.lean#L144-L147) · [Genus-zero equivalences and projection](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L789-L885) · [Inclusion witnesses](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L1010-L1025)

`isMarkedDisc_leading_witness_coefficient` takes a specified $c,f,a_0$. Both $f$ and $a_0$ are monic of order $-k$, $f=\sum c_a\iota a$, and every *other supported* $a$ has strictly greater order. Comparing the $-k$ coefficient forces $c_{a_0}=\mu^k$. No genus or window restriction is needed for this comparison. Under the ultrametric inequality and the bounded total evaluations, `isMarkedDisc_collision_ineq` gives
\[
 v(\mu)^k v(\operatorname{algebraMap}(\chi_i a_0))\le\max(1,v(R_i)),\qquad
 R_i=\sum_{a\ne a_0}c_a\,\operatorname{algebraMap}(\chi_i a).
\]
The separate unit-bound corollary requires $v(R_i)\le1$. The $\mathbb Q$ example above with $a_0=U^2+1/5$ attains $5=\max(1,5)$, so cancellation can defeat an unconditional unit bound. `isMarkedDisc_collision_witness` obtains $c,f$ from the archive for an actual $k$ in the window. Its final universal implication **assumes** isolation of a chosen $a_0$. It makes no assertion that such an $a_0$ exists. [Leading coefficient](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L887-L931) · [Remainder and witness quantifiers](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L933-L1006)

The in-file `IsolationWitnesses` section tests the isolation condition itself on the top Laurent subalgebra over $\mathbb Q$. For $a_0=T^{-1}$ the singleton $[a_0]$ satisfies it. Taking $\tfrac12[2T^{-1}]$ instead puts a distinct term at the same order $-1$ and refutes it. This $k=1$ lies outside the genus-one $[2,4]$ window. A scratch Lean proof also shows this entire top algebra admits no $\mathbb Q$-valued mark. A field homomorphism fixing $\mathbb Q$ would have to identify $T^{-1}$ with its rational image, contradicting their coefficients at $-1$. A separate Lean test used W7-04's one-mark `IsMarkedDisc 1` at $U=1$ and $k=2$. With $a_0=U^2$ and $c=\tfrac12[2U^2]$, the sum is $f=U^2$, monic and bounded, and every marked evaluation is 1. Yet $c_{a_0}=0\ne\mu^2=1$. This tests the missing hypothesis on a genuine marked-disc instance. The elliptic pointed-curve realization remains a further requirement. [In-file isolation tests](../lean_direct/DirectArrow_Wave7_Area_MixedZP_IsDisc.lean#L1029-L1061) · [Positive marked algebra](../lean_direct/Wave7_Genus1_IsDisc_Wieferich_And_CM_Lift.lean#L283-L299)

## Reproducible integrability probe

This is the independently compiled audit module, outside the pinned 352-declaration census. With W7-06 on the same Lean search path, compile this block as `AreaProbe.lean` and replay `AreaProbe` with the pinned `leanchecker -v`. Both exited 0. The UTF-8 source block has SHA-256 `6337fe3252fa64b0254b4113b5fc61f84bd555f975b3ab515dc4978fa35d95a6`. Each printed dependency set contained `propext`, `Classical.choice` and `Quot.sound`.

```lean
import DirectArrow_Wave7_Area_MixedZP_IsDisc
open MeasureTheory Set Filter Asymptotics
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Audit13
open DirectArrowWave7 SzpiroConjectureSharp.Corollaries
private def kernel (a z : ℂ) : ℝ := ‖z-a‖⁻¹

private theorem kernel_local (a : ℂ) : LocallyIntegrable (kernel a) := by
  have h : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨r, _, hr⟩ := hK.isBounded.exists_pos_norm_lt
    exact (integrableOn_inv_norm_ball r).mono_set fun z hz => mem_ball_zero_iff.mpr (hr z hz)
  have hm : Measure.map (Homeomorph.addRight (-a)) (volume : Measure ℂ) = volume :=
    (measurePreserving_add_right volume (-a)).map_eq
  have hk : kernel a = (fun z : ℂ => ‖z‖⁻¹) ∘ Homeomorph.addRight (-a) := by
    funext z
    change ‖z-a‖⁻¹ = ‖z + -a‖⁻¹
    rw [sub_eq_add_neg]
  rw [hk, ← locallyIntegrable_map_homeomorph, hm]
  exact h

private theorem local_factor (x a b c : ℂ) (hb : x ≠ b) (hc : x ≠ c) :
    IntegrableAtFilter (fun z => kernel a z * (kernel b z * kernel c z)) (𝓝 x) volume := by
  let U : Set ℂ := {z | z ≠ b ∧ z ≠ c}
  have hu : IsOpen U := (isOpen_ne (x := b)).inter (isOpen_ne (x := c))
  have hcont : ContinuousOn (fun z => kernel b z * kernel c z) U := by
    apply ContinuousOn.mul
    all_goals
      apply ContinuousOn.inv₀ (by fun_prop)
      intro z hz
      change z ≠ b ∧ z ≠ c at hz
      simp only [ne_eq, norm_eq_zero, sub_eq_zero]
      tauto
  have h := ((kernel_local a).locallyIntegrableOn U).mul_continuousOn hcont hu.isLocallyClosed x ⟨hb,hc⟩
  rwa [hu.nhdsWithin_eq ⟨hb,hc⟩] at h

private theorem triple_integrable (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Integrable (fun z => kernel a z * (kernel b z * kernel c z)) := by
  have hloc : LocallyIntegrable (fun z => kernel a z * (kernel b z * kernel c z)) := by
    intro x
    by_cases hb : x = b
    · subst x
      simpa only [mul_left_comm, mul_comm, mul_assoc] using local_factor b b a c hab.symm hbc
    by_cases hc : x = c
    · subst x
      simpa only [mul_left_comm, mul_comm, mul_assoc] using local_factor c c a b hac.symm hbc.symm
    exact local_factor x a b c hb hc
  have htail : Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])
  apply hloc.integrable_of_isBigO_cocompact _ (htail.integrableAtFilter _)
  apply IsBigO.of_bound 64
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
    (2 * (‖a‖ + ‖b‖ + ‖c‖) + 1)] with z hz
  have h (u : ℂ) (hu : ‖u‖ ≤ ‖a‖ + ‖b‖ + ‖c‖) : kernel u z ≤ 4 / (1+‖z‖) := by
    have hz' := norm_sub_norm_le z u
    have hl : 0 < ‖z-u‖ := by linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
    change (‖z-u‖)⁻¹ ≤ _
    rw [inv_eq_one_div, div_le_div_iff₀ hl (by positivity)]
    linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  have ha := h a (by linarith [norm_nonneg b,norm_nonneg c])
  have hb := h b (by linarith [norm_nonneg a,norm_nonneg c])
  have hc := h c (by linarith [norm_nonneg a,norm_nonneg b])
  have hnn (u : ℂ) : 0 ≤ kernel u z := inv_nonneg.mpr (norm_nonneg _)
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn a) (mul_nonneg (hnn b) (hnn c))),
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖z‖) _)]
  calc
    _ ≤ (4 / (1+‖z‖)) * ((4 / (1+‖z‖)) * (4 / (1+‖z‖))) :=
      mul_le_mul ha (mul_le_mul hb hc (hnn c) (by positivity)) (mul_nonneg (hnn b) (hnn c)) (by positivity)
    _ = _ := by rw [Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring_nf; field_simp; ring

theorem nonsingular_integrable (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    Integrable (fun x : ℂ => ‖twoCubic W x‖⁻¹) := by
  let P := W.twoTorsionPolynomial
  have ha : P.a ≠ 0 := by norm_num [P, WeierstrassCurve.twoTorsionPolynomial]
  obtain ⟨a, b, c, hroots⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).mp
    (IsAlgClosed.splits _)
  have hd : P.discr ≠ 0 := by
    dsimp only [P]
    rw [W.twoTorsionPolynomial_discr]
    exact mul_ne_zero (by norm_num) hΔ
  obtain ⟨hab,hac,hbc⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha hroots).mp hd
  have hpoly := Cubic.eq_prod_three_roots ha hroots
  have heval (x : ℂ) : twoCubic W x = 4 * (x-a) * (x-b) * (x-c) := by
    have hh := congrArg (fun p : Polynomial ℂ => p.eval x) hpoly
    rw [twoCubic_eq_eval_twoTorsionPolynomial]
    simpa [Cubic.map_toPoly, P, WeierstrassCurve.twoTorsionPolynomial] using hh
  have h := (triple_integrable a b c hab hac hbc).const_mul (4 : ℝ)⁻¹
  convert h using 1
  funext x
  simp [heval, kernel, mul_inv_rev, mul_comm, mul_assoc, mul_left_comm]

theorem audited_area (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) (X : ℝ)
    (hX : 0 < X) (h4 : ‖W.c₄‖ ^ 3 ≤ X) (h6 : ‖W.c₆‖ ^ 2 ≤ X) :
    X ^ (-(1 / 6 : ℝ)) < curveArea W :=
  curveArea_gt_elementary_of_integrable W X hX h4 h6 (nonsingular_integrable W hΔ)

theorem audited_height (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    faltingsHeightInt W ≤ (1 / 12 : ℝ) * Real.log
      (max 1 (max (‖(W.c₄ : ℂ)‖ ^ 3) (‖(W.c₆ : ℂ)‖ ^ 2))) := by
  apply faltingsHeightInt_le_elementary_of_integrable
  apply nonsingular_integrable
  rw [WeierstrassCurve.map_Δ]
  change (W.Δ : ℂ) ≠ 0
  exact_mod_cast hΔ

def cm : WeierstrassCurve ℤ := ⟨0,0,0,-2,0⟩
theorem cm_discr : cm.Δ = 512 := by
  norm_num [cm, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem cm_height : faltingsHeightInt cm ≤ 1 / 12 * Real.log 884736 := by
  have h := audited_height cm (by rw [cm_discr]; decide)
  norm_num [cm, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  exact h

def cusp : WeierstrassCurve ℂ := ⟨0,0,0,0,0⟩
theorem cusp_nonintegrable : ¬ Integrable (fun z : ℂ => ‖twoCubic cusp z‖⁻¹) := by
  intro hi
  have h : IntegrableOn (fun z : ℂ => (‖z‖ ^ 3)⁻¹) (Metric.ball 0 1) := by
    apply IntegrableOn.congr_fun ((hi.integrableOn (s := Metric.ball (0 : ℂ) 1)).const_mul (4 : ℝ)) _ Metric.isOpen_ball.measurableSet
    intro z _
    norm_num [twoCubic, cusp, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, norm_mul, norm_pow, mul_inv_rev]
    ring
  rw [integrableOn_fun_norm_addHaar (f := fun t : ℝ => (t ^ 3)⁻¹) (volume : Measure ℂ)] at h
  have hp : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioo 0 1) := by
    apply h.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    rw [Real.rpow_neg hx.1.le, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]
    field_simp [hx.1.ne']
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hp
  norm_num at this

theorem cusp_area : curveArea cusp = 0 := by
  simp [curveArea, integral_undef cusp_nonintegrable]

#print axioms nonsingular_integrable
#print axioms audited_height
#print axioms cm_height
#print axioms cusp_area
end Audit13
end
```

## Wiki receipt

The inbox publisher accepted one entry, `20261210-152417_gate-b-audit-13_wave-7-batch-2_9aaa.md`, with SHA-256 `e5addc517cc60b69430e46ee848ca998f8ced48fbe35636ace3ece5de65848b6`. The command `uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math` exited **0**. It passed all ten attack checks, the arithmetic framework and the B13 SymPy certificate. Wiki validation reported 19 pages, 41 archive inventory rows and zero broken internal links.
