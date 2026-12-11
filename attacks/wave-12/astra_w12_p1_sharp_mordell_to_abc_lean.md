# Sharp Mordell on the marked projective line

**The projective-line construction closes. The literal rational abc implication remains open at its prescribed constant.** From the complete Sharp Mordell statement, Lean proves that for every $\varepsilon>0$ there is a $K>0$ such that $c\le K\,\operatorname{rad}(abc)^{1+\varepsilon}$ for every primitive positive triple $a+b=c$. It proves both forms estimates on every split of the explicit line. For arbitrary genus-zero curves, both routes reduce to one classical classification theorem. [Rational abc](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4326-L4339) · [Explicit Pairs 1 and 6](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4194-L4204) · [Unrestricted implications](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4146-L4170)

## The three-point model

For every field of the archive’s universe, the curve is $\operatorname{Proj} F[X_0,X_1]$. Its structure morphism is proper, smooth of relative dimension one and geometrically integral. Comparing regular differentials on the two reciprocal polynomial charts gives $C.\mathrm{forms}=0$ and hence archive genus zero. [Charts and morphism](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L117-L239) · [Field fibres and curve](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L295-L331) · [Regular forms](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L854-L899)

For positive $a+b=c$, take infinity as the distinguished point and $0,a,c$ as the reduced divisor. Its degree is three. Away from the primes dividing $abc$, the four sections extend disjointly and their union gives the archive’s étale reduction. Consequently $P.\mathrm{conductor}\le\log\operatorname{rad}(abc)$. For a primitive triple **$P.\mathrm{DiscLe}(h)\iff\log c\le h$**, so the disc height is attained at $\log c$. The upper bound covers every allowable polynomial coordinate and every splitting field. [Integral model](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1112-L1151) · [Polynomial, degree and conductor](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1368-L1414) · [Exact disc height](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2581-L2628)

Put $t=1/u$ at infinity. The archive cubic section $(dt)^3/[(1-at)(1-ct)]^2$ has coefficient one there. For every complex embedding of $\mathbb Q$ its mass is

$$
\frac{I}{|abc|^{2/3}},\qquad I=\int_{\mathbb C}|z(z-1)|^{-4/3}\,dA(z),\qquad 0<I<\infty.
$$

The proof identifies the scheme fibres in the counting integral, changes variables by a Möbius transformation and proves convergence at the poles and infinity. The quadratic differential $(du)^2/[u(u-a)(u-c)]$ has a separate exact integral and positivity proof. [Quadratic mass](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1695-L1776) · [Cubic period](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1798-L1878) · [Convergence](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1947-L1965) · [Cubic mass at infinity](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2105-L2120) · [Parameter](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2240) · [Section](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2316-L2363)

## Which genus-zero rows close

| Domain | Kernel-checked result |
| --- | --- |
| Every archive pair on the explicit line | Pair 1 follows from the smaller archive `DiscMordell (fun s => ack 19 (s+5))`. Pair 6 follows from its line-height premise. Both have their literal intercepts and the $4s$ loss. This includes every distinguished rational point, reduced closed divisor, splitting field, choice of split model and positive tensor degree. [Exact statement](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4194-L4204) |
| Every archive genus-zero curve | One geometric premise remains for these routes. A genus-zero smooth proper geometrically integral curve over a number field with a rational point must be isomorphic **over that field** to the displayed line. This also gives the Pair 1 route from the line-height clause. The native route using the larger nested disc intercept and `Least` has the separate base-degree normalization identified in module #88. [Geometric premise and the three arrows](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4146-L4170) · [Native normalization](../lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean#L5087-L5110) |

The equation of the reduced divisor descends from the splitting field by Galois invariance. Translation and inversion move the distinguished point to infinity and center the marks. Pole clearing and the area comparison apply to the archive’s own tensors. [Descent](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L3681-L3748) · [Pointed isomorphism](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L3963-L3978) · [Pole clearing](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2878-L2921) · [Area](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2946-L2985) · [Full split chart](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4101-L4143)

## The quantitative obstruction

For every $s\ge3$, Sharp Mordell implies `NaturalInequalityAt (1/(s+1)) (Real.exp (ack 16 (s+5)))`. The rational archive requires $K_n=\mathrm{tower}\,3\,(12n+90)$. Lean proves $K_n<\exp(\mathrm{ack}\,16\,(s+5))$ whenever $s\ge\max(3,n)$. Applying the specialization at $s=n\ge3$ to the literal target produced a type mismatch at the constant. [Specialization](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1415-L1427) · [Strict comparison](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4306-L4324) · [Rational endpoint](../../statements_only/statements_only/AbcInequalityRationals.lean#L38-L49)

Under Sharp Mordell, the literal target is equivalent to one finite integer test per $n$. Set $U_n=3^{(4(n+1)+1)\,\mathrm{ack}\,16\,(2n+8)}$. Only $K_n<c\le U_n$ needs testing. For each primitive split $a+b=c$ in that interval the test is $c^{n+1}\le K_n^{n+1}\operatorname{rad}(abc)^{n+2}$. A sharper exponent absorbs the known intercept for large triples. The universal assertion that these tests pass remains unproved. [Large triples](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4341-L4382) · [Integer equivalence](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4407-L4462) · [Boolean tests](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L4469-L4493)

**The 41-file graph still has 31 generators.** Recomputing closure with both joint rules and R10 gives 31 with or without the derived R8 edge. Adding the proposed Sharp Mordell → rational abc edge hypothetically gives 30 in both cases. Rational abc is currently a forced generator. [Pinned rules and closure](../checks/carbon_audit_w11_p07_p12_check.py#L1513-L1567) · [Generator list](../wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L298-L307)

## Gate-B reproduction evidence

The input pin is `c0468b74e8d9b8104910eac7bf65b8a9ff6e0ce4`. All 41 archive Lean files matched both the tar and the pinned Git blobs byte for byte. The tar SHA-256 is `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`. The build reused the verified objects for #82, #87 and #88. Lean reported 4.34.1 at `5045d005`, with Mathlib at `d13f23b7`. [Imports](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L1-L5) · *Toolkit* *(private archive)*

| Check | Result |
| --- | --- |
| `lean_4341_toolkit.py compile` | Exit 0, zero warnings and errors, 29.965 s |
| `leanchecker -v` | Exit 0, 11.206 s |
| Stored declarations | All 510 declarations, including 429 theorems, passed `Lean.collectAxioms`. The 95,167-name dependency closure contains zero names ending in `.statement`. Zero `sorryAx` and zero custom axioms were reachable. |
| Positive controls and limits | All three imported archive endpoints exposed `sorryAx`. The full augmented audit ran with 1,600,000 heartbeats. The candidate’s explicit limits range from 700,000 to 1,200,000. |
| Fresh consumers | 20 exact-type checks plus the cubic mass quotient, positivity and finiteness passed against the replayed object. One concrete test used $1+8=9$, yielding disc height $\log 9$ and conductor at most $\log 6$. A separate literal-target control produced the expected type mismatch. |
| SHA-256 | Source `5d65d9e775e06e427dc51c8f6609190211e854d0d0603864851fce6b3ac01dc9`. Object `522248b4c4063c52a9db4b8f396dd2aba34d540a50e496153898b9f08a5d19f1`. |
| Wiki and privacy | The wiki validator accepted the inbox entry, reported zero broken internal links and passed all 13 attack checks. The candidate, report and inbox entry had zero privacy hits. |

With the three verified helper objects in the toolkit work directory’s `lib`, reproduce the standard check with

```sh
python3 tools/lean_4341_toolkit.py --work-dir "$W12_CACHE" compile \
  attacks/lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean \
  --out-dir "$W12_CHECK" --timeout 720
```

For the strict audit, set the command’s `maxHeartbeats` in the generated `AxiomAudit.lean` to 1600000 and reject every name in `seen` ending in `.statement`. The three standard axioms admitted by the audit are `propext`, `Classical.choice` and `Quot.sound`. *Audit source* *(private archive)*
