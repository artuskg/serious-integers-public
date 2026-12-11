# Wave 16 Lane A · One local cone and a four-marked counterexample

**[lean-direct]** One valuation-ring construction gives the four archive tests on their intended inputs. On the marked projective line `(∞; 0, 1, 9)`, every expansion at infinity satisfies every positive-degree holomorphic bound, while the exact disc threshold is `Real.log 9`. The final module contains both results and the consumer checks their public types. [Lean module](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean) · [Importing consumer](Wave16_LaneA_Consumer.lean)

## Theorem inventory

All 34 public theorems are in `Wave16.LaneA` or the indicated subnamespace. For a witness type $W$, the single operation `dlogCone O frame` consists of the elements $c\,\mathrm{frame}(u)$ with $u\in W$ and $c\in O$. The coefficient may vanish. [Definition](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L25)

| Archive test | Exact witness and theorem |
|---|---|
| `MilnorWood.IsIntegralForm` | `integral_iff` converts the original valuation inequality into divisibility by one Laurent logarithmic power. The witness lies in the subfield closure of the given algebra. This includes a zero generator. [Archive](../../statements_only/statements_only/SharpMordellConjecture.lean#L91) · [Proof](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L29) |
| `SmoothCurve.IsLogarithmic` | `logarithmic_iff` uses one element of the entire field and the archive tensor power. Both Sharp Mordell equivalences keep every extending valuation subring. [Archive](../../statements_only/statements_only/SharpMordellConjecture.lean#L413) · [Proof](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L45) |
| `DivisorialModels.IsDivisorialForm` | `divisorial_iff` retains the chart, divisorial condition, twist, nonzero logarithmic Jacobian and the conditional unit test on the tuple. The archive's nonzero chart coordinates justify clearing the quotient. [Archive](../../statements_only/statements_only/BombieriLangHeights.lean#L156) · [Proof](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L68) |
| `Neron.RegularOn` | `regularOn_iff_sum_cone` covers every exterior degree. `regularOn_iff_unitCone_of_spanning` collapses the sum on a singly generated space. `differential_basis`, `topForm_finrank` and `regularOn_iff_unitWitness` derive the single unit-witness wedge from a finite transcendence basis in characteristic zero. [Archive](../../statements_only/statements_only/HeightConjecture.lean#L153) · [Proofs](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L120) |
| `Neron.smoothMultipliers` | `smoothMultipliers_iff_sum_cone` matches the unrestricted set-membership signature. `smoothMultipliers_iff` and `smoothMultipliers_topFormModel` give one unit-witness wedge per smooth place on top forms. `compositum_basis` and `smoothMultipliers_formIn` prove this for the actual base-changed form, coefficient ring and compositum in the height bound. [Archive bound](../../statements_only/statements_only/HeightConjecture.lean#L279) · [Proofs](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L246) |

For a nonunit $a\in O$, the unit $1+a$ has the same differential. Moving the units through the exterior product converts each original summand into an integral multiple of a unit-witness wedge. On the top-form line the valuation compares any two coefficients. The larger multiplicative value yields a summand that absorbs the other by an integral multiple. The proof includes the empty sum and degree zero and uses valuation rings of arbitrary rank. The unrestricted archive definition of `RegularOn` itself assumes no relation between exterior degree and transcendence degree. [Unit replacement](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L94) · [Absorption](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L148) · [Wave 15R unit-witness argument](../wave-15r/opus_audit_w15r_01_05_p0_reset.md#L126) · [Original specification](../wave-15r/w15r_6pro_preflight_astra.md#L13)

| Obstruction | Verified result |
|---|---|
| Addition | `Plane.sum_ne_pure` and `Plane.logarithmic_not_additive` work on the fraction field of the polynomial ring in two variables over ℚ. Two coordinate functionals give diagonal entries 1 and off-diagonal entry 0 for the sum of the coordinate logarithmic squares. No scalar pure square has those three entries. Each summand passes the archive test, and the top valuation ring extends the trivial base absolute value and rejects their sum. [Proof](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L351) |
| Witness domain | `RationalLine.atZero_eq_X_adic`, `dtOverT_separates` and `dtOverT_archive` use the same $dt/t$ at the origin of ℚ(t). The field-unit cone accepts it. The valuation-unit cone and the degree-one `RegularOn` test reject it. The logarithmic tensor is accepted at every base absolute value. [Proof](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L412) |
| Graded ideals | `wildOrder_le_iff`, `wild_jump`, `wild_not_linear` and `wild_strict_ideal_power` prove the exponents 1 and 7, rule out every integral slope $k$, and prove strict inclusion of the eighth ideal power for every nonzero nonunit in a domain. The consumer specializes to `(256) < (128)` in ℤ. [Proof](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L501) |
| Archive valuation inequality | `local_integral_iff_wildOrder` and `integral_requires_wildOrder` derive the ceiling from a normalized, attained local logarithmic bound. `GradedChart.dlog_bound`, `local_test` and `archive_endpoints` exhibit the calculation in ℚ((X)) with scale $X^8$ and reference coefficient $X^{-8}$. All smaller exponents are excluded by one extending place. The global predicate attains 1 in degree 1 and 7 in degree 8. This chart realizes the slope by the stated normalization. Identifying the slope of a particular dyadic elliptic curve requires its own valuation computation. [Local theorem](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L532) · [Global endpoints](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L649) |
| Holomorphic forms and discs | `InfinityChart.isPluriform_iff_zero` and `InfinityChart.formsLe` treat ℚ[X⁻¹]. In `MarkedLine`, `regularOff_le_polynomials`, `isPluriform_zero` and `formsLe_expansion` extend vanishing to every archive expansion at infinity. `four_marked_line` exhibits a pair and an expansion and gives the exact disc cut at log 9. `holomorphic_forms_do_not_imply_disc` refutes the uniform implication over archive pairs with all expansions and all positive degrees in its premise. [Chart](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L722) · [Marked pair](../lean_direct/Wave16_LaneA_SinglePrimitive_DlogCone_And_FormsRefutation.lean#L880) |

The archive declares `MilnorWood.FormsLe m A h` and `SmoothCurve.Pair.DiscLe P h`. The global theorem supplies the native algebra `MilnorWood.regularOff j` at each `IsExpansion P.x j`. The valuation criterion places its functions in the polynomial coordinate ring. A positive-degree section there has negative order whenever it is nonzero, contradicting the support condition in `IsPluriform`. The disc computation uses the verified Wave 12 pair `triplePair 1 9`. [Forms](../../statements_only/statements_only/SharpMordellConjecture.lean#L99) · [Discs](../../statements_only/statements_only/SharpMordellConjecture.lean#L638) · [Wave 12 exact height](../lean_direct/DirectArrow_W12_SharpMordell_To_AbcRationals_And_P1.lean#L2596)

## Verification and custody

Lean 4.34.1 reported commit `5045d0056413266e57c625dcd7c365b10e377c52`. The Mathlib checkout and closure manifest agreed on `d13f23b723b8a846827a245b89c10fc7d3f11612`. The four imported archive sources matched both the original TAR and Git revision `820c2c502b6e5368e60166093b68e5e91cb7175e` byte for byte. The module imports the three requested archives directly. Its fourth direct import is the verified Wave 12 projective-line construction, whose dependency closure also imports `AbcInequalityRationals`. All four prior Wave 11/12 helper sources and objects matched their saved verification receipts.

| Final check | Wall seconds | Result |
|---|---:|---|
| Toolkit `init-statements` for the three direct archive imports, two jobs | 32.40 | Sharp Mordell 28.53, Bombieri–Lang 27.51, Height 4.88 |
| Toolkit `init-statements` for the transitive Abc archive | 4.98 | Abc 4.97 |
| Toolkit `compile` | 12.280 | Exit 0, 0 warnings, 0 errors |
| `leanchecker -v` on the compiled module | 4.968 | Exit 0, named module replayed |
| Toolkit stored-declaration audit | 9.399 | 150/150 declarations, including 127 theorem constants |
| Fresh importing consumer, warnings treated as errors | 4.382 | Exit 0, 20 type checks, 0 warnings, 0 errors |
| Independent transitive name and term scan | 14.865 | 150 roots, 82,299 distinct constants, 0 terminal `.statement` names, 0 `sorryAx` |

The axiom union was `propext`, `Classical.choice`, `Quot.sound`, with **0 custom axioms**. All four original lowercase archive proofs triggered the `sorryAx` positive control in both audits. The module and consumer use 800,000 heartbeats per declaration. Both audit drivers use 8,000,000. The toolkit ran with its audit limit replaced in memory before `compile`. A byte comparison verified that the heartbeat numeral was the only change to the generated audit driver. *Toolkit audit and term walk* *(private archive)*

| Input or product | SHA-256 |
|---|---|
| Lean source, 43,969 bytes | `0c5579ac0c6a708df2a74db822306e4a480d13ec12f21455941df4739f2e2163` |
| Replayed object | `3bed0a5ee857c5bac08ebd2f20c0919f4921f1201cf64bf3eb3952d6549fc12a` |
| Fresh consumer, 7,197 bytes | `afb740eef34f1f72622b026e3638554074aca8186695b51b9076955ecb039660` |
| Finite toolkit audit driver | `73507036c3943eef2a2bb70416568a48e67cd24c827d5ef5f0e70032d64f6fbb` |
| Independent scan driver | `cc9efc13baff3883de88a059c2a6fc318e58d2c071714631d70776e26459571d` |
| Unmodified toolkit | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Original TAR | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `SharpMordellConjecture` source | `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283` |
| `BombieriLangHeights` source | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| `HeightConjecture` source | `0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1` |
| `AbcInequalityRationals` source | `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af` |
| Wave 12 projective-line source | `5d65d9e775e06e427dc51c8f6609190211e854d0d0603864851fce6b3ac01dc9` |
| Wave 12 projective-line object | `522248b4c4063c52a9db4b8f396dd2aba34d540a50e496153898b9f08a5d19f1` |

The submission tool accepted one `astra-w16-lane-a` inbox entry. Offline wiki validation with `--math` exited 0 in 15.899 s and reported 13 attack checks, 41 Lean inventory rows and 0 broken internal links. The requested privacy scan returned 0 hits across the module, consumer, report and submitted entry.
