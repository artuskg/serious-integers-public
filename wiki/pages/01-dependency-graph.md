# Dependency graph of the 41 released statements

[lean-direct] **31 irredundant generating SCCs cover all 41 archive files.** Gate B #24 certified R10 (`EffectiveSubspace.Statement → FueterPolyaExplicit.Statement`) in module #78. Gate B #20 had already certified E09-Joint (`AbcInequalityFields.Statement → AbcInequalityRationals.Statement → SzpiroConjectureSharp.Statement`). The two changes are 33 → 32 and 32 → 31 respectively. [R10 theorem](../../attacks/lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1913-L1916) · [Closure and forced sources](../../attacks/wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L272-L310) · [Earlier count](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L116-L136)

## From 33 to 32 generating SCCs

[computed] The nine unary arrows R1–R9 condense the 41 files into 40 strongly connected components (SCCs). The only two-file component is `EffectiveMordell ⇔ MordellPlaneCurves`. Seven arrows between components have six distinct target components. This leaves 34 generators before joint implications. [Graph and edge counts](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L116-L124) · [Nine unary arrows](../../attacks/checks/webui_audit_w4_08_carbon_check.py#L376-L426)

| Topic | Premises and effect on the generator set |
|---|---|
| E08-Joint | [lean-direct] `BombieriLangHeights` and `BombieriLangConjecture` jointly imply `BombieriLangHypersurface`. Removing that target leaves 33 generators. [First hyperedge](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L118-L124) |
| E09-Joint | [lean-direct] The field premise is reachable from `AbcInequalityRelative` by R1. The rational premise is supplied by `AbcInequalityRationals`. Sharp Szpiro was a distinct generator. The new two-premise implication removes it, and R3 then also gives ordinary Szpiro. [Exact compositions](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L72-L80) · [Second hyperedge](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L120-L124) |
| Irredundancy | [computed] Forward closure from the resulting **32** generators reaches **41/41** files. Removing any one of the 32 loses coverage. Thus **33 → 32** counts irredundant generating components of this hypergraph. [Closure and deletion test](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L118-L124) |

[derived] The BMY node and regular-form consequences concern parts of other statements. The Frey height consequence has a semistable exponent-three conclusion. Neither adds a whole-file edge to this graph. [BMY hypotheses](../../attacks/wave-10/carbon_audit_astra_w10_core_and_bmy.md#L84-L89) · [Point-height deduction](../../attacks/wave-10/fable_meet_the_integers_core_definition.md#L215-L217) · [abc and Szpiro](../../wiki/pages/05-abc-szpiro-vojta.md)

## From 32 to 31 generating SCCs

[lean-direct] W11-01 removes `FueterPolyaExplicit` from the source set. `EffectiveSubspace` already generates `EffectiveRidout` through R7 and now also supplies injectivity of $(x,y)\mapsto x^n+3y^n$ at the printed odd-exponent threshold. The kernel scan found 12 literal theorem types realizing ten distinct whole-file implications: R1–R7, R10, E08-Joint and E09-Joint. [Literal arrow](../../attacks/lean_direct/DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit.lean#L1913-L1916) · [The ten implications](../../attacks/wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L272-L296)

| Topic | Unary components | Distinct unary targets | Generators before the two joint edges | Minimum after both | Closure and necessity |
|---|---:|---:|---:|---:|---|
| Recorded graph, including paper R8 and R9 | 40 | 7 | 33 | **31** | [computed] 41/41 reached, 31/31 forced. [Recorded closure](../../attacks/wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L298-L310) |
| Literal kernel arrows | 41 | 8 | 33 | **31** | [computed] 41/41 reached, 31/31 forced. [Kernel-only closure](../../attacks/wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L298-L310) |

[derived] R8 pairs the two Mordell files in the recorded graph. [QUALIFY] [lean-direct] #75 proves the exact reduction to Realization and Comparison. #73 and #74 give clause-level implications, #76 a BMY conjunct, #77 a conditional Frey estimate and #79 an ERH test on a module-local family of splitting fields. Of #73–#79, only #78 adds a whole-file edge. [Partial clauses and R8](../../attacks/wave-11/gateb_lean_audit_w11_m73_m76_fable.md#L181-L310) · [Graph scope](../../attacks/wave-11/gateb_lean_audit_w11_m77_m79_fable.md#L272-L310)

## Clause reductions at Pass v16

[computed] The minimum stays **31 generating SCCs for 41 files** at `42e905a`. Carbon checked 465 two-premise and 4,495 three-premise combinations on the 31-generator baseline. Gate B #28 keeps R9 as a paper arrow with one missing Lean cover. Gate B #29 removes two forms bounds and derives a third inside Sharp Mordell. These are changes to the obligations within a vertex. [Multi-premise census and R9](../../attacks/wave-11/carbon_audit_w11_p07_p12_swarm.md#L57-L79) · [R9 specification](../../attacks/wave-12/gateb_lean_audit_w12_m84_m86_fable.md#L8-L22) · [Consumer deletions and closure](../../attacks/wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md#L247-L261)

[computed] Two proposed edges can be tested at their exact target types. #89 reaches 3/5 Fueter–Pólya clauses from archive premises, with the generic pencil and signed bijection obligations outstanding. #90 reaches every positive rational abc exponent, with an intercept strictly above the prescribed tower. Completing either proposed whole-file rule would reach 30 in its respective closure test. At this v16 cut both awaited independent review. [Audit #30 confirms the 31-generator graph.](../../attacks/wave-15r/gateb_lean_audit_w15r_m89_m91_opus55.md#L534-L552) [Fueter–Pólya rule](../../attacks/wave-12/astra_w12_fueterpolya_4of5_lean.md#L3-L25) · [Rational abc rule](../../attacks/wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L28-L34)

## Clause reductions at Pass v17

[computed] The 12 working Horn rules on the 41 files still have 40 unary classes, ten derived files and **31 irredundant generators**. W13-P15's paper Szpiro consequence points into an already derived file. Omitting R8 preserves 31, while omitting R10 gives 32. Neither the six possible Torsion/Serre/Shafarevich arrows nor the advertised 31-to-30 Fueter–Pólya arrow has been proved. A rational cubic collision, the Serre reduction to quadratic fields and an individual ZP witness each remove only part of an archive obligation. [Exact graph scenarios](../../attacks/wave-13/fable_audit_w13_p09_p16_swarm.md#L27-L41) · [Serre threshold](../../attacks/wave-12/fable_audit_w12_p04_p16_swarm.md#L111-L121) · [ZP witness and Skolem receiver](../../attacks/wave-14/opus_audit_w14_p09_p16_swarm.md#L146-L168) · [Skolem's remaining arrows](../../attacks/wave-14/opus_audit_w14_p09_p16_swarm.md#L195-L202)

## Audit 30 and the 31 generators

[lean-direct] [computed] Opus’s consumer checks and four graph variants retain 31 generating SCCs. #89 leaves `BoundedPencilSections` and the signed polynomial-shear residual as hypotheses. #90 proves all-$\varepsilon$ rational abc at a larger intercept. A textual scan that read three consecutive `Statement` names in #89 as a new arrow omitted its hypotheses. Neither advertised whole-file rule enters the graph. The separate primitive-triple equivalence in v18 is a paper theorem on that family. [Literal types and graph audit, `046f01b`](../../attacks/wave-15r/gateb_lean_audit_w15r_m89_m91_opus55.md#L534-L552) · [Scope of the forms equivalence](../../wiki/pages/10-verified-building-blocks.md#b337-the-three-point-area-bound-and-rational-abc)

## The 41 files at Pass v20

[computed] The twelve documented rules again close all 41 files from 31 necessary generators. This is minimality for this list of rules. [derived] Within Erdős–Szemerédi, `ThreeSets` implies `ManyTerms` at the same ninefold tower height. Within `FourTermEquation` the excluded exponent eight has an infinite family in one number field. BMY gives a conditional weaker rational abc slope. The new calculations therefore supply no additional whole-file arrow in this graph. [Closure and substitution](../../wiki/pages/10-verified-building-blocks.md#b397-the-twelve-implication-rules-and-the-many-term-tower) · [Why the exception is necessary](../../wiki/pages/10-verified-building-blocks.md#b396-why-fourtermequation-excludes-exponent-eight) · [Exact strength of the BMY implication](../../wiki/pages/10-verified-building-blocks.md#b395-node-thickness-and-the-conditional-rational-abc-slope)
