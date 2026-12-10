# Dependency graph of the 41 released statements

[lean-direct] **E09-Joint is unconditionally closed.** Astra’s module #70, `DirectArrow_E09Joint_Complete.lean`, proves `AbcInequalityFields.Statement → AbcInequalityRationals.Statement → SzpiroConjectureSharp.Statement`. Carbon gave the exact archive implication an unqualified **PASS** in independent Gate B #20. [computed] Its 1,297 physical lines contain 212 stored declarations, including 174 theorems. [Archive exports](../../attacks/lean_direct/DirectArrow_E09Joint_Complete.lean#L1258-L1277) · [Replay, axiom scan and fresh consumer](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L45-L82)

## From 33 to 32 generating SCCs

[computed] The nine unary arrows R1–R9 condense the 41 files into 40 strongly connected components (SCCs). The only two-file component is `EffectiveMordell ⇔ MordellPlaneCurves`. Seven arrows between components have six distinct target components. This leaves 34 generators before joint implications. [Graph and edge counts](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L116-L124) · [Nine unary arrows](../../attacks/checks/webui_audit_w4_08_carbon_check.py#L376-L426)

| Topic | Premises and effect on the generator set |
|---|---|
| E08-Joint | [lean-direct] `BombieriLangHeights` and `BombieriLangConjecture` jointly imply `BombieriLangHypersurface`. Removing that target leaves 33 generators. [First hyperedge](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L118-L124) |
| E09-Joint | [lean-direct] The field premise is reachable from `AbcInequalityRelative` by R1. The rational premise is supplied by `AbcInequalityRationals`. Sharp Szpiro was a distinct generator. The new two-premise implication removes it, and R3 then also gives ordinary Szpiro. [Exact compositions](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L72-L80) · [Second hyperedge](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L120-L124) |
| Irredundancy | [computed] Forward closure from the resulting **32** generators reaches **41/41** files. Removing any one of the 32 loses coverage. Thus **33 → 32** counts irredundant generating components of this hypergraph. [Closure and deletion test](../../attacks/wave-10/gateb_lean_audit_w10_e09joint_carbon.md#L118-L124) |

[derived] The BMY node and regular-form consequences concern parts of other statements. The Frey height consequence has a semistable exponent-three conclusion. Neither adds a whole-file edge to this graph. [BMY hypotheses](../../attacks/wave-10/carbon_audit_astra_w10_core_and_bmy.md#L84-L89) · [Point-height deduction](../../attacks/wave-10/fable_meet_the_integers_core_definition.md#L215-L217) · [abc and Szpiro](../../wiki/pages/05-abc-szpiro-vojta.md)
