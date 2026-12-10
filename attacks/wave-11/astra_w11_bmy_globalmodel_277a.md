# A kernel-verified stable model of 277.a.277.1

At repository pin `1b305cfed3261bb13c741de4cc7f547cf967d422`, `Wave11BMY277.globalModel277` proves `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel` with no hypotheses. Its witnesses are `curve277`, `arithmeticModel`, `f277` and `genericIncl`. The genus is exactly two. Tensor degree one works at every arithmetic point against every generator quantified by `IsStable`. [Witness and stability](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2753-L2826) · [Archive existential](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L300-L301)

## The curve and its integral model

The calculation uses the integral equation verified in Wave 10. Put $h(t)=(t+1)(t^2+1)$. The charts are $y^2+h(x)y+x^2+x=0$ and $v^2+h(u)v+u^4+u^5=0$. On the overlap $u=x^{-1}$ and $v=x^{-3}y$. Each chart algebra is free of rank two over its affine-line coordinate ring. The two open immersions from the localized spectrum give a pushout in Mathlib’s category of schemes. Its structure morphism has target $\operatorname{Spec}(\mathcal O_\mathbb Q)$. The generic fibre is its pullback to $\operatorname{Spec}\mathbb Q$, and the projection back to the arithmetic model is an `IsPreimmersion`. [Equations and rank](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L23-L93) · [Pushout and projection](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L175-L284) · [Generic inclusion](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1127-L1142) · [Wave 10 equation](../wave-10/astra_w10_bmy_globalmodel_and_arrows.md#L5-L11)

## Archive fields

Every row below is proved for the same scheme, morphism and generic inclusion. [Archive definitions](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L135-L160)

| Requirement | Kernel-verified result |
|---|---|
| `SmoothCurve ℚ` | The generic fibre is smooth of relative dimension one, proper and geometrically integral. The two Jacobian opens give rational smoothness. In every field fibre the integral charts meet at the point represented by $x=-1,y=0$. [Geometric integrality](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L691-L742) · [Smoothness](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L771-L825) · [Curve structure](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1127-L1136) |
| `IsModel.fibre` | `generic_square` is the required `IsPullback` square with the canonical map from the ring of integers to the rationals. [Generic square](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L275-L284) |
| `IsModel.proper` | `arithmetic_proper` uses the valuative criterion. Either the coordinate or its inverse extends across the valuation ring. The monic quadratic then extends the second coordinate, and the Laurent transition gives uniqueness across different charts. [Existence](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L930-L971) · [Uniqueness and properness](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L992-L1061) |
| `IsModel.flat` | `modelFlat` descends flatness of the two chart morphisms through their open cover. [Flatness](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L247-L262) |
| `IsModel.reduced` | `geometric_reduced` checks the affine opens after field base change. Eisenstein at the coordinate plus one proves that both coordinate algebras are domains in every characteristic, including 2 and 277. [Primality](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L305-L330) · [Base change and reducedness](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L343-L396) |
| `IsModel.nodes` | `archive_nodes` gives a containing affine open and a literal `IsChart` at every arithmetic point. The same derivation on its section ring satisfies both `IsDualising` and `IsNodal`. [Presentation and derivation](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L553-L614) · [Chart neighbourhoods](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L641-L665) |
| `IsModel` as a whole | `isModel277` supplies all five fields together. [Complete term](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1143-L1149) |
| `C.genus = 2` | The archive defines genus by the rank of its intersection of regular differential spaces over all stalks. The basis here is $\vartheta=dx/(2y+h(x))$ and $x\vartheta$. Laurent matching gives exactly the finite-chart coefficients $a+cx$ and the infinity-chart coefficients $-c-au$. [Stalk criterion](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1470-L1504) · [Matching](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1362-L1390) · [Rank calculation](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1905-L1955) |
| `IsStable` model conjunct | `isStable277` uses the proved `isModel277`. [Stable model](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2820-L2826) |
| `IsStable` positive degree and neighbourhood | At each point `degree_one277` chooses $n=1$, a containing affine chart $W$, and the degree-one tensor of its canonical form. [Choices](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2753-L2765) |
| `IsStable` arbitrary generator, coefficient and basic open | For every allowed $(U,h,\theta)$ the proof produces $a\in\Gamma(U)$, proves $\omega=\operatorname{restrict}(a)\,\operatorname{power}(\theta)$ and proves the equality of opens $U\cap W=D(a)$ on the actual arithmetic scheme. [Coefficient and basic open](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2763-L2818) |

## Why the universal generator test holds

Both displayed forms satisfy `IsGenerator` on their full integral charts. On the overlap $\vartheta_\infty=-x\vartheta$. Thus the displayed coefficients for a chosen chart are $1$ on itself and the negative chart coordinate on the opposite chart. Their basic opens are respectively the full chart and the common Laurent open. [Integral generators](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2061-L2109) · [Form transition](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L1879-L1891) · [Displayed basic opens](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2153-L2174)

An arbitrary archive generator may use a different base open, different algebra generators and a different number of relations. At a common point $z$, both Jacobian row matrices present $\Omega_{\mathcal O_z/\mathbb Z}$. The base open is formally unramified over $\mathbb Z$. Choose a differential with nonzero image in the function field, and adjoin a row representing it to each matrix. The resulting square matrices present the same quotient module. Their determinants divide one another, so they differ by a unit in the local domain. The archive Jacobian formula identifies these determinants as coefficients of the same nonzero generic differential. Cancelling the nonzero determinant in the function field gives the ratio of frames at $z$. [Determinants and quotients](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2229-L2336) · [Localized presentations](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2453-L2471) · [Base open](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2525-L2538) · [Frame comparison](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2630-L2706)

The ratio and its inverse are regular at every point of the intersection, hence glue to inverse sections. Multiplying the displayed coefficients by these units gives compatible sections for the arbitrary generator. Sheaf gluing supplies its coefficient on $U$. Restricting its basic open to both charts proves $U\cap W=D(a)$. [Regular sections from stalks](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2541-L2567) · [Unit on the intersection](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2708-L2735) · [Sheaf gluing](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean#L2774-L2818)

## Scope of the archive statement

`IsModel.nodes` uses an affine presentation and formal unramifiedness of the quotient by the derivation image. The archive puts the geometric étale normal-form comparison in the separate proposition `FibreIdentities`. Likewise, `IsStable` explicitly tests every generator by its coefficient and its basic open. The proof verifies that universal clause and exhibits generators on a cover. This establishes the `GlobalModel` conjunct. The archive’s local-model infima $\nu,\tau$ and the determinant-degree difference $\kappa$ have separate definitions and require additional computations. [Chart predicates](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L105-L112) · [Stability](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L146-L160) · [Local infima](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L241-L250) · [Fibre comparison and determinant term](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L274-L285) · [Full conjunction](../../statements_only/statements_only/BogomolovMiyaokaYau.lean#L320-L329)

A search of all tracked Lean sources at the pin finds one explicit use of `GlobalModel` outside the archive. Wave 10’s `globalModel_curve_witnesses` takes it as a hypothesis, and the Wave 10 report records the construction as open. The new term is the first explicit closed witness identified in this corpus. [Wave 10 proof](../lean_direct/Wave10_BMY_GlobalModel_And_CrossFileAudit.lean#L424-L437) · [Wave 10 status](../wave-10/astra_w10_bmy_globalmodel_and_arrows.md#L3-L11) · [Carbon audit](../wave-10/carbon_audit_astra_w10_core_and_bmy.md#L84-L97)

## Verification and custody

Lean `4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`, with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The module imports only `Mathlib` and `BogomolovMiyaokaYau`. A fresh build from the pinned archive source reproduced the imported `.olean` byte-for-byte. Every explicit heartbeat limit in the candidate is positive, with values 350,000, 400,000 and 1,600,000. All 41 archive source files and the named Wave 10 and verification inputs listed below were compared byte-for-byte to the requested Git pin. [Candidate](../lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean) · *Pinned toolkit* *(private archive)*

| Check | Result |
|---|---|
| Candidate compile, `--timeout 180` | Exit 0 in 101.591s, 0 errors, 0 warnings |
| `leanchecker -v Wave11_BMY_GlobalModel_277a_Complete` | Exit 0 in 11.965s |
| Stored-declaration axiom and transitive dependency audit | Exit 0 in 12.572s for 403 stored declarations, including 310 theorem declarations |
| Candidate axiom results | 0 declarations using `sorryAx`, 0 custom axioms and 0 dependencies on `BogomolovMiyaokaYau.statement` |
| Positive archive control | 1/1 detected `sorryAx` in `BogomolovMiyaokaYau.statement` |
| Typed consumers | 4/4 passed for the literal `GlobalModel`, `IsStable`, `IsModel` and genus equality |
| Axioms of `globalModel277` | `propext`, `Classical.choice` and `Quot.sound` |
| Wiki | Offline `--math` exited 0 in the pinned view, with 13 attack checks, 20 pages, 41 Lean inventory rows, 86 ledger/archive pairs, 13 pending entries and 0 broken links |

The isolated wiki view uses the requested Git tree and the new contribution. Six existing, untracked transcripts were made available read-only for pre-existing links and tests. Three of these are inputs whose SHA-256 values the pinned Wave 5 checker verifies. [Validator](../../wiki/tools/validate_wiki.py#L165-L185) · [Wave 5 fixture hashes](../checks/webui_audit_w5_05_07_08_carbon_check.py#L33-L50)

Reproduce the proof, replay, dependency scan and four consumer checks with the pinned toolkit.

```sh
python3 tools/lean_4341_toolkit.py compile \
  attacks/lean_direct/Wave11_BMY_GlobalModel_277a_Complete.lean --timeout 180 \
  --expect-theorem 'Wave11BMY277.globalModel277 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel' \
  --expect-theorem 'Wave11BMY277.isStable277 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable Wave11BMY277.curve277 Wave11BMY277.f277 Wave11BMY277.genericIncl' \
  --expect-theorem 'Wave11BMY277.isModel277 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel Wave11BMY277.curve277 Wave11BMY277.f277 Wave11BMY277.genericIncl' \
  --expect-theorem 'Wave11BMY277.genus277 : Wave11BMY277.curve277.genus = 2'
uv run --offline --with sympy python3 wiki/tools/validate_wiki.py --math
```

### SHA-256

| Object | SHA-256 |
|---|---|
| Wave 11 Lean source, 2,829 lines | `ff5a2c724e3bba4ae326456a6a6df297f3343da0dd152b1ec341e07672e0db28` |
| Replayed Wave 11 `.olean` | `e421454be125f6edcfcee7c63a22e4e216a5dfe25c436bc32d68cb7721d97818` |
| Unmodified BMY archive source | `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70` |
| Rebuilt BMY archive `.olean` | `fff087daa6603644c2ef05c9470a55a85fe5a4078ba362c78d7e7629f60c0541` |
| Kernel replay log | `360aa0a0bdeacd1c6d75200ee8ee5277b9144e87b339836724cd458497421c70` |
| Stored-declaration audit log | `664fe21fa9359ce685ded527f6e0ef5fe45e60ebeccef5b81aa3d2bf73f3eab3` |
| Wave 10 Lean source | `e89f02e20065a0b42a30bb8c8d61f497c26104c5f56cb6d4fe533f7fb374714e` |
| Wave 10 model report | `31945fb9eb48ba1bd82502b56e3ab42da207ca91b36c7717136f07965478b532` |
| Wave 10 Carbon audit | `774e708cb8ea3363faa400486b2755bfa434cf4cb4144442f2ae65eefd6d8337` |
| Verification toolkit | `ae19818b64fe91a69297708db2cb2073e14c59458e957aeb350b76271a923cc9` |
| Wiki validator | `dd5e327602abb10b5c67e68b3df8e89d1903b6ffa05b11657c19efd80d42011c` |
| Wiki inbox entry | `9937a78500fc3ad62f095c7526203f0222c74722cffc02667ee71b611fd35762` |
