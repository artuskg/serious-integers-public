# Cross-Family Gate-B Lean `4.34.1` Audit #7: `R6` (`ArtinHolomorphy → DedekindConjecture`) and `E08-Joint` (`BombieriLangHeights ∧ BombieriLangConjecture → BombieriLangHypersurface`)

**Both `R6` and `E08-Joint` PASS Gate-B verification and qualify for `[lean-direct]` at pinned commit `ee5d076` (`ee5d076679966c39a0e942ae2dcc69b816515306`).** Across all three compiled modules (`DirectArrow_Artin_Dedekind`, `DirectArrow_BombieriLang_Hyperedge_v2`, and `DirectArrow_BombieriLang_Hyperedge_Complete`), unchanged Lean `4.34.1` compilation exited `0` with `0` errors, independent kernel replay via `leanchecker -v` exited `0` on every `.olean`, and an exhaustive `Lean.collectAxioms` + transitive `ConstantInfo.getUsedConstantsAsSet` scan across all **409** stored declarations (`165` authored theorems, `177` generated theorem constants, `64` definitions, `3` inductive/constructor/recursor constants) found **`0` `sorryAx`, `0` custom axioms, and `0` dependencies on archived `*.statement` placeholders**, while all **5** archived `*.statement` positive controls and **5** contaminated scratch positive controls reported `sorryAx`. [Specification protocol](../../tools/spec_integrity_checklist.md#L20-L40) · [R6 Turn-2 lock](web_ui_prompts/prompt_w5_01_turn2_offline_lean.md#L22-L26) · [E08-Joint lock](web_ui_prompts/prompt_w5_04_6pro_bombieri_hyperedge_direct_lean.md#L14-L26)

| Target | Audited module(s) | Gate-B verdict | `[lean-direct]` eligibility & exact scope |
| --- | --- | --- | --- |
| **`R6`** | [DirectArrow_Artin_Dedekind.lean](../lean_direct/DirectArrow_Artin_Dedekind.lean) (`1,217` lines) | **PASS** | **Eligible (`[lean-direct]`).** Proves `ArtinHolomorphy.Statement → DedekindConjecture.Quotient`, `ArtinHolomorphy.Statement → DedekindConjecture.Compositum` (for arbitrary non-normal subfields $K, M \subset \overline{\mathbb{Q}}$ without $K \cap M = \mathbb{Q}$), and `ArtinHolomorphy.Statement → DedekindConjecture.Statement`, covering all finite places including wildly ramified primes. |
| **`E08-Joint`** (`B72`) | [DirectArrow_BombieriLang_Hyperedge_Complete.lean](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean) (`939` lines) + local import [DirectArrow_BombieriLang_Hyperedge_v2.lean](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean) (`855` lines) | **PASS** | **Eligible (`[lean-direct]`) as a two-file DAG (`v2` → `Complete`).** Proves all 5 locked W5-04 signatures: unconditional `SizedDataExist`, `BombieriLangHeights.Statement → GeneralOver (ack 19 (· + 6))`, `GeneralOver (ack 19 (· + 6)) → OneHypersurfaceOver (ack 19 (· + 6))`, `BombieriLangConjecture.Statement → BombieriLangHypersurface.WithForms`, and the curried two-source hyperedge `BombieriLangHeights.Statement → BombieriLangConjecture.Statement → BombieriLangHypersurface.Statement`. |
| Audit-brief shorthand single-source strings | `BombieriLangHeights.Statement → BombieriLangConjecture.Statement` and `BombieriLangConjecture.Statement → BombieriLangHypersurface.Statement` | **Clarification (not target signatures)** | Neither single-source full-file implication is proved or claimed in `E08-Joint`. `BombieriLangHeights.Statement` and `BombieriLangConjecture.Statement` are the **two joint premises** of the curried hyperedge `bombieriLang_joint_implies_hypersurface` (`Heights` supplies `FromEquations` at row 19 with shift $g+6$; `Conjecture` supplies `WithForms` at row 17 with shift $g+5$). |

---

## 1. Frozen Inputs, Pinned Compilation & `leanchecker -v` Kernel Replay

### 1.1 Toolchain, Dependency & Source SHA-256 Verification

Pre-audit and post-audit SHA-256 digests matched byte-for-byte across all target files and all five unmodified `statements_only` modules at commit `ee5d076679966c39a0e942ae2dcc69b816515306`.

- **Pinned Lean toolchain:** `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`
  - `lean` binary SHA-256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`
  - `leanchecker` binary SHA-256: `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35`
- **Pinned Mathlib:** `v4.34.1` (`commit d13f23b723b8a846827a245b89c10fc7d3f11612`)
  - `Mathlib.olean` SHA-256: `14aeb8d4c69f45d6d9a29adf04bb5fa23de9a50e1ca7afe3e26316abc69146fe`

| Unmodified archive module | Lines | Source SHA-256 (verified in `.sha256` stamp & working tree) | Precompiled `.olean` SHA-256 |
| --- | ---: | --- | --- |
| [ArtinHolomorphy.lean](../../statements_only/statements_only/ArtinHolomorphy.lean) | 62 | `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84` | `ccfe5073403cac155df53a91c29b936e92efb90655536eb012812bd384ccb1cf` |
| [DedekindConjecture.lean](../../statements_only/statements_only/DedekindConjecture.lean) | 26 | `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4` | `d741c444597d86d9933b7f0e8cea9e677e892e78e4bc6bf0d467726ed5605f88` |
| [BombieriLangHeights.lean](../../statements_only/statements_only/BombieriLangHeights.lean) | 428 | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` | `4c9ca16123cb907b67f0fd17e5afffc75226be051ba7c29ce1122240222951d0` |
| [BombieriLangConjecture.lean](../../statements_only/statements_only/BombieriLangConjecture.lean) | 228 | `9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be` | `03c1820bfdae3820475118663a5a006d69d01375a7e09381cb81a82fd5ddda35` |
| [BombieriLangHypersurface.lean](../../statements_only/statements_only/BombieriLangHypersurface.lean) | 194 | `656d1e474e1d75ad4d2750290beeb145f9e67e87819948add4e20e280a4d5e2b` | `7383f485b5e8870f26444bbc2a1d83db98da8f6e1e3229f1e42459ee7e9d3c0a` |

| Audited module | Lines | Source SHA-256 (before & after audit) | Compiled `.olean` SHA-256 |
| --- | ---: | --- | --- |
| [DirectArrow_Artin_Dedekind.lean](../lean_direct/DirectArrow_Artin_Dedekind.lean) | 1,217 | `8458c1db2e72583ec53911354d90124f7e74eb9f9d99687ad0e95942605efa70` | `945076b2b9960074291b69fec45cbca53c3501d429f4c8451a1d64a111887b73` |
| [DirectArrow_BombieriLang_Hyperedge_v2.lean](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean) | 855 | `b2021180ab638ff502c8c989e403ddbfa4607fb1b37ec537135eb1858dd436f8` | `d206b24e43a0d3f3ea336c733f722c01c1f0f797fa2c88ff89bb97e44f6de52f` |
| [DirectArrow_BombieriLang_Hyperedge_Complete.lean](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean) | 939 | `d11e52691a00199d1bcd5808dc31f4ce50ada1f8fcad0b728deab6ced9a95208` | `370d913c498be18263c6fa04d4c358f110addc8a89e761edb1798c594c021257` |

### 1.2 Compilation & Kernel Replay Metrics

**Build-graph note on `E08-Joint`:** Line 4 of [DirectArrow_BombieriLang_Hyperedge_Complete.lean](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L1-L4) contains `import DirectArrow_BombieriLang_Hyperedge_v2`. Consequently, `E08-Joint` is a two-module DAG (`DirectArrow_BombieriLang_Hyperedge_v2` → `DirectArrow_BombieriLang_Hyperedge_Complete`): `DirectArrow_BombieriLang_Hyperedge_v2.lean` must be compiled first into a shared `--out-dir` via *lean_4341_toolkit.py* *(private archive)* so that `build_lib` exposes `DirectArrow_BombieriLang_Hyperedge_v2.olean` on `LEAN_PATH` when compiling `DirectArrow_BombieriLang_Hyperedge_Complete.lean`. Both modules were compiled unchanged, replayed through `leanchecker -v`, and audited across 100% of stored declarations.

| Module | Toolkit exit | Compile exit | Errors | Warnings | Compile time (s) | Toolkit `#print axioms` (thms / exit / s) | `leanchecker -v` (`rc` / time / stdout / stderr) |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `DirectArrow_Artin_Dedekind` | `0` | `0` | `0` | `0` | `8.490` | `46` / `0` / `3.681` | **`0`** / `24.588s` / `replaying DirectArrow_Artin_Dedekind` / `""` |
| `DirectArrow_BombieriLang_Hyperedge_v2` | `0` | `0` | `0` | `6` | `5.739` | `68` / `0` / `3.551` | **`0`** / `4.701s` / `replaying DirectArrow_BombieriLang_Hyperedge_v2` / `""` |
| `DirectArrow_BombieriLang_Hyperedge_Complete` | `0` | `0` | `0` | `0` | `20.828` | `50` / `0` / `3.849` | **`0`** / `4.884s` / `replaying DirectArrow_BombieriLang_Hyperedge_Complete` / `""` |

- **Inspection of the 6 warnings in `DirectArrow_BombieriLang_Hyperedge_v2.lean`:** All 6 warnings are benign Mathlib tactic-style linter diagnostics (`linter.unreachableTactic` and `linter.unusedTactic` on trailing `<;> ring` after `field_simp` closes the goal at [L522](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L522) and [L697](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L697); `linter.unusedSimpArgs` on `mul_assoc` at [L685](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L685); and `linter.unnecessarySimpa` at [L694](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L694)). Zero `declaration uses 'sorry'` warnings appear anywhere. Both primary target files (`DirectArrow_Artin_Dedekind.lean` and `DirectArrow_BombieriLang_Hyperedge_Complete.lean`) compile with **`0` warnings**.

---

## 2. Full Stored-Declaration `Lean.collectAxioms` Audit & Positive Controls

An independent Lean metaprogramming probe (`/tmp/gateb_audit7_probes/FullEnvAxiomAudit.lean`, SHA-256 `2f395d4cf6ad764f03e1de0b5f142084e32359473998a46e3ae5b9aca14a8d8d`) loaded the compiled environment, enumerated `env.header.moduleData[idx].constNames` and `env.header.moduleData[idx].constants` for all three modules, verified `constNames == constants.map (·.name)` (`extraCodegenNames = []`), ran `Lean.collectAxioms` on **every** stored declaration (public, `private`, and compiler-generated internal helpers), checked for any `.axiomInfo` declarations, and traversed the full `ConstantInfo.getUsedConstantsAsSet` dependency graph across all candidate and `statements_only` modules against the five forbidden `*.statement` endpoints.

| Module | Authored theorems (public + private) | Generated `thmInfo` constants | Total stored `thmInfo` | Stored `defnInfo` | Other stored (`induct`/`ctor`/`rec`) | Total stored constants audited | Nonstandard axioms / `sorryAx` / `*.statement` deps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `DirectArrow_Artin_Dedekind` | `46 + 0 = 46` | `97` | `143` | `49` | `3` (`LocalData`) | **`195`** | **`0` / `0` / `0`** |
| `DirectArrow_BombieriLang_Hyperedge_v2` | `68 + 1 = 69` | `30` | `99` | `5` | `0` | **`104`** | **`0` / `0` / `0`** |
| `DirectArrow_BombieriLang_Hyperedge_Complete` | `50 + 0 = 50` | `50` | `100` | `10` | `0` | **`110`** | **`0` / `0` / `0`** |
| **Total** | **`164 + 1 = 165`** | **`177`** | **`342`** | **`64`** | **`3`** | **`409`** | **`0` / `0` / `0`** |

- Note on `DirectArrow_BombieriLang_Hyperedge_v2`: `tools/lean_4341_toolkit.py` audited the `68` public theorems; the full-environment `Lean.collectAxioms` scan additionally verified the private theorem `W5_04_Sizing.nat_le_two_pow` ([L337](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L337-L343)) and its `private` helper constant, confirming `[propext, Classical.choice, Quot.sound]` subset compliance on 100% of declarations.
- Note on `DirectArrow_BombieriLang_Hyperedge_Complete`: the `50` non-authored `thmInfo` constants comprise `BombieriLangCover.finiteBox` ([L549](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L549), a `Prop`-valued `Finite` instance stored as `thmInfo`) plus `49` internal equation/proof helpers. Every one of the **409** stored constants uses only axioms in `{propext, Classical.choice, Quot.sound}`.

### Positive Controls (All 5 Archived Placeholders + 5 Contaminated Scratch Theorems)

| Positive control declaration | `Lean.collectAxioms` output | `hasSorryAx` | Reached forbidden `*.statement` |
| --- | --- | :---: | --- |
| [ArtinHolomorphy.statement](../../statements_only/statements_only/ArtinHolomorphy.lean#L60) | `[propext, sorryAx, Classical.choice, Quot.sound]` | `true` | `ArtinHolomorphy.statement` |
| [DedekindConjecture.statement](../../statements_only/statements_only/DedekindConjecture.lean#L24) | `[propext, sorryAx, Classical.choice, Quot.sound]` | `true` | `DedekindConjecture.statement` |
| [BombieriLangHeights.statement](../../statements_only/statements_only/BombieriLangHeights.lean#L426) | `[propext, sorryAx, Classical.choice, Quot.sound]` | `true` | `BombieriLangHeights.statement` |
| [BombieriLangConjecture.statement](../../statements_only/statements_only/BombieriLangConjecture.lean#L226) | `[propext, sorryAx, Classical.choice, Quot.sound]` | `true` | `BombieriLangConjecture.statement` |
| [BombieriLangHypersurface.statement](../../statements_only/statements_only/BombieriLangHypersurface.lean#L192) | `[propext, sorryAx, Classical.choice, Quot.sound]` | `true` | `BombieriLangHypersurface.statement` |
| `contaminated_ctrl_1 .. 5` (private scratch theorems referencing each placeholder) | `[propext, sorryAx, Classical.choice, Quot.sound]` (all 5) | `true` (5/5) | Exact matching `*.statement` (5/5) |

---

## 3. Audit of `R6` (`DirectArrow_Artin_Dedekind.lean`)

### 3.1 Independent Exact-Type Verification

An isolated probe (`/tmp/gateb_audit7_probes/Probe_R6_ExactType_And_Vacuity.lean`, SHA-256 `0a40b5e2def944badcc3c276bf311f06209fe009f4029b956eef432b02029511`) importing only `ArtinHolomorphy`, `DedekindConjecture`, and `DirectArrow_Artin_Dedekind` (plus `Lean` for kernel `Expr` inspection) verified both definitional type-checking and exact syntactic kernel `Expr == Expr` equality with `levelParams = []` on all three locked theorems, and unfolded `ArtinHolomorphy.Statement` and `DedekindConjecture.Statement` to their full quantified definitions by `rfl`.

| Locked theorem | Exact kernel type (`levelParams = []`, `syntacticExprEq = true`) | Source lines |
| --- | --- | --- |
| `artinHolomorphy_implies_dedekindQuotient` | `ArtinHolomorphy.Statement → DedekindConjecture.Quotient` | [L969–L975](../lean_direct/DirectArrow_Artin_Dedekind.lean#L969-L975) |
| `artinHolomorphy_implies_dedekindCompositum` | `ArtinHolomorphy.Statement → DedekindConjecture.Compositum` | [L1168–L1213](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1168-L1213) |
| `artinHolomorphy_implies_dedekindConjecture` | `ArtinHolomorphy.Statement → DedekindConjecture.Statement` | [L1215–L1217](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1215-L1217) |

- **Identifier check:** Turn 1's draft prompt wrote `artinHolomorphy_implies_dedekind`, which Turn 2's locked offline prompt updated to `artinHolomorphy_implies_dedekindConjecture` ([prompt_w5_01_turn2_offline_lean.md](web_ui_prompts/prompt_w5_01_turn2_offline_lean.md#L23-L25)). The file implements the exact Turn-2 locked identifier and exact archive type `ArtinHolomorphy.Statement → DedekindConjecture.Statement`.
- **Module-system compatibility:** `ArtinHolomorphy.lean` uses Lean 4's `module` / `public import` / `@[expose] public section` header ([ArtinHolomorphy.lean](../../statements_only/statements_only/ArtinHolomorphy.lean#L1-L15)), while `DedekindConjecture.lean` uses `import Mathlib`. Importing both directly in `DirectArrow_Artin_Dedekind.lean` elaborates and replays cleanly in `leanchecker -v` with zero visibility leakage or `sorryAx` contamination.

### 3.2 Line-by-Line Mathematical & Anti-Vacuity Audit

1. **Direct Euler product of `NumberField.dedekindZeta` on $\Re(s) > 1$ ([L14–L194](../lean_direct/DirectArrow_Artin_Dedekind.lean#L14-L194)):**
   - Because Mathlib `v4.34.1` defines `dedekindZeta K s` via the Dirichlet `LSeries` of ideal norm counts rather than an Euler product, `dedekindZeta_summable` derives absolute convergence on $1 < \Re(s)$ from `Ideal.tendsto_norm_le_div_atTop₀`, `idealTerm_hasSum` regroups nonzero integral ideals fiberwise by `Ideal.absNorm` (checking that the zero ideal contributes $0^{-s} = 0$ for $s \ne 0$), `sieve_partial_product` performs finite prime-ideal inclusion-exclusion via unique prime-ideal coprimality in Dedekind domains, and `dedekindZeta_eulerProduct` passes to the limit by dominated convergence (`WfDvdMonoid.exists_irreducible_factor` eliminates every non-unit nonzero ideal once its prime factors enter $S$).
   - Crucially, line 159 proves `dedekindZeta K s ≠ 0` for all $1 < \Re(s)$ directly from the limit `Tendsto ... (𝓝 1)`. `dedekindZeta_relative_eulerProduct` then partitions `HeightOneSpectrum (𝓞 E)` fibers over `HeightOneSpectrum (𝓞 k)` via `primesAboveEquiv`.

2. **Uniform local Frobenius/prime data & Maschke induction ([L196–L390](../lean_direct/DirectArrow_Artin_Dedekind.lean#L196-L390)):**
   - `ArtinHolomorphy.ArtinLSeries.ArtinConjecture` quantifies universally over *any* choice of local Euler factors `∀ P, (∀ v, IsEulerFactor ρ v (P v)) → ...` ([ArtinHolomorphy.lean](../../statements_only/statements_only/ArtinHolomorphy.lean#L48-L51)). `LocalData v E` fixes a **single** prime $Q \mid v$ of $\mathcal{O}_E$ and arithmetic Frobenius lift $\sigma \in \mathrm{Gal}(E/k)$ (`IsArithFrobAt.exists_of_isInvariant` via `IsGaloisGroup.of_isFractionRing`) once per base prime $v$, defining `factor (D v) ρ z = det(1 - z • frobeniusOnInertia (D v) ρ)`.
   - Fixing `D v` across all representations allows `factor_of_equivariant_prod` ([L310–L326](../lean_direct/DirectArrow_Artin_Dedekind.lean#L310-L326)) to commute inertia invariants with equivariant direct sums (`(U × W)^{I_Q} ≃ₗ U^{I_Q} × W^{I_Q}`) and factorize `det(1 - z • frob)` identically at every prime $v$ without needing to prove independence of $(Q, \sigma)$ first.
   - `artin_entire_of_no_fixed` ([L342–L389](../lean_direct/DirectArrow_Artin_Dedekind.lean#L342-L389)) runs strong induction on $\dim_{\mathbb{C}} V$ for any finite-dimensional representation $\rho$ with $V^G = \{0\}$:
     - When $\dim V = 0$ (`Subsingleton V`), $f(s) \equiv 1$ is entire and every local determinant over the subsingleton inertia-invariant subspace equals $1$.
     - When $V$ is nontrivial and irreducible, $V^G = \{0\}$ implies $\exists g, \rho(g) \ne 1$ (otherwise every $x \ne 0$ would be $G$-fixed), discharging all three hypotheses of `ArtinHolomorphy.Statement` (`Nontrivial V`, irreducibility, `∃ g, ρ g ≠ 1`) without modification.
     - When $V$ is reducible, Maschke's theorem (`Subrepresentation.exists_isCompl`) splits $V \cong S \oplus T$ into proper subrepresentations inheriting $S^G = \{0\}$ and $T^G = \{0\}$, and multiplies their entire witnesses (`Differentiable.mul`, `HasProd.mul`).

3. **All-prime (including wildly ramified) permutation Euler factor identity ([L534–L975](../lean_direct/DirectArrow_Artin_Dedekind.lean#L534-L975)):**
   - For any finite extension $K/k$ (not assumed normal), `exists_galois_overfield` constructs $E = \mathrm{normalClosure}(k, K, \overline{k})$ in `Type 0`, matching the universe signature of `ArtinConjecture`.
   - At **every** base prime $v \in \mathrm{HeightOneSpectrum}(\mathcal{O}_k)$ (unramified, tamely ramified, or wildly ramified), `ResiduePoint v K` classifies $\mathcal{O}_k$-homomorphisms $\mathcal{O}_K \to \overline{\kappa(v)}$ as pairs $(w, \iota)$ of a prime $w \mid v$ of $\mathcal{O}_K$ and one of the $f(w/v) = [\kappa(w) : \kappa(v)]$ Frobenius-cycled embeddings $\kappa(w) \hookrightarrow \overline{\kappa(v)}$ (`cyclicPointsEquiv`, `cyclicPoint_succ`).
   - Fixing `reduction D : 𝓞 E →+* ResidueClosure v` with kernel $Q = D.\mathrm{prime}$, `cosetPoint K D : (Gal(E/k) ⧸ H) → ResiduePoint v K` (where $H = \mathrm{Gal}(E/K)$) is proved:
     1. **Surjective (`cosetPoint_surjective`):** lifting any $\mathcal{O}_K \to \overline{\kappa(v)}$ to $\mathcal{O}_E$ and applying `geometric_fibers` (which uses the polynomial parameter $t = \sum_{g \in G} b_g X^{e(g)}$ in `MulSemiringAction.charpoly` so the transitivity proof works even over small finite residue fields!).
     2. **Constant on $I_Q$-orbits (`cosetPoint_inertia`) and injective on $I_Q \backslash (G/H)$ (`cosetPoint_fiber`):** if $gH$ and $g'H$ induce the same residue point on $\mathcal{O}_K$, `geometric_fibers` applied to $\mathrm{Gal}(E/K)$ over $\mathcal{O}_K$ produces $t \in H$ such that $i := g t (g')^{-1}$ preserves `reduction D` on all of $\mathcal{O}_E$, placing $i \in I_Q$ with $i \cdot (g'H) = gH$.
     3. **Frobenius-equivariant (`cosetPoint_frob`):** pulling back functions along `cosetPoint K D` identifies $(\mathbb{C}[G/H])^{I_Q} \simeq \bigoplus_{w \mid v} \mathbb{C}^{f(w/v)}$ intertwining `frobeniusOnInertia` with the fiberwise cyclic shift `cyclicShift (f(w/v))`, whose characteristic polynomial $X^n - 1$ gives $\det(1 - z \cdot \mathrm{frob}|_{(\mathbb{C}[G/H])^{I_Q}}) = \prod_{w \mid v} (1 - z^{f(w/v)})$ (`permutation_factor_at_prime`).
   - Substituting $z = (Nv)^{-s}$ yields $(Nv)^{-s f(w/v)} = (Nw)^{-s}$ (`prime_norm_parameter` via `Ideal.absNorm_pow_inertiaDeg`). Splitting off the 1-dimensional constant-function subrepresentation (`artin_permutation_quotient`, `trivial_factor`) gives $g(s)\,\zeta_k(s) = \zeta_K(s)$ on $1 < \Re(s)$ for an entire $g$, proving `DedekindConjecture.Quotient`.

4. **Non-normal `Compositum` coset-representation injection algebra ([L979–L1217](../lean_direct/DirectArrow_Artin_Dedekind.lean#L979-L1217)):**
   - For arbitrary $K, M : \mathrm{IntermediateField}\,\mathbb{Q}\,\overline{\mathbb{Q}}$ (neither assumed normal over $\mathbb{Q}$, and $K \cap M$ arbitrary), let $W = K \sqcup M$, $U = K \sqcap M$, and $E/\mathbb{Q}$ be a finite Galois closure of $W$, with $G = \mathrm{Gal}(E/\mathbb{Q})$, $H = \mathrm{Gal}(E/K)$, $J = \mathrm{Gal}(E/M)$.
   - Inside the Galois extension $E/\mathbb{Q}$, Galois correspondence (`IntermediateField.fixingSubgroup_sup` and `IsGalois.intermediateFieldEquivSubgroup.map_inf`) yields $\mathrm{Gal}(E/W) = H \sqcap J$ (`hsup`, [L1196–L1201](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1196-L1201)) and $\mathrm{Gal}(E/U) = H \sqcup J$ (`hinf`, [L1202–L1207](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1202-L1207)). Note that $H \sqcup J$ is the **subgroup generated by $H \cup J$** (not the setwise product $HJ$, which need not be a subgroup when neither $H$ nor $J$ is normal).
   - `squareMap H J` ([L1011–L1029](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1011-L1029)) defines the $G$-intertwining map
     $$\Phi : \mathbb{C}[G/H] \oplus \mathbb{C}[G/J] \longrightarrow \mathbb{C}[G/(H \sqcap J)] \oplus \mathbb{C}[G/(H \sqcup J)], \qquad \Phi(u, v) = \Big(x(H \sqcap J) \mapsto u(xH) + v(xJ),\; x(H \sqcup J) \mapsto \sum_{t \in H \sqcup J} u(xtH)\Big).$$
   - **Injectivity (`squareMap_injective`, [L1030–L1055](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1030-L1055)):** If $\Phi(u, v) = (0, 0)$, then $u(xH) = -v(xJ)$ for all $x \in G$. Consequently, $U(x) := u(xH)$ is right-invariant under $H$ and right-invariant under $J$ ($U(xj) = -v(xjJ) = -v(xJ) = U(x)$). Because `rightPeriods U = {h ∈ G | ∀ x, U(xh) = U(x)}` is a **subgroup** of $G$, `sup_le` immediately implies $H \sqcup J \le \mathrm{rightPeriods}(U)$! Then the second component gives $0 = \sum_{t \in H \sqcup J} u(xtH) = |H \sqcup J| \cdot u(xH)$ in $\mathbb{C}$; since $|H \sqcup J| \ge 1 \ne 0$ in characteristic zero, $u = 0$ and $v = -u = 0$.
   - **Coverage of $G$-invariants (`squareMap_contains_fixed`, [L1056–L1079](../lean_direct/DirectArrow_Artin_Dedekind.lean#L1056-L1079)):** Transitivity of $G$ on both target coset spaces forces any $G$-fixed vector in the codomain to be a pair of constants $(a, b)$, which is hit by the constant pair $(b / |H \sqcup J|,\; a - b / |H \sqcup J|)$. Thus the Maschke complement $T$ in $\mathbb{C}[G/(H \sqcap J)] \oplus \mathbb{C}[G/(H \sqcup J)] \cong \mathbb{C}[G/H] \oplus \mathbb{C}[G/J] \oplus T$ satisfies $T^G = \{0\}$, so `artin_quotient_of_embedding` produces an entire $g$ with $g(s)\,(\zeta_K(s)\zeta_M(s)) = \zeta_{K \sqcup M}(s)\zeta_{K \sqcap M}(s)$ for all $1 < \Re(s)$.

5. **Adversarial `/tmp/` Scratch Probes (`Probe_R6_ExactType_And_Vacuity.lean`, exit `0`, `0` warnings):**
   - **Non-normal $S_3$ test (`subH`, `subJ`):** Instantiated $G = S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ with the two conjugate non-normal order-2 point stabilizers `subH = {g | g 0 = 0}` and `subJ = {g | g 1 = 1}` (modeling two degree-3 non-normal cubic fields $K, M$ inside an $S_3$-sextic closure $E$ with $K \cap M = \mathbb{Q}$ and $[K M : \mathbb{Q}] = 6 < 3 \times 3$). Kernel-proved `¬ subH.Normal`, `¬ subJ.Normal`, `subH ⊓ subJ = ⊥`, `subH ⊔ subJ = ⊤`, and `Function.Injective (squareMap subH subJ) ∧ ¬ Function.Surjective (squareMap subH subJ)` via an explicit alternating-cycle evaluation against `(Equiv.Perm.sign, 0)` witnessing the 1-dimensional nontrivial `sgn` cokernel ($6 \to 7$).
   - **Falsifiability of `cosetTrace`:** Kernel-proved `s3_sum_only_not_injective`: omitting the `cosetTrace` component leaves the nonzero kernel vector `(1, -1)`.
   - **Non-vacuity of `dedekindZeta`:** Kernel-proved `dedekindZeta_two_ne_zero` ($\Re\,\zeta_K(2) \ge 1$, hence $\zeta_K(2) \ne 0$ for every number field $K$), ruling out degenerate $g \equiv 0$ witnesses.

---

## 4. Audit of `E08-Joint` (`DirectArrow_BombieriLang_Hyperedge_v2.lean` + `DirectArrow_BombieriLang_Hyperedge_Complete.lean`)

### 4.1 Independent Exact-Type Verification (All 5 Locked W5-04 Signatures)

An isolated probe (`/tmp/gateb_audit7_probes/Probe_E08_ExactType_And_Vacuity.lean`, SHA-256 `43afff0dee7f2f5e435d4aa40b9741ccc3722082057b6f9b60c0a9715e6fccfc`) importing only `BombieriLangHeights`, `BombieriLangConjecture`, `BombieriLangHypersurface`, and `DirectArrow_BombieriLang_Hyperedge_Complete` (plus `Lean` for kernel `Expr` inspection) verified both definitional type-checking and exact syntactic `ConstantInfo.type == expectedExpr` equality (`levelParams = []`) on all five locked W5-04 target theorems.

| # | Locked exported theorem | Exact kernel type (`levelParams = []`, `syntacticExprEq = true`) | Source lines |
| --- | --- | --- | --- |
| 1 | `sizedDataExist_unconditional` | `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist` | [L169–L192](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L169-L192) |
| 2 | `bombieriLangHeights_implies_generalOver` | `BombieriLangHeights.Statement → BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver (fun g => ack 19 (g + 6))` | [L417–L453](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L417-L453) |
| 3 | `generalOver_implies_oneHypersurfaceOver` | `BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver (fun g => ack 19 (g + 6)) → BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver (fun g => ack 19 (g + 6))` | [L919–L929](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L919-L929) |
| 4 | `bombieriLangConjecture_implies_withForms` | `BombieriLangConjecture.Statement → BombieriLangHypersurface.WithForms` | [L899–L917](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L899-L917) |
| 5 | `bombieriLang_joint_implies_hypersurface` | `BombieriLangHeights.Statement → BombieriLangConjecture.Statement → BombieriLangHypersurface.Statement` | [L931–L938](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L931-L938) |

- **Clarification of the audit brief's single-arrow phrasing:** As documented in [prompt_w5_04_6pro_bombieri_hyperedge_direct_lean.md](web_ui_prompts/prompt_w5_04_6pro_bombieri_hyperedge_direct_lean.md#L14-L26) and [prompt_w5_04_turn2_offline_lean.md](web_ui_prompts/prompt_w5_04_turn2_offline_lean.md#L15-L20), `E08-Joint` (`B72`) is the **two-source hyperedge** `(BombieriLangHeights.Statement ∧ BombieriLangConjecture.Statement) → BombieriLangHypersurface.Statement` (curried in Signature #5 as `BombieriLangHeights.Statement → BombieriLangConjecture.Statement → BombieriLangHypersurface.Statement`). Neither `BombieriLangHeights.Statement → BombieriLangConjecture.Statement` nor `BombieriLangConjecture.Statement → BombieriLangHypersurface.Statement` is a single-source theorem of this module: `BombieriLangHypersurface.Statement` splits as `WithForms ∧ FromEquations ∧ SizedDataExist` ([BombieriLangHypersurface.lean](../../statements_only/statements_only/BombieriLangHypersurface.lean#L184-L190)), where `WithForms` (`OneHypersurface (ack 17 (· + 5))`) comes from `BombieriLangConjecture.Statement` (Signature #4), `FromEquations` (`GeneralOver (ack 19 (· + 6)) ∧ OneHypersurfaceOver (ack 19 (· + 6))`) comes from `BombieriLangHeights.Statement` (Signatures #2 & #3), and `SizedDataExist` is proved unconditionally in ZFC (Signature #1).

### 4.2 Line-by-Line Mathematical & Anti-Vacuity Audit

1. **Zero-drift cross-archive transport (`W5_04_Transport`, [v2:L21–L258](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L21-L258)):**
   - All 12 shared predicates and differential-form constructors (`Bounded`, `Exceptional`, `AlgOfSize`, `QuotOfSize`, `wedgeD`, `PluriForm`, `IsRegularOn`, `HasTrdeg`, `IsDivisorial`, `IndependentRatios`, `IsGeneralType`, `BigDivisorial`) are verified definitionally identical across `BombieriLangHeights`, `BombieriLangConjecture`, and `BombieriLangHypersurface` via `Iff.rfl` / `rfl`.
   - The duplicate `ProjVariety` structures in `Conjecture` and `Hypersurface` are bridged by field-for-field coercions `toHypersurface` / `toConjecture` whose roundtrips and associated `FracField`, `coord`, `functionField`, `IsPoint`, and `indeterminateValues` all hold by `rfl`.

2. **Unconditional `SizedDataExist` ([Complete:L16–L192](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L16-L192), [v2:L332–L526, L638–L714](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L332-L526)):**
   - Extracts primitive element $\theta \in k$ over $\mathbb{Q}$ (`Field.exists_primitive_element ℚ k`), relevant chart coordinate $X_b \notin I(V)$ (`V.relevant`), single-chart generation $k(\{\mathrm{coord}_i / \mathrm{coord}_b\}) = k(V)$ (`fixedChart_eq_functionField`), and $\mathbb{Q}(\theta, \{\mathrm{coord}_i / \mathrm{coord}_b\}) = k(V)$ (`augmented_chart_generates`).
   - Extracts $T : \mathrm{Fin}\,n \to \mathrm{Fin}(V.M+1)$ giving a transcendence basis $t_l = \mathrm{coord}_{T(l)} / \mathrm{coord}_b$ of $k(V)/k$ (hence of $k(V)/\mathbb{Q}$ since $k/\mathbb{Q}$ is algebraic; works uniformly including $n = 0$).
   - Proves $\Omega_{k(V)/k}$ is spanned over $k(V)$ by $\{dt_0, \dots, dt_{n-1}\}$ (`differential_span`, using `Algebra.FormallyUnramified.of_isSeparable` for the algebraic extension $k(V)/k(t)$ in characteristic zero), deduces 1-dimensionality of $\bigwedge^n \Omega_{k(V)/k}$ and its $m$-th tensor power `PluriForm`, expresses $\omega_i = f_i \cdot (dt)^{\otimes m}$ (`pluriForm_multiple`), constructs nonzero $\mathbb{Z}$-polynomial relations for each $w(o)$ over $t$ (`relation_over_basis`) and $\mathbb{Z}$-polynomial ratio representations for each $f_i$ over $w$ (`integer_quotient_certificate`), and takes $g_0 = V.M + m + g_A + g_F$ so all size clauses hold monotonically for every $g \ge g_0$.

3. **Enlarged-coordinate `Site (V.M + 1)` transfer for `GeneralOver (ack 19 (· + 6))` ([Complete:L194–L453](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L194-L453), [v2:L535–L630](../lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean#L535-L630)):**
   - Because `BombieriLangHeights.Arithmetic.HeightTransfer.Site` is formulated over $\mathbb{Q}$ (`IntermediateField.adjoin ℚ (Set.range x) = ⊤`), `W5_04_AugmentedCoordinates` enlarges the projective dimension by $1$ ($M' = V.M + 1$, so $V.M + 2$ affine-chart coordinates), swapping slot $0$ and $b$ so $x_0 = \mathrm{coord}_b / \mathrm{coord}_b = 1$ and appending $\theta$ in the final slot `Fin.last (V.M + 1)`.
   - `divisorial_restrict` ([L290–L328](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L290-L328)) proves `IsDivisorial ℚ n O → IsDivisorial k n O`: since $\mathbb{Q} \subseteq O$ and $k/\mathbb{Q}$ is algebraic, every $\alpha \in k$ is integral over $\mathbb{Q} \subseteq O$, hence $\alpha \in O$ by integral closure of the valuation subring $O$; and $\mathbb{Q}$-algebraic independence of the $n-1$ residue parameters in $\kappa_O$ upgrades to $k$-algebraic independence because $k/\mathbb{Q}$ is algebraic. Combined with $\Omega_{K/k} \simeq_K \Omega_{K/\mathbb{Q}}$ (`differentialEquiv`, since $\mathbb{Q} \to k$ is formally unramified), this proves `IsGeneralType k K n → IsGeneralType ℚ K n` (`generalType_restrict`).
   - `dualDerivations` constructs the dual $\mathbb{Q}$-derivation basis $D_i(t_j) = \delta_{ij}$ via `Algebra.FormallyEtale.comp ℚ (ℚ[t]) K` and `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`.
   - For any $F$-point $x$ of $V$: if $x_b = 0$, the first disjunct `Or.inl hxb` holds immediately; if $x_b \ne 0$, `augmented_specialises` clears powers of $x_b$ to lift any $\mathbb{Z}$-relation on the generic augmented tuple into $I(V)$ (`generic_coord_kernel`), proving `Specialises X.x y`. Applying `ProjectiveHeights.General` (`h.2.1.2.1`, bound `ack 19 (g' + 5)`) at $g' = g + 1$ yields `ack 19 ((g + 1) + 5) = ack 19 (g + 6)` and `ack 19 ((g + 1) + [F:\mathbb{Q}] + 5) = ack 19 (g + [F:\mathbb{Q}] + 6)`, while coordinate projection `y ∘ originalIndex b = (x_b)⁻¹ • x` + projective scaling invariance (`Height.logHeight_smul_eq_logHeight` and `Height.logHeight_comp_le`) gives `logHeight x ≤ logHeight y`.

4. **Homogeneous hypersurface construction $\Psi = (X_b \cdot A) \cdot C$ & exact budget verification ([Complete:L456–L929](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L456-L929)):**
   - Given $0 < n$, `bounded_hypersurface` ([L834–L888](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L834-L888)) sets $j = \langle 0, hn \rangle \in \mathrm{Fin}\,n$, $U : \mathrm{Fin}\,1 \to \mathrm{Fin}(V.M+1)$ with $U(0) = T(0)$, $q = (6L + 2)d$, and defines:
     $$\Psi := (X_b \cdot A) \cdot C \in \mathbb{Z}[X_0, \dots, X_{V.M}], \qquad A := \prod_{p \in \mathrm{Box}(n, e, e)} \mathrm{homLift}(T, b, e, p), \qquad C := \prod_{p \in \mathrm{Box}(1, d, q)} \mathrm{homLift}(U, b, d, p).$$
   - **Homogeneity:** $X_b$ is homogeneous of degree $1$; every $p \in \mathrm{Box}(n, e, e)$ has $\mathrm{totalDegree}(p) \le e$, so $\mathrm{homLift}(T, b, e, p)$ is homogeneous of degree $e$ (`homogeneous_lift`), making $A$ homogeneous of degree $N_e \cdot e$ ($N_e = |\mathrm{Box}(n, e, e)|$); similarly $C$ is homogeneous of degree $N_h \cdot d$ ($N_h = |\mathrm{Box}(1, d, q)|$), so $\Psi$ is homogeneous of degree $r = 1 + N_e e + N_h d$.
   - **Non-membership in $V.\mathrm{ideal}$ (`lift_not_mem`, `box_not_mem`):** Because $t = (\mathrm{coord}_{T(i)} / \mathrm{coord}_b)_{i < n}$ is algebraically independent over $\mathbb{Q}$ (hence over $\mathbb{Z}$), and $U$ selects the first coordinate $t_0$ of $t$ (using $0 < n$), **no** nonzero integer polynomial in $\mathrm{Box}(n, e, e)$ or $\mathrm{Box}(1, d, q)$ can vanish at the generic ratios on $V$. Since $\mathrm{coord}_b \ne 0$ in $V.\mathrm{FracField}$, every homogenized factor maps outside $V.\mathrm{ideal}$; because $V.\mathrm{ideal}$ is prime (`V.isPrime`) and $X_b \notin V.\mathrm{ideal}$, the product $\mathrm{map}(\mathbb{Z} \to k, \Psi) \notin V.\mathrm{ideal}$. (This holds unconditionally even in the degenerate cases $d = 0$ or $D = 0$, where $\mathrm{Box}(1, 0, 0) = \{\pm 1\}$ gives $C = -1 \notin V.\mathrm{ideal}$.)
   - **Vanishing on all three point loci for $[F : \mathbb{Q}] \le d$, $|\mathrm{discr}\,F| \le D$, $x \in V(F)$:**
     1. **Chart boundary ($x_b = 0$):** `aeval x X_b = 0`, so `aeval x Ψ = 0`.
     2. **Exceptional locus ($x_b \ne 0$ and `Exceptional e (x ∘ T / x b)`):** The witnessing relation $p$ satisfies $p \ne 0$, $\deg p \le e$, $\|p\|_1 \le 2^e$, so $p \in \mathrm{Box}(n, e, e)$ is a factor of $A$, and `eval_lift` gives $\mathrm{aeval}_x(\mathrm{homLift}(T, b, e, p)) = x_b^e \cdot p(x \circ T / x_b) = 0$.
     3. **Bounded-height locus ($x_b \ne 0$ and $\mathrm{logHeight}(x) \le L$):** Projecting to the single coordinate ratio $u := x_{T(0)} / x_b \in F$ gives $\mathrm{logHeight}_1(u) \le \mathrm{logHeight}(x) \le L$ (`ratio_height_le`). In `height_relation` ([L698–L767](../lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean#L698-L767)), setting $B = 2^{2L}$ ($2\log 2 > 1 \implies \mathrm{mulHeight}_1(u) \le B$), `NumberField.exists_nat_le_mulHeight₁` produces $1 \le N \le B$ such that $a = N u \in \mathcal{O}_F$. Its monic minimal polynomial $P = \mathrm{minpoly}_{\mathbb{Z}}(a)$ has $\deg P \le [F:\mathbb{Q}] \le d$ and complex conjugate norms $\le B^2$, so Vieta (`Embeddings.coeff_bdd_of_norm_le`) gives $|P_i| \le \binom{[F:\mathbb{Q}]}{\lfloor [F:\mathbb{Q}]/2 \rfloor} B^{2d} \le 2^d B^{2d}$. Setting $p(Y_0) = \sum_{i=0}^{\deg P} (P_i N^i) Y_0^i$ yields $p \ne 0$ (leading coefficient $N^{\deg P} \ne 0$), $\deg p \le d$, $p(u) = P(N u) = 0$, and $\|p\|_1 \le (d+1) 2^d B^{3d} < 2^{2d + 6Ld} = 2^{(6L+2)d} = 2^q$. Hence $p \in \mathrm{Box}(1, d, q)$ is a factor of $C$, and `aeval x C = 0`.
   - **Exact archived degree & $\ell_1$-weight bounds (`exceptional_budget`, `height_budget`, `scalar_bound`):**
     - Since $t = (\mathrm{coord}_{T(i)}/\mathrm{coord}_b)$ is algebraically independent, $T : \mathrm{Fin}\,n \to \mathrm{Fin}(V.M+1)$ is injective (`hT`), forcing $n \le V.M + 1 \le g + 1$ (`hn'`).
     - Encoding coefficients into $[-2^q, 2^q]^{(D+1)^n}$ (`encode_injective`) gives $|\mathrm{Box}(n, D, q)| \le (2 \cdot 2^q + 1)^{(D+1)^n} \le 2^{(q+2)(D+1)^n}$ (`card_box_le`).
     - For $X_b \cdot A$: $1 + N_e e \le 2^{(e+2)(e+1)^n} (e+1) \le 2^{(e+2)(e+3)^{g+1} + e} \le 2^{(e+3)^{g+2}}$ (`exceptional_budget`), and $\|X_b \cdot A\|_1 \le 2^{N_e e}$.
     - For $C$ (univariate, $n = 1$): $N_h d \le N_h q \le 2^{(q+2)(d+1) + q} \le 2^{20(d+1)^2(L+1)}$ (`height_budget`, where $(6L+2)d(d+2) + 2(d+1) \le 20(d+1)^2(L+1)$ for all $d, L \in \mathbb{N}$), and $\|C\|_1 \le 2^{N_h q}$.
     - Submultiplicativity of $\ell_1$-weight (`weight_mul`) gives $\|\Psi\|_1 \le 2^{N_e e + N_h q} \le 2^{B_{\mathrm{exc}} + B_{\mathrm{ht}}} \le 2^{2^{B_{\mathrm{exc}}} + 2^{B_{\mathrm{ht}}}}$ and $\deg \Psi = 1 + N_e e + N_h d \le 2^{B_{\mathrm{exc}}} + 2^{B_{\mathrm{ht}}}$, matching `EffectiveForm.Bounded`:
       - In `WithForms` (`OneHypersurface`, [BombieriLangHypersurface.lean](../../statements_only/statements_only/BombieriLangHypersurface.lean#L124-L135)), `BombieriLangWith` bounds $\mathrm{logHeight}(x) / [F:\mathbb{Q}]$, multiplying $L$ by $d$ to match `2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))` at $G(g) = \mathrm{ack}(17, g+5)$ verbatim.
       - In `OneHypersurfaceOver` ([BombieriLangHypersurface.lean](../../statements_only/statements_only/BombieriLangHypersurface.lean#L154-L165)), `GeneralOver` bounds $\mathrm{logHeight}(x)$ directly without dividing by $[F:\mathbb{Q}]$, matching `2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))` at $G(g) = \mathrm{ack}(19, g+6)$ verbatim.

5. **Adversarial `/tmp/` Scratch Probes on $\mathbb{P}^1_{\mathbb{Q}}$ (`Probe_E08_ExactType_And_Vacuity.lean`, exit `0`, `0` warnings):**
   - Constructed concrete `P1 : ProjVariety ℚ` ($M = 1$, $\mathrm{ideal} = \perp$, chart $b = 0$, $T = ![1]$) and kernel-proved `P1_ratio_algIndep` (`AlgebraicIndependent ℚ` for $X_1/X_0$ in `P1.functionField`), confirming non-vacuity of all variety and transcendence hypotheses.
   - Proved **individual non-redundancy of all three factors** $X_b$, $A$, and $C$ in $\Psi = (X_b \cdot A) \cdot C$ via three concrete $\mathbb{Q}$-points on $\mathbb{P}^1_{\mathbb{Q}}$:
     1. `factor1_chart_boundary_strictly_necessary`: at $e = d = q = 0$ and boundary point $x_{\mathrm{bdry}} = [0 : 1]$, $\mathrm{aeval}_{x_{\mathrm{bdry}}}(A) \ne 0$ and $\mathrm{aeval}_{x_{\mathrm{bdry}}}(C) \ne 0$, while $\mathrm{aeval}_{x_{\mathrm{bdry}}}(X_0) = 0$.
     2. `factor2_exceptional_box_strictly_necessary`: at $e = 3, d = 1, L = 0$ ($q = 2$) and exceptional point $x_{\mathrm{exc}} = [1 : 5]$ (root of $Y_0 - 5$, weight $6 \le 2^3$), $\mathrm{aeval}_{x_{\mathrm{exc}}}(X_0) = 1 \ne 0$ and $\mathrm{aeval}_{x_{\mathrm{exc}}}(C) \ne 0$ (via `linear_box_root_bound`: $5 + 1 = 6 > 2^2$), while $\mathrm{aeval}_{x_{\mathrm{exc}}}(A) = 0$.
     3. `factor3_height_box_strictly_necessary`: at $e = 1, d = 1, L = 1$ ($q = 8$) and bounded-height point $x_{\mathrm{ht}} = [1 : 2]$ ($\mathrm{logHeight}_1(2) = \log 2 \le 1$), $\mathrm{aeval}_{x_{\mathrm{ht}}}(X_0) = 1 \ne 0$ and $\mathrm{aeval}_{x_{\mathrm{ht}}}(A) \ne 0$ ($2 + 1 = 3 > 2^1$), while $\mathrm{aeval}_{x_{\mathrm{ht}}}(C) = 0$.

---

## 5. Reproducible Audit Commands & Axiom Transcript Digests

With `$LEAN4341_BIN` pointing to the pinned Lean `4.34.1` `lean` binary and `$LEAN4341_WORK_DIR` pointing to the precompiled unmodified `statements_only` object cache:

```sh
export PATH="$(dirname "$LEAN4341_BIN"):$PATH"

# 1. Compile R6 unchanged and replay in leanchecker -v
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/DirectArrow_Artin_Dedekind.lean \
  --out-dir /tmp/gateb_audit7_r6 --timeout 240
LEAN_PATH="/tmp/gateb_audit7_r6/lib:$LEAN4341_WORK_DIR/lib:$LEAN4341_WORK_DIR/pinned-deps" \
  leanchecker -v DirectArrow_Artin_Dedekind

# 2. Compile E08-Joint two-file DAG (v2 -> Complete) unchanged and replay both in leanchecker -v
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/DirectArrow_BombieriLang_Hyperedge_v2.lean \
  --out-dir /tmp/gateb_audit7_e08 --timeout 240
python3 tools/lean_4341_toolkit.py compile attacks/lean_direct/DirectArrow_BombieriLang_Hyperedge_Complete.lean \
  --out-dir /tmp/gateb_audit7_e08 --timeout 240
LEAN_PATH="/tmp/gateb_audit7_e08/lib:$LEAN4341_WORK_DIR/lib:$LEAN4341_WORK_DIR/pinned-deps" \
  leanchecker -v DirectArrow_BombieriLang_Hyperedge_v2
LEAN_PATH="/tmp/gateb_audit7_e08/lib:$LEAN4341_WORK_DIR/lib:$LEAN4341_WORK_DIR/pinned-deps" \
  leanchecker -v DirectArrow_BombieriLang_Hyperedge_Complete
```

- `/tmp/gateb_audit7_r6/axioms.log` (`46` public theorems, all `[propext, Classical.choice, Quot.sound]`): SHA-256 `604edc4673508f6c72ccbfab1f9251a25818eddae48a3f5e5d194330caefabc8`
- `/tmp/gateb_audit7_e08/axioms_v2.log` (`68` public theorems, all `⊆ [propext, Classical.choice, Quot.sound]`): SHA-256 `1cd1d796925dc9c570c17d3b33420de54f032e636f0fc5605f80478d48b7d382`
- `/tmp/gateb_audit7_e08/axioms.log` (`50` public theorems, all `[propext, Classical.choice, Quot.sound]`): SHA-256 `3492391a67344e529b333b8b125897dd95adecf233b1eac1a9548369c202b7bc`

### Locked Exported Theorem `#print axioms` Summary

```text
'artinHolomorphy_implies_dedekindQuotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'artinHolomorphy_implies_dedekindCompositum' depends on axioms: [propext, Classical.choice, Quot.sound]
'artinHolomorphy_implies_dedekindConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'sizedDataExist_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'bombieriLangHeights_implies_generalOver' depends on axioms: [propext, Classical.choice, Quot.sound]
'generalOver_implies_oneHypersurfaceOver' depends on axioms: [propext, Classical.choice, Quot.sound]
'bombieriLangConjecture_implies_withForms' depends on axioms: [propext, Classical.choice, Quot.sound]
'bombieriLang_joint_implies_hypersurface' depends on axioms: [propext, Classical.choice, Quot.sound]
```
