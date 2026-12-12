# Cross-family Dual-List audit of W19-6P2 (Four Irreducible Chasms) against the blind benchmark `afb9997`

Independent audit by Fable 5.2 at pin `afb9997e9d7ec52b17a0af1fbd5b48b4b15a0e0d`. Every mathematical claim of the Web 6 Pro reply W19-6P2 is numbered and adjudicated, and each of its four parts is compared with the blind benchmark committed at the pin. The verdicts rest on a fresh exact verifier that shares no code with either source. No proof assistant was run.

| Document | Scope | Claims | VERIFIED | QUALIFIED | REFUTED |
|---|---|---|---|---|---|
| W19-6P2 (36,246 B) | W001–W101 | 101 | 97 | 4 | 0 |
| Benchmark `afb9997` (68,963 B) | B01–B34 | 34 | 27 | 6 | 1 |

- **W19-6P2 is sound at its stated scope.** Nothing in it is refuted. The four qualifications are an attachment bundle that was never collected (W002), a mislabelled list of ramification indices (W021), a reason in Part II that holds only for its own choice of forms (W033), and a Rankin–Selberg sentence that needs a base-order condition (W062).
- **Part I.** Neither source improves 35/33 or 71/11, and W19-6P2 does not claim to. It kept the primes 2 and 3, `IsDualising` and `nodeSum` in view. The benchmark's floors 11/9 and 23/3 are certified in their exact layer, and both lie above the baseline slopes.
- **Part II.** Both sources leave rank five open and agree on the coefficient 36864. They use the same surface and the same points. The benchmark is sharper on which premise protects the receiver. Its 15L+10K transformation law is machine-checked here for every parabolic second-order jet.
- **Part III.** Three independent computations (W19-6P2, the benchmark, this audit) give the same six and eleven inequalities, the same two compositum inequalities and the same minimal compensations. The two Rankin–Selberg statements are reconciled by a base-order dichotomy with exact thresholds.
- **Part IV.** The septic invariants agree, and the benchmark's 442,581 exclusions are reproduced with other parameters. The benchmark's sum–product bridge is derived correctly, but its conclusion holds with the premise deleted: line incidences give loss N^(3/4) in every number field, and that implies the benchmark's K_d·N^(10/11) for every N. The bridge creates no dependency. W19-6P2's verdict, that no genuine reduction is established, stands.
- **Gate C.** Neither document inflates any of the six anchors.

*W19-6P2 reply* *(private archive)* · [Blind benchmark](astra_w19_blind_four_chasm_benchmark.md) · [Prompt](web_ui_prompts/prompt_w19_6p2.md) · [Verifier](../checks/fable_audit_w19_6p2_check.py)

Evidence tags: **[computed]** by the verifier, **[read]** literal text of a pinned file, **[derived]** proved by hand in this audit, **[literature]** a published theorem that was not re-proved.

## 0. Custody, timeline and rules

| Input | Bytes | SHA-256 | Custody |
|---|---|---|---|
| `attacks/wave-15r/statements_only.tar` | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` | 41 regular members; each equals its blob at the pin, its blob at the benchmark's source commit `0a754b3`, and the working copy |
| `private-response-archive/prompt_w19_6p2_response.md` | 36,246 | `63aeabedad7c46030e48e31b421abfadfe826560583968baf9b2eb282cf7a759` | untracked; digest equals the collection record |
| `astra_w19_blind_four_chasm_benchmark.md` | 68,963 | `9b2c02a2d96582b4406372b0019290be701fff9ddf6e291488c2aef2ccef48a7` | blob `61b3d3e` at the pin |
| `../checks/astra_w19_blind_four_chasm_benchmark_check.py` | 35,915 | `6b0ffafa47c2380301b52e18e5d0325d66927e5e8ae49e42e00e4539819b7ce1` | blob `213bdb3` at the pin |
| `web_ui_prompts/prompt_w19_6p2.md` | 14,430 | `80d705ec8f62742a65ac403eba0e25ea6a1209057bed1fa477cbb0f954370d11` | blob `c87dc25` at the pin |

- [computed] All five digests and the 41 members are checked by the verifier's first stage, which also confirms 44 literal anchors in the statement files and the statement line of each of the 41 files.
- [read] **The benchmark is blind.** The prompt was committed at 05:37:18, the benchmark at 06:38:47, and the reply was collected at 06:55:35 (all +07:00, 12 December 2026). The reply was written from the prompt and the TAR alone.
- [computed] **HEAD drift.** HEAD at the time of writing is `cc78e1d`, 8 commits after the pin. The diff from the pin adds 22 files and modifies or deletes none. The pinned inputs, the statement files and the strength ledger are unchanged.
- **Rules kept.** No Lean toolchain command was run. Statement files were read as text. No tracked file was edited and nothing was committed, pushed or deleted. The deliverables are new untracked files.
- **Not in custody.** The reply links a report, a certificate archive and a results file. None of them was collected. Every statement of the reply was therefore derived again, and nothing here relies on its "every check passed".
- The reply's executive table (lines 1–15) restates claims that are proved later, among them W015, W022, W025, W032, W043, W047, W049, W057, W062, W073, W079, W080 and W093. It carries their verdicts, including the qualification of W062.

## 1. Head-to-head adjudication

### 1.1 Part I — BMY slopes

| Question | W19-6P2 | Benchmark | Ruling |
|---|---|---|---|
| Literal rows of `BoundsWith` | Four rows, area scale 2, minimum in ℕ∞ (W003–W005) | Same four rows | **Converge.** [read] Both match lines 280–288. |
| ν, τ and `nodeSum` | Kept apart (W007, W010–W012) | Kept apart, tested at thicknesses (2,5) | **Converge.** [computed] The reciprocal sum and the direct sum give different costs. |
| 35/33 and 71/11 | "No construction improves" them (W022) | "The best all-input slopes certified here remain" them | **Converge: no break.** [computed] From the literal ρ: W₀(1) = 35/18, S₀(3) = 4/3, W₀(3) = 11/6, hence 35/33; the remaining coefficient 11/36 gives 71/11 and 70/11. |
| Wild primes 2 and 3, `IsDualising`, `nodeSum` | Not overlooked: 2 and 3 stay in the sum (W016), a global stable model is required (W013), the chart conditions are cited (W006) | Split-node computation valid at 2 and 3; fallback bound (B04) | **W19-6P2 claims no break, so there is no proof to fault.** Its inequality W015 is conditional and is stated as such. |
| Lower barrier above 1 or 6 | None proved | None for all reductions | **Converge.** The infima stay in [1, 35/33] and [6, 71/11]. |
| Covers tested | Four-branch covers of the line: degree ≤ 3 gives only the cyclic cubic (W017–W020); one S₄ candidate of degree 4 (W021) | Clean one-point covers of the elliptic curve, including non-Galois S₃, D₅, A₅ and étale towers: floors 11/9 and 23/3 (B01, B02) | **Different classes, both negative.** See below. |

- [computed] **The floors.** For a profile (r_i) with every r_i ≥ 2, the two floors are computed exactly. Over all 5,603 profiles with at most 30 sheets the minima are 11/9 and 23/3, attained only by all-2 profiles, for example the regular D₄ origami. Since 11/9 > 35/33 and 23/3 > 71/11, no cover of this class can beat the baseline by this method.
- [read] The values 11/9 and 23/3 were baseline for *regular* covers (Wave 17, and line 16 of the prompt). The benchmark's new claim is that they are floors for the whole clean one-point class. [Wave 17 statement](../wave-17/astra_w17_nonabelian_parshin_bmy_and_all_abelian_stabilization.md#L243) · [Prompt](web_ui_prompts/prompt_w19_6p2.md#L16)
- B01 is QUALIFIED, not refuted: the identification of the determinant coefficient with S/12, the collar comparison and the cylinder thicknesses are paper proofs pinned from Wave 17 and were not re-proved. The benchmark itself calls the result a floor for one method.
- [computed] **W19-6P2's S₄ candidate is outside the benchmark's class.** Pulled back to the Legendre double cover and composed with doubling, it is a one-point cover of degree 16 and genus 5 with profile (3,3,2,2,2,2,1,1). It has unramified points above the mark, so it is not clean and the floor theorem does not apply. Neither source decides it.

### 1.2 Part II — rank five and all ranks

| Question | W19-6P2 | Benchmark | Ruling |
|---|---|---|---|
| Receiver | Normal bound 4^r·(r+1)²·(1+h_list), so 36864 at r = 5, and the literal `singleBound` (W024–W027) | Same (B05) | **Converge.** [read] [computed] |
| Is the rank-five or all-rank implication proved? | No. It "remains in List A" (W035) | No. "Literal implication OPEN" | **Converge.** W19-6P2 offers no induction or duality step, so there is no hidden gap. Its "REFUTED" refers only to the inference from bounded geometry to a small normal (W032), which is correct. |
| Counterexample | Surface [1:u:u²:v:uv], points (1,t,t²,t³,t⁴), least normal log t (W028–W031) | Ruled example (1,u,v,uv,u²) and the developable (1,u,u²,u³,v), same points, least normal log t (B09, B10) | **Converge.** [computed] W19-6P2's surface is the benchmark's ruled example up to the order of coordinates. |
| Which premise protects the receiver? | "The approximation premise fails", shown for the five coordinate forms (W033) | The product premise holds with unimodular frames at ∞, 2 and the primes of t+1 and t²+1; the height threshold fails (B10) | **Diverge; the benchmark is right.** See §2.2. |
| New positive result | None | Parabolic scalar of class 15L+10K, dense-open estimate with coefficient five (B06, B07) | [computed] The transformation law holds for every parabolic jet. The arithmetic estimate is paper-level, conditional on Vojta, and does not close rank five. |

### 1.3 Part III — Artin order cones

| Question | W19-6P2 | Benchmark | Ruling |
|---|---|---|---|
| A₅ cone | Six inequalities (W043) | The same six | **Converge, three ways.** [computed] Irredundant; both directions certified. |
| A₅ minimal compensations of a simple 3a pole | (0,−1,1,1,0) and (0,−1,1,0,1) (W046) | The same two | **Converge.** [computed] |
| SL₂(5) cone without composita | Eleven inequalities (W047) | The same eleven | **Converge.** [computed] W19-6P2's g, h are the benchmark's h, j. |
| Compositum clause | Adds exactly Q ≥ 0 and Q+4e+4f ≥ 0 (W049); only the 6s zero survives as a one-zero compensation (W052) | The same two inequalities and the same survivor (B15) | **Converge.** [computed] W19-6P2 calls this its strongest new result. The benchmark found it independently. |
| Counts | Primitive rows 23, 45, 38, 95 (W055) | Raw rows 17, 22, 33 and 32, 40, 63; compositum rows 28 and 53 (B13, B15) | **Converge.** [computed] Two counting conventions; both sets of numbers are reproduced. |
| Subgroup tower | Monomial and stabilized-tensor tests of all intermediate fields add nothing (W056, W057) | Same, with thresholds 4 and 12; the stronger test on every irreducible of every proper subgroup adds exactly a+b+j ≥ 0 for SL₂(5) (B14, B16) | **Converge on the shared tests.** [computed] The extra inequality belongs to a test family W19-6P2 did not consider. |
| Diagonal Rankin–Selberg tests | "Even every diagonal Rankin–Selberg order test is insufficient" (W062) | Nonnegativity for all reducible self-squares excludes every pole at a base-regular point; with base order four the minimizers pass (B18, B19) | **Diverge in wording; reconciled.** Both are true on their own domains. See §2.3. |
| Twists | Coefficientwise positivity of twists is false; no global all-twist model is built (W068, W069) | A synthetic Euler system keeps the pole while all nontrivial finite Dirichlet twists are entire and zero-free (B20) | **Compatible.** The benchmark goes further, in a synthetic system, at paper level. |
| Symmetric powers | Not treated | The minimizers survive Sym^k for all k ≥ 2 (B17) | [computed] Verified with a Newton-difference criterion on every residue class. |

### 1.4 Part IV — heights, septic, sum–product

| Question | W19-6P2 | Benchmark | Ruling |
|---|---|---|---|
| Fixed E¹² presentation | Scaling by a rational cancels by the product formula; a rescaled metric is a formal countermodel (W072–W075) | Same (B22) | **Converge.** [computed] [read] |
| Septic invariants | Smooth, integral, K = O(3), K² = 63, c₂ = 189, 147 lines (W076–W082) | Same, plus χ = 21, p_g = 20, K+D = 7H (B23) | **Converge.** [computed] Noether's formula holds: (63+189)/12 = 21. |
| General type | Explicit literal `IsGeneralType` witness with n = 2, m = 1 (W081) | Log general type | **Compatible.** [read] W19-6P2 is more explicit on the literal predicate. |
| Low-genus curves | None constructed, none excluded in all degrees (W085) | Kummer lift formula, pencil obstructions, three exact searches: 111,930 + 14,400 + 316,251 = 442,581 configurations at degrees 14, 22, 56 (B24–B26) | **Compatible.** [computed] The three searches are reproduced with another prime and independent curve arithmetic: no dependent configuration. The 54 seventh powers at degree 56 are even linearly independent. These are finite exclusions only. |
| FourTerm receiver at N = 7 | Literal bound; not supplied by general type (W086) | Printed field term stays open | **Converge.** [read] |
| Sum–product | Literal n = 0 instance, positive-real 4/3 bound, heights not controlled; "no genuine full cross-archive reduction is established" (W090–W098) | Conditional theorem: loss K_d·N^(10/11), balanced growth N^(12/11); "weak cross-archive implication PROVED" (B29, B30) | **Diverge; adjudicated for W19-6P2.** See §2.1. |

### 1.5 Divergence register

| # | Topic | Ruling |
|---|---|---|
| D1 | Scope of Part I (four-branch covers of the line against one-point covers of the elliptic curve) | No conflict. Both are negative results on disjoint classes. |
| D2 | Reason the Part II example does not contradict the receiver | Benchmark correct; W033 QUALIFIED. |
| D3 | Counting conventions in Part III | No conflict. Both reproduced. |
| D4 | Whether diagonal Rankin–Selberg tests can exclude the pole | Both correct on their domains; W062 QUALIFIED for the missing base-order condition. |
| D5 | Proper-subgroup irreducible test, symmetric powers, synthetic twist system | Benchmark only. First two VERIFIED, third QUALIFIED as paper-level. |
| D6 | Conditional thickness inequality, small-degree obstruction, literal general-type witness, positive-real 4/3 | W19-6P2 only. All VERIFIED. |
| D7 | Septic finite searches | Benchmark only. VERIFIED. |
| D8 | Sum–product bridge | Derivation VERIFIED (B29); significance REFUTED (B30); W098 stands. |

## 2. Key adjudications

### 2.1 The sum–product bridge (B29–B31, W098)

Write a, b, c for the sizes of A, B, C, all at most N, and T = min(a·b/#(A+B), a·c/#(AC)). The printed clause `ThreeSets` asks for T < N^(1/(n+1)) for every n, once N exceeds a tower. [ErdosSzemeredi 43–54](../../statements_only/statements_only/ErdosSzemeredi.lean#L43-L54)

**The benchmark's derivation is correct.** [derived] [computed] Assume a uniform bound G on the rational points of the genus-three quartics αX⁴ − βY⁴ = t over fields of degree at most d. Then the additive energy satisfies a·b·T ≤ E ≤ a·b + G·q²·b·(b−1), where q is the number of classes of A modulo fourth powers. The fivefold product set gives q ≤ 4a⁴c/T⁵. Hence T¹⁰·(T−1) ≤ 16·G·N¹⁰ and T ≤ K_d·N^(10/11) with K_d = max(2, (32G)^(1/11)). Every step was derived again and tested on rational sets. The premises are read correctly: `degreeBound` at genus 3, its sharp form, and the `Count` clause of `UniformBombieriLang`.

**Its conclusion does not need the premise.** [derived] [literature] Let 0 ∉ C. Take the #(A+B)·#(AC) points of (A+B) × (AC) and the b·c distinct lines y = γ(x − β) with β ∈ B, γ ∈ C. Each line contains the a points (α+β, αγ). So there are at least a·b·c incidences. If X points and Y lines have at most C·(X^(2/3)·Y^(2/3) + X + Y) incidences, one of the three terms is at least a·b·c/(3C), and each case gives

T⁴ ≤ 27·C³·N³, that is T ≤ (3C)^(3/4)·N^(3/4).

This is Elekes's argument in its three-set form. The constant is C = 5/2 over ℝ (Pach, Radoičić, Tardos and Tóth) and C = 10^60 over ℂ (Tóth), and every number field embeds in ℂ. For equal sets it gives growth N^(5/4)/(3C)^(3/4).

| Loss bound for T | Balanced growth | Source | Status |
|---|---|---|---|
| K_d·N^(10/11) | N^(12/11) | Benchmark, quartic twists | Conditional on a uniform point count |
| N^(9/10) | N^(11/10) | Best exponent of the same method: twists αX^p − βY^q = t with (p,q) = (2,5) or (3,4) | Conditional |
| (3C)^(3/4)·N^(3/4) | N^(5/4) | Line incidences | Unconditional, every number field |
| not applicable | N^(4/3) up to a logarithm | W19-6P2 for positive reals (Solymosi's argument, W093); Konyagin and Rudnev over ℂ | Unconditional, equal sets only |
| N^(1/2) | N^(3/2) | First nontrivial printed clause, n = 1 | Open |

[computed] **The implication holds for every N, not only asymptotically.**
- Real fields: T ≤ min(N, (7.5·N)^(3/4)) ≤ 2·N^(10/11) for every N. The trivial bound covers N ≤ 2048 and the incidence bound covers N ≥ 172. Since K_d ≥ 2, this is the benchmark's inequality.
- All number fields: the benchmark's bound is trivial for N ≤ K_d¹¹ = 32·G_d. Beyond that it follows from (3·10^60)³ ≤ 32·G_d. This holds in all three variants, because G_d is at least ack(37,9), ack(11,9) or ack(23,5), each at least ack(4,2) = 2^65536 − 3.

**Consequences.**
- The statement "UniformMordellCount ⇒ T ≤ K_d·N^(10/11)" is true, and so is the same statement with the premise deleted. It transfers no strength and is not a partial reduction of `ErdosSzemeredi`. The benchmark's sentences that this is "a genuine weaker exponent across the entire archive domain" and that it "refutes the claim that no nontrivial partial reduction can enter the sum–product family" are REFUTED (B30). Its own remark that no generating-set count changes is correct.
- The bound is weaker than the trivial T ≤ N unless N > 32·G_d ≥ 32·ack(37,9), and it reaches no printed clause beyond n = 0. Neither does the incidence bound: n = 1 needs T < N^(1/2).
- W19-6P2's unconditional 4/3 on positive reals already exceeds the benchmark's conditional 12/11 on that domain.
- The prompt asked for a genuine reduction or a separation argument. The comparison 3/4 < 9/10 is quantitative evidence for the second: on this problem the incidence input gives more than the point-count input can give by the twist method. It is not a proof of independence.
- [read] **Downstream wording.** The W19-6P3 prompt describes the cluster as "recently bridged at `12/11` from uniform genus-3 point counts". The blind benchmark for that prompt, committed after the pin at `cc78e1d`, lists the same two exponents as its test from cluster 1 to cluster 7, under the link text "Weak incidence bridge". An untracked Lean consumer in the working tree states both bounds as conditional lemmas. All three are accurate only as conditional restatements of a bound weaker than known theorems. [W19-6P3 prompt](web_ui_prompts/prompt_w19_6p3.md#L24) · [Blind benchmark for W19-6P3, inter-cluster test](astra_w19_blind_twin_w19_6p3_benchmark.md#L220)
- [read] **Convergence with the benchmark lane's own follow-up.** A later note of the same lane, committed after the pin at `6ac485a`, records the same incidence bound N^(3/4) and the same optimum 9/10 of the twist method. Its further conditional exponent 6/5 for equal sets is also below the unconditional 5/4. The derivation here was completed independently before that note was committed, and the note is not used as evidence. What this audit adds is the explicit constants, the comparison for every N, and the ruling on B30. [Later note, summary row](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L8) · [Optimum 9/10](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L37) · [Incidence argument](astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md#L102)

### 2.2 Part II: which premise protects the receiver (W033, B10)

[read] The receiver quantifies over every frame system. It needs the product premise `hle` and the strict height premise `hlt`, and then asserts a normal of height at most 4^r·(r+1)²·(1+h_list). [EffectiveSubspace 61–68](../../statements_only/statements_only/EffectiveSubspace.lean#L61-L68)

[computed] At x = (1,t,t²,t³,t⁴) with t = 2^m:
- With the five coordinate forms at the infinite place only, the product is t^(−10). The premise needs t^(−20−4/(n+1)), so it fails. This is W19-6P2's computation, and it is right.
- With the benchmark's frames (coordinate basis at ∞ and 2, e₀+e₁ at the primes of t+1, e₀+e₂ at the primes of t²+1) the product is exactly t^(−20)/((t+1)(t²+1)). The premise then holds for every n ≥ 1 and fails only for n = 0. Checked with explicit p-adic values for m ≤ 16.
- The least normal has height log t, which exceeds 36864 at m = 80000. The conclusion fails there.
- The receiver is still not contradicted, because `hlt` fails: `singleBound` is 2 to a power of at least 208^85, and `hlt` fails for every m up to `singleBound`/(4·ln 2).

So "the approximation premise fails" is true for W19-6P2's example and is not the general reason. The prompt's baseline already recorded that the premise can hold at such points. What separates this family from a counterexample to the receiver is the height threshold. W19-6P2's conclusion, that the implication is neither proved nor refuted, is unaffected.

### 2.3 Part III: the base-order dichotomy (W062, B18, B19)

Let M be the matrix of orders of the products χ_i·χ_j. A representation ρ with multiplicities x has self-square order xᵀMx. Nonnegativity for every representation is copositivity of M. [derived]

- **Base order 0.** If the base zeta function does not vanish and some irreducible has a pole, then m·1 ⊕ ρ has self-square order −2m + M_ρρ, negative for large m. Every pole is excluded. This is the benchmark's theorem (B18), and it is correct. [computed]
- **Base order ≥ 1.** Poles can survive every self-square test. W19-6P2's two vectors are of this kind, with base orders 3 and 4.

[computed] Exact thresholds, with the target at order −1 and all linear tests satisfied:

| Group | Order vector | All self-squares nonnegative from base order | Class function nonnegative from base order |
|---|---|---|---|
| A₅ | (t,−1,1,0,1) | 1 | 3 (W19-6P2's vector) |
| A₅ | (t,−1,1,1,0) | 2 | 4 |
| SL₂(5) | (t,−1,0,0,0,0,0,0,1), the single 6s zero | 2 | 4 (W19-6P2's vector) |
| SL₂(5) | (t,−1,0,0,1,0,0,0,1), zeros at 3b and 6s | 1 | 1 |

At base order 1 the single 6s zero fails on 2·1 ⊕ 3·2a ⊕ 2·3b. Exactly four two-zero vectors of SL₂(5) pass all tests at base order 1.

W062 is QUALIFIED because its sentence has no base-order condition. The benchmark's "base order four" (B19) is true and not sharp. W19-6P2's A₅ vector already works at 3, and copositivity needs only 1 or 2.

[read] The W19-6P3 prompt, committed after the pin, asks whether a pole can survive all reducible self-square tests at a zero of the base zeta function. For the order problem the table answers it: yes, already at a simple zero, in both groups. [W19-6P3 prompt, Part I](web_ui_prompts/prompt_w19_6p3.md#L33-L35)

[read] [computed] **Convergence with the blind benchmark for W19-6P3.** That benchmark was committed at `cc78e1d`, after the table above was computed, and is not used as evidence. It gives the same answer by the same copositivity criterion, and the two computations agree wherever they overlap:
- It permits (1,−1,1,0,1) for A₅ at base order 1, and its formula needs base order 2 for (t,−1,1,1,0). Both match the table.
- It rejects the single 6s zero at base order 1 on the same face (1, 2a, 3b), with the witness 1 ⊕ 2·2a ⊕ 3b of order −2, and it accepts the zeros at 3b and 6s. Both match. A double 6s zero does not help at base order 1 either.
- Its own minimal vector for SL₂(5) is a single 4s zero, (1,−1,0,0,0,0,1,0,0). That vector passes every self-square and the eleven inequalities here as well. It fails the first compositum inequality with value −2. The difference is one of test families: its table imposes the self-square and monomial tests and not the literal compositum clause.
- Its formulas cover every pole depth and every base order, which goes beyond the table above. They were not audited here. [Blind benchmark for W19-6P3, sharp compensation](astra_w19_blind_twin_w19_6p3_benchmark.md#L33-L48)

### 2.4 Smaller qualifications in W19-6P2

- **W002.** The certificate bundle cannot be audited because it was not collected. This concerns custody, not mathematics.
- **W021.** The tuple ((1234),(1234),(123),(124)) has product one when composed right to left, generates S₄ and gives genus two. The numbers 3,3,2,2 are the Riemann–Hurwitz contributions. The ramification indices are 4,4,3,3. The reply rightly calls the tuple a candidate, not a constructed family.

### 2.5 What stays at paper level in the benchmark

| Claim | Certified here | Not certified |
|---|---|---|
| B01 floors | Adjunction identity, envelope, monotone bounds, minimum over 5,603 profiles, origami profiles and towers | Determinant comparison, collar estimate, cylinder thickness (Wave 17 proofs) |
| B04 wild primes | Different exponent e−1+e·v_p(e) for x^e − p in nine cases | Uniformity of the fallback cost in fixed degree |
| B07 dense-open estimate | Weights 15 and 10, coefficients 5 and 10/3 | Regular extension over all divisors, the gain 10D, the application of Vojta |
| B09 ruled class | The example: J ≠ 0, B = 0 | The class estimate for ruled surfaces |
| B20 synthetic Euler system | Main-term calculus | Quadrature and normal convergence; the system is synthetic by design |
| B25 pencil obstructions | Budget arithmetic 60 = 12·5 and surplus 2 | The geometric obstruction arguments |

## 3. Claim ledger of W19-6P2

Line references are to the reply. The table is generated from the verifier's claim data, and the verifier checks that every row here carries the same verdict and that every claim is backed by a check that ran.

| ID | Lines | Claim of W19-6P2 | Verdict | Basis and remarks |
|---|---|---|---|---|
| W001 | *L16–L20* *(private archive)* | Archive custody: 346,624 bytes, 41 Lean members, SHA-256 `fc095790…f594a8`. | **VERIFIED** | Recomputed; the 41 regular members equal the blobs at the pin. |
| W002 | *L22–L28* *(private archive)* | The attached report, certificate bundle and results file hold complete proofs and exact certificates, replayable with `verify.py`; every check passed. | **QUALIFIED** | Not auditable: the three attachments are absent from the collected record, which holds the reply text only. Nothing here relies on them; every mathematical statement was derived again. |
| W003 | *L38* *(private archive)* | The operative statement is `BoundsWith` (BMY 280–288); no separate c₁² ≤ 3c₂ formula is printed. | **VERIFIED** | Literal; the file has no Chern-number, Green or Arakelov term. |
| W004 | *L40–L75* *(private archive)* | Definitions of e, κ (area scale 2), δ, Δ, S, and the four bounds with multipliers 2g−2+ε, 4g+2+ε, (1+ε)·min(2g−2, 3ν), τ+ε and ((2g+1)/(g−1))·τ+ε. | **VERIFIED** | All four rows match the source text. |
| W005 | *L77* *(private archive)* | The first-row minimum is taken in ℕ∞ and then converted to a natural number. | **VERIFIED** | Literal (`toNat`). |
| W006 | *L79–L91* *(private archive)* | Table of nine literal requirements (curve, genus, `IsDualising`, `IsNodal`, charts, model, stability, integrals, weighted nodes) with line ranges. | **VERIFIED** | Each range holds the named definition. |
| W007 | *L93–L100* *(private archive)* | ν is an infimum of node counts over local models; τ uses reciprocal thicknesses through ρ; neither equals the thickness-weighted `nodeSum`. | **VERIFIED** | Literal; the benchmark makes the same distinction. |
| W008 | *L104–L108* *(private archive)* | Degree identity D_m(1) = D_m(2) + [E:ℚ]·(r_m·m/2)·log 2. | **VERIFIED** | Line 209 with a = 2. |
| W009 | *L110–L118* *(private archive)* | r₁ = g and r₂ = 3(g−1), hence κ = (D₂(1) − D₁(1))/[E:F] − [F:ℚ]·(5g/2 − 3)·log 2. | **VERIFIED** | Exact algebra from `RankEq` and line 209. |
| W010 | *L124–L132* *(private archive)* | ρ(g,s) = 3s for 3s ≤ g−1, and 2(g−1) − (g−1)²/(3s) otherwise. | **VERIFIED** | Literal. |
| W011 | *L134–L144* *(private archive)* | 0 ≤ ρ ≤ min(3s, 2(g−1)) for s ≥ 0, by 3s − ρ = (3s − (g−1))²/(3s) on the second branch. | **VERIFIED** | Identity and bounds checked exactly on a rational grid; both branches agree at 3s = g−1. |
| W012 | *L146–L152* *(private archive)* | A local model with positive node thicknesses m_j gives τ ≤ ρ(g, Σ 1/m_j) ≤ 3·Σ 1/m_j. | **VERIFIED** | τ is an infimum of a set bounded below by 0 that contains this value. |
| W013 | *L154–L156* *(private archive)* | Localizing a global stable model over ℤ gives admissible local models; a node-free prime has ν = 0, so S ⊆ T. | **VERIFIED** | Paper proof read against `IsModel`, `IsChart`, `nu`: properness, flatness, reducedness and both chart conditions are stable under this base change. |
| W014 | *L158–L162* *(private archive)* | 3(2g+1)/(g−1) = 6 + 9/(g−1). | **VERIFIED** | Exact. |
| W015 | *L164–L175* *(private archive)* | Conditional all-prime inequality: Σ_{p∈T} Σ_j (m_{p,j} − (6+9/(g−1))/m_{p,j})·log p ≤ ε·Σ_{p∈T} log p + A(g,1,n). | **VERIFIED** | Follows from row four with F = E = ℚ; the chain of inequalities was replayed exactly on random rational data. |
| W016 | *L177–L179* *(private archive)* | Scope: the primes 2 and 3 stay in the sum; no use after a field extension; not an abc or Szpiro improvement. | **VERIFIED** | Correct reading; wild primes are not dropped. |
| W017 | *L183–L189* *(private archive)* | A connected degree-d cover of ℙ¹ with at most four branch points has 2g−2 = −2d + Σ(d − r_i) ≤ 2d − 4, so g ≤ d − 1. | **VERIFIED** | Riemann–Hurwitz; maximum attained, checked for d ≤ 7. |
| W018 | *L193* *(private archive)* | Degree two cannot reach g ≥ 2. | **VERIFIED** | g ≤ 1. |
| W019 | *L194* *(private archive)* | In degree three, g ≥ 2 forces four profiles (3) and geometric monodromy C₃. | **VERIFIED** | All 6 admissible tuples in S₃ generate a group of order 3. |
| W020 | *L196–L202* *(private archive)* | y³ = x(x−1)(x−λ)² has genus two, is totally ramified at 0, 1, λ, ∞, is cyclic over ℚ(ζ₃) and not Galois over ℚ. | **VERIFIED** | Exponents 1, 1, 2, −4 are prime to 3; [ℚ(ζ₃):ℚ] = 2 does not divide 3. |
| W021 | *L204–L210* *(private archive)* | The tuple ((1234),(1234),(123),(124)) has product one, generates S₄, has “ramification indices 3,3,2,2” and genus two; it is a candidate, not a constructed family. | **QUALIFIED** | Product one (composing right to left), the group S₄ and genus two are confirmed. The numbers 3,3,2,2 are the Riemann–Hurwitz contributions d − r_i; the ramification indices are 4,4,3,3. |
| W022 | *L214* *(private archive)* | Part I conclusion: no construction improves 35/33 or 71/11, and no universal lower barrier above 1 or 6 is proved. | **VERIFIED** | Agrees with the benchmark. No barrier is claimed broken, so there is no proof to fault. |
| W023 | *L216–L222* *(private archive)* | BMY gives an existential computable A(g,d,n), whereas rational ABC fixes K_n = tower₃(12n+90). | **VERIFIED** | Literal. |
| W024 | *L230–L236* *(private archive)* | The receiver bounds the normal by 4^r·(r+1)²·(1+h_list), not by a universal 6400·(1+h_list). | **VERIFIED** | Literal. |
| W025 | *L238–L244* *(private archive)* | Coefficients 144, 1024, 6400, 36864, 200704 for r = 2,…,6. | **VERIFIED** | Exact. |
| W026 | *L246–L253* *(private archive)* | Threshold B(r,R,d,n) = 2^((16(r+R+1))^(3r+70)·(d+1)⁷·(n+1)⁶·(⌊log₂((d+1)(n+1))⌋+1)⁷). | **VERIFIED** | Literal `singleBound`. |
| W027 | *L255–L265* *(private archive)* | The premise is the strict inequality B·(1 + h_list + log abs(disc K) + Σ_{v∈T} log Nv) < h(x); another cutoff needs a comparison. | **VERIFIED** | Literal. |
| W028 | *L269–L289* *(private archive)* | F = [1:u:u²:v:uv] is a smooth graph over the affine plane, inside three quadrics of coefficient mass two. | **VERIFIED** | The three quadrics vanish identically on F. |
| W029 | *L291–L295* *(private archive)* | det[F, F_u, F_v, F_uu, F_uv] = −2 and F_vv = 0. | **VERIFIED** | Symbolic. |
| W030 | *L297–L298* *(private archive)* | The Gauss map of this surface has full rank two. | **VERIFIED** | Second fundamental form (1,0), (0,1), (0,0) in the normal basis F_uu, F_uv; no tangent direction is killed. |
| W031 | *L300–L322* *(private archive)* | At x_t = [1:t:t²:t³:t⁴] the least height of a rational normal is exactly log t, attained by (t,−1,0,0,0). | **VERIFIED** | Digit argument, and exhaustive search over all integer vectors with entries below t for t ≤ 6. |
| W032 | *L324* *(private archive)* | So bounded exceptional equations plus full Gauss rank do not give a uniformly small normal. | **VERIFIED** | Follows from W028–W031. |
| W033 | *L326–L332* *(private archive)* | This does not refute Vojta ⇒ EffectiveSubspace: with the five coordinate forms and no finite place the product is t^(−10) against the required t^(−20−4/(n+1)); “the approximation premise fails”. | **QUALIFIED** | Right for those forms, and the conclusion is right. But the receiver quantifies over all frames: with the benchmark's unimodular frames at ∞, 2 and the primes of t+1 and t²+1 (t = 2^m) the product premise holds at the same points for every n ≥ 1. What keeps the example compatible with the receiver is the strict height threshold, which fails for every m up to singleBound/(4·ln 2). The stated reason is therefore not the general one. |
| W034 | *L336* *(private archive)* | Vojta's `Bounded`/`Exceptional` clauses (22–26, 312–314) control polynomial complexity and exceptional supports, not bounded-height hyperplane containment. | **VERIFIED** | Literal; same reading as the benchmark. |
| W035 | *L338–L340* *(private archive)* | The rank-five and all-rank implication stays open. | **VERIFIED** | No proof is claimed, so there is no hidden gap; the benchmark agrees. |
| W036 | *L348* *(private archive)* | ArtinHolomorphy 27–40 defines Euler factors from inertia invariants, Frobenius and determinants; 42–51 asks for an entire function equal to the Euler product on Re s > 1. | **VERIFIED** | Literal. |
| W037 | *L350–L355* *(private archive)* | DedekindConjecture has an entire-quotient clause (10–13) and an entire compositum clause (15–20), conjoined at 22. | **VERIFIED** | Literal. |
| W038 | *L357* *(private archive)* | ERH (8–12) locates zeros but gives neither simplicity nor disjointness. | **VERIFIED** | Literal. |
| W039 | *L359* *(private archive)* | Scope: the results classify integer local-order vectors under the specified linear tests, not globally realizable systems. | **VERIFIED** | Accurate scope. |
| W040 | *L363–L376* *(private archive)* | Order functional and monomial row M(H,λ)_i = (1/#H)·Σ_h χ_i(h)·conj λ(h). | **VERIFIED** | Frobenius reciprocity; all rows recomputed. |
| W041 | *L378–L388* *(private archive)* | Quotient rows p(H) − p(G) and p(J) − p(H); compositum row c(H,J) = p(H∩J) + p(⟨H,J⟩) − p(H) − p(J). | **VERIFIED** | Matches the two Dedekind clauses inside a fixed Galois closure. |
| W042 | *L390–L404* *(private archive)* | Every coordinate of c(H,J) is nonnegative. | **VERIFIED** | Proof correct; least entry over all pairs of subgroups is 0. |
| W043 | *L406–L423* *(private archive)* | A₅: monomial tests plus fixed-base quotients are equivalent to t, c, d ≥ 0, a+b ≥ 0, a+c+d ≥ 0, b+c+d ≥ 0. | **VERIFIED** | Both directions with explicit rational certificates; all six irredundant. |
| W044 | *L425–L427* *(private archive)* | A₅: all tower quotients and all compositum rows leave the same cone. | **VERIFIED** | 22 tower rows and 28 compositum rows lie in it. |
| W045 | *L429–L433* *(private archive)* | A₅ with a = −1 and the rest nonnegative: exactly b ≥ 1 and c+d ≥ 1. | **VERIFIED** | Exhaustive on a box. |
| W046 | *L435–L439* *(private archive)* | A₅: the only minimum two-zero vectors are (0,−1,1,1,0) and (0,−1,1,0,1). | **VERIFIED** | Same two vectors as the benchmark. |
| W047 | *L441–L461* *(private archive)* | SL₂(5): monomial tests plus fixed-base quotients are equivalent to eleven inequalities. | **VERIFIED** | Identical to the benchmark's eleven after renaming g,h ↔ h,j; all irredundant. |
| W048 | *L463* *(private archive)* | SL₂(5): tower quotients add nothing. | **VERIFIED** | 40 tower rows lie in the cone. |
| W049 | *L465–L471* *(private archive)* | SL₂(5): the compositum clause adds precisely Q = 2a+2b+c+d+3g+2h ≥ 0 and Q+4e+4f ≥ 0. | **VERIFIED** | Four primitive compositum rows leave the eleven-facet cone; these two generate them; all thirteen are irredundant. |
| W050 | *L474–L491* *(private archive)* | Witnesses: two subgroups of order 3 (and two of order 5) in SL₂(𝔽₅) with trivial intersection that generate the group. | **VERIFIED** | The four matrices give exactly the two new rows. |
| W051 | *L493–L499* *(private archive)* | SL₂(5) with a = −1 and the rest nonnegative under all tests: exactly f+h ≥ 1 and 2b+c+d+3g+2h ≥ 2. | **VERIFIED** | Exhaustive on a box. |
| W052 | *L502–L515* *(private archive)* | One-zero compensations: 4s or 6s without the compositum clause, only 6s with it (Q = −2 and Q = 0). | **VERIFIED** | Same conclusion as the benchmark. |
| W053 | *L519–L528* *(private archive)* | Method: groups rebuilt from scratch, 59 and 76 subgroups, all linear characters, tables certified by orthogonality and central convolution identities. | **VERIFIED** | Replicated independently; the response's own files are not in custody (W002). |
| W054 | *L530–L536* *(private archive)* | Both directions are proved by nonnegative rational identities, so the cones hold for all real vectors. | **VERIFIED** | An explicit identity is produced here for every tested row. |
| W055 | *L538–L543* *(private archive)* | Primitive tested rows: 23 and 45 for A₅, 38 and 95 for SL₂(5). | **VERIFIED** | Reproduced exactly. |
| W056 | *L549–L565* *(private archive)* | With ord_H(ψ) = ord_G(Ind ψ), induction in stages turns every intermediate-field monomial test into a monomial test over G. | **VERIFIED** | Transitivity of induction. |
| W057 | *L567–L571* *(private archive)* | With the stabilization baseline, subgroup-level stabilized-tensor tests add no new local inequality. | **VERIFIED** | Valid deduction from the accepted baseline. Independently: for A₅ every induction of an irreducible of a proper subgroup lies in the cone; for SL₂(5) all subgroup tensor rows up to exponent 40 lie in it except exponent 1 of the two-dimensional rational character of SL₂(3). |
| W058 | *L575–L593* *(private archive)* | A₅ vector (3,−1,1,0,1): Θ has class values 8, 2, 4, 3−√5, 3+√5, all positive. | **VERIFIED** | Exact in ℚ(√5). |
| W059 | *L595–L614* *(private archive)* | SL₂(5) vector (4,−1,0,0,0,0,0,0,1): Θ has values 8, 4, 3, 5+φ, 3−φ, 5, 6−φ, 2+φ, 0, all nonnegative. | **VERIFIED** | Same multiset of nine values. |
| W060 | *L616–L623* *(private archive)* | For every representation ρ, ord(ρ⊗ρ*) = (1/#G)·Σ_g Θ(g)·abs(χ_ρ(g))² ≥ 0 for these vectors. | **VERIFIED** | Pointwise nonnegativity of Θ. |
| W061 | *L625* *(private archive)* | Both vectors satisfy every monomial, quotient and compositum inequality while the target keeps order −1. | **VERIFIED** | Checked against all 6 and 13 facets. |
| W062 | *L573–L627* *(private archive)* | “Even every diagonal Rankin–Selberg order test is insufficient”: a stronger obstruction than one tensor square. | **QUALIFIED** | True only where the base zeta function vanishes: the two vectors use base order 3 and 4. At base order 0 the same family of tests excludes every pole (use m·1 ⊕ ρ), as the benchmark proves. Exact thresholds found here: base order 1 suffices for A₅ and, with two compensating zeros, for SL₂(5); the single 6s zero needs base order 2. |
| W063 | *L629–L633* *(private archive)* | Under the full Dedekind tests the single-pole stratum has regular-character order at least 4 in both groups. | **VERIFIED** | Minimum 4 in both; without the compositum clause it is 2 for SL₂(5). |
| W064 | *L635* *(private archive)* | A multiplicity bound ord ζ_E ≤ 3 would exclude that stratum; the ERH clause gives none. | **VERIFIED** | Follows from W063; literal reading of ERH. |
| W065 | *L639–L649* *(private archive)* | Separation: the tests force n_j ≥ 0 exactly when e_j lies in the cone of test rows; otherwise a rational separating vector exists. | **VERIFIED** | Farkas duality. Forced coordinates: 1, 4, 5 for A₅ and 1, 4, 5, 6s for SL₂(5). |
| W066 | *L651–L653* *(private archive)* | The boundary concerns the specified linear tests only; the all-twist, zero-spacing and Booker condition is not yet a defined axiom. | **VERIFIED** | The benchmark says the same. |
| W067 | *L657* *(private archive)* | The prime-power coefficients of the logarithm of a diagonal self-product are nonnegative. | **VERIFIED** | Inertia average of a squared absolute value. |
| W068 | *L658* *(private archive)* | Coefficientwise positivity of every twist is false: the real character modulo 4 is −1 at 3. | **VERIFIED** | χ₄(3) = −1. |
| W069 | *L660* *(private archive)* | Scope: no global all-twist model is built and no pole of an actual Artin L-function is exhibited. | **VERIFIED** | Accurate scope. |
| W070 | *L668* *(private archive)* | `finLogNorm` keeps its base-change infimum (LangSilverman 75–84); the E¹² theorem concerns a fixed-field presentation. | **VERIFIED** | Literal. |
| W071 | *L670* *(private archive)* | `Regular` (line 35) controls the archimedean integrals, not summability of the finite terms. | **VERIFIED** | Literal. |
| W072 | *L679–L693* *(private archive)* | Scaling by q ∈ ℚ^×: archSqNorm scales by q², and finLogNorm_p shifts by −v_p(q)·log p through the bijection c ↦ qc of witnesses. | **VERIFIED** | Read against `InLogLattice`, `logNormSet`, `normalizedLogAbs`. |
| W073 | *L695–L703* *(private archive)* | By the product formula F ↦ F − log abs(q) and A ↦ A + log abs(q), so −(F+A) is unchanged. | **VERIFIED** | Exact on sample rationals. |
| W074 | *L705–L717* *(private archive)* | h_F(E) ≤ C·log N_E + D is equivalent to A ≥ −F − 12C·log N_E − 12D, which the presentation does not supply. | **VERIFIED** | Exact algebra. |
| W075 | *L719–L728* *(private archive)* | Formal obstruction: ℤ with norm e^(−T) has arbitrary degree T while determinant degrees stay additive; not an elliptic-curve counterexample. | **VERIFIED** | Same countermodel as the benchmark. |
| W076 | *L734–L743* *(private archive)* | X_c: Σ c_i·X_i⁷ = 0 in ℙ³ is a smooth projective surface. | **VERIFIED** | The partials have no common projective zero. |
| W077 | *L745–L752* *(private archive)* | X_c is geometrically integral (w⁷ = P(u,v) with P squarefree, Kummer degree seven). | **VERIFIED** | gcd(P, P_u) and gcd(P, P_v) are 1. |
| W078 | *L754–L767* *(private archive)* | K_X = O_X(3). | **VERIFIED** | Adjunction. |
| W079 | *L769–L773* *(private archive)* | K_X² = 63. | **VERIFIED** | 9·7. |
| W080 | *L775–L786* *(private archive)* | c(T_X) = 1 − 3H + 27H², so c₂(X) = 189. | **VERIFIED** | Series arithmetic; Noether gives χ = 21 = 1 + p_g with p_g = 20. |
| W081 | *L790–L804* *(private archive)* | η = du∧dv/(7c₃w⁶) and the cubics X₀³, X₀²X₁, X₀²X₂ give η, uη, vη: the literal `IsGeneralType` holds with n = 2, m = 1. | **VERIFIED** | Read against the definition; regularity at every divisorial valuation follows from the centre on the smooth surface. |
| W082 | *L808–L814* *(private archive)* | The pair-cancellation locus is exactly 147 lines, 49 for each of the three partitions. | **VERIFIED** | Also checked point by point over 𝔽₂₉. |
| W083 | *L816* *(private archive)* | Literal Bombieri–Lang gives `PointsNotDense` only and does not identify the exceptional curves with the 147 lines. | **VERIFIED** | Literal. |
| W084 | *L818* *(private archive)* | The octic also has ample K = O(4) and contains the baseline's off-diagonal elliptic quartic, so general type does not give hyperbolicity off the lines. | **VERIFIED** | Uses the accepted N = 8 baseline; the benchmark uses the same check. |
| W085 | *L820* *(private archive)* | Scope: no off-diagonal rational or elliptic curve on the septic is constructed, and none is excluded in all degrees. | **VERIFIED** | Accurate; the benchmark adds finite exclusions only. |
| W086 | *L822–L833* *(private archive)* | Receiver at N = 7: 7·logHeight(x) ≤ logHeight(c⁻¹) + ack(13,28)·count(supp c) + ack(13,[F:ℚ]+29)·(1 + log abs(disc F)); general type does not supply it. | **VERIFIED** | Literal; `count` is the source's log-norm sum over the support. |
| W087 | *L837* *(private archive)* | ErdosSzemeredi quantifies over number fields of degree at most d. | **VERIFIED** | Literal. |
| W088 | *L839–L851* *(private archive)* | `ThreeSets`: N₀(d,n) = tower₉(10⁹(n+1)²+d) and a strict disjunction with loss N^(−1/(n+1)). | **VERIFIED** | Literal. |
| W089 | *L853* *(private archive)* | `ManyTerms` has its own tower constant, and repetitions are allowed. | **VERIFIED** | Literal. |
| W090 | *L857–L863* *(private archive)* | In characteristic zero #(A+B) ≥ #A + #B − 1. | **VERIFIED** | Proof correct; also tested on rational and Gaussian sets. |
| W091 | *L865–L871* *(private archive)* | For n = 0 the first `ThreeSets` disjunct holds at the printed threshold. | **VERIFIED** | Exact for all sizes up to 40. |
| W092 | *L873* *(private archive)* | `ManyTerms` holds for h = 2, n = 0. | **VERIFIED** | Exponent 1 and constant at least 1. |
| W093 | *L877–L887* *(private archive)* | For positive real A with k = #A ≥ 2 and L = 1 + ⌊log₂ k⌋: #(A+A)²·#(AA) ≥ k⁴/(8L), hence max(#(A+A), #(AA)) ≥ (k⁴/(8L))^(1/3). | **VERIFIED** | Proof derived again; no violation on progressions and random rational sets. |
| W094 | *L889–L905* *(private archive)* | Proof steps: energy ≥ k⁴/#(AA); dyadic classes; consecutive rays give (m−1)·2^(2j) ≤ #(A+A)²; each class contributes at most 8·#(A+A)². | **VERIFIED** | Each step tested exactly on the same sets. |
| W095 | *L907* *(private archive)* | Scope: this covers positive rational sets, not the three-set or all-number-field receiver. | **VERIFIED** | Accurate scope. |
| W096 | *L911–L926* *(private archive)* | A_t = {1,t,…,t^(k−1)}, t ≥ 3: k elements, 2k−1 products, k(k+1)/2 sums, list height (k−1)·log t; cardinalities do not bound heights. | **VERIFIED** | Checked for k ≤ 8 and t ≤ 5. |
| W097 | *L928–L938* *(private archive)* | If all sizes are at most M and N₀(d,n) > M^(n+1), the first disjunct already holds. | **VERIFIED** | Exact. |
| W098 | *L940* *(private archive)* | No logical independence is proved, and no genuine full cross-archive reduction is established. | **VERIFIED** | Stands after the benchmark's conditional bridge was examined: the consequent of that bridge is unconditional (B30). |
| W099 | *L946–L955* *(private archive)* | List A: eight open gaps. | **VERIFIED** | All eight are still open in both documents. |
| W100 | *L957–L977* *(private archive)* | List B: ten proved claims at their stated scope. | **VERIFIED** | Each item restates verified claims; item 7 should carry the base-order restriction of W062. |
| W101 | *L981–L997* *(private archive)* | Gate C table: every anchor entry is 0, local or restricted; the baseline arrows are unchanged. | **VERIFIED** | Zero anchor inflation. |

## 4. Key-claim ledger of the benchmark

| ID | Lines | Claim of the benchmark | Verdict | Basis and remarks |
|---|---|---|---|---|
| B01 | [L45–L50](astra_w19_blind_four_chasm_benchmark.md#L45-L50) | Clean one-point elliptic covers: the direct row-three method costs at least 11/9 (Legendre) and 23/3 (modular pole), with equality at uniform index two. | **QUALIFIED** | Exact layer certified: K_j = S/12 from the adjunction identity, the envelope W ≥ L − G²n/(3M), both monotone bounds, and the minimum over all 5,603 profiles with M ≤ 30 (attained only by all-2 profiles). The geometric inputs (collar comparison, cylinder thickness) are pinned Wave 17 paper proofs outside this audit. It is a floor for one method, as the benchmark says. |
| B02 | [L52–L58](astra_w19_blind_four_chasm_benchmark.md#L52-L58) | Non-Galois examples S₃ (profile 3), D₅ and A₅ (profile 5): (g, K_j) = (2, 2/9), (3, 2/5), (3, 2/5), floors (4/3, 17/2) and (13/9, 28/3); invariant under étale towers. | **VERIFIED** | Permutations rebuilt; commutator profiles, groups of order 6, 10, 60 and the lifts by m = 2, 3 reproduced. |
| B03 | [L62](astra_w19_blind_four_chasm_benchmark.md#L62) | Baseline recap: W₀(1) = 35/18, S₀(3) = 4/3, W₀(3) = 11/6 give 35/33; remaining coefficient 11/36 gives 71/11 and 70/11. | **VERIFIED** | Exact from the literal ρ. |
| B04 | [L60](astra_w19_blind_four_chasm_benchmark.md#L60) | Wild primes: in fixed degree the fallback cost is at most (L+ε)·log p and the different exponent at most e−1+e·v_p(e). | **QUALIFIED** | Standard Eisenstein bound, equality for x^e − p; the uniformity argument is paper-level. |
| B05 | [L66](astra_w19_blind_four_chasm_benchmark.md#L66) | Receiver: product premise with exponent r+1/(n+1), strict height premise with `singleBound`, normal bound 4^r(r+1)²(1+h_list), list height with an adjoined 1. | **VERIFIED** | Literal; agrees with W024–W027. |
| B06 | [L68–L80](astra_w19_blind_four_chasm_benchmark.md#L68-L80) | Parabolic surface lemma: J′ = a⁴d²J, B′ = a³d⁴B, factor f⁵ under a change of trivialization, so JB² is a section of 15L+10K. | **VERIFIED** | Machine-checked as a polynomial identity for every parabolic second-order jet (generic f, a, b, d and their derivatives), not only on the test surface. |
| B07 | [L80–L86](astra_w19_blind_four_chasm_benchmark.md#L80-L86) | The scalar extends regularly over all divisors, gains 10D on the log model with multiplicity at least three, and Vojta gives M ≤ 5h_L + (10/3)(h_K + m_S(D)) + O(1) on a dense open set. | **QUALIFIED** | Paper-level, conditional on Vojta; only the weights 15/3 and 10/3 are recomputed. It does not close rank five, as the benchmark itself states. |
| B08 | [L88–L92](astra_w19_blind_four_chasm_benchmark.md#L88-L92) | Test surface s = (1, v, v²+2u, v³+6uv, v⁴+12uv²+12u²): s_vv = s_u, minors (288, 0, 0), full Gauss rank, c = 1. | **VERIFIED** | Symbolic. |
| B09 | [L94](astra_w19_blind_four_chasm_benchmark.md#L94) | Degenerate cases: for c = 0 the surface is ruled (example (1,u,v,uv,u²) with J ≠ 0, B = 0); a single normal line forces a hyperplane. | **QUALIFIED** | The example is W19-6P2's surface up to the order of coordinates, and J ≠ 0, B = 0 is confirmed. The class estimate for ruled surfaces is paper-level. |
| B10 | [L96](astra_w19_blind_four_chasm_benchmark.md#L96) | Developable example with determinant 12; at x = (1,t,…,t⁴), t = 2^m, unimodular frames give product t^(−20)/((t+1)(t²+1)) < t^(−21), least normal log t, above 36864 for m = 80000 while the height threshold fails. | **VERIFIED** | Exact for m ≤ 16 with explicit p-adic values; ln 2 bounded rigorously for m = 80000. |
| B11 | [L98–L100](astra_w19_blind_four_chasm_benchmark.md#L98-L100) | Vojta's polynomial witness may be nonlinear and gives no bounded linear factor; the rank-five implication stays open. | **VERIFIED** | Literal reading; agrees with W034–W035. |
| B12 | [L106–L118](astra_w19_blind_four_chasm_benchmark.md#L106-L118) | Classification: six and eleven inequalities; for a = −u exactly b ≥ u, c+d ≥ u (A₅) and f+j ≥ u (SL₂(5)); minimizer families, including the two-pole vector (0,−1,−1,0,0,0,0,0,1). | **VERIFIED** | Reproduced for u = 1, 2, 3 (A₅) and u = 1 (SL₂(5)). |
| B13 | [L122–L125](astra_w19_blind_four_chasm_benchmark.md#L122-L125) | Counts: 59 subgroups, 246 nested pairs, 17 monomial, 22 quotient, 33 combined rows; and 76, 389, 32, 40, 63. | **VERIFIED** | All ten numbers reproduced. |
| B14 | [L127–L129](astra_w19_blind_four_chasm_benchmark.md#L127-L129) | Subgroup transport by induction; tail certificate; thresholds 4 for the triplets and 12 for the spin doublets. | **VERIFIED** | Thresholds 4 and 12 reproduced with an own exact tail bound for all d ≥ 61; the benchmark's tail lemma itself was not needed. |
| B15 | [L131–L135](astra_w19_blind_four_chasm_benchmark.md#L131-L135) | Compositum clause: 28 rows inside the A₅ cone; 53 rows for SL₂(5) giving exactly two further irredundant inequalities; only the 6s zero survives. | **VERIFIED** | Identical to W049 and W052. |
| B16 | [L137](astra_w19_blind_four_chasm_benchmark.md#L137) | Inductions of all irreducibles of proper subgroups: 16 rows for A₅, all redundant; 32 for SL₂(5), needing exactly one new test a+b+j ≥ 0; the 6s witness survives. | **VERIFIED** | Reproduced; the exceptional row is the induction of the rational two-dimensional character of SL₂(3). |
| B17 | [L139–L144](astra_w19_blind_four_chasm_benchmark.md#L139-L144) | For the minimizers with compensation (3b, 5) and 6s, ord L(Sym^k V) ≥ 0 for every irreducible V and every k ≥ 2. | **VERIFIED** | Newton-difference criterion verified on every residue class modulo 30 and 60. |
| B18 | [L150–L151](astra_w19_blind_four_chasm_benchmark.md#L150-L151) | Nonnegativity for all reducible self-squares is copositivity of M_ij = b(χ_i·χ_j); at a base-regular point it excludes every pole; irreducible-square orders (0,0,2,1,2) and nine zeros. | **VERIFIED** | Exact copositivity test; certificate m·1 ⊕ ρ. |
| B19 | [L152](astra_w19_blind_four_chasm_benchmark.md#L152) | With base order four the two minimizers become pointwise nonnegative in both groups. | **VERIFIED** | True. Sharper here: pointwise nonnegativity needs base order 3 (A₅) and 4 (SL₂(5)); copositivity needs 1 and 2. |
| B20 | [L154–L173](astra_w19_blind_four_chasm_benchmark.md#L154-L173) | Synthetic Euler system: a target pole at 1/2 ± it survives with nonnegative self-square logarithms while every nontrivial finite Dirichlet twist is entire and zero-free. | **QUALIFIED** | Paper-level analytic construction. The main-term calculus was derived again; the quadrature and normal-convergence steps are not machine-checkable here. The system is synthetic, as stated. |
| B21 | [L175](astra_w19_blind_four_chasm_benchmark.md#L175) | Analytic boundary: the synthetic functions lack degree, gamma factors and zero counting; no Booker inequality is specified. | **VERIFIED** | Accurate scope; agrees with W066. |
| B22 | [L181–L185](astra_w19_blind_four_chasm_benchmark.md#L181-L185) | Fixed twelvefold: scaling by a unit of the field cancels by the product formula; lengths add; rescaling the metric is an exact countermodel. | **VERIFIED** | Agrees with W072–W075. |
| B23 | [L189–L196](astra_w19_blind_four_chasm_benchmark.md#L189-L196) | Septic: smooth, K = 3H, K² = 63, c₂ = 189, q = 0, p_g = 20, χ = 21, K+D = 7H, 147 cancelling lines. | **VERIFIED** | All recomputed; Noether's formula holds. |
| B24 | [L198–L202](astra_w19_blind_four_chasm_benchmark.md#L198-L202) | Kummer lift: 2g′−2 = m(2g−2+6b/7), d′ = me/7, with the cases (14,1,0,7 or 49), (22,0,2,7), (56,0,0,1) and the genus-36 lift of a conic. | **VERIFIED** | Riemann–Hurwitz; all listed cases recomputed. |
| B25 | [L204–L207](astra_w19_blind_four_chasm_benchmark.md#L204-L207) | Pencil obstructions at degrees 14 and 22, and a Wronskian budget with surplus 2 at degree 56. | **QUALIFIED** | Paper-level; only the budget arithmetic 60 = 12·5 and 2 is recomputed. |
| B26 | [L209–L217](astra_w19_blind_four_chasm_benchmark.md#L209-L217) | Three exact searches exclude 111,930 + 14,400 + 316,251 = 442,581 configurations; Δ_E = −1664; P = (0,0) has order seven. | **VERIFIED** | Recomputed with another prime and own curve arithmetic: no dependent configuration. The 54 seventh powers even have full rank 54. These finite dictionaries are weak evidence, as the benchmark notes. |
| B27 | [L219](astra_w19_blind_four_chasm_benchmark.md#L219) | A hidden off-lines rational or elliptic curve would violate even a free field-only bound; none is constructed. | **VERIFIED** | Logic correct. |
| B28 | [L223](astra_w19_blind_four_chasm_benchmark.md#L223) | Literal reading of both ErdosSzemeredi clauses. | **VERIFIED** | Agrees with W087–W089. |
| B29 | [L225–L251](astra_w19_blind_four_chasm_benchmark.md#L225-L251) | Theorem: UniformMordellCount gives min(#A·#B/#(A+B), #A·#C/#(AC)) ≤ K_d·N^(10/11), hence balanced growth K_d⁻¹·N^(12/11). | **VERIFIED** | As a conditional derivation it is correct: quartic injection, energy bound, Petridis step, class count and final algebra were each derived again and tested on rational sets. |
| B30 | [L251–L253](astra_w19_blind_four_chasm_benchmark.md#L251-L253) | Significance: “a genuine weaker exponent across the entire archive domain”; a partial arrow that “refutes the claim that no nontrivial partial reduction can enter the sum–product family” (verdict row: “weak cross-archive implication PROVED”). | **REFUTED** | The consequent holds with the premise deleted. The incidence argument of Elekes gives T ≤ (3C)^(3/4)·N^(3/4) in every number field, with C = 5/2 over ℝ (Pach–Radoičić–Tardos–Tóth) and C = 10^60 over ℂ (Tóth). This is at most K_d·N^(10/11) for every N: the benchmark bound is trivial up to N = 32·G_d, and (3·10^60)³ < 32·ack(4,2) ≤ 32·G_d. Balanced growth N^(5/4) likewise beats N^(12/11). An implication whose consequent is a theorem creates no dependency, and no printed clause beyond n = 0 is reached. ErdosSzemeredi stays isolated. |
| B31 | [L255](astra_w19_blind_four_chasm_benchmark.md#L255) | The same estimate follows from `UniformBombieriLang.Count` with G_d = ack(23, max(4,d)+1). | **VERIFIED** | Hypotheses of the printed clause read and met; same remark as B30 on its significance. |
| B32 | [L257–L266](astra_w19_blind_four_chasm_benchmark.md#L257-L266) | Inventory of 40 source statement lines. | **VERIFIED** | All 40 line numbers, and line 60 of the target, match the TAR. |
| B33 | [L290–L297](astra_w19_blind_four_chasm_benchmark.md#L290-L297) | Gate C table of the benchmark: six anchors, no universal arrow claimed. | **VERIFIED** | Zero anchor inflation. Its GEOM entry “count clauses ⇒ B6” is true but carries no strength (B30). |
| B34 | [L10](astra_w19_blind_four_chasm_benchmark.md#L10) | Custody: source commit `0a754b3`, 41 members byte-identical, prompt digest. | **VERIFIED** | Confirmed against that commit and the pin. |

## 5. Gate C strength ledger

[read] The six canonical anchors are those of the strength ledger. [Anchor table](../../STRENGTH_LEDGER.md#L14-L21)

| Anchor | Archive source | W19-6P2 | Benchmark | Audit finding | New universal arrow |
|---|---|---|---|---|---|
| `ANCHOR-ABC` | `AbcInequalityRationals.lean`, `tower 3 (12n+90)` | 0. A restricted BMY consequence, "not yet an abc or Szpiro improvement" | Literal BMY gives the supplied slopes with a free intercept (baseline); a method floor in ZFC | Slopes recomputed. The thickness inequality and the floor are a conditional consequence and a method bound. Neither reaches the printed tower statement. | 0 |
| `ANCHOR-AXD` | Wave 1 record, B20–B22 | 0 | No modular-degree inequality derived | Nothing in either document bears on it. | 0 |
| `ANCHOR-ERH` | `ExtendedRiemannHypothesis.lean` | 0. ERH gives neither simplicity nor disjointness of zeros | No ERH statement for a number field | Literal reading confirmed. | 0 |
| `ANCHOR-ARTIN` | `ArtinHolomorphy.lean` | Local obstruction; no pole of an actual Artin L-function exhibited | Feasibility and synthetic separation in ZFC | Cones certified. All results are local or synthetic. The one extra subgroup inequality is unconditional for genuine Artin L-functions by the tetrahedral case. | 0 |
| `ANCHOR-DED` | `DedekindConjecture.lean` | Local consequences; no universal arrow | Quotient and join–meet identities add constraints and still permit a pole | Two compositum inequalities certified. No unconditional Dedekind statement follows. | 0 |
| `ANCHOR-GEOM` | `HeightConjecture.lean`, `LangSilvermanConjecture.lean`, `ZilberPinkConjecture.lean`, `ZilberPinkHeights.lean` | Restricted results and a fixed-curve identity | Vojta gives the dense-open estimate; "the count clauses ⇒ B6" | The first arrow is paper-level and restricted to one surface class. The second has a consequent provable in ZFC, so it carries no anchor strength. | 0 |

Zero unproved anchor inflation in both documents. The generating counts K_qual and K_exact are unchanged by either, as both say. The only correction is to the *significance* the benchmark attaches to its GEOM arrow (§2.1).

## 6. List A — uncertainties, gaps, qualified and refuted items

1. **BMY slopes (open, both).** No slope below 35/33 or 71/11, and no lower barrier above 1 or 6 over all reductions.
2. **Floors for one-point covers (B01, B04).** Certified in the exact layer only. They bound one method. Covers with unramified points above the mark (W19-6P2's S₄ candidate among them), other branch loci and joint cusp savings are outside.
3. **Rank five and all ranks (open, both).** The missing step is an arithmetic linearization of nonlinear exceptional loci under the literal height threshold. The benchmark's dense-open and ruled-class estimates are paper-level and conditional. Threefolds with two-dimensional Gauss image are not covered.
4. **W033.** The stated reason is specific to one frame system.
5. **W062, and item 7 of the reply's List B.** The base-order condition is missing.
6. **Synthetic twist system (B20).** Paper-level. It is not a genuine Artin L-function. Global extraction is open in both documents.
7. **Septic (open, both).** Only finite exclusions. The pencil obstructions are paper-level. No all-degree statement and no bound for the printed field term.
8. **Sum–product bridge (B30) REFUTED as a dependency.** Wording that calls the cluster "bridged" should be corrected downstream.
9. **W002 and W021.** Uncollected attachments; mislabelled ramification indices.
10. **Limits of this audit.** Subgroup-level tensor rows were checked up to exponent 40 without a tail bound. The constants 5/2 and 10^60 and the tetrahedral case of Artin's conjecture are taken from the literature. The localization argument W013 and the regularity at all divisorial valuations in W081 are proofs that were read, not computed.
11. **Printed sum–product clauses (open).** Every clause with n ≥ 1, and the many-term clause beyond its trivial cases.

## 7. List B — certified cross-family results

Results marked *new* first appear in this wave. "Both" means that the reply and the benchmark obtained the result independently.

1. **Exact order cones (both, new).** Six irredundant inequalities for A₅ and eleven for SL₂(5) describe all order vectors passing the monomial and quotient tests. Three independent computations agree. Every tested row has an explicit rational certificate, and every inequality has a separating vector.
2. **Compositum clause (both, new).** The literal join–meet clause adds exactly two inequalities for SL₂(5) and none for A₅. Under the full Dedekind tests the single 6s zero is the only one-zero compensation of a simple 2a pole. W19-6P2 supplies explicit matrix witnesses.
3. **Minimal compensations (both).** For A₅ exactly (0,−1,1,1,0) and (0,−1,1,0,1). The single-pole stratum has regular-character order at least 4 in both groups (W19-6P2).
4. **Base-order dichotomy (benchmark, W19-6P2, audit; new).** At a base-regular point the self-square tests exclude every pole. At a simple zero of the base zeta function a pole already survives all of them in both groups. Exact thresholds in §2.3. The later blind benchmark for W19-6P3 reaches the second half independently.
5. **Subgroup tests (benchmark, new).** Inductions of all irreducibles of proper subgroups add exactly a+b+j ≥ 0 for SL₂(5). It comes from the rational two-dimensional character of SL₂(3) and is unconditional for genuine Artin L-functions [literature]. The minimizers survive all symmetric powers from degree two.
6. **BMY (W19-6P2, new; benchmark, new).** The conditional all-prime thickness inequality and the small-degree obstruction (W19-6P2). The floors 11/9 and 23/3 for the clean one-point class in their exact layer (benchmark).
7. **Rank five (both; benchmark, new).** The coefficient 36864 and the same counterexample surface (both). The parabolic law J′ = f⁵a⁴d²J, B′ = f⁵a³d⁴B, so JB² has weight (15; 10, 10), checked for the general jet. The product premise holds with adelic frames for every n ≥ 1.
8. **Fixed E¹² presentation (both).** Scaling cancels by the product formula; the determinant identities alone bound nothing.
9. **Septic (both; benchmark, new).** K = 3H, K² = 63, c₂ = 189, χ = 21, p_g = 20, 147 lines (both). A literal general-type witness (W19-6P2). 442,581 excluded configurations, reproduced (benchmark).
10. **Sum–product (W19-6P2; audit).** The literal n = 0 instance and the positive-real 4/3 bound, verified step by step (W19-6P2). The unconditional loss N^(3/4) with explicit constants, which supersedes the conditional N^(10/11) (audit; the argument is classical).

Genuine advances of this wave: items 1, 2 and 4 in Part III, the parabolic law in Part II, and W19-6P2's thickness inequality. The sum–product bridge is not one of them.

## 8. The verifier

`../checks/fable_audit_w19_6p2_check.py` uses Python integers and fractions, pairs in ℚ(√5), vectors in ℤ[ζ₆₀] and SymPy polynomial rings. Groups are rebuilt from permutations and matrices, and each character table is certified through the class algebra. The only external program it calls is `git`, read-only.

| Stage | Content | Checks |
|---|---|---|
| S0 | custody, 41 members, literal sources | 610 |
| S1 | Part I: BMY rows, thickness inequality, covers, floors | 6,059 |
| S2 | Part II: receiver, surfaces, frames, parabolic law | 193 |
| S3 | Part III: order cones, composita, subgroups, powers, squares | 137,221 |
| S4 | Part IV: heights, septic, three searches, sum-product | 26,744 |
| S5 | Gate C tables and lists | 25 |

- **S6** checks that every ledger row is backed by a check that ran, that the tallies are 97/4/0 and 27/6/1, that the deliverables contain no private path or address, and that this report carries the same verdicts and working links.
- **S7** applies corruption controls, each of which must be rejected: a flipped archive byte, an altered Lean constant, altered digits in 36864, 35/18, 11/9, 189 and 442,581, a wrong surface coordinate, wrong weights in the parabolic law, a wrong character-table entry, a dropped facet, a false facet, an altered compositum coefficient, a base order one too small, a planted linear dependency, an overstated sector count in the 4/3 argument, a benchmark exponent below 3/4, a planted private token, a flipped report verdict and an altered summary count.

## 9. Reproduction and literature

```sh
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w19_6p2_check.py --selftest
uv run --offline --with sympy python3 -B attacks/checks/fable_audit_w19_6p2_check.py --emit-ledger
```

The first command exits 0 in about 20 seconds. The second prints the two ledgers of §3 and §4.

Literature used for [literature] statements:
- G. Elekes, On the number of sums and products, Acta Arith. 81 (1997) 365–367.
- J. Pach, R. Radoičić, G. Tardos, G. Tóth, Improving the crossing lemma by finding more crossings in sparse graphs, Discrete Comput. Geom. 36 (2006) 527–552: at most 2.5·m^(2/3)·n^(2/3) + m + n incidences in the real plane. <https://link.springer.com/article/10.1007/s00454-006-1264-9>
- C. D. Tóth, The Szemerédi–Trotter theorem in the complex plane, Combinatorica 35 (2015) 95–126: at most C·n^(2/3)·e^(2/3) + 3n + 3e incidences with C = 10^60. <https://arxiv.org/abs/math/0305283>
- J. Zahl, A Szemerédi–Trotter type theorem in ℝ⁴, Discrete Comput. Geom. 54 (2015). <https://arxiv.org/abs/1203.4600>
- J. Solymosi, Bounding multiplicative energy by the sumset, Adv. Math. 222 (2009) 402–408 (the 4/3 argument; cited from memory).
- S. V. Konyagin, M. Rudnev, On new sum-product type estimates, SIAM J. Discrete Math. 27 (2013) 973–990 (complex sets).
- I. D. Shkredov, J. Solymosi, The uniformity conjecture in additive combinatorics, SIAM J. Discrete Math. 35 (2021) 307–321: earlier use of uniform point counts in additive combinatorics. <https://arxiv.org/abs/2005.11559>
- R. P. Langlands, Base change for GL(2), Ann. of Math. Studies 96 (1980): the tetrahedral case (cited from memory).
