# Opus 5.5 cross-family Dual-List Audit: W19-6P3 against the blind twin, Frontier 15 (`9e966fe`), and Sol's Wave 20 deductions (`290a9ee`, `030196b` §1)

Pinned at `89f29cc56a6f0e41d9aada3ee510d0e0fd7bb68d`. This is the second-family (Opus 5.5) audit of three blocks:
1. the W19-6P3 web response, adjudicated head to head against the blind twin [`cc78e1d`](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md);
2. Frontier 15 [`9e966fe`](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md) §1–§4;
3. Sol's Wave 20 deductions in [`290a9ee`](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md) and the §1 jet certificate of [`030196b`](astra63_w20_artin_joint_zeros_zeta_vs_l5.md).

Every recomputable number was recomputed with code written for this audit; no Astra checker code was imported or run. No `lake`, `lean`, `leanchecker` or `.lake` access was used. No modular-form matrix, kernel or short frame was built at any level, and every level that enters a computation passes an explicit guard that refuses any N ∈ [120, 800].

| Block | Scope | Claims | VERIFIED | QUALIFIED | REFUTED |
|---|---|---:|---:|---:|---:|
| 1 | W19-6P3 against the blind twin [`cc78e1d`](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md), Parts I–IV | 42 | 33 | 9 | 0 |
| 2 | Frontier 15 [`9e966fe`](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md) §1–§4 | 31 | 21 | 10 | 0 |
| 3 | Sol's Wave 20 deductions in [`290a9ee`](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md) and the [`030196b`](astra63_w20_artin_joint_zeros_zeta_vs_l5.md) §1 certificate | 29 | 27 | 2 | 0 |
| **Total** | | **102** | **81** | **21** | **0** |

**Verdict.** No claim is refuted, and every recomputable number matches. Highlights:
- **Critical Sol check (Part III).** The good-factor invariance of the logarithmic threshold holds at **arbitrary valuation rank**, which the archive's `finLogNorm` and `InLogLattice` literally quantify. It does not overreach: the proof never uses a uniformizer. 6P3 compresses two steps (the étale extension is a valuation ring with the same value group, and every log differential decomposes), which this audit supplies (§1.1). The divisorial-DVR transfer is the rank-one special case. δ_d(A × B_good) = δ_d(A) follows; d₀(E₁ × E_good) = 6 then inherits the certified onset of E₁.
- **Head to head (Block 1).** 6P3 and the twin agree wherever they overlap, with no conflicting number. The twin is stronger on Parts III–IV: 229 against 428, an explicit E₁ = y² = x³ − x profile, and K_qual 21 against 22. 6P3 adds closed-form pole families for every (m, k), the principal-system decision procedure, two integral countermodels in Part II, and fully written Vojta ⇒ ABC and Artin ⇒ Dedekind arrows (§1.2–§1.4).
- **Frontier 15.** The quantifiers of `WeilOfDiscs`/`DiscsOfWeil` match the literal file: the real constant precedes the field and the point. The `HeightAckermannBounds ⇒ DivisorAckermannBounds` bookkeeping gives exactly the printed intercept `ack 19 (s+5) + 4s`. The moving genus-two Belyi obstruction and the genus-four example are exact. Both wild surfaces reproduce: inertia orders 64 and 128, slope 5/2, twists 3. The Knudsen/Smyth comparison proofs and the collapse to one leaf were read, not re-derived (§1.5–§1.7).
- **N = 53,130.** From scratch, by exact Legendre sums: S_f(55,296) = 2,991,530, so 118·S_f = 353,000,540 < m_f = 1,579,253,760 and t_f ≥ ⌈m_f/S_f⌉ = 528. PARI confirms m_f, all 15 committed rows and the ID 21 cutoffs. The hypotheses hold: squarefree level, so Agashe–Ribet–Stein applies at every prime, and the full Hecke image contains U_p^e = T_{p^e} (§1.8).
- **§6.2 Fricke–Schwarz–Petersson theorem.** Checked line by line, including the top-row lemma, the Fricke height, the Schwarz exponent 100π/6 = 52.3598… against the printed 50, absorption and the Petersson/Parseval step (§1.9). The trade-off region (1 + β)(α + 3/2) ≤ 2 and the elementary Stewart–Tijdeman construction are exact. The resulting infinite obstruction inherits a project-internal Frey degree lower bound (§1.10).
- **Sol's A₅ jet certificate.** Both triplet tests, the base-zero test, the quotient test and D(m, p, w) = min{m, p, w + ⌊p/2⌋} hold exactly on the 17-row raw cone (§1.11).

Errata are all nits; none changes a conclusion (§1.12):
- the SL₂(5) coordinates of 6P3 need 3a = Sym²(2a), which it does not state;
- the Frontier 15 headline at [L9](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L9-L9) omits the rational-torsion premise of its printed all-rank count;
- four Frontier 15 archive links land one or two lines before the declaration they cite.

Each QUALIFIED verdict names the input that this audit did not re-derive. These are:
- package files not in custody;
- inputs stipulated by the prompt;
- cited external theorems;
- long geometric proofs that were read;
- profiles inherited from W17;
- one project-internal degree bound.

## 0. Custody, rules and HEAD drift

[computed] Checks of the pinned inputs:
- **Archive TAR.** `attacks/wave-15r/statements_only.tar` has 346,624 B and SHA-256 `fc095790…94a8`. It is an untracked data file. All 41 `.lean` members are byte-equal to `statements_only/statements_only/*.lean` at the pin.
- **The 6P3 response.** It is untracked. It is bound by SHA-256 `3fbcb8c4…507f` (32,703 B), checked in the working tree. The session-scoped copy under `private-response-archive/6b1ca0ee-…/` is byte-equal, and the session ledger's digest entry agrees; the ledger is digest-checked only, never quoted. The prompt is tracked ([`d2579b5`](../wave-19/web_ui_prompts/prompt_w19_6p3.md)).
- **Tracked inputs.** The twin, Frontier 15 and its checker, the `290a9ee` report and checker, the `030196b` report and the prior audit each have the briefed SHA-256 at the pin and in the working tree. Their first-add commits are `cc78e1d`, `9e966fe`, `290a9ee`, `030196b` and `89f29cc`.
- **HEAD drift.** HEAD moved during this audit to `1280ea4`, 15 commits past the pin, with 112 files changed. None of them is an audited input.

[read] Post-pin context, not audited here:
- **Lane 2 Sparring 3, `28c7f5e`.** It reuses the §6.2 top-row argument with a different scale ([spar3 L48](astra63_w20_spar3_df_m32_and_higher_weight_lifting.md#L48-L48)). It proves a sharper D_f(M) ≥ min(M^{3/2}, M(M/N)^{5/4}). That does not affect B3-18 to B3-22.
- **Lane 3, `16deeb9`.** It restates the Belyi absorption margin on moving C_a and explains why it does not contradict a degree-four transport ([twofibre L241](astra63_w20_twofibre_cluster7_degree4_transport_and_rw.md#L241-L241)). This is consistent with B2-01 and B2-02.
- **Lane 2 radical census.** It cites the Frontier 15 singleton reduction ([radical L15](astra63_w20_radical_census_rf_and_e12_langsilverman.md#L15-L15)) as an input. Here that reduction is QUALIFIED (B2-17, B2-18).
- **Lane 2 Sparring 2, `37eb105`.** It notes that the Frontier 15 generating reduction still needs singleton `Below` in every dimension and the separate torsion premise ([BMY L111](astra63_w20_spar2_bmy_cluster1_collapse_vojta_iter_and_tail.md#L111-L111)). That agrees with B2-18 and B2-19.
- **Wiki pass v22, `8d2fa7e`.** It records the audited results from the authors' own entries. Apart from the earlier Opus checks that two of those blocks cite for other claims, none had a second-family audit. It also marks the six Gate C anchors OPEN (§6). The inbox entry for this audit maps its verdicts onto those blocks.

Rules followed:
- Read-only on tracked files.
- No shell deletion.
- SymPy only through `uv run --offline`.
- PARI/GP 2.17.4 only for the optional `--gp` cross-check, at the seven conductors above 800.
- §7 of `290a9ee`, the H4 replacement proposal, was not engaged.
- The verifier itself runs the privacy scan.

## 1. Key adjudications

### 1.1 Good-factor invariance at arbitrary valuation rank (critical Sol check): VERIFIED; d₀ = 6 QUALIFIED by inheritance

[read] **What the archive quantifies.** `finLogNorm` takes an infimum over number-field data (L′, K′, w′) of a **supremum over every `ValuationSubring K'`**. That subring must dominate w′ on L′ and satisfy the cofinality condition ∀a ∃k, N(w)^k a ∈ O ([LangSilverman L75–L84](../../statements_only/statements_only/LangSilvermanConjecture.lean#L75-L84)). `InLogLattice` quantifies the same arbitrary subring ([L53–L58](../../statements_only/statements_only/LangSilvermanConjecture.lean#L53-L58)). So valuations of any rank occur, for instance rank-two valuations with ℤ × ℤ lexicographic value group and N(w) in the dominant coordinate. A proof that only handles divisorial DVRs would therefore **not** suffice.

[derived] **6P3's three steps** (*6P3 L522–L545* *(private archive)*), in the notation F/K for the old function field with valuation ring O and B with smooth proper good model 𝔅 and primitive top form η:

*Upper bound (every valuation W′ of F(B)).* The restriction O′ = W′ ∩ F inherits domination and cofinality. Since 𝔅 is proper, W′ has a centre y on 𝔅 by the valuative criterion. At y, η = unit·⋀dg_i with g_i ∈ 𝒪_{𝔅,y} ⊂ W′, and dg_i = g_i·dlog g_i. Hence η lies in the top log lattice of W′, and ω ∧ η ∈ c·Λ^top_{W′} whenever ω ∈ c·Λ^top_{O′}. No rank assumption is used.

*Lower bound (one good extension of each O).* The audit fills in four lemmas, all valid at arbitrary rank:
- **(a) Gauss extension.** For any valuation O of F, the Gauss valuation W₀ = O[t]_{𝔪O[t]} on F(t₁, …, t_g) has the same value group and residue field k_O(t̄). This is Bourbaki, *Algèbre commutative* VI §10 no. 1, stated for arbitrary valuations.
- **(b) Étale extension.** Here we need two facts about the good model. Its special fibre is smooth and geometrically integral, since it is an abelian scheme. Lifts t_i of a separating transcendence basis of its function field therefore make 𝔅 → 𝔸^g étale at the generic point ξ of that fibre; this is the "relative étale coordinates" step. Over O, the local ring W of 𝔅_O at ξ is essentially étale over W₀. By Zariski's Main Theorem it is a localization of the integral closure of W₀ in F(B), which is Prüfer, so W is a valuation ring. It sits inside the strict henselization of W₀, so its value group is that of W₀, hence that of O. This replaces "common uniformizer": a uniformizer need not exist for a non-discrete value group, and the proof never uses one. In the DVR case it is exactly e = 1.
- **(c) Splitting off units.** Every u ∈ F(B)^× is u = r·ε with r ∈ F^× and ε ∈ W^×, because the value groups agree. So dlog u = dlog r + dlog ε.
- **(d) Differentials of W.** dW ⊂ WΛ¹_{F/K,O} ⊕ ⊕_i W dt_i. For a Gauss-normalized polynomial Σa_I t^I, d(Σa_I t^I) = Σ a_I t^I·dlog a_I + Σ a_I ∂_i(t^I) dt_i, with all coefficients in W₀. Quotients follow by the quotient rule. For W use implicit differentiation, since the defining derivative is a unit.

The sum is direct because Ω_{F(B)/K} = (F(B) ⊗ Ω_{F/K}) ⊕ ⊕F(B)dt_i. Λ¹_O is torsion-free, hence flat over O, so WΛ¹_O = W ⊗_O Λ¹_O and top exterior powers commute with the base change. This gives *6P3's decomposition* *(private archive)* at arbitrary rank, with η = unit·⋀dt_i at ξ.

*Descent.* IW ∩ F = I for every O-submodule I ⊂ F. In x = Σ i_j w_j factor out the i_j of least valuation; then x ∈ i₀(W ∩ F) = i₀O ⊂ I (*L541–L545* *(private archive)*). This uses only that Γ_O is totally ordered, so it holds at any rank.

*Matching the sup and the inf.* For each (L′, w′), the upper bound gives sup_{W′} ≤ sup_O, and the good extension gives sup_{W′} ≥ sup_O. The infima over (L′, w′) then agree term by term. The cofinality condition passes to W because v(N(w)) and the value group are unchanged. Hence α_K(X × B, ω ∧ η) = α_K(X, ω).

**Adjudication.** The arbitrary-rank claim does **not** overreach. The divisorial-DVR transfer is the special case where O is discrete of rank one and W is the divisorial valuation of the special fibre. 6P3 writes (a) and the descent explicitly. It compresses (b) into "relative étale coordinates give the same value group" and leaves (c) and (d) implicit. The twin supplies the Gauss-polynomial and étale details but uses a determinant expansion for the descent ([BT L126](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L126-L126)). Neither proof needs a uniformizer.

[derived] **Consequences.** (A × B)^d = A^d × B^d with B^d good, and s(B) = 0 in Néron units. So α_K((A × B)^d) = α_K(A^d) and δ_d(A × B_good) = δ_d(A) for every d (*L547–L560* *(private archive)*). Hence d₀(E₁ × E_good) = d₀(E₁) = 6. The value 6 is the W17-certified onset of E₁: 6P3 uses it without an equation (*L567* *(private archive)*). The twin names E₁: y² = x³ − x and prints the profile 7/8, 5/4, 27/16, 17/8, 41/16, then d/2 ([BT L128–L135](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L128-L135)). The verifier recomputes the defects 3/8, 1/4, 3/16, 1/8, 1/16, 0 and the onset 6 from that profile. The elliptic divisor values were audited earlier as inherited ([prior B1-26](../wave-19/opus55_audit_w19_post04bcf62_five_commits.md#L193-L193)). Δ(y² + y = x³) = −27 is recomputed from the Tate invariants.

### 1.2 Part I (formal Artin poles at a simple zeta zero): VERIFIED, with one label nit

[computed] The verifier builds the character tables of A₅, S₅ and SL₂(5) and all their subgroups (59, 156 and 76). It derives the B_H generators: 8, 24 and 20 nontrivial rows. It then checks the printed counts: rays 5/11/10 and facets 6/13/12 (*table* *(private archive)*). It also confirms that the printed inequalities cut out B_H exactly (*L205–L252* *(private archive)*).

Both families are certified **symbolically for every m, k ≥ 1**. Substitute m = 1 + α and k = 1 + β. Then M(n) − vvᵀ with v = e₀ − ke₁ has entries in ℕ[α, β], and so does every raw induction row paired with n (*L104–L120* *(private archive)*).

The m = k = 1 A₅ matrix is as printed, and M − (e₀ − e₁)(e₀ − e₁)ᵀ ≥ 0. Its (3a, 4) minor is −2. The SL₂(5) determinant −8 occurs on (3a, 6_s), one of 15 such principal minors. 6P3's procedure (*L154–L176* *(private archive)*) decides copositivity correctly: it agrees with Hadeler's closed-form 3 × 3 criterion on 382 random matrices, and it uses 31 and 511 principal systems.

**Label convention (nit).** The SL₂(5) family is copositive with 6P3's coordinates only if 3a is the constituent of 2a ⊗ 2a = 1 + 3a. With 3a and 3b exchanged, the verifier finds an actual negative self-square for (1, −2, 0, 0, 3, 2, 0, 0, 2). 6P3 lists the coordinates (*L96* *(private archive)*) without stating this convention.

Head to head:
- **A₅.** At m = 1 the 6P3 family equals the twin's minimal attaining vector.
- **SL₂(5).** At m = 1 the 6P3 family is the twin's vector plus k·e_{6s}, so it is feasible but not minimal. The twin's sharp counts 2 and 1 ([prior B5-01 to B5-09](../wave-19/opus55_audit_w19_post04bcf62_five_commits.md#L265-L273)) remain the stronger result.

### 1.3 Part II (congruence depth): VERIFIED except stipulated or cited inputs

[derived] The annihilator argument (*L322–L330* *(private archive)*) works as follows:
- **Differing prime.** A competing orbit differs at a prime ℓ ≤ B = ⌊I/6⌋. This follows from Sturm plus the Hecke recurrences, since a_{p^k} = a_p^k at bad p.
- **Annihilator.** p_g(a_ℓ(f)) is a nonzero integer, because a_ℓ(f) ∈ ℤ is not a conjugate of a_ℓ(g). Its absolute value is at most (4√B)^{deg} by Deligne.
- **Congruence ideal.** The product annihilates the complement, so it lies in Ann(ker λ_f). Its eigenvalue at f is therefore a multiple of r_new.

In the same-sign refinement, a_p(g) = ±1 at squarefree level. So A_f = ∏(1 + ε_pU_p) with ε_p = a_p(f) has eigenvalue 2^w on f and 0 on sign-different forms, and r_new ∣ 2^w when d_same = 1 (*L334–L354* *(private archive)*). The prompt stipulates squarefree N = rad(abc) with 32 ∣ abc ([prompt L16](../wave-19/web_ui_prompts/prompt_w19_6p3.md#L16-L16)), so the squarefree hypothesis and 2 ∣ N always hold. Hence the Sel₂ ambient (ℚ(S, 2))² has dimension 2(ω(N) + 1) as printed.

[computed] The two countermodels are exact:
- **T_t.** Pairing determinant −1, residual algebra 𝔽₂[X]/X² and I/I² ≅ ℤ/2^t, for t ≤ 11.
- **Lattices.** Primitive vectors of ℤ⁴ have v₂(‖v‖²) ≤ 2. Primitive (x_t, 1, 1, 1, 2) in ℤ⁵ has v₂ = t for every t = 3, …, 120.

‖dx/2y‖² ≥ 5π/(96c) follows from the substitution x = cu and the bound 3·4·4 = 48 on the annulus 2 ≤ |u| ≤ 3.

The remaining inputs are stipulated or cited: the bridge m_f = N L(1, Sym²f) e^{2h_F}/2π, the Manin constant, 2h_F ≤ log c + O(1) with the 163 isogeny bound, and Pastén. They stay QUALIFIED. The envelope log m_f ≪ N^{1/3}(log N)³ follows from them and Stewart–Yu. It matches the twin's independent period-shape derivation ([BT L94–L112](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L94-L112)).

### 1.4 Part IV (sharing inventory): census VERIFIED, final gate QUALIFIED

[computed] An own comment-stripping census of the 41 members gives every count both answers print:
- **6P3.** 1,162 named declarations, 184 equal-text groups, 188 written names declared in ≥ 2 files, 208 terminal names occurring in ≥ 2 files, and 41 `:= sorry` (*L626–L634* *(private archive)*).
- **Twin.** 189 terminal names, **zero** shared fully qualified names, 7,424 lines, 18 constructors and 29 anonymous instances.

The 188/189 difference is a convention (written versus terminal name), not a conflict. All 40 `file:line` anchors that 6P3 cites start the declaration it names, and the six "single-file" predicates are single-file. The archive declares no α_K, d₀ or c_∞.

[derived] The two arrows are exact:
- **Vojta ⇒ ABC.** `VojtaBothDegrees` applies to ℙ¹ with D = [0] + [1] + [∞], K = −2[∞], A = [∞]. Then h_A = log c, h_D = 3 log c and h_K = −2 log c. The truncated counting function is log rad(abc), checked on random triples. ε = 1/(n + 2) gives slope 1 + 1/(n + 1) (*L658–L685* *(private archive)*).
- **Artin ⇒ Dedekind.** W = P_{H∩J} + P_{⟨H,J⟩} − P_H − P_J has multiplicity dim V^{H∩J} − dim(V^H + V^J) ≥ 0, and trivial multiplicity 0. The verifier checks this over **every** subgroup pair of A₅, S₅ and SL₂(5) (*L689–L716* *(private archive)*), against the literal [`Quotient` and `Compositum`](../../statements_only/statements_only/DedekindConjecture.lean#L10-L22).

**QUALIFIED.** K_qual = 22 is the prompt's register value. The twin and Frontier 15 lower it to 21, through the Vojta ⇒ EffectiveFaltingsCosets gate that the prior audit QUALIFIED ([prior B3-05 to B3-07](../wave-19/opus55_audit_w19_post04bcf62_five_commits.md#L231-L233)). The final gate (*L814–L823* *(private archive)*) cites 85 payload files, nine negative controls and an archive with SHA-256 `d845d182…05f6`. None of these is in custody. The response carries six session-local download links that point outside the repository, and the archive digest does not occur at the pin.

### 1.5 Frontier 15 §2: quantifiers VERIFIED, comparison proofs and single-leaf collapse QUALIFIED

[computed] The literal [`ForHeights`](../../statements_only/statements_only/SharpMordellConjecture.lean#L644-L651) reads `∃ c : ℝ, ∀ F … P w, … → Q P w c`. So the constant depends on the family, the presentation and k, and is uniform over all number fields, fibres and points. This is exactly the order stated at [F15 L45](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L45-L45):
- `WeilOfDiscs` is `∀ h, P.DiscLe h → w ≤ h + c`;
- `DiscsOfWeil` is `P.DiscLe (w + c)`;
- neither imposes an Ackermann rate or computability.

[derived] **Form bookkeeping.** U = (1 + 1/(s+1))(Σ log Nv + log|D_F|) + A₁₉(s + 5), and m·[E:F]·(U + d log(12/√π)) ≤ m·[E:F]·(U + 4s). That equals the literal `DivisorFormsAt g n s (1/(s+1)) (ack 19 (s+5) + 4s)` budget ([HAB and DAB](../../statements_only/statements_only/SharpMordellConjecture.lean#L667-L678)). The analytic constants recompute:
- tails ≤ 1/7 on |X| ≤ 1/8;
- |q − X| ≤ |X|/3;
- Rouché radius 1/12;
- Koebe 48;
- (12/√π)^m with log(12/√π) = 1.9125 < 2.

The genus-zero row uses `LineHeightWith` at row 16 with 1/√π < 1 ([L101](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L101-L101)).

**QUALIFIED.** Three parts were read and not re-derived:
- the Knudsen identification ψ_x ≃ ω_π(Σz_i);
- the Smyth contraction and the stable-reduction globalization for `DiscsOfWeil`;
- the univalence argument for `WeilOfDiscs` ([L57–L81](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L57-L81)).

I found no gap in them. The "one sufficient leaf" claim ([L8](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L8-L8)) also depends on these and on the Frontier 14 reconstruction. The wiki still lists `WeilOfDiscs` and `DiscsOfWeil` as open.

### 1.6 Frontier 15 §1: Belyi obstruction and the genus-four family: VERIFIED

[computed] The Elkies margin N − (1 + 1/(t+1))(N − 2g + 2) = ((t + 2)(2g − 2) − N)/(t + 1) is verified symbolically. Riemann–Hurwitz gives N − (2g − 2) points over {0, 1, ∞}, and slope two fails exactly when N ≥ 2(2g − 2).

x(x−1)(x−2)(x−3)(x−a) has coefficients 1, −6 − a, 11 + 6a, −6 − 11a, 6a, 0. Every conjugate is bounded by 17 when |a| = 1. The counting argument also checks: 360 = 6·5·4·3 ordered cross-ratios and b(N) = Σ(j!)². So once p − 1 > 360·b(N), every conjugate of ζ_p has Belyi degree above N ([L27](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L27-L27)).

For C_a: y² = (x² − a)⁵ − (x² − a):
- the discriminant vanishes exactly at a ∈ {0, ±1, ±i}, so the curve has genus four;
- the x⁸ coefficient is −5a;
- the cross-ratio of ±√a, ±√(a+1) moves.

The radical bound is 1/8 + 1/8 + 1/2, with h(1 − z) ≤ h(z) + log 2, giving 3h(z)/4 + (log 2)/2. Applied to the literal [`SlopeOneExplicit`](../../statements_only/statements_only/AbcInequalityRelative.lean#L56-L57) at t = 3, it leaves 1/16 and the constants 2^40960, 2^(2^327680), 2^40960 ([L35–L39](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L35-L39)). This is a conditional arrow (relative abc ⇒ one moving Mordell family), as the report says.

### 1.7 Frontier 15 §3–§4: Lang–Silverman reductions QUALIFIED; wild surfaces VERIFIED

[computed] **Lang–Silverman literals.** `ForAllData` uses B = (2·finrank)^(ack 32 dim). `LangSilverman` is `Generates {P} → Below A (B * c.canon P)`. `HeightGap` counts by B·(⌊√(BT)⌋ + 1)^r ([L352–L359](../../statements_only/statements_only/LangSilvermanConjecture.lean#L352-L359)). The Torsion cap is (ack 6 (g+9)·d)^(ack 6 (g+9)), and the rational conjunct is at [Torsion L70–L72](../../statements_only/statements_only/TorsionConjecture.lean#L70-L72).

The verifier checks the remaining arithmetic:
- the grid lemma q(q+1)^{q−1} < (q+1)^q, giving the factor q⁴;
- |GL_{2g}(𝔽_ℓ)| < 5^{4g²};
- the different exponent and the H′ coefficient;
- the Ackermann inequalities, including u ≥ A₆(g+25) > 2a² + 2 and τ ≤ (2d)^{a²};
- the coset injection.

The Néron trace comparison and the reduction to "the sole additional free leaf" ([L120–L138](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L120-L138)) were read: QUALIFIED. The printed all-rank region ([L140–L142](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L140-L142)) takes `Below` **and** the Torsion rational conjunct as premises. Its headline ([L9](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L9-L9)) omits the latter (nit).

[computed] **Wild surfaces.** The verifier builds W = (Q₈ × Q₈) ⋊ C₂ from its residue formulas. It finds 256 subgroups, element orders 1/11/68/48, and index-two image pairs (1,4) once, (2,2) three times and (2,4) three times. The image-order census is 19, 69, 45, 59, 60, 4 ([L154–L156](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L154-L156)).

The elliptic identities hold on 40 random complex curves: Δ, c₄, Δ′/Δ = 16(q − 4), the 2-isogeny, j, θ³, ψ₃, the pair-product resolvent and the signed pair sums. A ring (ℤ/2^K)[ζ₃][ϖ]/(ϖ^e − 2) at e = 3, 6 gives:
- the valuations of q, q − 3 and q − 4;
- θ³ = 4(q − 3)³/(27(q − 4));
- triples (1, 1, 3), (1/2, 5/4, 1) and (2, 2, 5);
- slopes 5/2 for both, and 3 after the twists;
- the auxiliary primes 53 = 2·3³ − 1 (with π = 18) and 31·47 = 2·3⁶ − 1.

The sixteen Kummer **ratios** give levels {1: 12, 3: 3, 6: 1} (split) and {5: 12, 11: 3, 12: 1} (ramified interchange) ([L189](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L189-L189)). Products instead of ratios would give an even level 10, so the printed "ratios" reading is the right one.

The uniform 1/12 and 24 exclusion and the 2-part rule 2^{j − min(j, v₂(v_J(u)))} are exact. So 720 ∣ D(2) ∣ 2880 remains undecided, as the report states. The diagonal-minimum slope formula and the full-wreath identification were read (QUALIFIED).

### 1.8 Dual distance and the N = 53,130 refutation: VERIFIED

[derived] **The dual-distance proposition** ([R1 L127–L134](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L127-L134)) is norm duality on ℝ^M/V:
- D_f = max{ax : Cx = 0, ‖x‖_∞ ≤ 1};
- 0 < r_M ≤ |au| ≤ D_f‖u‖_∞ after subtracting any v ∈ V;
- the continuous minimum r_M/D_f by rescaling;
- the integral witness z from primitivity of Λ = V^⊥ ∩ ℤ^M.

The verifier checks LP primal = dual, the chain, t ≥ ⌈r/D⌉ and an integral z on 60 random exact instances.

**Hypotheses for r_M = m_f** ([SP2 L11–L19](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L11-L19)):
- V is the span of the **entire** complement, all old copies included. The Hecke image is the full unital Fourier one, with T_{p^e} = U_p^e for p ∣ N.
- Integrality through B = ⌊I/6⌋ propagates by the congruence Sturm bound.
- Agashe–Ribet–Stein Theorem 2.2 gives ord_p r = ord_p m for every p with p² ∤ N. Since 53,130 = 2·3·5·7·11·23 is squarefree, that is every prime, 2 included.
- m_f is the optimal degree, not the Frey-model degree.

All of this holds.

[computed] **The level table** follows from I = ∏(p + 1). There are no elliptic points: 2 kills order three, and a prime ≡ 3 mod 4 kills order two. Then D = 1 + I/12 − 2^{ω−1}, B, M₀, K₀ and M₁ = ⌈N^{4/3}⌉ all match ([L32–L43](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L32-L43)).

**All 15 rows** were recomputed from the primitive triples:
- the semistable signed minimal models, with a₂ = +1 iff (B′ − A − 1)/4 is even;
- the Fourier coefficients by exact Legendre sums, giving every S₀;
- K₀S₀, L₀ = ⌈m_f/S₀⌉, L₁ against the printed S₁, and L₁ = 1 re-derived directly for seven rows;
- the counts 10/15, 1/15 and 1/15.

At ID 21: S_f(55,296) = 2,991,530 and 118·S_f = 353,000,540 < 1,579,253,760, with ratio in (4.4737, 4.4739) and t_f ≥ 528 ([L21–L26](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L21-L26)). K₀‖z − w‖₁ = K₀S/m_f < 1. The area identity 80,231,144,620,032,000 = J₀·m_f with J₀ = 2·5040² = 50,803,200 holds.

PARI/GP independently confirms, for all 15 rows:
- the conductor;
- min ellmoddegree over the isogeny class = m_f;
- S₀ and S₁;
- the ID 21 first-M table 117,683 / 151,527 / 1,784,253 / 2,342,058 / 3,729,545 with both adjacent sums.

### 1.9 The §6.2 Fricke–Schwarz–Petersson theorem: VERIFIED line by line

[derived] Proof steps ([SP2 L198–L230](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L198-L230)):
1. **Top row.** For p ∣ N, d − jc ≡ 0 excludes one residue class of j if p ∤ c and none if p ∣ c, since gcd(c, d) = 1. Inclusion–exclusion leaves ≥ Lφ(N)/N − 2^ω > 0 choices once L ≥ J_N. (1, j)σ⁻¹ = (d − jc, ja − b) is primitive and coprime to N, so Bézout extends it to γ ∈ Γ₀(N), and γσ has top row (1, j). The verifier checks the count and the extension on 18 squarefree levels outside [120, 800].
2. **Fricke transform.** W_Nγσ = [[−c′, −d′], [N, Nj]] has determinant N. So Im z′ = η/(N|z + j|²) and |(G|₂σ)(z)| = |g(z′)|/(N|z + j|²). With |z + j|² ∈ [L², 4L² + η²] and X = NL² ≥ NJ_N² ≥ 16N, y′ ∈ [1/(6X), 1/X].
3. **Schwarz.** The remainder after M terms is O(q^{M+1}) on the disc of height y′/2, so |g(z′)| ≤ A + (2S/y′ + A)e^{−π(M+1)y′}. Since π(M+1)y′ ≥ πM/(6X) = (100π/6)log(2N), the error is ≤ (2N)^{−52.3598…}. The prefactor 2/η leaves slack below the printed 12S(2N)^{−50}. The main term (y′/η)A(1 + e^{…}) ≤ 2A/X.
4. **Cusps and absorption.** At width q, the cusp maximum principle gives decay e^{−2π(y−η)/q}, and max_{y≥η} y·e^{−2π(y−η)/q} ≤ max(η, q/2π) ≤ 2N. So S ≤ 2NP, and S(1 − 12(2N)^{−49}) ≤ 4NA/X gives P ≪ A/X.
5. **Pairing.** f is a Fricke eigenform orthogonal to the whole complement, so |⟨G, f⟩| = ‖f‖². Unfolding by cosets turns the two weight-two slash factors into dx dy. Parseval on the q translates ±q⁻¹f((z + j)/q) and Deligne give q^{1+2δ}y^{−2−2δ}. Cauchy–Schwarz and Σ_{q∣N} q^{1+δ} ≤ ζ(1 + δ)N^{1+δ} complete the upper bound.
6. **Conclusion.** With the standard lower bound ‖f‖² ≫ N/log(2N) (Hoffstein–Lockhart, Goldfeld–Hoffstein–Lieman), A ≫ M N^{−δ}/(100 log²(2N)), and taking the infimum over v gives D_f(M) ≫_ε M N^{−ε}.

At M₁ this gives N^{4/3−o(1)}, as stated in [L232](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L232-L232).

### 1.10 Trade-off and the Stewart–Tijdeman obstruction: region and construction VERIFIED, infinite obstruction QUALIFIED

[computed] m_f ≤ K S_f(M) ≪ K M^{3/2} log(2M) gives (1 + β)(α + 3/2) ≤ 2, that is α ≤ 2/(1 + β) − 3/2 with β ≤ 1/3. The verifier checks the boundary identity and the boundary points (0, 1/2), (1/7, 1/4), (1/3, 0) ([L167–L171](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L167-L171)); α ≥ 0 forces β ≤ 1/3. This is a conditional sufficiency region, not an unconditional bound.

[derived] **The elementary construction** ([L173–L178](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L173-L178)) is checked for k = 3, 4, 5 and holds in general:
- (L + 1)^k ≥ 2^s > 2^{s−1} products force a collision among odd residues mod 2^s.
- Cancelling the odd gcd gives coprime u < v with 2^s ∣ v − u. Then rad ≤ ∏p_i·2(v − u)/2^s, so c/N ≥ 2^{s−1}/∏p_i and log c ≤ LΣlog p_i.
- With θ(p_k) = k(log k + log log k − 1 + o(1)), log(c/N) ≥ k + o(k) and F(N) ≤ F(c) ≤ (1 + o(1))k/2. So κ < 2 works.
- The S-unit theorem makes N unbounded.

The consequences ([L180–L188](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L180-L188)) need m_f ≫ Nc/((1 + log(c/a))log N). That bound is cited from the project's own Z5 anatomy ([W19 Z5 L231–L252](../wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md#L231-L252)) and was not re-derived here. Granting it, the step to m_f ≥ N²exp(κ′F(N)) is correct: c/(1 + log c) is increasing, and exp((κ − κ′)F) beats every power of log N. Hence QUALIFIED.

### 1.11 Sol's §1 jet certificate (`030196b`): VERIFIED

[computed] The table's 17 rows equal the A₅ raw monomial rows built independently from the character table: seven generators and ten further rows, with z ≥ 0 **not** among them ([SOL L24–L34](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L24-L34)). On 13,016 integer points of the raw cone the verifier checks four things:
- the two-way identities x = j + w − h_b, y = j + w − h_a and z = j − p = b − m;
- both triplet tests |H_i| + |H_i′| + |JT| > 0;
- the base-zero test (T ≠ 0 and B′ ≠ 0 exclude both triplet poles when m ≥ 1);
- the quotient test |Z| + |P| + |TP′| > 0 ⇒ U regular.

D(m, p, w) = min{m, p, w + ⌊p/2⌋} is exact on a 7 × 9 × 7 box, with the witnesses x = ⌊p/2⌋, y = ⌈p/2⌉, z = −ℓ. The jet test passes iff D = 0, the attained lower bounds and the b = 0 examples are as printed, and the three converse failures (1,1,1,0,1), (1,−1,2,1,2), (1,0,1,−1,3) hold ([L76–L84](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L76-L84)). As [L22](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L22-L22) warns, Z in the second test is the **base** zeta, not B = ζ_F.

### 1.12 Errata and nits

1. **6P3 SL₂(5) labels (nit).** The family at *L100* *(private archive)* needs 3a = Sym²(2a). With 3a and 3b exchanged, (1, −2, 0, 0, 3, 2, 0, 0, 2) has an actual negative self-square.
2. **Frontier 15 headline (nit).** [L9](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L9-L9) states the printed all-rank count without the rational-torsion premise that its proof uses ([L142](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L142-L142)).
3. **Frontier 15 anchors (nit).** Four archive links land before the declaration cited: `SharpMordellConjecture` 412 (`IsLogarithmic` at 413), 500 (`NodalFamily` at 502), `UniformBombieriLang` 84 (`Uniformly` at 86) and `EffectiveMordellSharp` 53 (`Genus` at 55). The other 24 F15 anchors are exact.
4. **Superseded values in 6P3, not errors.** 428 is superseded by 229 ([prior B1-11](../wave-19/opus55_audit_w19_post04bcf62_five_commits.md#L178-L178)), and K_qual 22 by 21.

## 2. Block 1 ledger: W19-6P3 against the blind twin (42 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B1-01 | Copositivity is the exact actual self-square test; M(n) = mI + M(0, n₁, …); Q_n(t1 + ρ) = mt² + 2tn_ρ + n(ρρ̄) (*6P3 L36–L73* *(private archive)*) | Character tables of all three groups; ⟨χ_iχ_j, 1⟩ = δ_ij recomputed | VERIFIED |
| B1-02 | A₅ family n = (m, −k, k, 0, k² + k − 1) passes every self-square, Hecke and induced-zeta test for all m, k ≥ 1 (*L79–L91* *(private archive)*, *L104–L120* *(private archive)*) | Symbolic certificate M − vvᵀ ∈ ℕ[m−1, k−1]; all raw rows pair into ℕ[m−1, k−1]; copositive at m, k ≤ 3 by the 31-system test | VERIFIED |
| B1-03 | SL₂(5) family n = (m, −k, 0, k² − 1, 0, k, 0, 0, k) (*L94–L102* *(private archive)*) | Same certificate; requires 3a = Sym²(2a); exchanged labels give an actual negative self-square (nit) | VERIFIED |
| B1-04 | m = k = 1 A₅ matrix; M − (e₀−e₁)(e₀−e₁)ᵀ ≥ 0; minors −2 and −8 (*L122–L134* *(private archive)*) | Matrix as printed; (3a, 4) minor −2; −8 on (3a, 6_s), one of 15 | VERIFIED |
| B1-05 | Scope; twisting by ψ keeps the mt² term; all irreducible diagonals positive (*L136–L150* *(private archive)*) | ψψ̄ = 1; positive constant terms on every diagonal | VERIFIED |
| B1-06 | Principal-system criterion; 31 and 511 systems (*L154–L176* *(private archive)*) | Proof checked; exact LP implementation agrees with Hadeler on 382 matrices | VERIFIED |
| B1-07 | B_H generated by P Ind λ (λ ≠ 1, dim 1); rational membership gives entire continuation (*L182–L195* *(private archive)*) | Ind λ has no trivial constituent; clearing denominators and meromorphy | VERIFIED |
| B1-08 | Cone table 59/8/5/6, 156/24/11/13, 76/20/10/12 (*L197–L201* *(private archive)*) | Subgroups, rows, extreme rays and facets recomputed | VERIFIED |
| B1-09 | 12 SL₂(5) facets do not replace the certified 11 of an earlier system (*L203* *(private archive)*) | 12 verified for B_H; the 11-facet system's generators are not supplied ([prompt L13](../wave-19/web_ui_prompts/prompt_w19_6p3.md#L13-L13)) | QUALIFIED |
| B1-10 | Explicit A₅, S₅ and SL₂(5) inequalities cut out the self-square preimages (*L205–L252* *(private archive)*) | Printed normals equal the computed facets | VERIFIED |
| B1-11 | Anti-circularity; witnesses; violations by −2t; P(3a²) = 3a + 5 ∉ B_H (*L256–L288* *(private archive)*) | Only negative fusion entries join 1 to the pole; violations for t ≤ 6 | VERIFIED |
| B1-12 | `decide_orders.py` and package-printed coefficients and facet matrices (*L178* *(private archive)*, *L213* *(private archive)*) | Not in custody; the procedure itself is B1-06 | QUALIFIED |
| B1-13 | r_new ≤ (4√B)^{d−1}; v₂(r_new) ≤ (d − 1)(2 + ½log₂B) (*L298–L330* *(private archive)*) | Sturm B = ⌊I/6⌋ on seven conductors; annihilator argument (§1.3) | VERIFIED |
| B1-14 | Same-sign refinement 2^w(4√B)^{d_same−1}; d_same = 1 ⇒ r_new ∣ 2^w (*L334–L354* *(private archive)*) | Eigenvalues 2^w and 0 for w ≤ 6; squarefree level stipulated | VERIFIED |
| B1-15 | T_t = ℤ₂[X]/(X(X − 2^t)) is Gorenstein with fixed residual algebra and congruence length t (*L358–L383* *(private archive)*) | Determinant −1; 𝔽₂[X]/X²; I/I² = ℤ/2^t for t ≤ 11 | VERIFIED |
| B1-16 | dim Sel₂ ≤ 2(ω(N) + 1) (*L385–L390* *(private archive)*) | Kummer ambient; 2 ∣ N in the stipulated regime 32 ∣ abc | VERIFIED |
| B1-17 | v₂(‖v‖²) ≤ 2 in ℤ⁴; every t ≥ 3 occurs in ℤ⁵ (*L392–L404* *(private archive)*) | Mod-8 argument; one-bit lifts for t = 3, …, 120 | VERIFIED |
| B1-18 | Bridge m_f = N L(1, Sym²f) e^{2h_F(O)}/2π with c_f = 1 (*L408–L414* *(private archive)*) | Stipulated by the prompt; Manin constant cited | QUALIFIED |
| B1-19 | ‖dx/2y‖² ≥ 5π/(96c) (*L416–L429* *(private archive)*) | x = cu, area 5π, bound 48 checked on 4000 samples | VERIFIED |
| B1-20 | 2h_F(O) ≤ log c + O(1); a least rational isogeny has degree ≤ 163 (*L431–L435* *(private archive)*) | Cited | QUALIFIED |
| B1-21 | log m_f ≤ log c + (1 + ε)log N + C_ε; log m_f ≪ N^{1/3}(log N)³ (*L437–L454* *(private archive)*) | Correct implication from B1-18, B1-20 and Stewart–Yu; equals the twin's [BT L107–L112](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L107-L112) | VERIFIED |
| B1-22 | Pastén's two estimates (*L456–L468* *(private archive)*) | Cited | QUALIFIED |
| B1-23 | Squarefree conductor: congruence number = modular degree; new ideal divides full (*L470* *(private archive)*) | Agashe–Ribet–Stein; the full complement contains the new one | VERIFIED |
| B1-24 | Gap N^{1/3}(log N)² to the (2 + ε)log N target (*L472–L480* *(private archive)*) | Exponent arithmetic | VERIFIED |
| B1-25 | D₂ ≪ N^{2+ε} forces S_odd ≥ N^{δ/2}; N^C does not (*L484–L504* *(private archive)*) | ε = δ/4 leaves 3δ/4 − o(1) | VERIFIED |
| B1-26 | Δ(y² + y = x³) = −27: good at 2 (*L512–L520* *(private archive)*) | Tate invariants; j = 0 | VERIFIED |
| B1-27 | Good-factor invariance of the log threshold at arbitrary valuation rank (*L522–L545* *(private archive)*) | §1.1: upper bound by properness; Gauss/étale extension with equal value group; descent IW ∩ F = I; the archive literals quantify arbitrary rank | VERIFIED |
| B1-28 | δ_d(E₁ × E_good) = δ_d(E₁) and d₀ = 6 (*L547–L560* *(private archive)*) | Deduction verified; E₁'s onset is the W17 certificate; twin profile recomputed | QUALIFIED |
| B1-29 | 6 ≤ max_{dim A = 2} d₀(A) ≤ 428 (*L562–L567* *(private archive)*) | 428 inherited; superseded by 229 ([prior B1-11](../wave-19/opus55_audit_w19_post04bcf62_five_commits.md#L178-L178)) | QUALIFIED |
| B1-30 | Common denominator forces stabilization; the h·ℤ version needs no monotonicity (*L571–L588* *(private archive)*) | Discreteness argument checked | VERIFIED |
| B1-31 | Countermodels δ_d = 1/d and the step at H (*L592–L602* *(private archive)*) | Subadditive, monotone, as printed | VERIFIED |
| B1-32 | normalizedLogAbs at L′ = L lies in (log Nw)ℤ; unbounded e gives (log Nw/e)ℤ; α_K, d₀, c_∞ undefined in the archive (*L604–L618* *(private archive)*) | Literal [L46–L51](../../statements_only/statements_only/LangSilvermanConjecture.lean#L46-L51) and [L75–L84](../../statements_only/statements_only/LangSilvermanConjecture.lean#L75-L84); no such declarations | VERIFIED |
| B1-33 | Census 1,162 / 184 / 188 / 208 / 41 (*L626–L634* *(private archive)*) | Own census; twin's 189, 0 FQN, 7,424 lines also reproduced | VERIFIED |
| B1-34 | Interface table anchors (*L636–L650* *(private archive)*) | All 40 cited lines start the named declaration | VERIFIED |
| B1-35 | Six named predicates are single-file (*L652* *(private archive)*) | Declared and used in one file each | VERIFIED |
| B1-36 | `VojtaBothDegrees` ⇒ qualitative rational ABC with slope 1 + 1/(n + 1) (*L658–L685* *(private archive)*) | Hypotheses on ℙ¹; heights; truncated counting = log rad on random triples | VERIFIED |
| B1-37 | Artin ⇒ both literal Dedekind conjuncts (*L689–L716* *(private archive)*) | W multiplicities ≥ 0, trivial 0, over every subgroup pair of three groups | VERIFIED |
| B1-38 | A foundational minimum needs an admissible principle language (*L720–L729* *(private archive)*) | Conjunction packaging; agrees with [BT L215](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L215-L215) | VERIFIED |
| B1-39 | K_qual = 22 and K_exact = 28 remain register-relative values (*L731–L735* *(private archive)*) | Supplied by the prompt; 21/28 in the twin and Frontier 15 | QUALIFIED |
| B1-40 | Missing bridges; 12/11 does not reach 3/2 (*L737–L748* *(private archive)*) | 12/11 < 3/2 ≤ 2 − 1/(n + 1) | VERIFIED |
| B1-41 | Final gate: 85 payload files, nine controls, archive `d845d182…` (*L814–L823* *(private archive)*) | Not in custody; six session-local links; digest absent at the pin | QUALIFIED |
| B1-42 | Input custody: 346,624 B, supplied SHA-256, 41 Lean files (*L28* *(private archive)*) | Recomputed | VERIFIED |

## 3. Head-to-head register: W19-6P3 against `cc78e1d`

| Part | W19-6P3 | Blind twin `cc78e1d` | Adjudication |
|---|---|---|---|
| I | Closed-form families for every m, k ≥ 1; decision procedure; explicit inequalities for three groups (*L77–L252* *(private archive)*) | Sharp minimal compensation 2 (A₅ 3a) and 1 (SL₂(5) 2a), rising to 2 with Sym^j ([BT L33–L52](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L33-L52)) | Agree. The twin is sharper; 6P3's A₅ vector equals the twin's at m = 1 and its SL₂(5) vector adds k·6_s |
| II | Same Sturm and same-sign construction; T_t and ℤ⁵ countermodels; Stewart–Yu envelope (*L296–L504* *(private archive)*) | Same construction; E¹² period-shape formula log m_f = log c + log N − log(1 + log(c/min)) + O(log log 3N) ([BT L66–L114](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L66-L114)) | Agree on N^{1/3}(log N)³. The twin is sharper on the period shape; 6P3 adds two exact countermodels |
| III | Invariance with an explicit decomposition and the descent IW ∩ F = I; d₀ = 6 with the supplied E₁; 428 (*L510–L618* *(private archive)*) | Invariance with Gauss/étale details; explicit E₁ profile; J₃ onset 4; order-32 onset 33; 229 ([BT L120–L185](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L120-L185)) | Both invariance proofs are sound at arbitrary rank (§1.1). The twin is stronger overall |
| IV | Census; Vojta ⇒ ABC and Artin ⇒ Dedekind written in full; K_qual 22 (*L622–L748* *(private archive)*) | Census with FQN; register 21/28 with closures ([BT L189–L215](../wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md#L189-L215)) | No conflicting count. The twin is stronger (21); the 6P3 arrows are verified and complementary |

## 4. Block 2 ledger: Frontier 15, `9e966fe` (31 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B2-01 | Elkies absorption margin ((t+2)(2g−2) − N)/(t+1); slope two fails for N ≥ 2(2g−2) ([F15 L18–L25](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L18-L25)) | Symbolic identity; Riemann–Hurwitz count | VERIFIED |
| B2-02 | Moving genus-two obstruction: height ≤ log 17, 360 cross-ratios, b(N) covers, p − 1 > 360b(N) ([L27](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L27-L27)) | Coefficients 1, −6−a, 11+6a, −6−11a, 6a, 0; bound 17; 360; b(N) | VERIFIED |
| B2-03 | Map over the coefficient field; (x−M)⁴ presentation height in [4 log M, 4 log M + log 6]; h(x) ≤ h(x−M) + log M + log 2 ([L29](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L29-L29)) | Checked for M ≤ 10⁴ and on random rationals | VERIFIED |
| B2-04 | C_a: y² = (x²−a)⁵ − (x²−a) has genus four and moves in moduli; x⁸ coefficient −5a; h(a) ≤ 2H + log 5 ([L33](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L33-L33)) | Discriminant zero set {0, ±1, ±i}; moving cross-ratio | VERIFIED |
| B2-05 | Radical ≤ 3h(z)/4 + (log 2)/2 and the all-field bound from `SlopeOneExplicit` at t = 3 ([L35–L39](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L35-L39)) | Orders divisible by 8 and 2; leaves 1/16; constants match the literal | VERIFIED |
| B2-06 | Allowance comparisons for Vojta, SharpMordell, Height and BMY ([L41](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L41-L41)) | Read | QUALIFIED |
| B2-07 | Quantifier order of `WeilOfDiscs`/`DiscsOfWeil` ([L45](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L45-L45)) | Literal `ForHeights`: ∃ c before ∀ F, P, w; no rate or computability | VERIFIED |
| B2-08 | Genus-zero comparisons through log dualizing residues ([L47–L55](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L47-L55)) | Read; no gap found | QUALIFIED |
| B2-09 | Positive genus: Knudsen ψ_x ≃ ω_π(Σz_i), Smyth contraction, `DiscsOfWeil` ([L57–L73](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L57-L73)) | Read; no gap found | QUALIFIED |
| B2-10 | `WeilOfDiscs` by the uniform univalence estimate ([L75–L81](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L75-L81)) | Constants 1/12 and 48 verified; argument read | QUALIFIED |
| B2-11 | Row-19 forms: m·[E:F]·(U + d log(12/√π)) ≤ m·[E:F]·(U + 4s) ([L83–L99](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L83-L99)) | Equals the literal `DivisorFormsAt` budget; tails 1/7, \|q − X\| ≤ \|X\|/3, 1/12, (12/√π)^m | VERIFIED |
| B2-12 | `HeightAckermannBounds` ⇒ `DivisorAckermannBounds` in every genus at the printed rows ([L101](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L101-L101)) | Row 16 via `LineHeightWith`, 1/√π < 1; row 19 via B2-11 | VERIFIED |
| B2-13 | Height-bundle comparisons; diag(2^j, 2^{−j}) ([L103](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L103-L103)) | Fixed determinant, unbounded evaluation | VERIFIED |
| B2-14 | One SharpMordell leaf suffices in either register ([L3](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L3-L3), [L8](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L8-L8)) | Rests on B2-08 to B2-10 and the Frontier 14 reconstruction | QUALIFIED |
| B2-15 | `Generates` ⟺ density; singleton and small-set clauses; the mP example ([L107](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L107-L107)) | Literal [Below and ForAllData](../../statements_only/statements_only/LangSilvermanConjecture.lean#L335-L359) | VERIFIED |
| B2-16 | Isotypic projections and the grid: OverPoint ⇒ OverSmall with factor q⁴ ([L111–L118](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L111-L118)) | q(q+1)^{q−1} < (q+1)^q; hyperplane counts on the grid; √ĥ ≤ q²√t | VERIFIED |
| B2-17 | Néron trace comparison; N_g = 5^{4g²}; c_v ≤ g(1 + d⌈log₂N_g⌉); H′ ([L120–L136](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L120-L136)) | Inequalities verified; Néron-model argument read | QUALIFIED |
| B2-18 | The sole additional free leaf is the generating-singleton `Below` budget ([L138](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L138-L138)) | Needs rational torsion and the Frontier 14 implications | QUALIFIED |
| B2-19 | Printed all-rank count when S_A ≥ 4 ([L140–L142](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L140-L142)) | Ackermann inequalities, τ ≤ (2d)^{a²}, 4B_bτ² ≤ B_g, coset injection verified; premises `Below` and Torsion; headline omits Torsion (nit) | QUALIFIED |
| B2-20 | Frame-independent slope classes; 143/48, 43/36, 2/5 force 720; D(2) = M(2) ([L148](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L148-L148)) | lcm = 720; 2880 = lcm(720, 64) | VERIFIED |
| B2-21 | 2-groups in characteristic two are unipotent; image sizes 1, 2, 4 ([L150–L152](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L150-L152)) | Standard; three sizes realized in the census | VERIFIED |
| B2-22 | W residue actions; seven index-two subgroups; 256-subgroup census 19/69/45/59/60/4 ([L154–L156](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L154-L156)) | Built from the printed formulas; orders 1/11/68/48 | VERIFIED |
| B2-23 | H¹(G, 𝒪_J^×) ≅ ℤ/e for totally ramified J/K ([L158](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L158-L158)) | Units/valuation sequence and Hilbert 90 | VERIFIED |
| B2-24 | Elliptic identities, s_E, h_P and the E[3] inertia level ([L160–L173](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L160-L173)) | 40 random curves; resolvent and pair sums; odd level below 2e | VERIFIED |
| B2-25 | Order 64: triples (1,1,3), (1/2,5/4,1); slope 5/2; prime 53; no principal polarization; twist 3 ([L175–L181](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L175-L181)) | Ring computation at e = 3; parity of polarization degrees | VERIFIED |
| B2-26 | Order 128: (2,2,5) with v_L(2) = 6; level 11 < 12; slope (6−1)/2 = 5/2; prime 31·47; twist 3 ([L183–L187](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L183-L187)) | Ring computation at e = 6; σ(f)/f leads at level 11 | VERIFIED |
| B2-27 | Kummer-unit levels {1: 12, 3: 3, 6: 1} and {5: 12, 11: 3, 12: 1} ([L189](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L189-L189)) | Ratios of representatives; products would give level 10 | VERIFIED |
| B2-28 | Uniform exclusion: slopes in (1/12)ℤ, ground denominator divides 24 ([L191](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L191-L191)) | Discriminant slopes and the diagonal formula | VERIFIED |
| B2-29 | 2-part rule; 720 needs 8 ∣ v_J(u) at order 128 and 4 ∣ v_J(u) at order 64 ([L193](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L193-L193)) | 2^{j − min(j, v₂(v_J(u)))}; 1440 and 2880 cases | VERIFIED |
| B2-30 | Diagonal-minimum slope formula and the full wreath image ([L177–L179](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L177-L179), [L185](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L185-L185)) | Read | QUALIFIED |
| B2-31 | Register 21/28 restated with the Frontier 14 gate digests ([L198–L203](../wave-19/astra_w19_frontier15_mordell_langsilverman_and_d2.md#L198-L203)) | Same digests; the coset gate stays QUALIFIED ([prior B3-05 to B3-07](../wave-19/opus55_audit_w19_post04bcf62_five_commits.md#L231-L233)) | QUALIFIED |

## 5. Block 3 ledger: `290a9ee` and `030196b` §1 (29 claims)

| ID | Claim | Evidence | Verdict |
|---|---|---|---|
| B3-01 | Dual-distance proposition and integral witness ([R1 L127–L134](astra63_w20_short_hecke_frames_and_congruence_crucible.md#L127-L134)) | Norm duality; 60 exact instances: LP primal = dual, chain, t ≥ ⌈r/D⌉, integral z | VERIFIED |
| B3-02 | r_M = m_f: full Fourier Hecke image with U_p^e, Sturm integrality, Agashe–Ribet–Stein at every prime ([SP2 L11–L19](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L11-L19)) | 53,130 squarefree; complement includes all old copies; optimal degree | VERIFIED |
| B3-03 | ID 21: S_f(55,296) = 2,991,530; 118S_f < m_f; ratio in (4.4737, 4.4739); t_f ≥ 528 ([L21–L25](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L21-L25)) | Legendre-sum coefficients; PARI | VERIFIED |
| B3-04 | Integral dual obstruction with K₀‖z − w‖₁ < 1 ([L26](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L26-L26)) | K₀S/m_f < 1; extension from primitive Λ | VERIFIED |
| B3-05 | Signed-cell difference strictly negative on the a-direction ([L28](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L28-L28)) | Uses round 1's H, F, G, U, not re-derived | QUALIFIED |
| B3-06 | Level table for the seven conductors ([L32–L43](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L32-L43)) | No elliptic points; D = 1 + I/12 − 2^{ω−1}; B, M₀, K₀, M₁ | VERIFIED |
| B3-07 | 15 committed rows, their signed minimal models and S₀ ([L45–L64](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L45-L64), [L85–L89](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L85-L89)) | Allowlist parsed by regex; primitive even triples; exact S₀ for all 15 | VERIFIED |
| B3-08 | Conductors and the m_f column ([L47–L63](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L47-L63)) | PARI: conductor and min ellmoddegree over the isogeny class | VERIFIED |
| B3-09 | K₀S₀, L₀, S₁ and L₁ columns ([L47–L63](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L47-L63)) | L₀ recomputed; S₁ by PARI; L₁ = 1 re-derived for seven rows | VERIFIED |
| B3-10 | Rejections 10/15 (ternary), 1/15 (K₀), 1/15 (heights one and two at M₁) ([L66](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L66-L66)) | Counted from the recomputed columns | VERIFIED |
| B3-11 | ID 21 first-M cutoffs and adjacent sums ([L68–L77](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L68-L77)) | PARI | VERIFIED |
| B3-12 | Independent period degrees; ID 21 area/J₀ = m_f ([L79–L117](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L79-L117)) | Outcome confirmed by PARI for all 15 rows; 80,231,144,620,032,000 = 50,803,200·m_f; rounding budget read | VERIFIED |
| B3-13 | Exponents 1.3654 < log S₀/log M₀ < 1.3655 and 0.5740 < log 528/log M₀ < 0.5741 ([L123](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L123-L123)) | Recomputed | VERIFIED |
| B3-14 | Sufficient region (1 + β)(α + 3/2) ≤ 2 and its boundary points ([L167–L171](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L167-L171)) | Boundary identity; points (0, 1/2), (1/7, 1/4), (1/3, 0); β ≤ 1/3 | VERIFIED |
| B3-15 | Elementary Stewart–Tijdeman family with c/N ≥ exp(κF(N)), κ < 2 ([L173–L178](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L173-L178)) | Pigeonhole, radical bound, PNT, S-unit unboundedness; k = 3..5 | VERIFIED |
| B3-16 | m_f ≥ N²exp(κ′F(N)); t_f lower bound; no fixed polylog allowance at the boundary ([L180–L188](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L180-L188)) | Correct given the cited project-internal Frey degree bound | QUALIFIED |
| B3-17 | §6.1: Fricke-sign valence contradiction ([L194](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L194-L194)) | 2(⌊B/2⌋ + 1) > I/6; same sign at 0 and ∞ | VERIFIED |
| B3-18 | §6.2 top-row lemma: j count and Bézout extension into Γ₀(N) ([L205–L207](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L205-L207)) | 18 squarefree levels outside [120, 800] | VERIFIED |
| B3-19 | Fricke height y′ = η/(N\|z + j\|²) ∈ [1/(6X), 1/X] and the slash factor ([L208–L212](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L208-L212)) | Matrix W_Nγσ; determinant N | VERIFIED |
| B3-20 | Schwarz bound, P = 2A/X + 12S(2N)^{−50}, cusp decay, S ≤ 2NP, absorption ([L214–L218](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L214-L218)) | Exponent 100π/6 = 52.3598…; max(η, q/2π) ≤ 2N | VERIFIED |
| B3-21 | Petersson pairing, Parseval and Deligne, divisor sum; D_f(M) ≫ M N^{−ε} ([L220–L230](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L220-L230)) | Unfolding; ‖f‖² ≫ N/log(2N) cited (Hoffstein–Lockhart) | VERIFIED |
| B3-22 | At M₁: D_f ≫ N^{4/3−o(1)}; real threshold N^{2/3+o(1)} under abc ([L232](astra63_w20_spar2_sf_n53130_refutation_and_tradeoff.md#L232-L232)) | Exponent arithmetic | VERIFIED |
| B3-23 | The 17 raw rows; z ≥ 0 not a row ([SOL L15–L34](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L15-L34)) | Rebuilt from the A₅ character table | VERIFIED |
| B3-24 | Two-way identities and pole criteria ([L38–L44](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L38-L44)) | 13,016 cone points | VERIFIED |
| B3-25 | Triplet tests \|H_i\| + \|H_i′\| + \|JT\| > 0 and attained bounds ([L46–L58](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L46-L58)) | Exhaustive on the cone sample | VERIFIED |
| B3-26 | Base-zero test: T ≠ 0 and B′ ≠ 0 exclude both triplet poles ([L60–L66](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L60-L66)) | b + w ≥ m + k | VERIFIED |
| B3-27 | Quotient test \|Z\| + \|P\| + \|TP′\| > 0 ⇒ U regular ([L68–L74](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L68-L74)) | p + 2w ≥ 2ℓ | VERIFIED |
| B3-28 | D(m, p, w) = min{m, p, w + ⌊p/2⌋}; the test passes iff D = 0 ([L76–L82](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L76-L82)) | 7 × 9 × 7 box with witnesses | VERIFIED |
| B3-29 | Converse failures (1,1,1,0,1), (1,−1,2,1,2), (1,0,1,−1,3) ([L84](astra63_w20_artin_joint_zeros_zeta_vs_l5.md#L84-L84)) | Checked | VERIFIED |

## 6. Gate C strength ledger (six anchors)

[derived] The anchors and benchmarks are those of the pinned ledger, where they are rows L16–L21. The wiki commit `8d2fa7e` moved them to [L18–L23](../../STRENGTH_LEDGER.md#L18-L23) and marks each one OPEN; the rows are otherwise unchanged. No anchor is proved.

| Universal anchor | Benchmark | What the audited results establish | Audit status |
|---|---|---|---|
| **`ANCHOR-ABC`** | `ABC-QUAL-FREY` | `VojtaBothDegrees` ⇒ qualitative rational ABC (B1-36); relative abc ⇒ one explicit moving genus-four Mordell family (B2-05); the Elkies/Belyi absorption degenerates on moving genus-two models of height ≤ log 17 (B2-02); log m_f ≪ N^{1/3}(log N)³ (B1-21) | Conditional arrows VERIFIED; no arrow to the benchmark |
| **`ANCHOR-AXD`** | `AXD-DYADIC` | Targeted SF fails at N = 53,130 (t_f ≥ 528 > 118, B3-03); the region (1 + β)(α + 3/2) ≤ 2 is sufficient for m_f ≤ N^{2+o(1)} (B3-14); unconditional D_f ≫ M N^{−ε} (B3-21); 6P3's v₂(r_new) bounds control only the 2-part, as the anchor note says | Refutation and theorem VERIFIED; the infinite obstruction QUALIFIED (B3-16); benchmark untouched |
| **`ANCHOR-ERH`** | `ERH-F12-SIZE` | Nothing in the three blocks | Untouched |
| **`ANCHOR-ARTIN`** | `ARTIN-A5-PAIR` | Formal poles of every depth survive all reducible self-square and Hecke tests at m = 1 (B1-02, B1-03); Sol's value-and-first-derivative certificate excludes triplet poles pointwise (B3-25, B3-26) | Obstruction and pointwise certificate VERIFIED; no pair holomorphy |
| **`ANCHOR-DED`** | `DED-A5-RHO4` | Artin ⇒ both Dedekind conjuncts (B1-37); the quotient test makes L(ρ₄) = B/Z regular wherever \|Z\| + \|P\| + \|TP′\| > 0, and D(m, p, w) is the exact information limit (B3-27, B3-28) | Conditional arrow and pointwise test VERIFIED; benchmark untouched |
| **`ANCHOR-GEOM`** | `GEOM-INTERFACE` | `InLogLattice` threshold invariance under good factors at arbitrary valuation rank (B1-27); literal normalization lattices (B1-32); Lang–Silverman reductions to the singleton `Below` budget (B2-15 to B2-19); wild surfaces of orders 64 and 128 with slope 5/2, 720 ∣ D(2) ∣ 2880 open (B2-25 to B2-29) | Local results VERIFIED; global reductions QUALIFIED |

## 7. List A: uncertainties, errata and follow-up spot-checks

1. **Part III inputs.** The onset 6 of E₁ and its divisor values come from the W17 certificate (B1-28). The upper bound 428 is inherited and superseded by 229 (B1-29). The arbitrary-rank invariance itself is closed (B1-27).
2. **6P3 package not in custody.** This covers `decide_orders.py`, the printed coefficient and facet files, the 85-file archive `d845d182…` and its final gate (B1-12, B1-41). The six session-local links lead outside the repository.
3. **Stipulated or cited Part II inputs.** The E¹² bridge, the Manin constant, the 2h_F/163 comparison and Pastén (B1-18, B1-20, B1-22).
4. **Register.** 6P3's K_qual = 22 is superseded by 21. That rests on the Vojta ⇒ EffectiveFaltingsCosets paper proof (B1-39, B2-31).
5. **Label nit.** 6P3 should state that 3a = Sym²(2a) in its SL₂(5) coordinates (B1-03).
6. **Frontier 15 comparisons.** The Knudsen identification, the Smyth contraction and the univalence estimate were read, not re-derived (B2-08 to B2-10). The single-leaf collapse depends on them (B2-14). The wiki still lists `WeilOfDiscs`/`DiscsOfWeil` as open; a dedicated check should come before it is changed.
7. **Frontier 15 Lang–Silverman.** The Néron comparison and the free-leaf reduction were read (B2-17, B2-18). The printed region needs the Torsion rational conjunct, which the headline omits (B2-19, nit).
8. **Frontier 15 anchors (nit).** Four links land one or two lines early (§1.12).
9. **`290a9ee` dependencies.** The signed cells rest on round-1 objects (B3-05). The infinite obstruction rests on the project-internal Frey degree lower bound (B3-16).
10. **Not audited in depth.** In `290a9ee`: the §3.3 rounding budget (its outcome is PARI-confirmed), §4.2, §6.3–§6.4, and §7, the H4 proposal, which was deliberately not engaged. In Frontier 15: the §4 diagonal-minimum formula and the wreath identification (B2-30).

## 8. List B: high-impact load-bearing claims certified by the second family

1. **Good-factor invariance at arbitrary valuation rank.** This is the critical Sol check. Upper bound by properness; Gauss/étale extension with equal value group; descent IW ∩ F = I. No uniformizer is needed, so the claim does not overreach (B1-27).
2. **Formal Artin poles at a simple zeta zero.** Symbolic certificates for every (m, k), the exact B_H cones and the anti-circularity witnesses (B1-01 to B1-11).
3. **Part II integral bounds and countermodels.** The Sturm annihilator and same-sign bounds; T_t and the ℤ⁵ lattice (B1-13 to B1-17).
4. **Two conditional arrows.** Vojta ⇒ qualitative ABC and Artin ⇒ both Dedekind conjuncts; the literal sharing census (B1-33 to B1-37).
5. **Frontier 15 §1.** The moving genus-two Belyi obstruction and the explicit genus-four family under relative abc (B2-01 to B2-05).
6. **Frontier 15 §2 bookkeeping.** The literal quantifier order and HeightAckermannBounds ⇒ DivisorAckermannBounds at the printed intercepts (B2-07, B2-11, B2-12).
7. **Wild surfaces of inertia orders 64 and 128.** Slope 5/2 and twists 3; the census of W; Kummer levels; the 2-part rule leaving 720 ∣ D(2) ∣ 2880 open (B2-20 to B2-29).
8. **Exact-cap SF refutation at N = 53,130.** Proved under squarefree ARS with U_p in the Hecke ring; all 15 rows, from scratch and by PARI (B3-01 to B3-12).
9. **The §6.2 real-distance theorem.** Verified line by line, with the trade-off region and the Stewart–Tijdeman construction (B3-14, B3-15, B3-17 to B3-22).
10. **Sol's A₅ jet certificate.** The triplet, base-zero and quotient tests, with the exact information limit D(m, p, w) (B3-23 to B3-29).

## 9. Verifier stages

[computed] Timings come from the run that generated this report: total 54.6 s, including `--selftest` and `--gp`. `--selftest` adds 33 mutation controls, all rejected. The ledger stage checks this report's own table: contiguous IDs, header tallies, the total row and the quoted verifier SHA-256.

| Stage | Measured (s) | Checks | Code |
|---|---:|---|---|
| `custody` | 0.5 | 8 pinned inputs and working copies; untracked 6P3 digest, its session copy and ledger digest; TAR size, SHA-256 and 41 members against the pin; drift touches no audited input | [L30–L57](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L30-L57), [L135–L169](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L135-L169) |
| `census` | 0.0 | Own declaration census (1,162 / 184 / 188 / 189 / 208 / 0 FQN / 41 sorry / 7,424 lines); 40 6P3 and 24 F15 anchors; four F15 near misses; six single-file predicates | [L175–L370](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L175-L370) |
| `block1_I` | 0.5 | Character tables, subgroups 59/156/76, rows, rays, facets; printed inequalities; symbolic family certificates; 31/511 systems; minors −2/−8; label convention; witnesses; Hadeler cross-check | [L377–L875](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L377-L875) |
| `block1_II` | 0.1 | Sturm B; v₂ corollary; A_f eigenvalues; T_t; Sel₂ ambient; ℤ⁴ and ℤ⁵ valuations; 5π/(96c); envelope exponents | [L882–L955](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L882-L955) |
| `block1_III` | 0.0 | Δ = −27; twin E₁ × B profile and d₀ = 6; countermodels; literal `normalizedLogAbs`/`finLogNorm`; rank-two Gauss lemma | [L962–L1049](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L962-L1049) |
| `block1_IV` | 0.3 | `VojtaBothDegrees` hypotheses; ABC slope; log rad; W multiplicities over all subgroup pairs; Dedekind literals; K_qual 22/21; 12/11; final gate not in custody | [L1056–L1108](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1056-L1108) |
| `block2` | 0.2 | Belyi margin, 17, 360, b(N); genus-four family and `SlopeOneExplicit`; `ForHeights` order; m·[E:F]·(U+4s); Lang–Silverman literals and inequalities; elliptic identities; ring computations; Kummer levels; W census; 720/1440/2880 | [L1114–L1495](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1114-L1495) |
| `block3_frey` | 7.2 | Level table; 15 rows against the allowlist; signed models; S₀ by exact Legendre sums; L₀, L₁, counts; ID 21 arithmetic, area/J₀, exponents | [L1501–L1515](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1501-L1515), [L1539–L1625](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1539-L1625), [L1723–L1815](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1723-L1815) |
| `block3_analytic` | 8.5 | Trade-off boundary; 60 dual-distance instances; Stewart–Tijdeman k = 3..5; §6.2 top row, Bézout, Fricke height, slash factor, cusp maxima, Schwarz and absorption constants, divisor sums | [L1526–L1536](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1526-L1536), [L1628–L1720](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1628-L1720), [L1818–L1910](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1818-L1910) |
| `block3_sol` | 0.0 | 17 raw rows; 13,016 cone points; triplet, base-zero and quotient tests; D(m, p, w) with witnesses; converse failures | [L1516–L1523](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1516-L1523), [L1913–L1975](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1913-L1975) |
| `gp` | 33.2 | PARI/GP: conductors, min `ellmoddegree` over `ellisomat` = m_f, S₀ and S₁ for 15 rows; ID 21 first-M cutoffs | [L1981–L2045](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L1981-L2045) |
| `privacy` | 0.0 | 0 hits in the verifier, this report and the inbox entry once published | [L2051–L2074](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L2051-L2074) |
| `ledger` | 0.0 | Ledger IDs contiguous; header table equals the tallies; total row; the report quotes the verifier SHA-256 | [L2077–L2103](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L2077-L2103) |
| `selftest` | 3.9 | 33 mutation controls, each rejected | [L2106–L2170](../checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py#L2106-L2170) |

## 10. Reproduction and deliverables

[read] From the repository root:

```
uv run --offline --with sympy python3 -B attacks/checks/opus55_audit_w19_6p3_9e966fe_sol_and_290a9ee_check.py --selftest
```

Add `--gp PATH` with a PARI/GP binary for the conductor, modular-degree and Fourier-sum cross-check (about 35 s). Without `--gp` the run takes about 20 s. Verifier SHA-256: `171608958d4315df1b85f51dc601c289e590a135f12151b97833c7c425f5a463`.
