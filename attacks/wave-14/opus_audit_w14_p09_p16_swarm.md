# Wave 14 Swarm B (`5.6 Pro`): cross-family audit of W14-P09 and P11–P16

Opus 5.5, cross-family auditor. Research pin `3cc066b`; grades are against the literal archive files in `statements_only/statements_only/`. Written at HEAD `42e905a` and rechecked at `0d8ea3e`; the eight post-pin commits change no input and no verdict (§8). Verifier: [opus_audit_w14_p09_p16_check.py](../checks/opus_audit_w14_p09_p16_check.py), all default stages pass in 7.9 s (§9).

## 1. Headline verdicts

| Probe | Main result of the response | Audit verdict |
|---|---|---|
| *P09* *(private archive)* | All eight degree-nine/ten, genus-zero-to-three cells on $X_7$ stay open; two exact $D=2H-R$ censuses; log BMY too weak | **OPEN, agreed.** Both censuses reproduced exactly (new). The log-BMY refutation is `VERIFIED`. The lattice and degree-six facts are `VERIFIED` but already in the repo |
| *P11* *(private archive)* | $\mathrm{Jac}(C_s)\sim_K E_A\times E_T^3$ and every local factor above $p\le100$ over $K=\mathbf Q(\zeta_7)^+$ | **`VERIFIED`:** 36/36 good rows, $(7,t)$ and $(13,t-11)$. $(2)$ is `QUALIFIED`. The 343 diagonal translates remain `OPEN`, so the "1,029 curves" request is answered only for the three Galois-conjugate seeds |
| *P12* *(private archive)* | No exponent-seven off-line family of image degree $D\le6$; Theorems S and A | **`VERIFIED`**, conditional on the census as stated. Two items are `QUALIFIED`: $D=7$, and "census transfers to all $N\ge7$" |
| *P13* *(private archive)* | Tricanonical quadratic cover for every genus $g\ge2$ (R9) | **Mathematics `VERIFIED`** but not new (W11-P11, Module 84). Lean `OPEN`; the 31 generators remain |
| *P14* *(private archive)* | 193 heads; 3 "proved" and 15 open named leaves | **Counts `VERIFIED`.** BL-2 is the only Lean-proved full leaf (Module 82, not new). Snippet 4 fails in Lean 4.34.1 |
| *P15* *(private archive)* | Affine-line lemma, all-degree even–even corner theorem, Pell residual family | **`VERIFIED`** (narrow, new). `NoIntPairing` remains `OPEN`; the 31 generators remain |
| *P16* *(private archive)* | Skolem receiver matrix, dominations on a subclass, route refutation | **Transcription and subclass `VERIFIED`.** Both arrows `OPEN`; the 31 generators remain |

**31 → 30: no route closes.**
- P13, P15 and P16 each end at a conditional statement. Each names the missing assertion correctly:
  - P13: a Lean proof of `TricanonicalQuadraticEmbeddingHypothesis` (*P13 L1105-L1141* *(private archive)*);
  - P15: the residual implication $\mathcal R(f)\wedge\neg\mathcal C(f)\Rightarrow\neg\mathrm{BijOn}$ (*P15 L954-L1005* *(private archive)*);
  - P16: dominations (D1)/(D2) for all recurrences (*P16 L926-L1014* *(private archive)*).
- The manifest's own count confirms this: either rule would give 30 only if it were proved in full ([manifest L64](w14_56pro_swarm_manifest_astra.md#L64)).
- Post-pin Module 90 recomputes the count and still finds 31 generators ([report L34](../wave-12/astra_w12_p1_sharp_mordell_to_abc_lean.md#L34)).

## 2. Custody

All seven inputs match byte for byte. Each untracked flat copy is identical to its UUID copy under the private response archive. All seven responses cite the TAR `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

| Input | Bytes | SHA-256 | Provider time |
|---|---:|---|---|
| P09 response | 22,527 | `65525a4e787b309ad3fc8f09f461dba7fc29e5cd6c325bb93a47132893569884` | 61 m 21 s |
| P11 response | 20,516 | `02e1e9540244fbb2383866eaabf80ec28e1b0c2644f3f21b4b5c1ce278e85f84` | 44 m 19 s |
| P12 response | 19,498 | `df33d5b68b401ae4333735fc57abc214ba68a49495ce5bbbe8bc571f7f5c528b` | 13 m 10 s |
| P13 response | 28,589 | `b4a644a410a75f8731cfbec51f1e39eb74f7a7bc17e05649c4976e78bf2f841e` | 26 m 30 s |
| P14 response | 11,592 | `d87bdc161e86959f45a96fcafa4b076869d2ae13daa06893ed3b71d46010244e` | 41 m 48 s |
| P15 response | 23,250 | `f4227ad552d3f3c027efd01992102ed2bfba2adfd3db9b8d9f8b0622c9aeb8d4` | 13 m 40 s |
| P16 response | 27,448 | `1d72c92da855ef2145b6a7aa8be35248a8dec619e70713914368061013a5993b` | 15 m |

Prompt digests (bytes, SHA-256) agree with the [manifest](w14_56pro_swarm_manifest_astra.md#L115-L122) and the pinned blobs:

| Prompt | Bytes | SHA-256 |
|---|---:|---|
| P09 | 4,436 | `98f3402e3f9a0ae332f977cdc69536523200bc302cc2200d7c1f1fd1a5d705ed` |
| P11 | 5,007 | `382a320aca682167d45c86ed3146174c00ff6d8353bdd3e8824652ecf23576da` |
| P12 | 5,116 | `0609113fbe378d35ac13301351d6f920afd882256775a42fd446f7cfa2c6d37d` |
| P13 | 5,651 | `e8b0c11bf8152acdac092754c289ba91d14fdcdfa381df6dd37b640a78eb94e7` |
| P14 | 5,892 | `c69a8442c1cacb8078d67d6069bcf31e9a1ebdcbf907fb8d7ca30eb69866676b` |
| P15 | 6,030 | `c84522c72e6a6a36c9180777c318a1648060b4f4a4074689187a98a02952b7fa` |
| P16 | 6,727 | `2548fe1228ca3e6919d363dd042beaee663d3f56b185ca943bf63f46ffb71d8f` |

Pinned sources (bytes, SHA-256):

| Source | Bytes | SHA-256 |
|---|---:|---|
| `BombieriLangHeights.lean` (428 lines, 66 starter declarations) | 19,290 | `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d` |
| `HeightConjecture.lean` (312 lines, 47 declarations) | 14,124 | `0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1` |
| `ZilberPinkHeights.lean` (397 lines, 79 declarations) | 21,842 | `0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66` |
| Module 73 | 61,011 | `67f341a48121f8362f2953c88c5b1c8cce589e7b3a294efdba167239bfcd0da2` |
| Module 84 | 52,459 | `ff482a31fe9ac391b9386f4a3b5a589aa78654e6a0511e0cda36ff2ea859bd45` |
| Module 86 | 23,060 | `94075b7f6dc332f009cc62496ba51ae30bf976b182057f8c6daab26b4f74d4e4` |

**Dispatch deviation.** The manifest says P13, P15 and P16 were to receive their module sources alongside the TAR ([L10](w14_56pro_swarm_manifest_astra.md#L10), [L15-L22](w14_56pro_swarm_manifest_astra.md#L15-L22)). The session ledger records only the TAR for all seven. P13 states that Module 84 was absent and worked from the interface text quoted in its prompt (*P13 L9* *(private archive)*, *L21* *(private archive)*). P15 and P16 likewise rely on the interfaces embedded in their prompts. I found no verdict that this changes. Every Lean-facing claim below was checked against the pinned modules.

## 3. P11: local factors and Jacobian of the genus-four sextics

[`VERIFIED`] **$\mathrm{Jac}(C_s)\sim_K E_A\times E_T^3$** for $C_s:\ e_2=se_1^2,\ e_3=(2s-1)e_1^3$ with $7s^3-7s^2+1=0$ (*P11 L227-L328* *(private archive)*).
- $E_A=C_s/A_4$ is $w^2=\operatorname{disc}_z(z^4-z^3+sz^2-(2s-1)z+u)$.
- $E_T=C_s/\langle(12)\rangle$ is $Y^2=(1-X)[1+3X-4s(X+1)^2+4(2s-1)(X+1)^3]$.
- Both quotient maps check symbolically, and so does $C_s\subset X_7\iff 7s^3-7s^2+1=0$.
- The $S_4$-idempotent count of holomorphic differentials is $1+3$.
- Hence the local factor is $(1-a_AT+qT^2)(1-a_TT+qT^2)^3$ and $\#C_s(\mathbf F_q)=q+1-a_A-3a_T$.
- The prompt proposed this shortcut as a lead taken from the unaudited W13-P09 snapshot ([manifest L40](w14_56pro_swarm_manifest_astra.md#L40), [L49](w14_56pro_swarm_manifest_astra.md#L49)). This audit is its first independent confirmation.

[`VERIFIED`] **Census of the 39 prime ideals of $\mathcal O_K=\mathbf Z[t]$, $t^3-7t+7=0$, $s=1/t$, above $p\le100$:** 21 split, 17 inert and 1 ramified.
- The bad ideals are $(2)$, $(7,t)$ and $(13,t-11)$, together with $(181,t-6)$ and $(883,t-372)$ above 100.
- The quotient discriminants are $-16U^2V^3$ and $-256U^2V$ with $U=12s-7$, $V=32s^3+207s^2-270s+81$.
- **Nit:** the response writes $N(U)=13$ and $N(V)=181\cdot883$ (*P11 L407-L419* *(private archive)*). These are the norms of the numerators. The true values are $N(U)=-13/7$ and $N(V)=159823/343$.

[`VERIFIED`] **All 36 good rows** (*P11 L329-L386* *(private archive)*). Entries are $(q;\ a_A,\ a_T;\ \#C)$:
- **Split rows, $q=p$:**
  - $(13,t-3)$ $-4,4;6$
  - $(13,t-12)$ $-4,0;18$
  - $(29,t-15)$ $-6,-6;54$
  - $(29,t-18)$ $3,-9;54$
  - $(29,t-25)$ $-9,-5;54$
  - $(41,t-23)$ $-9,7;30$
  - $(41,t-25)$ $-6,10;18$
  - $(41,t-34)$ $-6,-2;54$
  - $(43,t-4)$ $-10,-6;72$
  - $(43,t-7)$ $-4,4;36$
  - $(43,t-32)$ $-4,-8;72$
  - $(71,t-33)$ $-6,-14;120$
  - $(71,t-48)$ $6,-2;72$
  - $(71,t-61)$ $15,-5;72$
  - $(83,t-41)$ $-12,0;96$
  - $(83,t-47)$ $-9,7;72$
  - $(83,t-78)$ $12,-4;84$
  - $(97,t-5)$ $2,10;66$
  - $(97,t-11)$ $-1,-1;102$
  - $(97,t-81)$ $8,0;90$
- **Inert rows, $q=p^3$:**
  - $(3)$ $-8,8;12$
  - $(5)$ $-18,6;126$
  - $(11)$ $-60,12;1356$
  - $(17)$ $-93,-69;5214$
  - $(19)$ $-91,29;6864$
  - $(23)$ $78,94;11808$
  - $(31)$ $8,100;29484$
  - $(37)$ $362,154;49830$
  - $(47)$ $-240,424;102792$
  - $(53)$ $63,-213;149454$
  - $(59)$ $-600,476;204552$
  - $(61)$ $542,186;225882$
  - $(67)$ $-190,482;299508$
  - $(73)$ $-901,443;388590$
  - $(79)$ $536,-1140;495924$
  - $(89)$ $210,-258;705534$

How the rows were checked:
- **Split rows:** direct curve counts plus quotient character sums.
- **Inert rows:** a baby-step giant-step order on both quotients over $\mathbf F_p[\alpha]/(\alpha^3-7\alpha+7)$.
- **Inert rows with $q\le1331$:** direct character sums as well. These settle the one ambiguous BSGS case, $(3)$ with $a_A\in\{-8,10\}$, at $-8$.
- **Inert rows with $q\le4913$:** direct curve counts as well.
- **Controls:**
  - The prompt's control at $(29,\ s=7)$ comes out as $(1+9T+29T^2)(1+5T+29T^2)^3$.
  - The counts 72, 120 and 72 at 71 agree with the manifest preflight ([L63](w14_56pro_swarm_manifest_astra.md#L63)).
  - The prompt supplied earlier split-prime examples at 29, 41 and 43 as controls.
- **New factorizations:** the split rows at 13, 71, 83 and 97, the 16 inert rows and the bad rows.
- **Degree-four check** (*P11 L513-L551* *(private archive)*): the counts $6,210,2382,29514$ over $\mathbf F_{13^j}$ give $L(T)=1-8T+52T^2-184T^3+758T^4-\cdots+13^4T^8$. This equals $(1+4T+13T^2)(1-4T+13T^2)^3$ at $(13,t-3)$.

**Bad rows** (*P11 L387-L510* *(private archive)*):
- [`VERIFIED`] $(13,t-11)$ gives $(1-T)(1+T)^3$: 42 points, $E_A$ split $I_2$, $E_T$ nonsplit $I_2$.
- [`VERIFIED`] $(7,t)$ gives $1-T$. Use the exact valuation $v(a+bt+ct^2)=\min(3v_7a,3v_7b+1,3v_7c+2)$.
  - $E_A$ has $(v(c_4),v(c_6),v(\Delta))=(-4,-6,-11)$. Scaling by $\pi^{-1}$ gives $I_1$, and $-c_6$ is a square, so the reduction is split.
  - $E_T$ has $(-2,-3,-5)$, which becomes $I_1^*$.
- [`QUALIFIED`] $(2)$ gives $(1+T)(1+T+8T^2)^3$. The special-fibre counts $13,109,445$ over $\mathbf F_{8},\mathbf F_{64},\mathbf F_{512}$ and the $E_T$ cubic counts $10,80$ are reproduced. All five equal the values predicted by one nonsplit node plus $(1+T+8T^2)^3$. The char-2 Tate analysis of $E_A$ ($I_{12}$, nonsplit) was not replicated.

**Other P11 claims:**
- [`VERIFIED`] The moduli fingerprint $R=B_s^2/A_s^3=-9(12s-7)^2/(8s-3)^3$ has minimal polynomial $7645373R^3-36518013R^2-58826817R-862407$, with isolating intervals (*P11 L29-L132* *(private archive)*).
- [`VERIFIED`] Quadric data: determinant, signature, anisotropy and $\tau$-cycles.
- [`QUALIFIED`] "$R$ separates the three abstract curves". It needs the external classification of the larger-automorphism locus.
- [`VERIFIED`, scope only] "`FourTermEquation.lean:22-35` holds Euler-factor information" is refuted. The prompt itself says so, and the lines define only `HeightLe`, `OffLines` and `Bound` ([archive L22-L35](../../statements_only/statements_only/FourTermEquation.lean#L22-L35)).
- [`VERIFIED`] Inert rows need a descent before they can be read over $\mathbf F_p$.
- [`OPEN`, agreed] The 343 diagonal translates (*P11 L23* *(private archive)*).

## 4. P14: Lean-immediate unconditional conjuncts

**Leaf counts:**
- [`VERIFIED`] 193 heads: 66 + 47 + 79 starter declarations, plus `inductive Chain` at [BombieriLangHeights L236](../../statements_only/statements_only/BombieriLangHeights.lean#L236).
- [not replicated] 47 Prop-valued fields and 140 proposition paths.
- [agreed] The 15 open leaves, including AH-1, AH-2 and ZP-2, which are open as full leaves.
- [`QUALIFIED`] AH-3 `DegreeIsStable` and AH-5 `AllVarietiesOccurInFamilies` are proved on paper only. Both are standard mathematics, but neither is Lean-immediate: each needs semistable reduction and the identification of the Hodge ideal, which neither Mathlib nor the archive provides.

**Ranked list of what Lean 4.34.1 proves now, unconditionally, inside the three files:**

| Rank | Conjunct | Status |
|---|---|---|
| 1 | BL-2 `LogFormsAreDivisorial` ([archive L412-L413](../../statements_only/statements_only/BombieriLangHeights.lean#L412-L413)) | Full named leaf. **Already Lean-proved** in [Module 82 L151](../lean_direct/Wave11_CoreEngine_SmoothCurve_DiscToForms_And_Genus0Abc.lean#L151) and certified at [Gate B 26](../wave-12/astra_gateb26_audit_fable_m82_smoothcurve.md#L7). Not new. |
| 2 | ZP-2 first child: `∃ ξ, ProjectiveModel … (ackermannBound s) ξ` from the input model ([archive L320-L323](../../statements_only/statements_only/ZilberPinkHeights.lean#L320-L323)) | **Compiled by this audit:** `projectiveModel_mono` and `anyModel_model_component`, standard axioms only ([verifier L1581-L1601](../checks/opus_audit_w14_p09_p16_check.py#L1581-L1601)). The response's term calls an unshown lemma `projectiveModel_to_ackermannBound` (*P14 L164-L177* *(private archive)*). It is only a sub-conjunct: under the shared `∃ ξ`, `ModelBound` and `OptimalHeights` remain open. New in the repo. |
| 3 | Mixed `Models.model_mono` and 20 further terms (*P14 L179-L190* *(private archive)*) | **Unverifiable.** They are in an artifact that was not collected, and the response says it ran no Lean. |
| — | AH-1 GLB child `IsGLB (bounds m) (stableHeight m)` ([archive L291-L292](../../statements_only/statements_only/HeightConjecture.lean#L291-L292)) | **Conditional.** The lemma needs `Nonempty` and `BddBelow`, which only AH-3's paper argument supplies. The lemma itself is already in the repo as `stableHeight_has_glb` ([Wave 6 L426-L432](../lean_direct/Wave6_Septic_ZilberPink_HeightDim1.lean#L426-L432)). |

**Lean 4.34.1 compile** (optional verifier stage `p14_lean`; file at [verifier L1536-L1608](../checks/opus_audit_w14_p09_p16_check.py#L1536-L1608)):
- Snippets 1–3 (*P14 L62-L130* *(private archive)*) compile with their text unchanged. The verifier adds only `namespace` and `open` lines.
- Snippet 4 (*P14 L134-L141* *(private archive)*) **fails verbatim**. `have hs : s.Infinite := by simp [s]` leaves the unsolved goal `Set.univ.Infinite`, giving exactly one error, and its theorem depends on `sorryAx`.
- Replacing that proof by `Set.infinite_univ` makes all five theorems compile on `propext`, `Classical.choice` and `Quot.sound` only.
- Warm-cache times are 3.9 s for the verbatim file and 3.8–7.5 s for the fixed one. On a loaded host the import alone took 40–50 s and tripped the 15 s alarm; `--resume` then completed the stage.
- **Net result:** no new full leaf of the three files is Lean-closed.

## 5. 31 → 30 routes

**P13 (R9).**
- [`VERIFIED`] The chain (*P13 L1001-L1039* *(private archive)*) is standard and matches the Module 84 interface ([L914-L926](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L914-L926), [L979-L984](../lean_direct/DirectArrow_W12_R9_UniformBombieriLang_UniformMordellCount.lean#L979-L984)):
  - $\deg 3K=6g-6\ge2g+2$;
  - $h^0=5g-5$;
  - Green's $N_1$, quadratic generation and the standard charts of total degree at most 2.
- It is **not new**: W11-P11 gave the same paper proof ([Carbon W11 audit L18](../wave-11/carbon_audit_w11_p07_p12_swarm.md#L18), [L61](../wave-11/carbon_audit_w11_p07_p12_swarm.md#L61)).
- [`VERIFIED`] Kernel dimensions $15-11=4$ (genus two) and $55-22=33$ (Fermat quartic) (*P13 L67-L628* *(private archive)*).
- [`VERIFIED`] The rank-only shortcut is refuted.
- [`OPEN`] The Lean terms in §6 were never compiled, and `ChartRing`, the bridge from `forms` to $H^0$ and Riemann–Roch are missing (*P13 L1044-L1060* *(private archive)*).

**P15 (`NoIntPairing`).**
- [`VERIFIED`] The affine-line lemma (*P15 L27-L198* *(private archive)*). Let $f(p+kv)=\alpha k+\beta$ on a primitive line and write $f(p+kv+jw)-\alpha k-\beta=j\,h(k,j)$. A suitable multiple $N$ makes $f(p+Nw)=f(p+k'v)$, so $f$ is not injective.
  - The verifier replays 200 random collisions.
  - The lemma strictly contains Module 86's `TargetCollision` scope ([L35-L37](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean#L35-L37), [L54-L56](../lean_direct/DirectArrow_W12_L2_FueterPolya_NoIntPairing_ShearReduction.lean#L54-L56)).
- [`VERIFIED`] The even–even corner theorem (*P15 L199-L378* *(private archive)*).
  - The cutoff $R_f=2+S_f$ fixes the sign outside both strips; 100 random corners confirm it.
  - On the strip lines either the affine lemma applies or a restriction of degree at least 2 has $O(\sqrt B)$ points.
  - So $B$ signed values cannot all be hit.
- [`VERIFIED`] Unimodular invariance and the shifted coset; the literal rational-translation claim is refuted, trivially.
- [`VERIFIED`] The Pell family $(X^2-dY^2)^2+$ a matched linear term (*P15 L505-L779* *(private archive)*). With $H=(X^2-2Y^2)^2+X-Y$, $H(x_{k+1},y_{k+1})=H(x_k,-y_k)$ along $(3+2\sqrt2)^k$; four other $(u,v,d)$ were checked too.
- Both theorems follow the outline the prompt gave. They are new to the repo as proofs and narrow as progress.
- [`OPEN`] The residual regimes (*P15 L780-L835* *(private archive)*).

**P16 (`SkolemPositivity` → `SkolemProblem`).**
- [`VERIFIED`] The transcription of `skolemExplicit`, `signsExplicit` and `skolemPeriod`.
- [`VERIFIED`] The seven-row receiver matrix (*P16 L105-L122* *(private archive)*) is consistent with [Module 73 L1246-L1270](../lean_direct/DirectArrow_W10_SkolemPositivity_SkolemProblem.lean#L1246-L1270).
- [`VERIFIED`] The inflation refutation, which is trivial, and the existence of minimal witnesses by finite enumeration.
- [`VERIFIED`, narrow] The positive-integer-root subclass and its (D1)/(D2) instances, exhaustive for $H\le6$ (*P16 L351-L562* *(private archive)*).
- [`QUALIFIED`] The §7 frames depend on hypotheses (7.3)–(7.4), which were not replicated.
- [`QUALIFIED`] The §8 refutation is route-level (*P16 L795-L883* *(private archive)*). The family facts check out: norms $65^2$, no root-of-unity ratios, and $H_t=\Theta(t^7)$ with log₂ slopes $7.011\to7.001$. The step $n=\Omega(t)$ uses the response's own condition (7.8), and P16 itself says this is no counterexample.
- [`OPEN`] Arrows A and B.

## 6. P09: degrees nine and ten on $X_7$

**Exact counts:**
- [`OPEN`, agreed] All eight cells (*P09 L9-L25* *(private archive)*).
- [`VERIFIED`, known] Incidence rules: each of the 147 lines meets 26 others (exact $4\times4$ determinants over $\mathbf Z[\zeta_7]$).
- [`VERIFIED`, known] Gram rank 91, with a kernel certificate of 41 plane differences and 21 diagonal relations.
- [`VERIFIED`, known] Smith form $1^{48}7^{38}49^5 0^{56}$; the repo already has it ([W11 nodal sextics L42](../wave-11/fable_w11_x7_nodal_sextics.md#L42)).
- [`VERIFIED`, new] **Census for $d=10$ ($k=4$)**: $1{,}347{,}402$ raw, then $371{,}910$ after the 343 quartics, split by $e$ as $200{,}802/123{,}480/47{,}628$ for $e=0/3/4$.
- [`VERIFIED`, new] **Census for $d=9$ ($k=5$)**: $1{,}640{,}373$ raw, then $178{,}164$, split as $91{,}728/61{,}740/24{,}696$ for $e=0/4/6$ (*P09 L233-L321* *(private archive)*).
- [not replicated, `QUALIFIED`] The orbit counts and the "pairwise distinct classes" claim.
- [`VERIFIED`] The 343 triangles are exactly coplanar.
- [`VERIFIED`] The sextic–line distribution $0^{72}1^{24}2^{51}$ at 29.

**Strata** (*P09 L323-L622* *(private archive)*):
- [`VERIFIED`] Plane strata are excluded, since a plane section has degree 7.
- [`VERIFIED`] The $(5,5)$ configurations have rank 8, so they form pencils.
- [`VERIFIED`] Smooth-cubic numerical types $N_9,N_{10}$.
- [`VERIFIED`] Castelnuovo, liaison and Hilbert arithmetic.
- [`QUALIFIED`] Quadric, cone and reducible-quadric strata, and the general $(5,5)$ member of genus 16. Their incidence and smoothness steps were read, not replicated.

**Degree six, minimum degrees and log BMY:**
- [`VERIFIED`, known] The degree-six table (*P09 L40-L95* *(private archive)*) restates the $d\le6$ classification and the $H-L$ node table already in the repo ([Astra W11 audit L77-L79](../wave-11/astra_audit_fable_x7_d6_classification.md#L77-L79)).
- [`VERIFIED`] Minimum degrees: $m_0=1$, $m_3=4$, and $m_1,m_2\ge7$ follow from that classification.
- [`VERIFIED`] Log BMY is too weak. For a six-nodal rational $D=2H-R$ with $p=6$, $\bar c_1^2=61+27+12=100\le3\bar c_2=579$ (*P09 L623-L680* *(private archive)*).

## 7. P12: four-term equation

**Verified as stated:**
- [`VERIFIED`, census-conditional as stated] Theorem $G_6$, $D=e\,d$ and diagonal-line removal (*P12 L20-L154* *(private archive)*).
- [`VERIFIED`, known] The $H-L$ pencil (*P12 L155-L306* *(private archive)*): $a(y)=y^7+(1-y)^7$ with critical values $1/64$, $1$ and $-1/27$.
  - Node table: $\lambda=-64,-1/64,27/64,64/27$ give 2 nodes; $1/27$ and $27$ give 4; $-1$ gives 9.
  - At $\lambda=-1$, $A(X)-A(Z)=-7(X-Z)(U-X-Z)Q_4$ with $Q_4$ smooth.
  - Extra lines occur only at $t\in\{0,\infty\}$ and $t^7=-1$.
  - The same facts are in the repo ([Astra W11 audit L77-L79](../wave-11/astra_audit_fable_x7_d6_classification.md#L77-L79)).
- [`VERIFIED`] The $D=8$ reduction; also "$N\ne8$ keeps degree-eight curves", which restates the prompt.
- [`VERIFIED`] Theorem S (*P12 L365-L481* *(private archive)*).
- [`VERIFIED`] The function-field substitution is refuted.
- [`VERIFIED`, narrow] Theorem A: $c=(1,1,1,-3v^N)$, $x=(v,v,v,1)$ lies in `OffLines` and satisfies `HeightLe`, because $\log H(c^{-1})=\log3+N\log v$ (*P12 L575-L719* *(private archive)*; [archive L22-L28](../../statements_only/statements_only/FourTermEquation.lean#L22-L28)).
- [`VERIFIED`] The starter heights.

**Qualified:**
- [`QUALIFIED`] The $D=7$ reduction (*P12 L309-L323* *(private archive)*) assumes that "the separate degree-seven investigation excludes nonplanar septics". The prompt reports only partial exclusions, and the repo records degree seven as an open finite search ([Fable W12 audit L20](../wave-12/fable_audit_w12_p09_p15_swarm.md#L20), [L103](../wave-12/fable_audit_w12_p09_p15_swarm.md#L103)).
- [`QUALIFIED`] "Census transfers to every $N\ge7$" is refuted only for the coordinate-power mechanism (*P12 L518-L568* *(private archive)*).

## 8. HEAD drift and novelty

**Post-pin commits.** The commits `832bd8b`, `e648b66`, `9854b62`, `d7c5ee7`, `39fb6ed`, `42e905a`, `16f5fc5` and `0d8ea3e` do not touch:
- the three archive files or the `statements_only/` tree;
- Modules 73, 84 or 86;
- the Wave 14 prompts or the manifest.

`9854b62` parks further $X_7$ enumeration at $d\ge7$ as P3. This bears on the value of P09 and P12, not on their correctness. Module 90 (`42e905a`) recomputes 31 generators. Curator Pass v16 (`16f5fc5`) records the same minimum of 31 and merges nothing from this batch. `0d8ea3e` changes only the public exporter.

**New and verified:**
- P11: the complete prime-ideal table through 100, the inert rows, the bad rows and the moduli polynomial.
- P09: both $D=2H-R$ censuses.
- P15: the corner and Pell theorems, whose outline the prompt gave.
- P16: the subclass dominations.
- The Lean ZP-2 component compiled here.

**Known facts or returned controls:**
- the lattice Smith form;
- the $H-L$ pencil;
- the degree-six classification;
- R9 on paper;
- BL-2 and the GLB lemma;
- P11's controls at 29 and 71.

## 9. Verifier

[`attacks/checks/opus_audit_w14_p09_p16_check.py`](../checks/opus_audit_w14_p09_p16_check.py): 90,229 B, SHA-256 `ae28ce9a96f2d82272dde8b190bf7e09cfa574d0d632eccbf40cf30ba9e63b7e`.

```sh
SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
  attacks/checks/opus_audit_w14_p09_p16_check.py [--stage NAME] [--checkpoint FILE [--resume]] [--selftest] [--list]
```

How it runs:
- Every stage runs under `signal.alarm(15)`.
- After each stage the checkpoint is rewritten atomically. It is keyed by a fingerprint of the script and input digests.
- `--resume` skips stages that have already passed.
- Lean is compiled inside `tempfile.TemporaryDirectory()`.
- Paths resolve from the script location.

The default run passes all stages in **7.92 s** (8.05 s wall including `uv`) at load average 8–10. An earlier run at load average 18 took 10.9 s. Resume takes 0.08 s, and `--selftest` passes in 0.11 s.

Stage times in seconds:
- **sha:** 0.00
- **P11:** p11_sym 0.29, p11_split 0.02, p11_inert 0.69, p11_deg4 0.61, p11_bad 0.09
- **P09:** p09_lattice 0.22, p09_census4 0.14, p09_census5 2.59 in 36 chunks, p09_misc 0.89
- **Other probes:** p12 0.04, p13 0.00, p14 0.00, p15 0.06, p16 0.08
- **mutations:** 2.16

The optional stage `p14_lean` compiles twice: the verbatim file must fail exactly at snippet 4, and the fixed file must compile on the standard axioms.

**Mutation controls (20, all detected), plus a SHA bit-flip control:**
- **P11:**
  - a changed $a_T$ in the table;
  - a wrong split trace;
  - a wrong inert group order;
  - degree-four counts and $L$-polynomial;
  - a wrong $E_A$ constant;
  - $E_T$ claimed split at 13;
  - $E_A$ claimed nonsplit at 7.
- **P09:**
  - incidence rule $A\cdot B$;
  - $N_{10}$;
  - the $d=10$ raw count;
  - the $d=9$ $e$-split.
- **P12:**
  - the node table;
  - Theorem A;
  - a singular quartic.
- **Other probes:**
  - P13 kernel;
  - P14 declaration count;
  - P15 Pell form;
  - P16 transcription;
  - P16 (D2).
