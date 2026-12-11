# Opus 5.5 cross-family audit of W17-6P2 and W17-6P3

**Stage-B Wave 17 P0 combined dual-list audit** (Opus 5.5, max effort, 2026-12-12). Two Web 6 Pro returns are audited:

- **W17-6P2** (Z2): Wall 3A growth rigidity, the H3 envelope on \(F_{12}\), binary lifts, and the even \(\rho_4\) at \(P=41959\).
- **W17-6P3** (Z5): exact Frey–Hecke congruences at coefficient 2, Eisenstein visibility, and the characteristic-blind H2 no-go.

Every mathematical claim was re-derived or recomputed with fresh self-contained code. The exceptions are four literature citations (P2-09, P2-11, P3-15, P3-34), which are marked as such. Each claim was then cross-checked against the blind Astra results 29a4dc8 (Z2) and 55b679a (Z5), Astra's 726f75b audit, Carbon 90bb9c0 and 7ff5564, and Fable deacc36.

| Response | Claims | Verdicts |
|---|---:|---|
| W17-6P2 | 55 | 53 VERIFIED, 2 QUALIFIED, 0 REFUTED |
| W17-6P3 | 56 | 50 VERIFIED, 6 QUALIFIED, 0 REFUTED |

**Verifier.** `attacks/checks/opus_audit_w17_6p2_and_6p3_check.py`, 140,321 bytes, SHA-256 `801633ef0280113a30de87cb78bd04ec191183d387311da2c01bf9c1bcfb0b99`. All 12 stages pass in 26.58 s. `--selftest` passes every stage and rejects 46/46 mutation controls in 30.6 s. No claim is REFUTED. Eight claims are QUALIFIED:

- two literature citations not re-derived (P3-15, P3-34);
- two arrows that inherit the ARS citation beyond the computed suite (P3-35, and the Gate C arrow P3-55);
- one orientation convention (P3-04);
- one table-based identification (P3-06);
- one bound whose constants sit in an unsupplied report (P2-10);
- one "not established" statement that Astra 726f75b makes exact under \(\mathrm{GRH}(\zeta_{L_h})\) (P2-07).

## 0. Custody, rules and HEAD drift

| Input | Read from | Bytes | SHA-256 |
|---|---|---:|---|
| `attacks/wave-17/private-response-archive/prompt_w17_6p2_response.md` | disk (untracked) | 32,031 | `7848e50c97d66328b45ef2a25f275316086f8a9e57f6c464f197890f0df38350` |
| `attacks/wave-17/private-response-archive/prompt_w17_6p3_response.md` | disk (untracked) | 30,530 | `926880d538bd98caf47d5cc967f0b6bd266a0c4c6bdff10adb38fb5b907d4f6b` |
| `attacks/wave-15r/statements_only.tar` | disk (untracked) | 346,624 | `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8` |
| `attacks/wave-17/web_ui_prompts/prompt_w17_6p2_6pro_z2_polygrowth_h3_envelope_and_rho4_41959.md` | blob at `0d71842` | 13,391 | `e85701eab878eeabe9a6c6aad97799ef2be6df37b7f3576527e926685dac479d` |
| `attacks/wave-17/web_ui_prompts/prompt_w17_6p3_6pro_z5_frey_l2_hecke_and_h2_nogo.md` | blob at `0d71842` | 12,203 | `be66269288851c0e18e72576941d1ed557674757553258d002bb86c13324fd49` |
| `attacks/wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md` | blob at `0d71842` | 49,940 | `e4cc66022974e0257c69f839b47bac23bc563740fb1896189039abe644776637` |
| `attacks/checks/astra_w17_z2_a5_lifts_cone_and_offline_obstruction_check.py` | blob at `0d71842` | 20,053 | `866333e763858a569b362e7a9e0850a25fbfc66c4bedde4369d4f980b7e2325a` |
| `attacks/wave-17/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge.md` | blob at `0d71842` | 49,178 | `fc6bfe733ac0ab1856b0c906d79ae2203dff0ace80eea32685be875d9668b43e` |
| `attacks/checks/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check.py` | blob at `0d71842` | 88,924 | `156773a5a32f2982b15448cc711db81f00a0198ea7f0d162051e2b417b8ebf8a` |
| `attacks/wave-16/carbon_redteam_w17_phase4_and_fable_audit.md` | blob at `0d71842` | 20,358 | `8ebca04eb53f86e8359d216c3dfb493edeee5d50d947158a062d11ab0c5df59f` |
| `attacks/wave-17/carbon_deliberation_w17_anchor_lemma_lambdaw_and_z5.md` | blob at `0d71842` | 20,390 | `b3d7fac07e8aee943d9e1f323535826e4193850421357ac3ae7bc9332736ea91` |
| `attacks/wave-17/fable_deliberation_w17_anchor_lemma_lambdaw_and_z5.md` | blob at `0d71842` | 25,271 | `a8801825cc70b5278d7563e2bf265cb8034a28142393105300253cb71faf2849` |
| `attacks/wave-17/astra_w17_audit_carbon_and_tame_alpha.md` | blob at `0d71842` | 57,622 | `37942bc6e93d8bf77bff36ec379328a84adbf78d3239308a21171eb7db8e9167` |
| `STRENGTH_LEDGER.md` | blob at `0d71842` | 10,761 | `8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54` |
| `attacks/checks/opus_audit_w17_6p1_check.py` | blob at `0d71842` | 90,271 | `582880221c00b37ce84313dbba887ea90c512fbdbb7abe5179f4b08e38aafe50` |

- **Pins.** Workspace pin `0d71842`. At the final run HEAD was `bb76e67`, 12 commits after the pin. Among the audited tracked inputs only `STRENGTH_LEDGER.md` changed, so every tracked input is read as its blob at the pin.
- **Responses.** The two responses are untracked at the pin. Their sizes and SHA-256 values match the brief, and each has exactly one byte-identical web-UI mirror (mirror paths are not quoted).
- **Archive.** The TAR has 41 regular Lean files and one directory entry. All 30 cited line ranges contain the expected tokens. No file name mentions `LFunction`, `Stepanov`, `Discrepan` or `Axiom`.
- **Rules observed.**
  - No `lean`, `lake` or `leanchecker` command was run.
  - Nothing was committed or pushed, no `rm` was used, and no tracked file was edited.
  - Inside the repository only the three untracked deliverables were written; scratch files stayed outside it. Python ran as `uv run --offline --with sympy python3 -B`.
- **Sealed holdout H1.** No H1 curve was evaluated, computed on, translated or compared by hand, and none appears in any deliverable.
  - The verifier evaluates only an explicit allowlist of 51 audited Weierstrass tuples (Cremona validation curves, the twelve Frey triples, \(E_3,\dots,E_8\) and the two (1,8,9) orientations).
  - It also refuses the sealed tuples through a denylist read at run time from the pinned W17-6P1 verifier. That denylist is never printed, and its disjointness from the allowlist is an exact-tuple test.
  - **Disclosure:** the sealed row appeared on screen twice, without any use. The first time was in the output of a pin-to-HEAD diff of `STRENGTH_LEDGER.md`; the second was in a search of the W17-6P1 verifier for its guard.

## 1. Key adjudications

1. **H3 normalization.** The prompt's displayed identity (prompt L62) is false.
   - Its estimator \(-\tfrac2{\sqrt5}(P_1-P_2)\) equals \(-\mu/2+\tfrac1{\sqrt5}\sum_{\gamma\ne0}\Delta m\,h\).
   - The estimator of \(\mu\) is \(\tfrac4{\sqrt5}(P_1-P_2)=\mu-\tfrac2{\sqrt5}\sum_{\gamma\ne0}\Delta m\,h\).
   - W17-6P2 (L397–L414) and Astra 29a4dc8 §4.2 (L239–L244) agree exactly. Astra's \(-2/\sqrt5\) (L222–L226) is the one-sided positive-height Perron coefficient, a different statistic.
   - An exactly solvable toy confirms the factor \(-2\) in \(\sum\Delta m\,H=-2(P_1-P_2)\). It uses \((1\mp q^{1/2-s})^2\) with \(q=5\) and the triangle with \(L=2\log q\): the zero side is 2 and \(P_1-P_2=-1\).
2. **H3 envelope.** W17-6P2's \(R(3/2)=3C/\sqrt5=52.4389042631233501230\ldots\) and Astra's \(R(1)=42.2680106966\ldots\) are both valid, and neither is optimal in \(a\).
   - The infimum over \(a>1/2\) is \(41.9942498008\ldots\) at \(a^*\approx0.93345\). The cutoff condition \(La\ge2\sqrt3\) holds at all four requested cutoffs.
   - Every \(R(a)\) exceeds Astra's class bound \(10.70108498\ldots>2/\sqrt5\). So no finite \(X_*\) exists for this certificate class, and the \(10^7\) kill is not certified; both sources agree on this.
   - The prompt's \(\log D\approx85.1544\) (prompt L58) is wrong. The correct value is \(8\log41959=85.1555858400406285652\ldots\).
3. **Binary lifts.** Every lift claim in W17-6P2 verifies.
   - Its open sign/inertia correlation (L676) is settled by Astra's two principal-ideal certificates, which are re-verified here.
     - \((z_\infty)=\mathfrak q_2^6\mathfrak q_{23}^2\mathfrak q_{41}^4\) with negative norm gives \(e=1\).
     - \((z_P)=\mathfrak p_P\mathfrak q_{89}^2\) gives \(\eta(\mathfrak p_P)=-1\).
   - So the \(C_3\)-inertia lift has \(r(c)=-I\), and W17-6P2's "\(+I\) member" (L674) is the \(C_6\)-inertia lift.
   - Both determinant-one lifts unramified outside \(P\) have root number \(-1\) (Astra L5, L82), recomputed here.
     - Complex conjugation acts on the \(C_3\) lift as \(sI\) with \(s=-1\). Its inertia character \(\kappa\) is cubic, so \(W=W_\infty W_P=s\,\kappa(-1)=-1\).
     - The \(C_6\) lift is its \(\chi_{-P}\)-twist, so \(W=(-s)(-1/P)=-1\), because \(P\equiv3\pmod4\).
   - W17-6P2 states no root number for the lifts, so nothing conflicts.
   - Its minimum \(P^2\) is the determinant-one minimum. With all finite scalar twists the minimum is \(P\) (Astra L5), which is a different class.
4. **Sign-Hecke pair.**
   - Conductors \(P^6,P^4\) and gamma factors \(\Gamma_{\mathbb R}^{10},\Gamma_{\mathbb R}^6\).
   - Local factors \((1-P^{-s})^{-4},(1-P^{-s})^{-2}\).
   - Root numbers \(+1,+1\), as in Astra L85.
   - The prompt's \(W(\mathrm{sgn}_{D_5})=-1\) (prompt L85) is false.
5. **Wall 3A.** Polynomial and sub-polynomial rigidity hold in the class \(\vert b(n)\vert\le K\Lambda(n)\).
   - W17-6P2's necessary constraint \(A\ge(\beta-a)/(1-\beta)\) tends to 726f75b's \(a_c(\beta)=(\beta-\tfrac12)/(1-\beta)\).
   - 726f75b proves attainment under \(\mathrm{GRH}(\zeta_{L_h})\) (L18–L20, L154). So "attainability not established" is QUALIFIED.
   - The supplied \(T\!-\!4^{++}\) inequality is equivalent to \(\theta<1-\beta\), which the prompt supplies (prompt L35).
6. **\(r_f=m_f\).** It is computed directly for all ten W17-6P3 Frey forms and Astra's second 210 class, as exact Hecke-lattice orders with integral Sturm generation.
   - The general claim rests on Agashe–Ribet–Stein Theorem 2.2, cited by W17-6P3 (L191–L195) and Astra 55b679a (L55). It is QUALIFIED as a citation not re-derived.
   - Carbon 7ff5564 Trap 4B (L56) is not observed on any computed form. Its general status is the ARS scope question (List A1).
7. **Cross-check with Astra 55b679a** (L40–L51).
   - On the shared levels 30, 42, 66, 102, 114 and 510 the pairs \((m_f, r_{\rm new})\) agree: (2, 1), (4, 1), (4, 2), (16, 2), (60, 2), (128, 4).
   - At 210 the two use different isogeny classes. W17-6P3's (3, 32, 35) gives \(16=8\cdot2\); Astra's (1, 2400, 2401) gives \(128=64\cdot2\). Both are recomputed here.
8. **(1,8,9).**
   - The literal \(y^2=x(x-1)(x+8)\) has conductor 48 (I₂\* at 2, \(a_{11}=-4\), matching 48a1 through 37).
   - Carbon 90bb9c0 (L48) used \(x(x+1)(x-8)\), its \(-1\) twist: conductor 24, III\*, \(f_2=3\), Swan 1, matching 24a1. The prompt (L43) took Carbon's orientation.
   - W17-6P3's "48, not 24" is therefore an orientation statement and is QUALIFIED; Carbon did not err.
9. **Level 110.** No conductor-110 curve has full rational 2-torsion.
   - The new \(T_3\) polynomial \((x-1)^2(x+1)(x^2+x-8)\) has no root 0, while Hasse plus \(4\mid\#E(\mathbf F_3)\) forces \(a_3=0\).
   - The full \(T_3\) has eigenvalue 0 with multiplicity 2.
   - The definite discriminants 6 and 10 (prompt L44) are impossible.
   - For the ten examples \(N=\operatorname{rad}(abc)\), not \(\operatorname{rad}(abc)/2\) or \(2\operatorname{rad}(abc)\) (prompt L24).
   - The Eisenstein dimension is \(2^{\omega}-1\), not \(2^{\omega-1}\) (prompt L47).
10. **H2 retirement.**
    - The characteristic-blind mechanism is refuted: \(x^p\) and \(R^p\) are ring-definable.
    - The fixed-jet no-go and the ordinary-derivation no-go are correct and narrow.
    - Freezing H2 as a passive filter (Carbon 7ff5564 L12; Fable deacc36 L14, L74) is supported, provided the registry records the excluded class.
    - **Answer to Fable's question:** Fermat quotients \(\delta_p(n)=(n-n^p)/p\) lie outside that class. They are \(p\)-derivations, and they are not additive: \(\delta_3(2)=-2\) while \(2\delta_3(1)=0\). So neither the fixed-jet no-go nor the ordinary-derivation no-go applies to them. W17-6P3 itself leaves \(p\)-derivations and Witt/Buium jets outside (L510, L517).

## 2. Prompt-level errors confirmed

| Prompt | Prompt line | Prompt statement | Correct statement | Corrected in |
|---|---:|---|---|---|
| W17-6P2 | 58 | \(\log D_F\approx85.1544\) | \(85.1555858400406285652\ldots\) | W17-6P2 L457–L461 |
| W17-6P2 | 62 | \(-\tfrac2{\sqrt5}(P_1-P_2)=\mu+\tfrac2{\sqrt5}\Sigma'\) | the left side is \(-\mu/2+\Sigma'/\sqrt5\); the estimator of \(\mu\) has coefficient \(+4/\sqrt5\) | W17-6P2 L397–L414 |
| W17-6P2 | 85 | \(W(\mathrm{sgn}_{D_5})=-1\) | \(+1\) (a quotient of Dedekind zetas) | W17-6P2 L714–L722 |
| W17-6P3 | 24 | \(N=\operatorname{rad}(abc)/2\) or \(2\operatorname{rad}(abc)\) | \(\operatorname{rad}(abc)\) if \(v_2(b)\ge5\), \(\operatorname{rad}(abc)/2\) if \(v_2(b)=4\) | W17-6P3 L111–L118 |
| W17-6P3 | 42 | a Frey curve at \(N=110\) | none exists | W17-6P3 L156–L167 |
| W17-6P3 | 43 | \(N=24\) for (1, 8, 9) | 24 only in the orientation \(x(x+1)(x-8)\); the literal \(E_{1,8}\) has 48 | W17-6P3 L129 (qualified) |
| W17-6P3 | 44 | definite discriminants 6 and 10 | impossible: an even number of finite ramified primes | W17-6P3 L377 |
| W17-6P3 | 47 | the full \(2^{\omega-1}\) Eisenstein subspace | dimension \(2^{\omega}-1\); \(2^{\omega-1}\) is the \(U_2=1\) sector | W17-6P3 L310 |

## 3. W17-6P2 claim-by-claim verdicts (53 VERIFIED, 2 QUALIFIED, 0 REFUTED)

| ID | Response lines | Claim | Verdict | Evidence (stage) | Audit note |
|---|---|---|---|---|---|
| P2-01 | L96–L144 | Borel-Caratheodory: one disk bounds g' by (2R/delta^2)[log C + M log(2+\|t\|+R) + K log(7/4)] | **VERIFIED** | derivation+computed (`wall3a`) | disk geometry R - \|z\| >= delta; log zeta(2) < log(7/4) |
| P2-02 | L148–L152 | A zero-free quotient does not give a zero-free product (L1 = L2 = s - z) | **VERIFIED** | derivation (`wall3a`) | — |
| P2-03 | L156–L207 | Explicit Perron bound with c_2, C_*, B, the three kernel ranges and the truncation tail | **VERIFIED** | symbolic (`wall3a`) | all kernel integrals and c_2 >= -zeta'/zeta(2) re-derived |
| P2-04 | L209–L216 | h = x^a gives A(x) = O(x^a log^2 x); prime powers O(sqrt(x) log^2 x); S_X = O(X^{sigma_0+eps}) | **VERIFIED** | derivation (`wall3a`) | — |
| P2-05 | L218–L261 | Sub-polynomial log growth (every eta) forces S_X = O(X^{sigma_0+eps}); T-4++(log), 1 < B <= 2, excluded | **VERIFIED** | symbolic (`wall3a`) | in the bounded-Euler-coefficient class \|b(n)\| <= K Lambda(n); agrees with 726f75b section 4 |
| P2-06 | L263–L271 | Supplied T-4++ exponent: A = 1/2 + (beta-1/2)/theta > beta/(2(1-beta)) > 1/2; (3/5, 7/20) gives 11/14 | **VERIFIED** | symbolic (`wall3a`) | the first inequality is equivalent to theta < 1 - beta, which the prompt supplies |
| P2-07 | L273–L277 | Necessary constraint A >= (beta-a)/(1-beta); attainability not established, not an exact threshold | **QUALIFIED** | symbolic (`wall3a`) | the bound is correct and tends to 726f75b's a_c(beta); 726f75b proves attainment under GRH(zeta_{L_h}), so it is exact under that hypothesis |
| P2-08 | L281–L296 | FE + finite order does not force polynomial growth: log\|F\| = t^2 + 3 pi \|t\| + O(log) | **VERIFIED** | symbolic+numeric (`wall3a`) | — |
| P2-09 | L298 | Absolute Dirichlet convergence + finite-order pole clearing + FE give convexity without an Euler product | **VERIFIED** | literature (`wall3a`) | standard Phragmen-Lindelof argument |
| P2-10 | L300–L312 | Explicit convexity bound with Binet constants; B_{1+eta} <= zeta(1+eta)^d <= (1+1/eta)^d | **QUALIFIED** | numeric (`wall3a`) | only the zeta inequality is checkable; the C_eta constants are in an unsupplied report |
| P2-11 | L316–L320 | Full Weil positivity is equivalent to GRH; zero equivalence credit | **VERIFIED** | literature (`wall3a`) | Weil's criterion |
| P2-12 | L322–L346 | Restricted-support fake E_beta: symmetry, off-line zeros, W_E = 2a sum cosh(cna) phi(na), positive below support a | **VERIFIED** | symbolic+numeric (`wall3a`) | Poisson identity checked numerically for supports 0.9a and 1.5a |
| P2-13 | L348–L352 | Negative witness W_E(g*g~) = 4a\|\|f\|\|^2 (1 - cosh(ca)) < 0 | **VERIFIED** | numeric (`wall3a`) | — |
| P2-14 | L354 | The fake has degree 0, conductor r^2, violates local bounds; not a Selberg-class counterexample | **VERIFIED** | derivation (`wall3a`) | — |
| P2-15 | L362–L395 | Even explicit formula sum m_j H = log D phi(0) + 12 A_R - 2 P_j; difference -2(P_1 - P_2) | **VERIFIED** | symbolic (`h3`) | confirmed by the q = 5 toy test |
| P2-16 | L397–L404 | The prompt's estimator equals -mu/2 + (1/sqrt5) sum'; the displayed identity is wrong | **VERIFIED** | symbolic (`h3`) | toy test: prompt estimator +2/sqrt5 while mu = -4/sqrt5 |
| P2-17 | L406–L414 | Correct estimator (4/sqrt5)(P_1 - P_2) = mu - (2/sqrt5) sum' | **VERIFIED** | symbolic (`h3`) | identical to Astra 29a4dc8 section 4.2 |
| P2-18 | L416–L420 | W_1 = W_2 = +1 self-dual FEs make both central orders even; ord_{1/2} Q even without GRH | **VERIFIED** | derivation (`h3`) | premise W = +1 from the prompt's T-3 |
| P2-19 | L432–L454 | Lorentzian moment identity and L'/L(2) <= 12(-zeta'/zeta(2)) give C = 39.0856515326491097509 | **VERIFIED** | computed (`h3`) | — |
| P2-20 | L457–L461 | log D = 85.1555858400406285652, correcting the prompt's 85.1544 | **VERIFIED** | computed (`h3`) | — |
| P2-21 | L463–L471 | sinc^2 x <= 1/(1+x^2/3); h_L <= a^2/(a^2+t^2) when L >= sqrt12/a | **VERIFIED** | numeric+symbolic (`h3`) | L >= 2/a fails (quadratic Taylor term) |
| P2-22 | L472–L491 | \|U_1 - U_2\| <= max <= aC; R_res = 3C/sqrt5 = 52.4389042631233501230; not claimed optimal | **VERIFIED** | computed (`h3`) | R(1) = 42.2680106966 (Astra) and inf_a R(a) = 41.9942498008 at a = 0.9334454 are sharper |
| P2-23 | L493–L500 | Cutoff table L = log X at 10^7, 10^10, 10^15, 10^20 and 2/sqrt5 | **VERIFIED** | computed (`h3`) | — |
| P2-24 | L502–L513 | Zero count N_j(T) <= min{C(a^2+T^2)/a, (4(T+a)/pi)[C + 6 + 6 log(1+(T+a)/2)]} | **VERIFIED** | symbolic+numeric (`h3`) | re-derived via Re psi(1+iy) + gamma <= 1 + log(1+y) |
| P2-25 | L517–L532 | A small unmatched pair contributes -> 4/sqrt5 > 2/sqrt5: count-only information-class obstruction | **VERIFIED** | symbolic (`h3`) | matches Astra 29a4dc8 section 4.3 |
| P2-26 | L534 | For the fixed pair U_j(L) -> 0; a qualifying cutoff exists under GRH but is not determined | **VERIFIED** | derivation (`h3`) | — |
| P2-27 | L536–L549 | Gap bound R(L;g) <= 8C(1+a^2/g^2)/(sqrt5 a L^2) and sufficient condition L^2 > 4C(1+a^2/g^2)/a | **VERIFIED** | symbolic (`h3`) | — |
| P2-28 | L551 | Kill verdict: 10^7 kill not certified; no finite X_* for the conductor-only certificate | **VERIFIED** | computed (`h3`) | every single-moment certificate exceeds 10.70 (Astra), here re-derived |
| P2-29 | L559–L567 | disc(h) = 41959^2; h irreducible mod 2; h = x(x+1)(x^3+x^2-x+1) mod 3 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-30 | L567 | Square discriminant, transitivity and a 3-cycle give G = A_5 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-31 | L569–L572 | Five sign-changing intervals; h totally real | **VERIFIED** | computed (`z2_alg`) | — |
| P2-32 | L574–L586 | h = (x+12190)(x+16862)(x+4302)^3 mod P; valuations (1,1,1,0,0,0); D_P = I_P = C_3 | **VERIFIED** | computed (`z2_alg`) | P = 1 mod 3 |
| P2-33 | L590–L605 | dim V^{C_3} = (dim V + 2 chi(3A))/3; local factors and conductors 1, p^2, p^2, p^2, p^4 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-34 | L607 | All five A_5 irreducibles are trivial at c, gamma Gamma_R^{dim}, root number +1 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-35 | L611–L618 | r (x) r' = rho_4, Ad r = chi_3, Ad r' = chi_3' | **VERIFIED** | computed (`z2_alg`) | set equality {Ad r, Ad r'} = {chi_3, chi_3'} on SL(2,5) |
| P2-36 | L619–L628 | A common binary lift gives omega = 1 and rho~ (x) rho~' = rho_4 | **VERIFIED** | derivation (`z2_alg`) | — |
| P2-37 | L630–L652 | Binary inertia C_3 or C_6 has no invariants; tensor eigenvalues (zeta^2,1,1,zeta); L_p agrees with rho_4 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-38 | L654 | A binary lift exists (local obstructions vanish; Brauer injectivity) | **VERIFIED** | derivation (`z2_alg`) | agrees with Astra 29a4dc8 section 1.1 |
| P2-39 | L656–L663 | Minimum binary conductor p^2 = 1,760,557,681, attained | **VERIFIED** | derivation+computed (`z2_alg`) | binary = determinant one: inertia has no invariants, so a_p = 2; the quadratic-twist argument attains it. The 32-case squareclass certificate is not supplied. With all finite scalar twists the minimum is p (Astra 29a4dc8), a different class |
| P2-40 | L665–L674 | Exactly two binary lifts unramified outside p, differing by chi_{-p}; c -> +I and -I; Gamma_R(s)^2, Gamma_R(s+1)^2 | **VERIFIED** | computed (`z2_sign`) | P = 3 mod 4 |
| P2-41 | L674 | Fixing the +I member gives a compatible pair with Gamma_R(s)^2 and omega = 1 | **VERIFIED** | computed (`z2_sign`) | by Astra's certificate the +I member is the C_6-inertia lift; both lifts have root number -1 |
| P2-42 | L676 | The sign versus C_3/C_6 correlation is not computed; it changes no Euler factor or conductor | **VERIFIED** | computed (`z2_sign`) | true as stated; the open correlation is settled by Astra 29a4dc8 (the C_3 lift has r(c) = -I, so the +I member has C_6 inertia), re-verified here |
| P2-43 | L678 | Twisting only the second member by kappa gives omega = kappa; the adjoints do not determine omega | **VERIFIED** | derivation (`z2_alg`) | — |
| P2-44 | L682–L694 | Ind_{S3} sgn = (10,-2,1,0,0), Ind_{D5} sgn = (6,-2,0,1,1), difference rho_4 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-45 | L702–L707 | D_{F6} = p^4, D_{F10} = p^6, D_{F12} = p^8, D_{F20} = p^12; relative conductors one | **VERIFIED** | computed (`z2_alg`) | — |
| P2-46 | L709–L712 | A: p^6, Gamma_R^10, (1-p^-s)^-4, W = +1; B: p^4, Gamma_R^6, (1-p^-s)^-2, W = +1 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-47 | L714–L722 | A = zeta_F20/zeta_F10, B = zeta_F12/zeta_F6 give W = +1; W(B) = -1 is false | **VERIFIED** | derivation (`z2_alg`) | agrees with Astra 29a4dc8 |
| P2-48 | L726–L757 | A/B = L(rho_4) = zeta_K/zeta; zeta < 0 on (0,1); central cancellation unconditional; ord A = ord B + 2m | **VERIFIED** | derivation+numeric (`z2_alg`) | — |
| P2-49 | L759–L768 | Trivial-zero orders 10, 6, 4 at 0, -2, ...; 0 at odd negatives and at 1 | **VERIFIED** | computed (`z2_alg`) | — |
| P2-50 | L770–L781 | Remaining obstruction: L(rho_4) entire iff ord zeta_K >= ord zeta at nontrivial zeta zeros | **VERIFIED** | derivation (`z2_alg`) | a restatement, zero credit |
| P2-51 | L51–L56 | Archive custody: 346,624 bytes, SHA-256, 41 Lean files and one directory entry | **VERIFIED** | computed (`archive`) | — |
| P2-52 | L58–L68 | Anchors ERH 8-12, Artin 27-40 and 42-51, Dedekind 10-13, 15-20, 22, Abc 15-18, 28-30, 40 | **VERIFIED** | computed (`archive`) | — |
| P2-53 | L70 | No LFunction, Stepanov, discrepancy or Axiom D file in the TAR | **VERIFIED** | computed (`archive`) | — |
| P2-54 | L45 | H => D for both archive components, including the join-meet quotient | **VERIFIED** | derivation (`archive`) | the virtual character has multiplicity dim psi^{H cap H'} - dim(psi^H + psi^H') >= 0 |
| P2-55 | L28–L43 | Gate C arrows: no anchor proved; Weil and remaining-cancellation equivalences get zero credit | **VERIFIED** | derivation (`ledger`) | — |

## 4. W17-6P3 claim-by-claim verdicts (50 VERIFIED, 6 QUALIFIED, 0 REFUTED)

| ID | Response lines | Claim | Verdict | Evidence (stage) | Audit note |
|---|---|---|---|---|---|
| P3-01 | L100–L110 | Frey minimal model via x = 4X, y = 8Y + 4X; c4 = a^2+ab+b^2, Delta = (abc/16)^2, gcd = 1 | **VERIFIED** | computed (`frey_tate`) | all ten levels and E_3..E_8 |
| P3-02 | L111–L118 | N = rad(abc)/2 if v_2(b) = 4, rad(abc) if v_2(b) >= 5; all ten in the second case | **VERIFIED** | computed (`frey_tate`) | first case tested on (-1,16,15), conductor 15 |
| P3-03 | L120–L125 | E_k: y^2 = x(x+1)(x+2^{2k}), N_k = 2 rad(2^{2k}-1); 42 and 510 | **VERIFIED** | computed (`frey_tate`) | — |
| P3-04 | L129 | The literal (1,8,9) curve has conductor 48, not 24; a_11 = -4 against +4 at level 24 | **QUALIFIED** | computed (`frey_tate`) | true for x(x-1)(x+8); the sign-reversed orientation x(x+1)(x-8) used by Carbon 90bb9c0 is its -1 twist with conductor 24 (III*, f_2 = 3); Carbon did not err |
| P3-05 | L129–L138 | Level-24 control 24a1 [0,-1,0,-4,4] with m_f = r_f = 1 | **VERIFIED** | computed (`frey_tate`) | X_0(24) has genus 1; eta-product q-expansion matches |
| P3-06 | L130 | Level 32: m_f = 1; optimal curve y^2 = x^3+4x; y^2 = x^3-x has degree 2 | **QUALIFIED** | computed (`frey_tate`) | genus 1, the 2-isogeny and conductors verified; which model is optimal is table-based |
| P3-07 | L136–L150 | dim S_2 and dim S_2^new at 24, 30, 32, 42, 62, 66, 102, 110, 114, 130, 138, 210, 510 | **VERIFIED** | computed (`modsym_small`) | — |
| P3-08 | L136–L150 | m_f column (ten Frey levels) | **VERIFIED** | computed (`modsym_small`) | full-homology projector denominators; agree with Astra 55b679a |
| P3-09 | L136–L150 | r_f column, r_f = m_f at all ten levels | **VERIFIED** | computed (`modsym_small`) | exact Hecke-lattice orders, independent of ARS |
| P3-10 | L136–L152 | Triples column: a + b = c, a = 3 mod 4, v_2(b) >= 5, rad = N | **VERIFIED** | computed (`frey_tate`) | — |
| P3-11 | L156–L167 | Level 110: new T_3 polynomial (x-1)^2(x+1)(x^2+x-8); Hasse forces a_3 = 0; no Frey form | **VERIFIED** | computed (`modsym_small`) | — |
| P3-12 | L169 | The full T_3 at 110 has zero eigenvalues | **VERIFIED** | computed (`modsym_small`) | factor x^2 |
| P3-13 | L173–L178 | Integral relation and boundary certificates; a rank-two Hecke factor; rational projector | **VERIFIED** | computed (`modsym_small`) | — |
| P3-14 | L180–L189 | The least denominator of e_f on full integral homology is m_f | **VERIFIED** | derivation+computed (`modsym_small`) | — |
| P3-15 | L191–L195 | ARS: m_f \| r_f with equal valuations when v_l(N) <= 1, so r_f = m_f at squarefree level including 2 | **QUALIFIED** | literature (`modsym_small`) | citation not re-derived (Astra cites the same Theorem 2.2); equality holds on all 11 tested forms by direct witnesses |
| P3-16 | L197–L204 | 510: 1296, 217, 202, new dimension 9, traces 0,4,-2 give 32,4,2; (W_2,W_3,W_5,W_17) = (-,+,-,-) | **VERIFIED** | computed (`modsym_510`) | — |
| P3-17 | L206–L210 | [Lambda : Lambda+ + Lambda-] = 2^98 at 510, a gluing index | **VERIFIED** | computed (`modsym_510`) | — |
| P3-18 | L214–L240 | C_2(f) = O/eta_full, eta_full in eta_new, exact sequence and additive lengths | **VERIFIED** | derivation (`modsym_small`) | — |
| P3-19 | L242–L260 | Sturm generation of the full Hecke order; T_new; r_new column | **VERIFIED** | computed (`modsym_small`) | lower bound (new-lattice denominator) = upper bound (restricted Hecke order) |
| P3-20 | L249–L260 | r_f/r_new, full-to-new length and new length columns | **VERIFIED** | computed (`modsym_small`) | — |
| P3-21 | L249–L260 | Maximum Eisenstein image depth column | **VERIFIED** | computed (`frey_tate`) | — |
| P3-22 | L249–L260 | Tamagawa product and its 2-adic valuation columns | **VERIFIED** | computed (`frey_tate`) | — |
| P3-23 | L262–L268 | Only the two lengths add; 30: v_2(prod c_p) = 3 > 1; 62: depth 2 > v_2(m_f) = 1 | **VERIFIED** | computed (`frey_tate`) | — |
| P3-24 | L270–L274 | Overlap example T_s: full length s, each pairwise length s, sum 2s | **VERIFIED** | computed (`frey_tate`) | — |
| P3-25 | L278–L302 | Eisenstein ideals I_{M,N} and the depth formula d_{M,N} = min(d_away, ...) | **VERIFIED** | computed (`frey_tate`) | d_away lower bound (2-power torsion in the isogeny class) = upper bound (point counts) at every level |
| P3-26 | L304–L308 | Full 2-torsion gives a_l = l + 1 mod 4; order-8 subgroups give 8 where applicable; matching witnesses | **VERIFIED** | computed (`frey_tate`) | — |
| P3-27 | L310 | Eisenstein dimension 2^omega - 1; 2^{omega-1} is the U_2 = 1 sector | **VERIFIED** | computed (`frey_tate`) | — |
| P3-28 | L312 | 82 branches, 15 at 510; image ideals, not full indices | **VERIFIED** | computed (`frey_tate`) | — |
| P3-29 | L312 | The M = N = 30 branch has constant term 1/3 and depth 1 | **VERIFIED** | computed (`frey_tate`) | — |
| P3-30 | L314–L327 | Uniform dyadic theorem: max_M d_{M,N_k}(f_k) = 2 for k >= 3 | **VERIFIED** | derivation+computed (`frey_tate`) | proof checked; computed for k = 3..8 |
| P3-31 | L329–L334 | Atkin-Lehner argument: v_2(m_f) >= max(0, omega(N) - 3) | **VERIFIED** | derivation+computed (`frey_tate`) | — |
| P3-32 | L336–L352 | k_j = lcm(p_i - 1): omega >= j+1, v_2(m_f) >= j-2, depth/v_2 -> 0; narrow impossibility | **VERIFIED** | derivation+computed (`frey_tate`) | — |
| P3-33 | L356–L358 | 510 splits 5/7 full-to-new and 2/7 new; 62 all new; 66 and 114 ties | **VERIFIED** | computed (`modsym_small`) | — |
| P3-34 | L360–L365 | Pasten: prod v_p(Delta_min) << N^{11/2+eps}; c_p <= v_p(Delta) gives an O(log N) Tamagawa budget | **QUALIFIED** | literature (`frey_tate`) | c_p <= v_p(Delta) checked on the suite; the cited exponent is not re-derived |
| P3-35 | L367–L373 | eta_new object; eta_full has generator m_f at squarefree level; its whole index is Axiom D on the class | **QUALIFIED** | derivation (`modsym_small`) | inherits the ARS citation of P3-15 beyond the computed suite |
| P3-36 | L375 | N = 114 has m_f = 60 with odd factor 15 | **VERIFIED** | computed (`modsym_small`) | — |
| P3-37 | L377 | Definite quaternion discriminants 6 and 10 are impossible | **VERIFIED** | computed (`frey_tate`) | an even number of finite ramified primes forces an indefinite algebra |
| P3-38 | L383–L398 | x^p and R^p are ring-definable; p 1 = 0 and 2x = 1 separate F_p[t], Q[t], Z; 1 is definable | **VERIFIED** | computed (`h2`) | — |
| P3-39 | L400–L402 | The indistinguishability mechanism is refuted; no decision algorithm is claimed | **VERIFIED** | derivation (`h2`) | — |
| P3-40 | L404–L412 | D_v = alpha^{-1} D_u for v = alpha u + beta; the divisor of D_u(a) b - a D_u(b) is choice-free | **VERIFIED** | symbolic (`h2`) | — |
| P3-41 | L416–L431 | Local different d_q = v_q(W), sw_q = d_q - e + 1; tame d = e - 1, wild d >= e | **VERIFIED** | derivation+computed (`h2`) | — |
| P3-42 | L433–L439 | max(deg a, deg b, deg c) <= deg rad(abc) - 1 - sum sw_q deg q | **VERIFIED** | derivation+computed (`h2`) | — |
| P3-43 | L441–L447 | Global refinement n <= r - 2 - Sw_S | **VERIFIED** | derivation+computed (`h2`) | — |
| P3-44 | L453–L459 | Hidden-prime table for p = 3, 5, 7 (pi, a, c, deg f, deg rad) | **VERIFIED** | computed (`h2`) | — |
| P3-45 | L461–L470 | W = pi^p; (e, d, sw) = (p, p, 1) at pi and (2p, 2p, 1) at infinity | **VERIFIED** | computed (`h2`) | — |
| P3-46 | L472–L478 | R_f = p[pi] + 2p[inf], div W = p[pi] - 2p[inf], deg R_f = 4p = 2 deg f - 2 | **VERIFIED** | computed (`h2`) | — |
| P3-47 | L480–L483 | Weighted wild excess 2 + 1; deg f = deg rad(abc) - 1 - 3 | **VERIFIED** | computed (`h2`) | — |
| P3-48 | L485–L490 | p-th power inputs give W = 0; integer controls (27,2,29), (3125,2,3127), (823543,2,823545) | **VERIFIED** | computed (`h2`) | — |
| P3-49 | L494–L510 | Fixed-jet no-go with r = 2p+1, s = 2p+2, J = 3p+1 | **VERIFIED** | computed (`h2`) | jets taken modulo u^J |
| P3-50 | L512–L517 | An ordinary derivation Z -> M is zero | **VERIFIED** | derivation (`h2`) | p-derivations (Fermat quotients) stay outside |
| P3-51 | L519 | No canonical single minimal primitive; the unrestricted no-go is the first unsupported step | **VERIFIED** | derivation (`h2`) | — |
| P3-52 | L75–L80 | Archive custody: 346,624 bytes, 41 Lean files, SHA-256 | **VERIFIED** | computed (`archive`) | — |
| P3-53 | L82–L90 | Source anchor table (Abc, Szpiro, SzpiroSharp, SharpMordell, ERH, Artin, Dedekind) | **VERIFIED** | computed (`archive`) | — |
| P3-54 | L92–L94 | SzpiroSharp 226-232 index and Tamagawa product, 242-247 bounds; Dedekind 22 both; sorry | **VERIFIED** | computed (`archive`) | — |
| P3-55 | L51–L71 | Gate C: congruence-index bound <=> Axiom D via r_f = m_f; tower(3, 12n+90) is a separate constant | **QUALIFIED** | derivation (`ledger`) | the arrow uses r_f = m_f on the whole squarefree class, i.e. the ARS citation of P3-15; D <=> A_qual is carried as supplied input; the constant distinction is correct |
| P3-56 | L16 | Corrections: no 110 example, no additive shares, signature keeps characteristic; Axiom D and H2 open | **VERIFIED** | derivation (`ledger`) | — |

### Recomputed Frey–Hecke data

| N | Triple (a, b, c) | g | g_new | m_f | r_f | d_minus | h_new, h_new⁻ | r_new | full-to-new / new length | ∏c_p (v₂) | max Eisenstein depth | d_away |
|---:|---|---:|---:|---:|---:|---:|---|---:|---|---|---:|---:|
| 30 | (-5, 32, 27) | 3 | 1 | 2 | 2 | 2 | 1, 1 | 1 | 1 / 0 | 24 (3) | 1 | 2 |
| 42 | (-1, 64, 63) | 5 | 1 | 4 | 4 | 4 | 1, 1 | 1 | 2 / 0 | 16 (4) | 2 | 3 |
| 62 | (-1, 32, 31) | 7 | 3 | 2 | 2 | 2 | 2, 2 | 2 | 0 / 1 | 4 (2) | 2 | 2 |
| 66 | (-33, 32, -1) | 9 | 3 | 4 | 4 | 2 | 2, 2 | 2 | 1 / 1 | 8 (3) | 2 | 2 |
| 102 | (-81, 64, -17) | 15 | 3 | 16 | 16 | 8 | 2, 1 | 2 | 3 / 1 | 64 (6) | 3 | 3 |
| 114 | (-513, 512, -1) | 17 | 3 | 60 | 60 | 30 | 2, 2 | 2 | 1 / 1 | 40 (3) | 2 | 2 |
| 130 | (-65, 64, -1) | 17 | 3 | 8 | 8 | 4 | 2, 2 | 2 | 2 / 1 | 16 (4) | 2 | 2 |
| 138 | (-9, 32, 23) | 21 | 5 | 8 | 8 | 8 | 2, 2 | 2 | 2 / 1 | 8 (3) | 2 | 2 |
| 210 | (3, 32, 35) | 41 | 5 | 16 | 16 | 8 | 2, 2 | 2 | 3 / 1 | 16 (4) | 1 | 2 |
| 510 | (-1, 256, 255) | 101 | 9 | 128 | 128 | 128 | 4, 4 | 4 | 5 / 2 | 64 (6) | 2 | 3 |
| 210 | (-2401, 2400, -1) = Astra's (1, 2400, 2401) | 41 | 5 | 128 | 128 | n.r. | n.r. | 2 | 6 / 1 | n.r. | n.r. | n.r. |

n.r. = not recomputed for Astra's class; only \(m_f\), \(r_f\) and \(r_{\rm new}\) were recomputed there. The columns are computed as follows.

- \(m_f\) is the least denominator of \(e_f\) on the full \(H_1(X_0(N),\mathbf Z)\).
- \(r_f\) is the order of \(e_fv\) in \(\mathbb T v\), where \(v\) is a \(\mathbb T\otimes\mathbf Q\)-generator of the sign \(-1\) quotient and \(\mathbb T\) is the \(\mathbf Z\)-span of \(T_1,\dots,T_{\mu/6+9}\).
- \(r_{\rm new}\) has two bounds. The lower bound is the least common multiple of the new-lattice denominators (both signs, and sign \(-1\)). The upper bound is the order in the lattice generated by eight restricted good \(T_p\) and the \(U_p\). The two bounds agree at every level.
- \(d_{\rm away}\) has two bounds as well. The lower bound is the 2-power torsion in the 2-isogeny class; the upper bound comes from point counts for \(\ell<400\). They agree at every level.
- At 110, \(g=15\), \(g_{\rm new}=5\) and the full \(T_3\) polynomial is \(x^2(x-1)^2(x+1)^5(x^2-8)^2(x^2+x-8)\).

## 5. Gate C strength ledger (six anchors)

| Universal anchor | Benchmark | Arrows established by W17-6P2 | Arrows established by W17-6P3 | Audit status |
|---|---|---|---|---|
| **`ANCHOR-ABC`** | `ABC-QUAL-FREY` | None. The response records that Wave 1 Axiom D is not defined in its inputs. | \(A_{\rm exp}\Rightarrow A_{\rm qual}\); \(D\Leftrightarrow A_{\rm qual}\) is carried as a supplied input; the literal constant `tower 3 (12 * n + 90)` is not certified. | No new arrow. The carried equivalence earns no credit. The constant distinction is correct (archive `AbcInequalityRationals.lean` L40). |
| **`ANCHOR-AXD`** | `AXD-DYADIC` | None. | ZFC ⇒ finite certificates: \(r_f=m_f\) on ten Frey forms, and \(7=5+2\) at 510. Whole congruence-index bound \(\Leftrightarrow D\) via \(r_f=m_f\). \(D\Rightarrow\) the coefficient-2 new-index bound (converse unproved). A narrow no-go: the scalar maximum Eisenstein depth cannot bound \(v_2(m_f)\) on the dyadic family. | The finite data are VERIFIED. The arrow \(\Leftrightarrow D\) depends on the ARS citation (QUALIFIED). There is no bound on \(m_f\); the 114 odd factor 15 shows that 2-adic control cannot close the anchor. |
| **`ANCHOR-ERH`** | `ERH-F12-SIZE` | \(E\Rightarrow\) zero-freeness for the Hecke pair; \(E\Rightarrow G\); Weil positivity \(\Leftrightarrow G\) (no credit); \(G\Rightarrow\) conductor-only envelope; a count-class obstruction. Wall 3A rigidity holds in the class \(\vert b(n)\vert\le K\Lambda(n)\). | None. | The conditional rigidity and envelope are VERIFIED. There is no ERH progress. Every single-Poisson-moment certificate with the universal Euler majorant and pointwise absolute domination exceeds \(10.70>2/\sqrt5\) (Astra 29a4dc8 L276–L282), so H3 at \(X\le10^{20}\) is a calibration diagnostic, not a GRH falsifier. |
| **`ANCHOR-ARTIN`** | `ARTIN-A5-PAIR` | ZFC ⇒ local factors at \(P\) and \(\infty\); \(H\Rightarrow H_4\); \(H\Rightarrow D\) for both Dedekind components. Binary lifts: determinant-one minimum \(P^2\), \(\omega=1\). | None. | VERIFIED. The local data are unconditional. Both determinant-one lifts unramified outside \(P\) have \(W=-1\) (Astra, re-verified). There is no holomorphy progress. |
| **`ANCHOR-DED`** | `DED-A5-RHO4` | ZFC ⇒ central cancellation (\(\zeta(1/2)\ne0\)) and trivial-zero orders 10, 6, 4. \(H_4\Leftrightarrow\) multiplicity dominance (no credit). \(D\Rightarrow H_4\). | None. | VERIFIED. The remaining obstruction restates the benchmark. |
| **`ANCHOR-GEOM`** | `GEOM-INTERFACE` | None. | None. H2 is a function-field statement and touches none of the four geometric files. | No arrow in either response. |

## 6. List A — every technical uncertainty and edge case for follow-up spot-checks

1. **ARS scope at ℓ = 2 (W17-6P3 P3-15, P3-35, P3-55).** Both W17-6P3 and Astra 55b679a (L55) cite Agashe–Ribet–Stein Theorem 2.2 for \(r_f=m_f\) at squarefree level, including \(\ell=2\). Frey forms are residually reducible mod 2, so the spot-check is whether the cited proof needs multiplicity one at Eisenstein maximal ideals of residue characteristic 2. Carbon 7ff5564 Trap 4B (L56) raises exactly this point. Here \(r_f=m_f\) is computed directly on 11 forms only.
2. **Pasten's exponent (P3-34).** The bound \(\prod v_p(\Delta_{\min})\ll N^{11/2+\varepsilon}\) is cited, not re-derived. Only \(c_p\le v_p(\Delta)\) is checked, on the ten Frey curves and the dyadic \(E_3,\dots,E_8\).
3. **Optimal model at 32 (P3-06).** Genus one, the 2-isogeny \(y^2=x^3+4x\to y^2=x^3-16x\cong y^2=x^3-x\) and both conductors are verified. The claim that \(y^2=x^3+4x\) is the optimal model is table-based.
4. **Orientation of the (1,8,9) control (P3-04).** \(x(x-1)(x+8)\) has conductor 48 (I₂\* at 2). \(x(x+1)(x-8)\) is its −1 twist, with conductor 24 (III\*, \(f_2=3\), Swan 1). A registry row should store the oriented model with the control.
5. **Binet constants (P2-10).** The explicit convexity bound's \(C_\eta\) and its factor \(e^{d(1+2\eta)^2/2}\) are in the unsupplied W17-6P2 report. Only \(\zeta(1+\eta)\le1+1/\eta\) is checked.
6. **Squareclass certificate (P2-39).** The "32 squareclass cases" certificate was not supplied. The minimum \(P^2\) follows from \(a_P=2\) for every determinant-one lift together with the quadratic-twist argument.
7. **The a-optimum of the H3 envelope.** \(\inf_{a>1/2}R(a)=41.9942498008\ldots\) at \(a^*=0.93344535\ldots\). This is below Astra's \(R_*=R(1)=42.2680106966\ldots\) and W17-6P2's \(R(3/2)=52.4389\ldots\). The minimizer is found numerically (`findroot` on \(R'\), then a grid scan); a certified enclosure was not attempted. No verdict changes.
8. **θ-relation search.** There are 1,493 principal relations among the norms \(F_6(c,d)\). They have \(1\le d\le40\) and \(\vert c\vert\le600\), and each norm factors over primes below 3000 with at most one further prime below \(10^6\). None violates θ-parity. On its own the search does not determine \(e\). The value \(e=1\) rests on Astra's two explicit norm certificates, re-verified, and on \(\eta\) being unramified at finite places for the \(C_3\) lift (no element of order 3 in the dicyclic group of order 20).
9. **Supplied H3 premises.** \(W(\xi_1)=W(\xi_2)=+1\) and \(D=41959^8\) come from the prompt's `T-3`. The envelope is conditional on GRH for \(L(\xi_1)L(\xi_2)\).
10. **Class of the Wall 3A theorem.** The rigidity is proved only for \(\vert b(n)\vert\le K\Lambda(n)\). Spot-check that every earlier `T-4` model, including the greedy-sign `T-4^{++}`, lies in that class before the exclusion is inherited.
11. **726f75b attainment.** Equality at \(a_c(\beta)\) is conditional on \(\mathrm{GRH}(\zeta_{L_h})\) (726f75b L18–L20, L154). The unconditional statement is exclusion below \(a_c\).
12. **Level-510 bookkeeping.** The joint eigenspace dimensions 32, 4, 2 are in the 202-dimensional absolute homology (both signs); per sign they are 16, 2, 1. The \(2^{98}\) gluing index is \(2^{\operatorname{rank}_{\mathbf F_2}(1+*)}\) for a \(\mathbf Z[C_2]\)-lattice, computed on the spanning-tree cycle basis.
13. **Cross-source comparability at Z5.**
    - **Level 210.** W17-6P3's example (3, 32, 35) and Astra's (1, 2400, 2401) are different isogeny classes (\(a_{17}\) differs). Their congruence data must never be pooled.
    - **Level 30.** W17-6P3 uses (−5, 32, 27) and Astra uses (3, 125, 128). Level 30 has a single newform, so \(m_f\) is shared.
    - **Astra's Smith-type columns.** Astra's "Homology old/new Smith" columns (55b679a L40–L51) are invariant types of finite quotients. They are not this audit's per-sign denominators \(h_{\rm new},h_{\rm new}^-\); at 102 this audit has \(h_{\rm new}^-=1\). Only \(m_f\), \(r_f\) and \(r_{\rm new}\) are compared.
14. **Unaudited artifacts.** The following are excluded from the claim counts:
    - certificate ZIPs, replay logs and external links;
    - the "22 rejected mutation checks" (W17-6P2 L787);
    - the outward-rounded interval enclosure of \(R_{\rm res}\) with stated width \(1.10578272\times10^{-92}\);
    - the "148 prime operators, 546 \(T_n\) span elements" counts (W17-6P3 L529).

    W17-6P3 itself declines to identify the historic denominators 64, 32, 16, 8 with the present lattice indices (L377), and this audit does not audit them either.
15. **H2 scope edges.** The fixed-jet no-go covers ordinary jets with \((e,d)\) observations in \(\mathbf F_p[[u]]\). Unbounded or adaptive jets, complete polynomial input, Witt or Buium jet functors and Fermat-quotient \(p\)-derivations are outside it, as W17-6P3 says (L510, L517).
16. **Supplied D ⇔ A_qual.** The Wave 1 B20–B22 equivalence is carried by W17-6P3 as an input and not re-derived here.
17. **Numerical (non-interval) checks.** The checks of \(\operatorname{sinc}^2x\le1/(1+x^2/3)\) and \(\operatorname{Re}\psi(1+iy)+\gamma\le1+\log(1+y)\) are numerical. The first uses the Taylor series at 0, a grid on \((0,\pi]\) and the bound \(1/x^2\) beyond \(\pi\). The second uses a grid of step 1/4 on \([0,2000]\) with margin 0.423. Beyond 2000 it rests on the standard asymptotic \(\operatorname{Re}\psi(1+iy)=\log y+O(y^{-2})\), which is not machine-checked. Neither check uses interval arithmetic.
18. **Sealed holdout.** No H1 curve was evaluated or computed on. The verifier refuses tuples by an allowlist plus a run-time denylist. Two incidental on-screen displays of the sealed row occurred; they are disclosed in §0.

## 7. List B — high-impact load-bearing audited claims

1. **\(r_f=m_f\) on every computed Frey form**, as exact Hecke-lattice orders, independent of any citation: 2, 4, 2, 4, 16, 60, 8, 8, 16, 128 at N = 30, 42, 62, 66, 102, 114, 130, 138, 210, 510, and 128 on Astra's second 210 class (§4).
2. **Level 510**: \(m_f=r_f=128\), \(r_{\rm new}=4\) (lower bound = upper bound), \(v_2=5+2\). Also #P¹ = 1296, ranks 217 and 202, \(g_{\rm new}=9\), \(U=(1,-1,1,1)\) so \(W=(-,+,-,-)\), and \([\Lambda:\Lambda^+\oplus\Lambda^-]=2^{98}\).
3. **The full-to-new / new length split** on all ten levels, with Tamagawa products 24, 16, 4, 8, 64, 40, 16, 8, 16, 64 and maximum Eisenstein depths 1, 2, 2, 2, 3, 2, 2, 2, 1, 2 over all 82 branches.
4. **Uniform dyadic theorem** \(\max_M d_{M,N_k}(f_k)=2\) for \(k\ge3\). The proof is checked and the value computed for \(k=3,\dots,8\). With the Atkin–Lehner bound \(v_2(m_f)\ge\omega(N)-3\) along \(k_j\) it gives the narrow impossibility.
5. **Level-110 exclusion**: new \(T_3\) polynomial \((x-1)^2(x+1)(x^2+x-8)\) and Hasse force \(a_3=0\).
6. **H3 normalization** \(+4/\sqrt5\) (W17-6P2 = Astra 29a4dc8). The prompt's estimator is \(-\mu/2+\Sigma'/\sqrt5\).
7. **H3 constants**: \(\log D=85.1555858400406285652\ldots\), \(C=39.0856515326491097509\ldots\), \(R(3/2)=52.4389042631233501230\ldots\), \(R(1)=42.2680106966\ldots\), \(\inf_aR=41.9942498008\ldots\). The class lower bound \(10.70108498\ldots>2/\sqrt5\) means the \(10^7\) kill is not certified.
8. **Binary lifts**: \(\omega=1\), \(\widetilde\rho\otimes\widetilde\rho'=\rho_4\) with the same \(P\)-factor, determinant-one minimum \(P^2\), and two lifts unramified outside \(P\) differing by \(\chi_{-P}\). The \(C_3\) lift has \(r(c)=-I\) (\(e=1\)); the \(+I\) member has \(C_6\) inertia; both have \(W=-1\).
9. **Sign-Hecke pair**: conductors \(P^6,P^4\), local factors \((1-P^{-s})^{-4},(1-P^{-s})^{-2}\), root numbers \(+1,+1\). Central denominator cancellation is unconditional: \(\zeta<0\) on \((0,1)\), so \(\zeta\) has no central zero. Central nonvanishing of \(L(\rho_4)\) stays open, as in wiki B392. The trivial-zero orders are 10, 6, 4.
10. **Wall 3A**: polynomial and sub-polynomial rigidity in the bounded-Euler class; \(T\!-\!4^{++}(\log)\) is impossible there; the supplied \(T\!-\!4^{++}\) exponent stays above \(\beta/(2(1-\beta))\).
11. **Functional-equation boundary**: the explicit entire \(F\) with symmetric completion and \(\log\vert F\vert=t^2+3\pi\vert t\vert+O(\log)\). The restricted-support fake passes every test supported in \((-a,a)\) and fails a larger-support witness.
12. **H2 certificates** for p = 3, 5, 7: \(W=\pi^p\), \((e,d,\mathrm{sw})=(p,p,1)\) at \(\pi\) and \((2p,2p,1)\) at \(\infty\), \(\deg f=\deg\operatorname{rad}(abc)-4\), and equality in \(n\le r-2-\mathrm{Sw}_S\). Also the fixed-jet no-go and the ordinary-derivation no-go over \(\mathbf Z\).
13. **Archive anchors**: all 30 cited ranges contain their tokens. No archive file name mentions `LFunction`, `Stepanov`, `Discrepan` or `Axiom`.
14. **\(H\Rightarrow D\)** for both Dedekind components, by the genuine-character argument.

## 8. Verifier stages, evidence and timings

| Stage | What it checks | Seconds |
|---|---|---:|
| `custody` | SHA-256 and size of 15 inputs, mirrors, HEAD drift, cited response ranges, allowlist/denylist disjointness | 0.16 |
| `archive` | 41 files plus one directory, 30 anchor ranges, absent interfaces | 0.0 |
| `z2_alg` | \(h\) arithmetic, the \(A_5\) and \(2.A_5\) character theory, coset discriminants, local factors and conductors | 0.44 |
| `z2_sign` | sextic resolvent, type correlation, Astra's norm certificates, \(e\), \(\eta(\mathfrak p_P)\), lift root numbers, θ relation search | 0.44 |
| `h3` | rounded constants, \(R(a)\) and its infimum, class bound, toy normalization, symbolic identities, count and gap bounds | 0.94 |
| `wall3a` | Borel–Carathéodory, Perron integrals, threshold algebra, \(T\!-\!4^{++}\), FE counterexample growth, Poisson identity and witness | 0.35 |
| `frey_tate` | Tate's algorithm on 17 curves, (1,8,9), controls, Frey local data, 82 branches, dyadic \(E_3,\dots,E_8\), AL and \(k_j\), quaternion parity, Hasse step | 0.3 |
| `modsym_small` | exact modular symbols at 11, 30, 42, 62, 66, 102, 114, 130, 138, 210 (two classes) and 110 | 3.28 |
| `modsym_510` | level 510 with structural data | 20.64 |
| `h2` | hidden-prime certificates over \(\mathbf F_3,\mathbf F_5,\mathbf F_7\), controls, jets, change of variable | 0.02 |
| `ledger` | 111 claims, counts, Gate C covers six anchors | 0.0 |
| `deliverables` | privacy scan of the verifier, this report and the wiki entry; the report quotes the verifier SHA-256 and the counts | 0.01 |
| **Total** | | **26.58** |

## 9. Reproduction

```sh
uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w17_6p2_and_6p3_check.py
uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w17_6p2_and_6p3_check.py --selftest
```

The verifier writes nothing unless `--json` or `--checkpoint` names a file. A checkpoint is keyed by the SHA-256 of every input and of the verifier itself, so a resumed run reuses only stages computed on identical inputs. `custody` and `deliverables` always rerun.
