# Serious Integers — Live Distilled 5-Bin Frontier (`FIVE_BIN_FRONTIER.md`)

**Pinned baseline:** `7b75f51` (`2026-12-13T02:45Z`) · **Archive invariant:** `attacks/wave-15r/statements_only.tar` (`41` unmodified Lean 4.34.1 files, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`).
**Gate Accounting (strictly separated):**
- **`Gate C` (Tier-1 Lean-checked `trusted_imports/` ONLY):** **`1/6`** canonical anchors Lean 4.34.1 kernel-compiled (`ANCHOR-ERH` / `Row 20`: `defeq direct_erh ExtendedRiemannHypothesis.statement true`, `[propext, Classical.choice, Quot.sound]`, `135,920` decls fresh-replayed, `17f07df`) · **`3/41`** whole archive files multi-family paper-closed (`Row 20 ERH` [kernel-compiled], `Row 31 SkolemPositivity`, `Row 27 PolynomialValues`; `38/41` open; Lean 4.34.1 compilation of `Rows 31 & 27` in progress).
- **`CONDITIONAL-PREPRINT` Shelf (`STRENGTH_LEDGER.md §1.2`, ZERO `Gate C` credit):** Tier-2 unformalized internal LaTeX preprint lemmas — `Rows 22 & 23` (`FueterPolya*`, triple-audited deduction resting on 5 `V/W` preprint lemmas) and `Closer #3 R2` all-field `g=1` `LangSilverman` (`QUALIFIED`, 16 `W/VJ/AC` preprint lemmas).
- **`Gate D` (Strict Unconditional — ZERO External Imports):** **`0/6`** anchors, **`0/41`** whole files.

This living frontier document rolls up (a) all status flips across the `211`-claim baseline `five-bin` register (`16af57a` → `7b75f51`), (b) the four post-`19:00Z` external-mining and public-source sweeps (`c20a370`, `5691b9c`, `76f661b`, `79cd6d5`), and (c) the highest-leverage surviving hunches, bridges, and hard kills across `Astra`, `Fable`, and `Carbon`, organized strictly around **Track 1's Three Core Archive Walls** toward *die Entdeckung der gemeinsamen zugrunde liegenden Theorie der Integer*.

---

## 0. Status Flips Since Baseline `16af57a` (`five-bin` Register + Post-`19:00Z` Sweeps)

| Claim / Source | Baseline (`16af57a`) | Current Status (`7b75f51`) | Exact Mathematical Change & Audit Receipt |
|---|---|---|---|
| `OA-34` (`Row 20` `ExtendedRiemannHypothesis`) | `Bin 1` paper implication | **UPGRADED — `kernel_verified`** | Lean 4.34.1 kernel-compiled `defeq direct_erh ExtendedRiemannHypothesis.statement true` (`[propext, Classical.choice, Quot.sound]`, `135,920` decls fresh-replayed, `17f07df`); triple-audited on paper (`Carbon Paid #2`, `Fable 384`). |
| `OA-08` (`deg-154 -> deg-17` $S_3$ quotient) | `Bin 1` paper (`deg-154`) | **DOUBLE-CERTIFIED + GUARDED** | $S_3$ quotient $154\to 40\to 17$ with exact common-divisor credit `136,902,082,560`, leaving $\ln 255$, required tolerance $\eta=1/384$ (`Lane 4 R11` + `Carbon #11` + `c20a370`); **Guard (`Fable 382–383`):** `C=-60` forces $2\le |r|\le 1.8837\times 10^{20}$ into exceptional set, no numerical cutoff yet. |
| `OA-01..OA-37` (`EffectiveABC` / `Vojta`) | Mixed Tier-1/Tier-2 | **TIER-1 LOCKED (`7b75f51`)** | `Gate C` strictly restricted to machine-checked Lean declarations in `trusted_imports/`; `Rows 22 & 23` (`V/W` 5 LaTeX lemmas) and `g=1` LS (`W/VJ/AC` 16 LaTeX lemmas) fenced on `CONDITIONAL-PREPRINT` shelf (`0` Gate C credit). |
| `BX-02`, `BX-08`, `BX-20` (Brox `IR42–IR46`) | `Bin 2` pending | **AUDITED (`QUALIFIED` on `C1`)** | `Fable ba5ade0`: `0` failed equalities across `IR42 §§2–7`, `IR43 §§1–3`, `IR44 §§2–6`; conditional on Moriwaki gate `C1`; for $d\ge 3$ consecutive minimal labels, `IR42 (3)` already follows from `BS-18` (surface inequality carries load only at $d=2$ and separated runs). |
| `JT-17` (moving `BIG7` slope `1/139`) | `Bin 2` provisional | **PROMOTED (`independent_audit`)** | `Fable ba5ade0` (`338/338` checks, `46/46` muts): verified on full box $m\ge 9$; retains same absolute fee $L/8$. |
| `SC-04` (`41959` signed orders) | `Bin 1` late windows | **EXTENDED + BARRIER SHARPENED** | `Lane 2 R15` + `Carbon Paid #4`: all `25/25` initial base zeros cleared under ERH ($|\Im s|<92.49$); `W21-D06` unconditionally excludes ordinary central poles over $\mathbb Q$; `Lane 2 R16` refutes 26-measurement residue floor (infimum `0`, faithful $2.A_5$ doublet `D_{73}` open). |
| `c20a370` (`atg-si` marked lifts) | Post-`16af57a` drop | **CERTIFIED & 4× SHARPENED** | `Lane 4 R12` certified & sharpened $L_k\le \max(D_k,\lceil\lfloor(a+b)/2\rfloor/k\rceil)$; `U1–U4` + `Carbon Coach #4` halved secondary bound for $k\ge 6$ to $\lceil(b-1)/(2k)\rceil$. |
| `5691b9c` (`archive-audit-20261212`) | Post-`16af57a` drop | **ABSORBED & REPAIRED** | Caught `Skolem L132` order-4 counterexample ($u_P=-1$, repaired & double-certified through $k\le 9$); caught `BMY(2)` $p=5$ witness ($y^2=x^5-1 \to x^6+x+2$, $C_2<-11.53$); confirmed `26` indispensable blocks (`Row 18` unique max singleton reach). |
| `76f661b` (`brox-diophantine-z-q`) | Post-`16af57a` drop | **ABSORBED (WALL 1 & WALL 3)** | `Row 21` finite-enumeration rigidity at fixed degree $e$ (open: global cutoff on $e$); `14`-var $\mathbb P^1/\mathbb Q$ receiver at $m=5,k=3$; `Row 19` 8-prime Sidon collision witness ($P=26006777474201$); `Row 39` chart coverage cross-check. |
| `79cd6d5` (`open-source-search-2206Z`) | Post-`16af57a` drop | **ACTIVE LEADS (WALLS 1–3)** | `SkolemPeriod` first-zero cutoff $B\ge \nu+P-1$ leaves only `skolemZerosPeriodic_explicit` & `positivity_explicit` on `Row 32`; `fermat-ns-ranks` bounds nonpositive self-intersection `Row 21` lifts ($\deg\le 252$, plane $\le 1764$, field $\le 1200$); Brox `IR61` cuts `Row 39` exponent $8\to 4$ on bounded-composition-factor normal closures; **Gao–Gu `arXiv:2608.22285v2` §6.2** gives `Row 25` semistable simple-surface local test $H\le QS$; **Ţurcaş v2 `arXiv:2612.13015v2` + level `30`** cuts `Row 28` Serre field to $138240d$; **Osborne `G3`** recovers `Row 05` reciprocal node weights from $F_h(N)=N^2/h+r(h-r)/h$. |

---

## 1. LOAD-BEARING PROVED (Audited Foundation Anchoring Track 1)

### Wall 1 — Heights, Small Normals & Tower Structure (`Rows 02, 18, 22, 23, 27, 31, 39`)
- `[theorem | independent_audit | universal]` **Row 18 all-rank curved descent & `18 => 15` (`EffectiveRidout`):** Under effective truncated Vojta (`EV`), `EffectiveSubspace` holds for all ranks $r\ge 2$ with exact printed normal-height bound $4^r(r+1)^2(1+H)$ ($A_5=27$) and computable cutoff (triple-certified `Astra R1/R2`, `Carbon Seat #7`, `Opus Seat #3`); `18 => 15` verified at printed constants (`Row 18` uniquely maximizes singleton reach across the `26` indispensable archive blocks).
- `[implication | independent_audit | universal]` **Tier-1 paper closures (`Row 31 SkolemPositivity` & `Row 27 PolynomialValues`):** `Vojta A` $\implies$ all 10 `SkolemPositivity` conjuncts (`Astra`, `Opus Bedrock`, `Carbon`) and `VojtaConjecture` $\implies$ all `PolynomialValues` clauses (`Astra`, `Carbon Seats #9/#10`); Lean 4.34.1 bridges compiling on AWS.
- `[theorem | independent_audit | class]` **Marked lifts & common-row contact (`WIDTH.md`, `L4 R12`, `U1–U4`):** Augmented minor $\sum \mathcal H_a \ge -wH - C_r(w)$ and sharp $k$-th eigenvalue threshold $\eta_0 < k/(d-k)$ (`BS-12`, `BS-20`); marked integral lift bound $L_k \le \max(D_k, \lceil\lfloor(a+b)/2\rfloor/k\rceil)$ with halved secondary bound $\lceil(b-1)/(2k)\rceil$ for $k\ge 6$ (`U1–U4` + `Carbon Coach #4`); rational `abc` reindexes to $cK_n^{(n+2)^2-1}\le K_{n+1}^{(n+2)^2}$ (`L4 R12`).

### Wall 2 — Signed Analytic Effectivity (`Rows 04, 10, 20`)
- `[theorem | kernel_verified | universal]` **`Row 20` (`ExtendedRiemannHypothesis`):** Lean 4.34.1 kernel-verified directly from Tier-1 `openai/math@0a7d702b` (`17f07df`).
- `[theorem | independent_audit | class]` **Ordinary central-pole exclusion & nonreal Dirichlet bounds (`W21-D06`, `Opus #1`, `Lane 2 R15`):** Ordinary central poles over $\mathbb Q$ excluded unconditionally (`|t|\le 21/20000`, optimal exponent `3` for permutations, `2` for linear inductions, `W21-D06`); nonreal Dirichlet disk $1/(20\log f)$ and $|L(1,\chi)|>1/(24\log f)$ (`Opus #1`, superseding Guo); all `25/25` initial `41959` base zeros cleared under ERH (`Lane 2 R15` + `Carbon Paid #4`).
- `[theorem | independent_audit | class]` **Cyclic & $A_5$ signed-order geometry (`Fable C2 §1.4`, `Astra C2`, `Lane 2 R14`):** On cyclic groups, Dedekind's two clauses are orders `1` and `2` of mixed subgroup differences — they suffice for all abstract profiles iff $\omega(n)\le 2$; at a simple $A_5$ base zero, $R_{37}<0$ iff reduced kernel has rank `9` mod $\mathfrak p_5$ and top-field zeta order $D\in\{3,6\}$.

### Wall 3 — Non-CM & `O`-Target Uniformity (`Rows 05, 09, 19, 25, 28, 35`)
- `[theorem | independent_audit | class]` **Compact QM $X^6$ sharp regulator & theta threshold (`U1–U4`, `Closer #3 R2`, `Fable C2`, `Carbon Coach #4`):** Exact regulator law $9m(P)^4 \le R(P) \le 36m(P)^4$ with closed-form Klein–Beltrami identity $36(1-2x^2-3y^2)^2 = 36/\cosh^4 d_{\mathrm{Klein}}$ (triple-certified); resolved theta curve surface $\mathcal C^{\mathrm{univ}}/X^6(5)$ has exact bigness threshold $\beta_* = 1/2$ and $K_C^2 = 11W$ (double-certified).
- `[theorem | independent_audit | class]` **Unconditional `ClassGroups`, `BMY(2)`, `TorsionCM`, `ErdosSzemeredi` (`Carbon #4/#8/#12`, `Closer #3 R2`, `Fable #2`, `W21-S08`):** Unconditional $D_5$ closure through $g\le 7$, cubic/quartic `2`-torsion through $g\le 2$, $N_4(X)<2^{244}X$, and `HeightConjecture(g=2) => BMY(2)` ($x^6+x+2$, $2^8\pi^{20}$, $C_2<-11.53$); unconditional all-CM `TorsionCM` (pairing audited `Closer #2 R2` + Guo `3b65a17`); unconditional `ErdosSzemeredi` orthant closure at $h_{\mathrm{proj}}\le \frac{\log\log N}{20d(n+1)\log(4n+4)}\log N$ and AP-prime cube expansion through rank $(\log_2 N)^{1.10}$.
- `[theorem | independent_audit | class]` **Char-0 Hodge bigness threshold (`W21-D03`):** On neat toroidal compactifications in characteristic `0`, $g(K_X+B)-2u^*\lambda$ is pseudoeffective on every positive-dimensional interior subvariety (sharp $2/g$).

---

## 2. CONDITIONAL-SKETCH (Active Audits & Unverified High-Leverage Deductions)

- **#1 Active Audit — `Row 05` (`BogomolovMiyaokaYau`, `Q3 R2`):** Proposes whole-file `Row 05` (all 7 conjuncts under trusted `EV`) via all-strata relative Higgs inequality `(4)`. `Carbon Coach #4` verified local gluing/BDPP/collar and isolated 2 remaining seams (`f_{\mathrm{cov}}^* V` unsaturation over $Y^\circ$ across $R_{\mathrm{cov}}$; RCF $|dt/dx|$ & `[F:\mathbb Q]\le d`); `Fable Referee #3` auditing now (`W21-D23` testing nodal/log-BMY equality).
- **Tier-2 `CONDITIONAL-PREPRINT` Shelf (`0` `Gate C` credit):** `Rows 22 & 23` (`FueterPolya*`, triple-audited deduction using 5 `V/W` LaTeX preprint lemmas) and `Closer #3 R2` all-field $g=1$ `LangSilverman` (`QUALIFIED`, 16 `W/VJ/AC` preprint lemmas).
- **External Preprint Inputs (`79cd6d5` — unaudited upstream proofs, verified transfers):**
  - **Gao–Gu `arXiv:2608.22285v2` §6.2 (`Row 25`):** For semistable $K$-simple principally polarized abelian surfaces with $\mathrm{NS}(A_{\bar K})^{G_K}=\mathbb Z[\Theta]$, $H\le QS$ ($Q=(2D)^{2^{24}}$) suffices for all three printed `LangSilverman` clauses; compact everywhere-good QM families remain outside ($W=0$).
  - **Ţurcaş v2 `arXiv:2612.13015v2` + level `30` (`Row 28`):** Cuts Serre field degree to $138240d$ ($p>\max(29,15d+1)$); reduces printed `SerreUniformity` thresholds (with audited Guo $L(1,\chi_{-q})$) to a single uniform polarized-class bound $R(d)\le 2^{2^{160}-174}d^2/\log(2d)$.
  - **Brox `IR61` (`Row 39`):** Cuts logarithmic exponent $8\to 4$ on normal closures with bounded nonabelian composition factor orders (incl. all solvable normal closures), conditional on Brox's packet/comparison hypotheses.
  - **Unchecked SI deductions awaiting audit:** `Closer #2 R3` `QM_PUSH` (`TV.thi` on $\mathcal A_Y^m$ with empty boundary for free-const `LS` on $X^6$) and `EV0`-only `PAIR.md` ($t_3(E)\ll |\Delta_E|^{1/4}$, $M_4(D)\ll 2^{20\omega(D)}D^{5/12}$); `Fable Dream Seat` `Row 25` ramification lemmas `DS-C`, `DS-RD` ($\widehat h(Q)\ge \eta^3 h(j)/11$), `DS-RM`.

---

## 3. HUNCHES & HALF-PROOFS (Top Surviving Bridges Strictly Aligned to Track 1's 3 Walls)

1. **Wall 1A — Direct Dissection of `atg_main.tex` §§9 & 15 (Cook–Levin / Self-Simulation / Witt-Jet) into `Row 18` & `Row 02` (`Track 1` + `W21-D13/D14/D22`):** OpenAI's Tier-1 `ComparatorChallenges/*.lean` export only coarse `T_4` / existential corollaries, whereas `atg_main.tex` §§9 & 15 + `adc_main.tex` carry the actual shared non-linear Witt-jet & small-relation engine. Test whether the `ATG` jet-pricing core directly resolves (a) the first nonsplit rank-3/rank-4 `Row 18` circuit (`X,Y,Z,X+Y+Z`, calibrated on order-10 `2Re(a^n)+4Re(b^n)`), (b) ternary Witt transport (`W21-D14`, beating Siegel $2H/L$ by $L^9$ using $I_i^E\mid (a_i)$), and (c) `Row 02` `T_4 -> T_3(12n+90)` collapse without `s^{50} \le 4n+30`.
2. **Wall 1B — Joint Frame + Marked-Lift Pairing (`JT-14 × BS-03`, `BX-10 × BS-16`, `NV-10 × BS-22`):** Test whether a single integral identification survives both pole orientations (`3,5`), all embeddings (beating `BS-11` conjugate-swap), and the inactive word quotient (`BS-22`) — linking `WIDTH.md`'s augmented minor directly to `Adelic A.1`'s active-length defect $\eta \ge (1-\beta_+)/256$.
3. **Wall 2 — Non-Linear Euler-Product Escape of $\theta = \chi_3 - \chi_{3'}$ (`W21-D19` + `Phase-2 Lab R10` + `U2`):** Linear prime sweeps and static squares cannot kill $\theta = \chi_3 - \chi_{3'}$ or distinguish the faithful `2.A_5` doublet `41959` (`D_{73}`). Test (a) degree-16 even-power Rankin/Euler continuation and fourth-derivative Euler-coefficient bounds (`U2`, `Fable C2 T7`), (b) third mixed orbit-sum differences on three independent quotient directions (`Astra C2`), and (c) cusp-period / harmonic-form non-ERH Artin controls (`Phase-2 Lab R10`).
4. **Wall 3A — Compact QM $X^6$ Orbit-Minimum Single-Point Gap (`W21-D18` + `Programm-A R4` + `Fable DS-RD` + `QM_PUSH`):** Since `9m^4 \le R \le 36m^4` makes the regulator clause free once the orbit minimum $m(P)$ is bounded, focus 100% of `Row 25` non-CM effort on $m(P) \ge H\cdot (\eta/(2[F:\mathbb Q]))^C$ on geometrically simple $X^6$ fibres (combining `DS-RD` ramification, `QM_PUSH` empty-boundary powers, and Gao–Gu's semistable local test on non-compact surfaces).
5. **Wall 3B — `O`-Target Global Mechanisms (`Row 09`, `Row 19`, `Row 05`, `Row 28`):**
   - `Row 09`: Audit & extend `PAIR` toward cubic `#Cl(R)[2] \ll D_R^{1/4}` (`W21-D20`, closing hard-range quartics via `W21-D11`).
   - `Row 05`: Complete `Fable Referee #3` audit of `Q3` `(4)–(8)` + test Osborne `G3` finite-length reciprocal-weight comparison against the two determinant lattices.
   - `Row 19`: Escape constant-field global-field no-go (`Fable Dream Seat`) using genuinely characteristic-0 / multiplicative prime-structure beyond AP-prime hypercubes (`W21-D21`).
   - `Row 28`: Test whether Brunebarbe level-30 hyperbolicity + `Row 05`/effective Vojta yields $R(d)\le 2^{2^{160}-174}d^2/\log(2d)$.

---

## 4. REFUTED-NEGATIVE (Hard Kill Register Across Walls 1–3 — Never Re-Propose)

- **Wall 1 Kills:**
  - `BS-11` (`ACTIVE_ERRATA.md` & `WIDTH.md`): Switching best labels across conjugate embeddings overprices fixed-label log gain by $2\times$ (orthogonal conjugate pair over $\mathbb Q(\sqrt 2)$).
  - `L4-R10-POS/FOLD/GRID/TYPES/PATH` (`L110`): Helper transports, free activation, exact full-grid cardinality at $\epsilon\ln s\le 3/20$, diagonal digit collapse, and signed path cancellation all fail to close `Row 02` Tower 3.
  - `Fable 382–383` (`L158`): Matrix-level `ADC Theorem A` holds over $\mathbb F_q[t]$ (cannot prove `abc` alone); `ATG Lemma 16.3` fails on reducible orders; tuning `EffectiveABC` cutoff to `T_3` requires $s^{50}\le 4n+30$.
  - `Fable C2 §1.1–§1.2` (`W21-D13/D14`): `X, Y, X+Y, Z` is split (`Z` coloop) and at `x=(a,b,ab)` ($\min(a,b)>e^{1024}$) implies polynomial `abc` (`B46`); binary `m=2` Witt transport fails by Gelfond's inequality ($H/(7u^2)\gg 4cH$).
  - `Row 18 R1/R2` (`L102, L111`): Non-proportional ambient scalar R28 fails on $\mathbb P^1\times \mathbb P^1$, $A=(1,2)$; proper-flat projections fail on spanning circuits; prescribing intercept `0` in `V:A` fails to bound rational-point padding `[1:M]`.
- **Wall 2 Kills:**
  - `Fable C2` & `Lane 2 R14–R16` (`L125, L155, L160`): Linear prime sweeps, static squares, `+45I` shifted rank, fixed finite smooth observations + deflated jets, and 26-measurement `41959` residue floors ALL fail to exclude signed poles ($\theta = \chi_3 - \chi_{3'}$ passes every linear sweep; compensated `41959` spectrum has residue infimum `0`).
  - `Fable Dream Seat` & `Astra C2` (`L165`): Pair-level monotone+modular laws fail to force a Dedekind Galois module once $\omega(n)\ge 3$ ($C_{30}$ counterexample); adelic zero jets have trivial Galois action; Hecke torus period gives $\zeta_k(ns)$ not $\zeta_k(s)$.
  - `Carbon Paid #2` & `S1` (`L127, L149`): Monomial Brauer induction fails on `12/225` `SL_2(\mathbb F_3)` pairs (`KC-DED-1`); maximal-pair + line/doublet tests fail on orders `108` and `375`.
- **Wall 3 Kills:**
  - `U1–U4` & `Carbon Coach #4` (`L161, L174`): Universal pointwise $R(P)=36h(P)^4$ is REFUTED by unit translation $2\pm j$ (use $9m(P)^4\le R(P)\le 36m(P)^4$); resolved theta threshold is `1/2`, NOT `1/4` (`L162`).
  - `Carbon Paid #1` (`L147`): Relative DGH / $\mathcal L_{\mathrm{box}}-\varepsilon\pi_m^*\omega$ bigness on $(\mathcal A^{\mathrm{univ}})^m/X^6(5)$ fails identically ($\mathcal L^{2m+1}=0$, torsion multisections); $g=2$ Gross–Schoen $\equiv 0$ at $\delta_0=0$; single-point parity fails on `B5_real^sq`.
  - `Carbon Paid #3`, `W21-D02`, `Carbon Coach #4` (`L156, L173, L174`): `TV.open` `Ample H` fails on toroidal $\overline{\mathcal A}_g^{\mathrm{tor}}$ ($g\ge 2$); smooth fibred ball-quotient equality is impossible by Liu's theorem ($K_S^2<3c_2(S)$); `D02` level-3 lift is NOT a `Row 05` STOP (`BMY.lean` $\tau_p=2$ covers $\frac12\log p$); `4/9` unsubdivided crossing counterexample (`L154`).
  - `Carbon #12` & `Fable #2` (`L167, L170`): Exponential $2^{10.89 D}$ QM torsion does not asymptotically close polynomial archive `TorsionConjecture`; default `LangSilverman` rank-0 count exceeds printed `Torsion` already at $D=d=1$ (`L164, L169`).
  - `Fable Dream Seat` & `76f661b` (`L165`): Any global-field-uniform principle implying `ErdosSzemeredi` is REFUTED by $\mathbb F_q\subset \mathbb F_q[t]$; pure Sidon + Gaussian order tests still admit product-sum collisions ($P=26006777474201$).

---

## 5. DO-NOT-REDO & STOP RULES (Standing Hard Freeze)

- **IF** an external drop or proposed attack only bumps a local numerical floor (`FourTerm` deg 36+, `Skolem` fixed-order bump without general circuit mechanism, `solvable <648` finite-order bump without killing $\theta=\chi_3-\chi_{3'}$, `D_5` moment tweak) **THEN** DROP IT immediately under the `2026-12-13T02:33Z` hard freeze.
- **IF** an argument consumes an unformalized Tier-2 LaTeX preprint lemma (`V/W`, `W/VJ/AC`, Gao–Gu §7, Brox `IR42–44` gate `C1`) **THEN** fence it strictly on `STRENGTH_LEDGER.md §1.2 CONDITIONAL-PREPRINT` with **ZERO `Gate C` credit** until independently verified or Lean-checked.
- **IF** a proposed `Row 04/10` proof does not explicitly break on $\theta = \chi_3 - \chi_{3'}$ (and $C_{30}$ for pair laws) **THEN** reject before compute.
- **IF** a proposed `Row 18` proof builds on `X, Y, X+Y, Z` unconditionally **THEN** test `x=(a,b,ab)` ($\min(a,b)>e^{1024}$) first (equivalent to `B46` polynomial `abc`).
- **IF** a proposed `Row 25` non-CM proof relies on $R(P)=36h(P)^4$ or $\beta_*=1/4$ or smooth DGH on $\mathcal A^{\mathrm{univ}}/X^6$ **THEN** reject immediately (`L147, L161, L162`).
- **IF** a proposed `Row 19` unification holds verbatim over $\mathbb F_q[t]$ **THEN** reject immediately ($\mathbb F_q$ constant-field kill).

```yaml
completion_record:
  proved: "[theorem | kernel_verified | universal] Row 20 ERH Lean 4.34.1 compiled (17f07df). [theorem | independent_audit | class] Audited baseline across Walls 1-3: Row 18 all-rank curved descent & 18=>15, Tier-1 paper bridges for Rows 31 & 27, OA-08 deg-17 (credit 136902082560, eta=1/384), W21-D06 ordinary central-pole exclusion, 41959 25/25 under ERH, triple-certified QM regulator 9m^4<=R<=36m^4 & theta 1/2, unconditional D_5 g<=7, BMY(2) with x^6+x+2, all-CM TorsionCM + Guo, W21-D03 2/g Hodge bigness."
  open_assumptions: "Tier-1 Lean 4.34.1 compilation of Rows 31 & 27 in progress; Row 05 Q3 displays (4)-(8) under Fable Referee #3 audit; Tier-2 CONDITIONAL-PREPRINT lemmas (Rows 22/23 5 V/W lemmas, Closer #3 R2 16 W/VJ/AC lemmas, Gao-Gu §7, Brox C1) carry zero Gate C credit."
  hunches: "Track 1 3-wall synthesis: (1) ATG §§9 & 15 Witt-jet / small-relation engine directly into Row 18 nonsplit circuits & Row 02 T_4->T_3; (2) degree-16 even-power Euler continuation & 3-direction mixed orbit differences breaking theta=chi_3-chi_3' on Rows 04/10; (3) compact QM X^6 orbit-minimum single-point gap m(P) + Gao-Gu / Turcas level-30 / Osborne G3 / PAIR cubic D^{1/4} on Wall 3."
  refuted: "Consolidated hard kills across Walls 1-3: BS-11 label switching, L4-R10 Tower-3 shortcuts, ADC Thm A over F_q[t], split X,Y,X+Y,Z (B46 abc), binary Witt transport, linear/static-square Artin sweeps (theta=chi_3-chi_3' & C_30), universal R=36h^4 & theta 1/4, X^6 ambient DGH, toroidal Ample H & smooth ball-quotient equality, D02 as Row 05 STOP, global-field-uniform ErdosSzemeredi (F_q[t]), and 8-prime Sidon collision."
  do_not_redo: "IF a drop only bumps local numerical floors (FourTerm deg 36+, Skolem fixed-order, solvable <648, D_5 moments) THEN drop under hard freeze. IF a deduction uses Tier-2 unformalized LaTeX lemmas THEN assign zero Gate C credit. IF an Artin route passes theta=chi_3-chi_3' or an ES route holds over F_q[t] THEN reject immediately."
  gate_c_delta: "0/6 (live rollup at locked 1/6 kernel-compiled anchors / 3/41 Tier-1 paper-closed files; Gate D 0/6)"
  research_leverage: "HIGH — unifies 211 five-bin claims, 4 post-19Z mining sweeps, and all Wave-20/21 tri-family verdicts into one live Track-1 3-wall frontier document."
  audit_needed: "Keep refreshed on each Track-1-gated 6h watchlist sweep and 4-hourly tri-family reassessment; verify Fable Referee #3 Row 05 verdict and AWS Lean Row 31/27 receipts upon arrival."
  next_attack: "Complete Track 1 (Carbon + Astra + Fable) primary dissection of staged atg_main.tex §§9 & 15 + adc_main.tex + erh_main.tex against Walls 1-3; land Row 31 & Row 27 Lean 4.34.1 kernel builds."
  deliverables_sha256:
    report: "attacks/wave-20/FIVE_BIN_FRONTIER.md (living frontier rollup, updated on each 6h/4h cycle)"
    verifier: "history/external-mining-20261212/five-bin/check/retrieval.py (211-claim baseline verifier)"
    inbox: "attacks/wave-20/ACTIVE_ERRATA.md (canonical refutation override register)"
```
