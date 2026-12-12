# FINAL REPORT — Persistent Discovery Lab, Twin B (Fable 5.2 max, Frontier-Aware)

12 December 2026. Start `HEAD` `84a18fd`; `HEAD` at the Phase-3 novelty check `28f9bbd` (other agents committed during the run). Archive `attacks/wave-15r/statements_only.tar`: 346,624 bytes, SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 0. Verdict

**No universal anchor is closed (0/6).** This run is an Axis-2 result: one carrier object with proved theorems, exact checks, one model-separation table, and sharp residual obligations.

The carrier is the **cusp polar lattice**: relations among Fourier coefficients of weight-two cusp forms on `X_0(N)` are integral polar parts of modular functions (T1). Its three main results are:

1. **A frame inequality in the frontier's own window at prime level (T6).** For `N` prime and every `h ∈ S_2(Γ_0(N))`, `c_0‖h‖² ≤ Σ_{n≤M} |a_n(h)|² e^{-2√3πn/N}/(4πn) ≤ 3‖h‖²` with `c_0 ≥ 0.298` for `M = max(2B, 4D)`. It gives `D_f(M) ≥ (4π/3)^{1/2} c_0 ‖f‖` at the literal window, a factor of order `N^{1/2}` beyond the bound in the record.
2. **The all-cusps tiling identity (T9).** For every squarefree `N`, the window "`n ≤ κQ` at the cusp of width `Q`" (polar divisor `⌊κ·j^*∞⌋`, `κψ(N)` functionals, the frontier's window length at `κ = 1/3`) is a frame with constants `[1 − 3e^{-2π(√3−1)κ}, 3]` independent of `N`. The one-cusp window has no such bound at composite level: its lower frame constant is at most `3(1 − a_1(P_1)e^{-8πp/(√3N)})` for any prime factor `p` of `N` (D-6), which is `≤ 0.0059` at `N = 53,130` and `≤ 0.085` at `N = 2534`. In an exact experiment at the eight levels without old forms, ternary universal frames and ternary targeted functionals with response `m_f` persist in the all-cusps window.
3. **A separation table in positive characteristic (S-4).** Over global function fields the zero-location statement holds while the literal transports of the abc, field-counting, three-sets and Dedekind/Artin statements fail, each through the Frobenius endomorphism of `G_a`.

Two items I derived blind were reached independently by another lane in reports committed during the run: the targeted sandwich (T5) and the eigenform case of T9. Section 1 marks them.

**Evidence tags.** `[P]` proved in `LAB_NOTEBOOK.md` with the argument written out. `[C]` computed by a script in `scripts/` (exact unless marked numeric). `[R]` recalled literature, not source-checked in this run. `[H]` heuristic. `[F]` frozen frontier.

## 1. List B — proved or verified

Notation: `N` squarefree, `g = D = dim S_2(Γ_0(N))`, `ψ(N) = N∏(1+1/p)`, `B = ⌊ψ(N)/6⌋`, `M = max(2B, 4D)`, `K = ⌈√M/2⌉`, `T` the Hecke order, `Λ_full(M)` the lattice of integer relations among `a_1..a_M` on `S_2`, `m_f` the modular degree, `D_f(M)` the `ℓ¹` distance from `(a_n(f))_{n≤M}` to the real span of the complement, `‖·‖` the Petersson norm for the measure `dx dy`.

| id | statement | evidence | receipt | novelty against the allowed record |
|---|---|---|---|---|
| T1 | `Σ u_n a_n(h) = 0` for all `h` iff a function in `L(M·∞)` has polar part `Σ u_n q^{-n}`. Hence: pivot columns = Weierstrass gaps at `∞`; non-pivots form a numerical semigroup with least element at least the gonality; `Z^M/Λ_full(M) ≅ T` for `M ≥ B`, with `T_n` the class of `q^{-n}` in `H^1(X_0(N), O)` | `[P]`; surjectivity onto `T` is Sturm `[R]`, checked `[C]` | `s01`: pivots are `{1..g}` and the semigroup axiom holds at all 67 squarefree levels `11 ≤ N < 120` | not found |
| T2 | Hecke dilation `(H_p u)_k = [p∣k]u_{k/p} + p·u_{pk}` (`p ∤ N`) and height-preserving dilation `(V_p u)_{pk} = u_k` (`p ∣ N`) map relation lattices to relation lattices; `Λ_full ∩ {support in pZ} = V_p Λ_full(⌊M/p⌋)` for `p ∣ N` | `[P]` | `s01`: 822 dilated relations exact | not found |
| T3 | The polar part of an eta quotient with poles only at `∞` is a relation with leading coefficient 1. For a prime `p ≡ 1 (mod 12)` the first relation sits in window `g+1` and is the reversed coefficient vector of `∏(1−q^k)²` | `[P]`; divisor bound for `η(12τ)²` `[R]` | `s01`, `s02`: 28,153 eta quotients, every polar part satisfies `C·u = 0` exactly; with dilations they have full rank `M − g` at 20 levels, including all nine with `ω(N) = 3`; `Z`-index 1 at `N = 14, 15, 21, 30, 42, 66`; least spanning height 6 to 931, never within the cap | not found |
| T4 | `det Λ_full(M)² = det(C C^t)` for a `Z`-basis `C` of `S_2(Z)`; the unknown covolume `v` of the frontier's determinant refinement satisfies `v² = ∣disc T∣` at prime level; corank-one identity `det Λ_full = det Λ_C · d_2/r_f` | `[P]` | `s03`: exact at all 67 levels and for all 73 rational newforms | identification with `disc T` and the corank-one identity not found |
| T5 | `m_f/D_f ≤ K_target ≤ m_f/D_f + μ_∞(Λ_full(M))`, with the coefficient-rounding bound for `μ_∞` | `[P]` | `s03`: consistent with the certified `K_target = 1` for all 73 | **already in the record**: Wave 20 round 3, §3, inequality (11). Independent rederivation |
| Lemma A | For `Y > 1/(2N)` at most 3 translates of a point lie above height `Y` in the cusp `∞` (every `N`) | `[P]` | `s04`: maximum 3 on 4,000 random points | the level-one case is in Wave 20 round 2, §4.2 |
| Lemma B | For `H > 1/N`: the Petersson mass of a cusp form above height `H` is at most `e^{-4π(H−1/N)}` times its squared norm (every `N`) | `[P]` (proof chain corrected in the notebook) | — | not found |
| T6, T6' | `N` prime: `c_0‖h‖² ≤ Σ_{n≤M} ∣a_n(h)∣² e^{-2√3πn/N}/(4πn) ≤ 3‖h‖²`, `c_0 = 1 − e^{-4π(√3/2−1/N)} − 3e^{-2π(√3−1)M/N}`. Every `N`: upper bound 3 for `Y > 1/(2N)`, and `∣a_n(h)∣ ≤ (12πn)^{1/2} e^{πn/N}‖h‖` | `[P]` | `s04` (numeric): ratios 1.05 to 1.16 for six eigenforms, `[1.034, 1.123]` on the full space at `N = 37`; norm anchor at `N = 11` to 9 digits | not found for arbitrary forms in the literal window |
| T7 | `log det Λ_full(M) ≤ (g/2) log(3M e^{2πM/N}/π) − h_Pet(N)` for every squarefree `N`, and `≥ (g/2) log(c_0/π) − h_Pet(N)` for prime `N`, where `h_Pet = −½ log det(4π² G_Pet(S_2(Z)))`. At prime level `h_Pet = ½ log∣disc T∣ − ½ Σ_f log(4π²‖f‖²)` | `[P]`; `h_Pet ≥ h_F(J_0(N))` with equality at prime level is `[R]` | `s04` (numeric): four levels inside the interval; `h_Pet(11) = −0.30801` | not found |
| T8 | `N` prime, `f` a rational newform: weighted collective sine `≥ (c_0/3)^{1/2} ≥ 0.31`; `D_f(M) ≥ (4π/3)^{1/2} c_0 ‖f‖` at the literal window; real targeted cost `m_f/D_f ≤ (3.07/c_0)(m_f/vol Λ_E)^{1/2}` (Manin constant 1 `[R]`) | `[P]` | `s07`: sine between 0.6157 and 1 for all 73; prime levels `≥ 0.9983` | the qualitative statement is in Wave 20 round 2, §6.2–6.3 and round 3 (2). New: the literal-window bound, stronger by a factor `≍ N^{1/2}` than §6.3 |
| Lemma D, T9 | `N` squarefree, any `h`, `θ > 0`: `Σ_{Q∣N} Σ_n ∣a_n(h∣W_Q)∣² e^{-4πnθ/Q}/(4πn) = ∫_{X_0(N)} m_θ ∣h∣² dx dy`, `m_θ` the level-one multiplicity. Hence `c(κ)‖h‖² ≤ Σ_{Q∣N} Σ_{n≤κQ} ∣a_n(h∣W_Q)∣² e^{-2√3πn/Q}/(4πn) ≤ 3‖h‖²`, `c(κ) = 1 − 3e^{-2π(√3−1)κ}`; relation lattice = polar parts of `H^0(O(⌊κ·j^*∞⌋))`; collective sine `≥ (c(κ)/3)^{1/2}` for a newform against all other forms at every squarefree level | `[P]`; Atkin–Lehner facts `[R]` | `s08` (numeric): Lemma D to `1.5·10^{-12}`; all-cusps ratios 1.091 to 1.168 at 10 levels; one-cusp window down to 0.439 | the eigenform case with the same constants is in Wave 20 round 2, §4.2. New: arbitrary forms through all-cusps coefficients, the exact identity, constants free of `τ(N)`, the divisor `⌊κ·j^*∞⌋` |
| D-6 | Cusp separation: `(Q_1 ht_{Q_1})(Q_2 ht_{Q_2}) ≤ (lcm(Q_1,Q_2)/N)²`. For composite squarefree `N`, a prime factor `p` and `h = P_1∣W_p` (`P_1` the first Poincaré series): `Σ_n ∣a_n(h)∣² e^{-2√3πn/N}/(4πn) ≤ 3(1 − a_1(P_1)e^{-8πp/(√3N)})‖h‖²`. So the one-cusp window has lower frame constant `O(p/N)` | `[P]`; `a_1(P_1) ≥ 1 − 4π²ζ(3/2)²d(N)N^{-3/2}` is the weight-two Petersson formula with Weil's bound `[R]` | `s10`: separation attained (maximal ratio 1.000000 on 400 points); bounds 0.00586 (`N = 53,130`), 0.0843 (`N = 2534`), arithmetic only | not found; Wave 20 round 2, §6.3 notes only that intermediate cusp widths obstruct its argument |
| D-3 | At `N = 14, 15, 21, 26, 35, 39, 65, 91` the all-cusps index window of cardinality `M` (indices up to 2730) generates `T`, has a relation lattice generated by vectors of height 1, and carries height-1 targeted functionals of response exactly `m_f` for all 10 rational newforms | `[C]` exact | `s09` | new experiment |
| S-4 | In the class of global function fields, with archive constants independent of `p`: zero location holds `[R]`; the literal transports of the statements below fail, each by a Frobenius witness | `[P]` given Weil, Artin–Schreier theory, conductor–discriminant `[R]` | `s05`: `t^q+(1−t)^q = 1`; 353,808 separable triples with 0 Mason–Stothers violations; Artin–Schreier class counts 15, 40, 31; three-sets witness for `p ≤ 13` | witnesses classical; the table against the four engines not found |
| S-6 | The frontier's formal chain decoy has pivot set `{1} ∪ {d primes}`; its non-pivots are not a semigroup and start at 2; its weighted collective sine is `2.0·10^{-3}`, `1.5·10^{-4}`, `2.7·10^{-6}` for `d = 4, 7, 12` | `[C]`, `[P]` via T1 | `s06`, `s07` | a different contradiction (valence formula) is in Wave 20 round 2, §6.1 |

**Archive bindings.** These are the statements each item bears on. No implication to them is claimed.

| item | archive file and lines |
|---|---|
| T1–T9, D-3 (through the frontier's chain Targeted SF ⇒ degree bound) | `AbcInequalityRationals.lean` L17 `NaturalInequalityAt`, L40 `AbcInequality`, L46–49 `Statement` |
| S-4, height engine | `AbcInequalityFields.lean` L45–47 `SharpInequalityAt` |
| S-4, spectral engine | `ExtendedRiemannHypothesis.lean` L8–12; `DedekindConjecture.lean` L10–13 `Quotient`; `ArtinHolomorphy.lean` L42–51 `ArtinConjecture` |
| S-4, stack counting | `ClassGroupsAndFields.lean` L53–54 `UnramifiedOutsideWith`, L56–57 `DiscriminantMultiplicityWith` |
| S-4, additive incidence | `ErdosSzemeredi.lean` L43–46 `SumProductWith`, L52 `ThreeSets` |

**Script receipts** (all exit 0; command `uv run --offline --with sympy python3 -B <script>` from `scripts/`). The first ten were run in one consolidated final pass; `s10` was written and run after that pass, and nothing else changed afterwards.

| script | content | digest line |
|---|---|---|
| `ms_engine.py` | Manin-symbol engine and self-test | `self-test: PASS` |
| `s01_cusp_dictionary.py` | gaps, semigroup, eta relations, dilations | `DIGEST s01 a76f96df4e75b2e7` |
| `s02_eta_frames.py` | eta spanning heights and indices | `DIGEST s02 e0666a1b07c58d1f` |
| `s03_covolume_pivots.py` | covolumes, discriminants, corank-one identity, LLL and rounding bounds | `DIGEST s03 e7d5a11afa54827b` |
| `s04_archimedean_sturm.py` | T6, T7, Lemmas A and C (floating point) | `DIGEST s04 8518aef7b133549f` |
| `s05_function_field_separation.py` | separation witnesses | `DIGEST s05 0709b5f8f609af36` |
| `s06_decoy_semigroup.py` | chain decoy against T1 (synthetic) | `DIGEST s06 6cf197448e50f68a` |
| `s07_collective_angle.py` | collective sines, decoy sines, benchmark arithmetic | `DIGEST s07 6e0869bd9026dfaf` |
| `s08_all_cusps_frame.py` | Lemma D, T9 (floating point) | `DIGEST s08 ca980ec7ecbc1b4e` |
| `s09_all_cusps_integral.py` | integral frames in the all-cusps window | `DIGEST s09 59209a89017b7fbb` |
| `s10_one_cusp_degeneration.py` | cusp separation inequality; one-cusp bound at the benchmark levels (arithmetic) | `DIGEST s10 baa825e60b25e84c` |

## 2. List A — open gaps

### 2.1 Residual proof obligations

| id | exact statement | what is known |
|---|---|---|
| R-9.1 | For squarefree `N` and `κ = 1/3`: the operators `T_n W_Q` (`Q ∣ N`, `n ≤ κQ`) generate the order `Z[T_n, W_Q]`, and the lattice of integral polar parts of `H^0(X_0(N), O(⌊κ·j^*∞⌋))` is generated by vectors of height 1; targeted form: integers `∣u∣ ≤ K` with `Σ u^{(Q)}_n T_n W_Q = q·e_f`, `q ≠ 0` | verified at the 8 levels `< 120` without old forms (D-3). With old forms it needs `W_Q` on `S_2(Z)` and the lattice of forms integral at every cusp. Any such identity lies in `End(J_0(N))`, so it forces `m_f ∣ q` |
| R-2.1 | `μ_∞(Λ_full(M)) ≤ M^{o(1)}` in weight two for `M = max(2B, 4D)` (sup-norm covering radius of the universal relation lattice) | by T5 this is the whole integral content of the targeted tier. Weight-two data: `K_target = 1` in every window tested; rounding bound `≈ M/3`. The record shows large covering radii in weight 16, so a proof must use weight two. Open in the record too |
| R-1.1 | For `ω(N) ≥ 3`, polar parts of eta quotients with poles only at `∞` span `Λ_full(M) ⊗ Q` in the window `M = max(2B, 4D)` | true at all nine such levels `< 120`; would give an explicit universal frame at `N = 53,130` |
| R-D2 | Order of `D_f(M)` at the literal window: prime level, is `D_f(2B) ≽ N^{3/2}`? | `(4π/3)^{1/2} c_0 ‖f‖ ≤ D_f ≤ ‖a_f‖_1`; the record has the sharp order only for `M ≥ N^{3/2+o(1)}` |
| R-9.3 | Does the one-cusp window `[1, ψ(N)/3]` have lower frame constant `≥ N^{-A}` at composite squarefree level? | upper bound `O(p/N)` proved (D-6); T9 locates the missing mass: heights `≥ √3/(2Q)` in the cusps of width `1 < Q < N` |
| R-9.2 | Least `κ_*` with an `N`-uniform lower frame constant | `1/12 ≤ κ_* ≤ 0.2389` |
| R-3.2 | Source-check the two recalled inputs of T7 with explicit error terms | see 2.2 |
| R-1.2 | The cusp `∞` of `X_0(N)` is not a Weierstrass point for every squarefree `N` | true at all 67 levels tested, including `N = 105` |
| R-4.1 | The transported `ThreeSets` over `F_p(t)` for one fixed `p` | not refuted by the witness; expected true |
| R-5.1 | Weight-one analogue of T1 for Voronoï polar data and the conductor-41959 packet | not attempted |
| R-6.1 | A formal Hecke family with pivot set `{1..d}`, Ramanujan bounds, a frame inequality with constants `[c_0, 3]` and exponential targeted cost | excluded for the real cost by T8; open for the integral cost (this is R-2.1 for formal families) |

### 2.2 Recalled inputs, not source-checked

Sturm's bound; Atkin–Lehner theory at squarefree level (`f∣W_Q = μ(Q)a_Q(f) f`, `a_p = −ε_p`); `r_f = m_f` at squarefree level (Agashe–Ribet–Stein); Manin constant 1 for the optimal curve (used only in the reformulation with `vol Λ_E`); Deligne's bound; the `q`-expansion principle for regular differentials and Mazur's equality at prime level; Ullmo's formula (rederived here as an identity, T7); the asymptotic `h_F(J_0(N)) = (g/3) log N + o(g log N)` (Jorgenson–Kramer), which as recalled assumes `2, 3 ∤ N` and has no explicit error term here; Ogg's criterion; Weil's theorem; Mason–Stothers; Artin–Schreier conductor formulas; the weight-two Petersson formula for `a_1(P_1)` and Weil's bound for Kloosterman sums (D-6).

### 2.3 Statements that are not proved

- The improved bulk rank `M − (4/3)d − o(d)` and the figure "Siegel deficit `≤ 1.06 g`" at `N = 53,130` depend on the recalled asymptotic, outside its stated hypothesis for that level. They are illustrations.
- The composite-level heuristic "window mass `≈ 500/q²` times squared norm" (S-3) is `[H]`.
- The searches in `s03` (unimodular Hecke pivot sets) and `s09` (ternary generation, targeted functionals) are heuristic searches. Positive findings are exact certificates; "not found" is not a proof of absence.
- `s04` and `s08` are floating-point computations with stated tolerances.
- The novelty column rests on keyword searches of the allowed record, with the lines displayed through the standing filter. It is not a proof of absence.

## 3. Hostile anti-circularity audit against the six universal anchors

| anchor | does anything here close it? | where circularity would enter |
|---|---|---|
| `ANCHOR-ABC` | No | T5 and T8 show that Targeted SF at height `K` is the inequality `m_f ≤ K·D_f` up to the covering radius. A proof of Targeted SF therefore contains a degree bound; it cannot be an independent route to abc. The bound `m_f/D_f ≤ (3.07/c_0)(m_f/vol Λ_E)^{1/2}` has `m_f` on both sides and bounds nothing by itself |
| `ANCHOR-AXD` (`OBL-Z5-AXD`) | No | same as above; T9 and D-3 change the window, not the size of `m_f` |
| `ANCHOR-ERH` | No | S-4 transports the statement to function fields, where it is Weil's theorem; nothing is proved for number fields |
| `ANCHOR-ARTIN` | No | H-4 fails the Euler-tail negative control by construction (price at least the cut-off). D-5 presupposes the weight-one form |
| `ANCHOR-DED` | No | the literal transport fails for constant extensions (S-4); no number-field statement follows |
| `ANCHOR-GEOM` | No | T7 expresses a covolume through `h_F(J_0(N))`; the height is an input, not an output |

Checks made against my own results:

- *Definition test.* T1 predicts constraints that are not Hecke identities (semigroup, gonality) and they separate the decoy. T6 and T9 produce constants of level one, a threshold `κ > 0.2389` and the window size `ψ(N)/3`, none of which is put into the definitions. T9 predicted that ternary integral frames survive in a window never tested; D-3 confirmed it. T4 and T7 identify a quantity the frontier left as "`v ≥ 1`".
- *Negative control.* H-2 and H-4 were dropped because every finite datum they use is shared by the Euler-tail decoy. The carrier itself makes no claim about analytic continuation, so the control does not apply to it; this is also why it cannot reach the Artin and Dedekind anchors.
- *Assumed inputs.* No `[P]` item assumes an anchor. `r_f = m_f` and Manin constant 1 enter only the reformulations in terms of `m_f` and `vol Λ_E`.
- *Proof audit.* Seven corrections were found and appended to the notebook (one wrong intermediate inequality in Lemma B, one constant rounded the wrong way, the direction and scope of the Néron-lattice statement, the exact meaning of "carried by `μ_∞`", and three wordings). No theorem statement changed except the constant `2.05 → (4π/3)^{1/2}`.

## 4. Benchmarks (modified kill-test pact)

- **Benchmark 1 (Frey).** `N = 53,130` and `N = 2534` are squarefree: T9 holds there with constants `[0.352, 3]` at `κ = 1/3`, and the collective sine of each benchmark newform against all other forms is `≥ 0.343` in the all-cusps norm. In the one-cusp window the lower frame constant is `≤ 0.0059` and `≤ 0.085` at these two levels (D-6, `s10`). Parameter arithmetic only was run (`s07`, `s10`): index 165,888, genus 13,793, `B = 27,648`, `M = 55,296`, `K = 118`; `⌈m_f/‖a‖_1⌉ = 528 > K` reproduced from the frozen numbers; `N = 2534`: index 4,368, genus 361, `M = 1,456`, `K = 20`. No modular-form matrix was formed at any level `≥ 120`. The wild control `N = 3360` is not squarefree, and Lemma D fails for it as stated. Still needed: the degree bound in the form `m_f ≤ K·D_f`, R-2.1, and the benchmark coefficients in the all-cusps window.
- **Benchmark 2 (conductor 41959).** Not reached. Needed: R-5.1.
- **Benchmark 3 (local curves).** Not reached. Nothing in the carrier concerns them.

## 5. Guardrails

Outputs are confined to this directory; scratch output went to a scratch volume outside the repository. No read, grep or listing of the Twin A directory or of `attacks/wave-20/web_ui_*`. Modular-form matrices only at `N < 120` (the engine refuses other levels); `N = 53,130`, `2534` appear only in integer arithmetic; Lemma D was checked on geometry alone. No `lean`, `lake`, `leanchecker`. No commit, push or shell delete. Wiki, ledger and report lines were displayed only through the filter dropping lines that match `h1\b|sealed|holdout|showdown`; nothing matching was displayed.
