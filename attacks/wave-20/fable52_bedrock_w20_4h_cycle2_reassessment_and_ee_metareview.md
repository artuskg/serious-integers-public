# Cycle 2 reassessment · Fable 5.2 (Bedrock `max`) · board, W21-D13..D24 vet, steering audit, `.ee/` review

**Pin.** `cf19f9da05f7fb702980a83439315fafda72c129`, cut `2026-12-12T19:33:13Z` → `23:36Z`, plus the three untracked reports named in the brief (quant smasher R2, Closer 2 R3, dream seat), read as leads. Family recommendation only: nothing is promoted, steered or edited here.

**State after the pin** (working tree, `2026-12-13T00:07Z`). Errata rows L170–L172 and log lines 59–63 arrived while I worked. L170 (a separate Fable referee seat) triple-certifies Rows 22 and 23 under the wider V/W pin; L172 is the custody hold that waits on this review. Gate C: `1/6` anchors kernel-verified; paper-closed files `3/41` at the pin and `5/41` in the working-tree ledger. Gate D: `0/6`, `0/41`. This review adds `0` to both.

**Independence.** My nine grades were written to scratch at `00:03Z`, before I opened Astra's Cycle 2 review (`23:57Z`). The board and the vet were drafted before it and finished after it; every agreement with Astra below is marked.

## 0. Verdict

1. **Board.** Three changes: Rows 22 and 23 leave the open board; Row 05 becomes the first audit; Row 18 stays the hub, but its first move changes from a direct determinant to a relative reduction.
2. **Forced dissent.** The draft's first priority, D13, cannot succeed unconditionally as written. Its first case contains the polynomial abc inequality that block B46 derives from Row 18 in rank two (Section 1.1), and that case is a direct sum, not a nonsplit circuit.
3. **D13–D24.** Two targets are mis-posed (D13 first case, D14 binary case), three need a named oracle or a new kill (D17, D19, D22), two should be merged or split (D20, D23), five can go out as drafted (D15, D16, D18 trimmed, D21, D24).
4. **Steering.** `RED`. `S3`, `S4`, `S5`, `S9` are out of target and `S6` fails by its letter. The outcomes were good; the process cannot be measured from its own log, which has no `ack` row and four key schemas.
5. **Protocol.** One merged `v1.1` diff: Astra's Step 0 hunk with a one-phrase amendment, a pace rule that keeps persistent seats boundary-only, log-before-send, and a stall glance at landings.
6. **`.ee/`.** Adopt Astra's read-path candidate with two amendments (keep store items under a stale banner; identifier atoms). The write path and the custody check need a durable fix at Cycle 3, with operator approval.
7. **Custody co-review (L172).** Roster: clean, I concur. Store: I concur with the fail-closed hold and with zero disclosure. The failing check rejects any imported session whose file has since been rotated, so the hold will recur by construction until that is fixed (Section C.4).

## A. Block 1 · Core board (15 lines)

1. `[theorem | kernel_verified | universal]` Row 20 (`ANCHOR-ERH`, `17f07df`) is the only kernel-verified anchor. Paper-closed: 20, 27, 31 at the pin; 22 and 23 after L170, under the wider V/W pin. Open under Gate C: `36/41`.
2. **Δ1 (verified event).** Rows 22 and 23 leave the open board. What closed them is one imported non-linear inequality (`EffectiveABC.log_radical_bound`) plus priced Witt-jet bookkeeping. It is the first closure by a mechanism other than a direct import of the statement, and it removed no indispensable input (I agree with Astra's dissent on that point).
3. **Δ2 (Astra and Fable agree).** Row 05 moves to first audit. The quant smasher R2 proposal is the only pending whole-file claim, and it rests on one unchecked inequality, its display (4), on one flattened model. A pass gives `6/41`; a fail is cheap to find (targets T3).
4. **Δ3 (mine, contested).** Row 18 stays the most connected input (`18 → 15, 23, 31, 32`). Its first move should be a relative theorem from the rank-two oracle, and the first frame that does not reduce to it. A direct determinant on the draft's first circuit is an attack on polynomial abc, the conclusion of block B46 (Section 1.1).
5. **No change** for Row 25. `22860f2` replaces the refuted identity `R = 36h⁴` of `c7dc195` by `9m⁴ ≤ R ≤ 36m⁴`, which I re-derived by hand. The regulator clause is not a separate target: Programm-A §1.1 already derives it from a point gap and a sublevel bound by Minkowski's second theorem. Section 1.3 adds only the isotypic case at the printed constant, where the first clause of `OverGround` gives the other two (unchecked).
6. **No change** for Rows 04 and 10. On cyclic groups Dedekind's two clauses are orders 1 and 2 of a hierarchy of mixed differences; Artin-type effectivity needs every order up to `ω(n)`, and no order follows from the lower ones (Section 1.4). This confirms and extends Astra's cyclic calibration.
7. **`c7dc195` against `22860f2`.** The four-axis list survives as coordinates, not as a theorem. Its regulator identity and its "necessary axiom" reading are refuted. Its five obstructions to Bridge A stand and are already in D23's kill list.
8. **`d67ac96`, `cf19f9d` and the three untracked reports** are single-family and unchecked except where Seats 10 and 13 certified earlier pins. Highest fan-out among the unchecked: the Row 05 display (4), `QM_PUSH`, the `PAIR` bound `t₃ ≪ |Δ|^{1/4}`, simple positivity through order 11, all-field `g = 1` Lang–Silverman.
9. **Picture, one sentence.** Every file asks that a signed (virtual) integral object be effective at the price printed in its statement (`log|disc|`, the log-radical, `Σ log Nv`), uniformly in rank. The draft's own hunch already names rank-uniform effectivity and the signed order; the printed price is the addition.
10. **Five shadows.** A.1: a signed sum of local log-norms of one primitive exterior vector. H.1: signed variation of an integrally marked filtration. V/W: the Witt-jet obstruction to dividing a marked lift. EV0 on fixed-curve powers: a point outside one cut, the power chosen before the cut. Relative Higgs: `3c₂ − c₁²` on every stratum of one model. Artin and Dedekind: the virtual character `Σ n_χ χ` of zero orders.
11. **Common law.** Linear data never certifies effectivity; each closure so far pays through one non-linear global identification (the radical bound in 22 and 23, a quadratic form in 25 and 05, even-power continuation in 04 and 10). One witness per strand: the trace determinant 36 is constant on a unit orbit while the height moves; `θ = χ₃ − χ₃′` passes every linear sweep; pair laws admit non-modules once `ω(n) ≥ 3`; Row 18 on the first circuit is AM–GM plus abc.
12. **Forced dissent.** D13 should not be dispatched as the first priority in its present form (Sections 1.1 and B).
13. **Premises at risk.** Table A.1. The three with most consumers: the wider V/W grant, display (4) of the Row 05 proposal, and the unchecked dream-seat lemmas DS-C, DS-RD, DS-RM that D18 builds on.
14. **What would refute this picture.** One closure of a whole file from linear data alone (traces, determinants of trace forms, pair laws, sweeps linear in the character) without an imported or proved non-linear inequality.
15. **Next twelve seats.** Targets T1–T12 in A.2, strictly pure mathematics.

### A.1 Premises at risk

Tags: all rows `[implication | unchecked | class]` unless stated. "Consumers" are files or draft targets that would build on the premise.

| Premise (source) | Consumers | Smallest decisive test |
|---|---|---|
| Wider V/W pin: five pinned lemmas beyond the comparator signatures (L163, L170) | 22, 23; next 21, 32, D14 | A written grant ruling. Without it the count is `3/41`. |
| Row 05 display (4), `k ≤ L·b + 3Σ sᵢaᵢ²dᵢ/rᵢ` (quant smasher R2 §2.1, a sketch) | 05, 24, D23, bounded-degree abc | One flattened model with divisorial inertia, same flag for the pushed Higgs bundle; equality case on a fibred ball quotient. |
| `9m⁴ ≤ R ≤ 36m⁴` (`22860f2` §1.16) | D18, Programm-A, Row 25 on `X⁶` | Done on paper here for displays (16)–(18); a script on one explicit point is still missing. |
| Dream-seat lemmas DS-C, DS-RD, DS-RM, DS-Phi (mine, unchecked) | D18, Closer 3 R2 | Second-family audit of the archimedean constants on one elliptic curve. |
| Theta bigness threshold `1/2`, all-field `g = 1` and product Lang–Silverman (`d67ac96`) | 25, 35, D18 | Freeze the pre-target count; check both label-error ranks before copying. |
| `QM_PUSH`, `PAIR` (`t₃ ≪ D^{1/4}` for discriminant size `D`, `M₄(D) ≪ 2^{20ω}D^{5/12}`), FourTerm `N ≥ 9`, simple positivity through order 11 (Closer 2 R3) | 09, 21, 25, 32, D15, D20, D22, D24 | Break order 11 first: the instance in B, row D22, already needs four dominant roots at order 10. |
| ERH solvable Dedekind below order 648, `A₅` exponent `79/80`, mixed Zilber–Pink `dim ≤ 3` (`cf19f9d`) | 04, 10, 09, 40, 41, D19, D20 | Primitive and central descent; degree-16 even-power continuation. |
| Sections 1.1–1.4 of this report (mine, unchecked) | Δ3, D13, D14, D18, D19 | One hostile reader per section; each proof is under ten lines. |

### A.2 Twelve pure-mathematics targets

1. **T1 · Relative circuit theorem.** From the rank-two statement (Row 15 or the radical bound) derive Row 18 on every frame system that is a rank-two circuit plus coloops, with a constant ledger against `singleBound`. Then name the first frame it does not reach; my candidate is `X, Y, Z, X+Y+Z`, the four-term unit equation. If the earlier D08 flag reduction, which I did not see, covers split frames, start at the second half.
2. **T2 · One rank-four instance.** Forms `X₁, X₂, X₃, X₄` and `X₁+X₂+2X₃+2X₄` at the complex place of `ℚ(i)`, with the primes above 5 and 13: an explicit `n₀` beyond which `abs(2Re(aⁿ) + 4Re(bⁿ)) ≥ q^{n/2}` for `a = 39+52i`, `b = 25+60i`, `1 < q < 4225`.
3. **T3 · Row 05 audit.** Displays (4)–(8) on one flattened model with divisorial inertia; then the equality test: on a fibred ball quotient the inequality must hold with equality.
4. **T4 · Row 25 interface at the printed constant.** Programm-A §1.1 derives all three statements from a point gap, a torsion count and a sublevel bound, with its own constant. Audit the literal form: with the printed `B`, the regulator clause follows from the sublevel clause and the point gap of `HeightGap` by Minkowski's second theorem, and on isotypic `A` from the first clause alone (Section 1.3).
5. **T5 · Single-point gap on the discriminant-six quaternionic family.** `m ≥ H·(η/(2[F:ℚ]))^C` at the orbit minimum `m`; the regulator then costs nothing (`4m⁴ ≤ R ≤ 36m⁴`).
6. **T6 · Hierarchy beyond cyclic groups.** For each group of order below 60, compute the cone cut out by Dedekind's two clauses on subgroup profiles and its gap to the cone of genuine modules.
7. **T7 · A non-linear input for `A₅`.** Degree-16 even-power continuation, tested against the virtual character `θ = χ₃ − χ₃′`, which must fail every valid argument.
8. **T8 · Bridge B.** A uniform bound for cyclic isogenies whose kernel field is abelian over a field with a real place; then the Weil-restriction form for fields without one.
9. **T9 · Witt transport in three variables.** Does almost-`E`-th-power structure put the point on a curve of degree at most `L` whose height is `L⁹` times below Siegel's lemma? Test `α = 2(1+√2)^N`, `β = 3`.
10. **T10 · Diagonal septics.** Classify curves of genus at most one on `Σ cᵢxᵢ⁷ = 0`; the Row 21 inequality at `N = 7` forces every one of them into the pair-sum locus.
11. **T11 · Cubic two-torsion.** `#Cl(R)[2] ≪ D_R^{1/4}`, as an audit and extension of the `PAIR` notes.
12. **T12 · Discriminant coefficient.** From rational abc, either reach relative abc with coefficient `1 + 1/(n+1)` on `δ_F` or prove that every transfer through a finite map multiplies it.

## B. Block 1 addendum · vet of W21-D13..D24

Read: all 311 lines of `attacks/wave-21/w21_step2_12x6pro_puremath_blueprint_draft.md`. Each printed bound that I compared with the archive matches it (D13, D15, D18, D19, D23 `rho` and `tau`, D24). The problems are conceptual, and half of the portfolio shares one of them: six targets (D13, D15, D16, D17, D20, D22) restate open problems at explicit constants (height bounds of abc type, the Skolem problem, a record class-group exponent), and only some of them say which trusted import is granted. Every question should open with one line, "oracle granted" or "no oracle".

| Target | Verdict | Finding | Change before dispatch |
|---|---|---|---|
| D13 Row 18, first circuit | **Reformulate** | The first case `X, Y, X+Y, Z` is a rank-two circuit plus a coloop, so it is split. Unconditionally it gives `ab ≤ (e·rad(ab(a+b)))^B` for coprime `a, b > e^{1024}` (Section 1.1), which no known method reaches; in rank two this is block B46. | Grant the rank-two oracle and ask for T1; move the first attack to `X, Y, Z, X+Y+Z`. New kill: an unconditional construction must fail on `x = (a, b, ab)`. |
| D14 Witt transport | **Fix** | Binary case: every form vanishing at `(a₁, a₂)` is a multiple of `a₂X₁ − a₁X₂`, so its log house is at least `H/(7u²)`, far above `4cH`. The answer is "no" for every admissible point (Section 1.2). Ternary case is well posed; Siegel's lemma alone gives about `2H/L`. | Drop `m = 2` or restate it in the three marks. State the Siegel baseline and require that the proof use `Iᵢ^E` dividing `(aᵢ)`. |
| D15 FourTerm, `N = 7` | Keep | Matches `HeightLe 29`. At `N = 7` the inequality forces every curve of genus at most one on a diagonal septic into the pair-sum locus; I know no proof of that. Overlaps the unchecked `N ≥ 9` claim (L167). | Add that classification as a named premise and as a kill; assign the `N ≥ 9` audit to the same seat. |
| D16 Shafarevich plane model | Keep | A bound linear in `Σ log Nv` is Szpiro-strength in genus `g`. The question already asks for the coefficient under an assumed moduli estimate, which is the right relative form. | Oracle header (18, 05). Not vetted beyond its statement. |
| D17 relative abc | **Reformulate** | With rational abc granted, the only unknown is the coefficient of `δ_F`. Transfers through a finite map multiply that coefficient by the degree of the map (from memory, unchecked). | Name the oracle; add the kill "any map of degree above one"; see T12. |
| D18 quaternionic family | Keep, trim | Kill verified (`(2+j)(2−j) = 1`, images sum to `4Q`). `9m⁴ ≤ R ≤ 36m⁴` re-derived; `4m⁴ ≤ R` is free by Hermite. The regulator clause needs no deliverable: it follows from a point gap and a sublevel bound (Programm-A §1.1), and on isotypic `A` from the single-point clause (Section 1.3). | Make the single-point gap at the orbit minimum the only deliverable. State that endomorphisms are defined over `k`, which is what preserves the collision hypothesis under unit translation. The rank-one rational case stays outside. |
| D19 signed Euler derivative | **Add kill** | Calibration values are right (`C(−1,4) = C(4,4) = 1`, `C(−1,5) = −1`, `C(4,5) = 0`). Orientation already sits in `j = 1`; `j = 5` only makes the window insensitive to orders 0–4. The sweep bracket is linear in `χ`, so `θ = χ₃ − χ₃′` (degree 0, indicator 0, values `±√5` on 5-cycles) satisfies every granted hypothesis and has poles. | Add: "the argument must fail for `θ`"; ask which non-linear input is used. Say what `j = 5` buys. |
| D20 class groups | **Merge** | In the hard range the quartic bound reduces to cubic `#Cl(R)[2] ≪ D^{1/4}`, below the best exponent I recall (about `0.2785`, the draft's `7/25`). The unchecked `PAIR` bounds (L167) hit the same wall. | Make the cubic case primary and run it as audit-and-extend of `PAIR` (T11). |
| D21 primes in progression | Keep | Consistent with the proved `(log₂ N)^{1.10}` (L162); the constant-field counterexample is already a kill. | None. |
| D22 Skolem 6 and 7 | **Reformulate** | The order-10 instance is `m_n = 2Re(aⁿ) + 4Re(bⁿ)`, an integer sequence with four dominant roots; the test is `abs(m_n) ≥ q^{n/2}`. That is Row 18 on a rank-four circuit at one complex place (T2), one past the three-root range of known effective bounds (from memory). Conjunct 6 is the Skolem problem. | Run it as the test instance for the general-circuit step of D13. Break L167's order-11 claim first. |
| D23 Bridge A and Row 05 | **Split** | Two different jobs: a hostile audit of displays (4)–(8), and the semiample transfer. The five obstructions and the `(1,5)`, `(5,1)` crossing are present as kills. `κ`, `δ` not compared with the archive. | Seat 1: audit plus ball-quotient equality (T3). Seat 2: transfer, only if seat 1 passes. |
| D24 Bridge B | Keep, sharpen | Chain verified: `c` central, `(1±c)E[n]` cyclic also at 2, `#T ≤ 4·#C·deg ψ ≤ 8·I_K(E)`; over `ℚ` this gives `8·163 = 1304` (L169). The kernel field is abelian over `K`. | Ask for the uniform cyclic-isogeny bound only for abelian kernel fields over a field with a real place; add the Weil-restriction variant (T8). |

**Portfolio effect.** With these changes the first priority is the Row 05 audit (D23, seat 1), then the relative circuit theorem (D13 as T1) with D22's instance as its test. D14 keeps its ternary case. Nothing is dominated outright; D20 and the `PAIR` audit are one problem and should be one seat.

## C. Block 4a · steering audit, Cycle 1 → Cycle 2

**Grade: `RED`** (rule: `S5` or `S6` failing, or three or more signals out of target). Evidence base: the log at 63 lines (SHA-256 prefix `7b33c3f250b7`), the 64 reports under `attacks/wave-20` modified since the cut, and the 49 commits `315b2b9..cf19f9d` (3 h 26 min). I cannot see coordinator messages; where a row rests on Astra's delivery receipts it says so.

Log census `[theorem | independent_audit | finite_test]`: 6 `packet`, 3 `steer_event` (11 lane-targets), 50 `ee_feedback`, 2 `review`, 1 `cycle2_start`, 1 `ee_probe`. No `ack`, `decision`, `snapshot` or `stop` row. Four different key sets.

### C.1 Scorecard

| Signal | Evidence | Frozen `00:03Z` | Final |
|---|---|---|---|
| `S1` kill latency | No `P0-KILL` row exists. Two kill epochs appear only as ACK lines in the quant smasher R2 report. The one kill I can time: `c7dc195` at 22:20:37Z, refutation landed at 22:51:31Z, correction delivered at 22:51:09Z by Astra's receipts. | AMBER | AMBER, as Astra |
| `S2` stale builds | None in errata rows L153–L171 or in the W21 draft, whose D18 kill discards both refuted claims. Stale metadata only: three reports still print `Gate C: 0/6`. A sample, not a census. | GREEN | GREEN on the sample. Astra's AMBER is the stricter reading. |
| `S3` packet yield | `0` `ack` rows. Of 6 packets, 1 `APPLIED` and 5 delivery-only: 83% unmatched against a 25% target. ACK lines in 4 of the 64 reports and in the dream seat; none in the Programm-A report. At least 4 epochs named in reports have no `packet` row. | RED | RED, as Astra |
| `S4` interruption load | Three broadcasts reach `3+4+4 = 11` lane-targets against a fleet cap of 3. Programm-A: contacts at 19:05Z, 20:39Z, 21:36Z and the regulator correction. Astra's receipts show seven, median gap 23 minutes, against a 3-hour quiet span. | RED | RED, as Astra |
| `S5` premise downgrades | The U1–U4 report carries an `APPLIED` ACK for the epoch that brought the four-axis material, and refutes its regulator identity and its "necessary axiom" reading. Per Astra's receipts a second contact called the theta threshold `1/4` proved. Whether either went out as `BUILD-ON` is not in the log. | AMBER, near-miss | RED. The sender has to show `TRY-TO-BREAK`, and cannot. I concur. |
| `S6` quarantine | Contacts to quarantined lanes: `0` on the evidence I can see. Store check at `23:59Z`: `restricted_tiering` fails on 1 of 403 session rows. | GREEN | RED by the letter of `S6`, with zero disclosure (C.4) |
| `S7` stability | No unmotivated reversal. Astra's three changes and two of mine are event-backed. Stale gate labels as in `S2`. Cycle 1 left no consumer register, so omissions cannot be certified. | AMBER | AMBER, as Astra |
| `S8` overhead and saves | Saves: Seat 10 recovered at its cutoff; three steered leads settled within an hour; the regulator identity refuted in 31 minutes. Overhead: Astra's review passed the 15-minute target; this seat ran about 80 minutes against a 60-minute cap. | AMBER | AMBER, as Astra |
| `S9` shared memory | Index 1,465 generations behind the database at `23:40Z`. My probe: 54.4 s, seven degraded flags, no pack id. A query on the newest erratum's own source id returns it in position 5. 37 of 50 feedback notes report a stale index, a gap reported twice and still open. `check_ee.py` 10/12. | RED | RED, as Astra |

### C.2 The three questions

**Did mid-turn steering save compute, or over-steer Programm-A R4?** It over-steered that seat and paid off elsewhere.

- Programm-A was contacted at least four times by the log and seven times by Astra's receipts. No contact was priced against the protocol's own bar (`max(90, 3·switch_cost)` avoidable minutes), and its report carries no ACK line.
- The `36h⁴` contact made a discovery seat spend its §1.37 on a correction that `22860f2` landed independently, 31 minutes after `c7dc195`. Two seats refuted one claim.
- The damage is nil because the recipients broke the claim. The permission map already forbids sending an unchecked claim `APPLY: NOW` into a discovery seat; the log cannot show that the rule was kept.
- The counter-example is the `20:49Z` broadcast. Its three unchecked leads went to audit lanes and were settled within about an hour: one refuted (`df33ec1`, 21:06Z), one verified (`c540669`, 21:11Z), one certified and sharpened (`bf8bec8`, 21:46Z). Unchecked material belongs in exactly one audit-capable lane.

**How did Block 2 catch Seat 10?** Through the cut itself. The roster pass that opened Cycle 2 (logged at 23:36Z as `caught_stalled`) found the seat hung for about two hours. One recovery message went out at 23:34Z; the verifier was on disk at 23:37:40Z and the report at 23:49:22Z, at the edge of its 23:49Z window. Seats 11–13 were launched later and had finished at 22:13Z, 22:24Z and about 23:06Z. A glance at the roster at any of those landings would have flagged Seat 10 some 70 to 90 minutes earlier. `v1.0` has no mid-cycle check, so the save depended on when the cut fell.

**How should `v1.1` absorb the `22:35Z` pace shift?**

1. A steer no longer buys calendar time. It only saves or wastes compute, and for a persistent seat the waste side is certain. Persistent seats become boundary-only (hunks L7 and L16).
2. The review must fit its own budget. Block 3 is budgeted at 10 minutes and the cycle at 60. Both reviews of this cycle overran, because the briefs asked for a board, a twelve-target vet, an audit, a code review and two gated files. Recommendation, no diff: a regular cut returns the board, the scorecard and at most one diff in about 60 lines; a code review of the store runs on a `RED` `S9` or every third cut; a draft vet is its own seat.
3. The costliest inefficiency of this cycle is a fleet-wide hold triggered by a rotated file (C.4). That needs a design fix, not a waiver.

### C.3 One `v1.1` diff (merged candidate, unapplied)

Generated against the pin and checked with `git apply --check --unidiff-zero`; the file goes from 94 to 95 lines (cap 250). It contains Astra's Step 0 hunk (L52) with one amendment: release on four successes "at the pinned SHA", not "at current HEAD". With a commit every four minutes and an export that ran over three hours the store is never at current HEAD, and newer kills are read live from the errata file in any case.

| Hunk | Class | Predicted effect | Review-by; revert if |
|---|---|---|---|
| L7, L16 · pace rule | Tightening after the `S4` breach and the `S5` event: immediate with Astra and Fable | Non-kill mid-turn contacts to persistent seats `0`; their median quiet span at least 3 h (Programm-A: 23 to 94 minutes) | C4; two documented unlocks in one cycle that would each have saved 90 minutes mid-turn |
| L22 · counting rule, one audit lane | `MINOR` wording | No unchecked claim reaches a discovery seat before a verdict; `S5` events `0` | C4; the audit lane delays a verified unlock by more than one round, twice |
| L52 · Step 0 (Astra's) | As Astra states | No silently skipped rebuild, no false release | C4 |
| L63 · stall glance | Block input, so `MAJOR`: needs Carbon, or holds to Cycle 3 | A stalled multi-round lane flagged within 45 minutes (Seat 10: about 118) at zero extra contacts | C5; two false recoveries |
| L78 · log-before-send | `MINOR` wording, safety basis `S3`, `S5`, `S6` | Every outbound message has a `packet` row with status and permitted use; at least 75% get an `ack` row; `S1`, `S3`, `S5`, `S6` decidable from the log alone | C4; coverage below 90% |

~~~diff
--- a/tools/LONG_RUN_STEERING_AND_4H_PROTOCOL.md
+++ b/tools/LONG_RUN_STEERING_AND_4H_PROTOCOL.md
@@ -1 +1 @@
-# Protocol v1.0 — Long-Running Session Steering, `.ee/` Memory & 4-Hourly Tri-Family Reassessment
+# Protocol v1.1 — Long-Running Session Steering, `.ee/` Memory & 4-Hourly Tri-Family Reassessment
@@ -3 +3 @@
-**Version:** `v1.0` (baseline `2026-12-12T19:38Z`, synthesized from Astra `44aa15d7` and Fable `968a2e7f`) · **Hard cap:** `<= 250` lines (one in, one out). Never overrides `GEMINI.md` or `tools/RESEARCH_GOVERNANCE.md`.
+**Version:** `v1.1` (baseline `2026-12-12T19:38Z`, synthesized from Astra `44aa15d7` and Fable `968a2e7f`) · **Hard cap:** `<= 250` lines (one in, one out). Never overrides `GEMINI.md` or `tools/RESEARCH_GOVERNANCE.md`.
@@ -7 +7 @@
-2. **Everything else waits for a boundary by default:** Use `mode: "queue"` (or `AT-NEXT-CHECKPOINT` on persistent seats) unless the quantitative waste test licenses a mid-turn `P1-UNLOCK`. **Never use `mode: "auto"` on a running long-duration seat.**
+2. **Everything else waits for a boundary by default:** Use `mode: "queue"` (or `AT-NEXT-CHECKPOINT` on persistent seats) unless the quantitative waste test licenses a mid-turn `P1-UNLOCK`. **Pace rule (operator, `2026-12-12T22:35Z`):** with no sprint deadline a steer is priced in compute only; a persistent seat is contacted mid-turn for `P0-KILL` alone, and everything else for it (operator directives, corrections and leads included) is folded into one digest at its next checkpoint unless the operator writes `NOW`. **Never use `mode: "auto"` on a running long-duration seat.**
@@ -16 +16 @@
-| `P1-UNLOCK` (audited B1 removes blocker) | `steer` (`AT-NEXT-CHECKPOINT`) only if avoidable min `>= max(90, 3*switch_cost)`; else `queue` | `steer` (`APPLY: NOW`) only if avoidable min `>= max(30, 2*switch_cost)`; else `queue` | Wait for shard boundary; new epoch dir | Fold into next unsent brief (inline all formulas) |
+| `P1-UNLOCK` (audited B1 removes blocker) | `queue` only: one digest at the next checkpoint (never `steer`) | `steer` (`APPLY: NOW`) only if avoidable min `>= max(30, 2*switch_cost)`; else `queue` | Wait for shard boundary; new epoch dir | Fold into next unsent brief (inline all formulas) |
@@ -22 +22 @@
-- **Anti-thrash caps:** At most `1` non-`P0` mid-turn steer per lane per rolling 4h, and `<= 3` non-`P0` mid-turn steers fleet-wide per 4h cycle. Hold while an earlier non-`P0` steer is unacknowledged; never chase ACKs.
+- **Anti-thrash caps:** At most `1` non-`P0` mid-turn steer per lane per rolling 4h, and `<= 3` non-`P0` mid-turn steers fleet-wide per 4h cycle. Hold while an earlier non-`P0` steer is unacknowledged; never chase ACKs. A broadcast counts once per recipient lane, and operator directives, corrections and unchecked leads count as non-`P0`. A `PROVED-FULL [unchecked]` claim goes to exactly one audit-capable lane as `TRY-TO-BREAK`; discovery seats receive it only with that lane's verdict.
@@ -52 +52 @@
-1. **Sync at Step 0 & after major landings:** Run `ROOT=$(git rev-parse --show-toplevel); python3 -B tools/export_ee.py --commit HEAD && EE_CASS_BINARY="$ROOT/tools/ee/bin/cass" ee import cass --workspace "$ROOT" --limit 50 --json && ee index rebuild --workspace "$ROOT" && python3 -B tools/check_ee.py --skip-benchmark`. No non-kill steering packet goes out while `.ee/` lags landed errata.
+1. **Step 0 and major landings.** §5 S6 HALT takes precedence. Otherwise pin HEAD once and use Quickstart §3 with that SHA. Require export success. Capture the shimmed import result separately. Once the writer has exited and custody is clear, rebuild and check even after an import timeout. Record all four outcomes in `ee_probe`. Unknown writer state or failed stage keeps non-kill traffic on hold. Release only on four successes at the pinned SHA and a passing newest-erratum probe.
@@ -63 +63 @@
-| **Block 2** | `<= 20m` | Coordinator + family checks (Astra: Lean/Web; Fable: persistent/conceptual; Carbon: exactness/obstructions) | Durable roster lines (`lane \| class \| blind \| branch \| cp_age \| action`) — zero status pings | `1` decision/lane (`NO-OP` `>= 70%`), packets sent, prior ACKs reconciled, `.ee/` sync confirmed |
+| **Block 2** | `<= 20m` | Coordinator + family checks (Astra: Lean/Web; Fable: persistent/conceptual; Carbon: exactness/obstructions) | Durable roster lines (`lane \| class \| blind \| branch \| cp_age \| action`) — zero status pings; the coordinator rereads these lines at every landing, and a multi-round lane whose `cp_age` exceeds `max(45m, 2x median round)` gets one recovery message (logged, no second nudge) | `1` decision/lane (`NO-OP` `>= 70%`), packets sent, prior ACKs reconciled, `.ee/` sync confirmed |
@@ -78 +78 @@
-- **Single append-only log:** Coordinator appends events (`snapshot`, `decision`, `packet`, `ack`, `stop`, `review`, `ee_probe`) to private `attacks/wave-20/steering_and_reassessment_log.jsonl` (zero PII/hostnames/raw thread IDs/secrets).
+- **Single append-only log:** Coordinator appends events (`snapshot`, `decision`, `packet`, `ack`, `stop`, `review`, `ee_probe`) to private `attacks/wave-20/steering_and_reassessment_log.jsonl` (zero PII/hostnames/raw thread IDs/secrets). Every row carries `ts_utc`, `event` and `cut`. **Log before send:** each outbound message to a running lane gets its `packet` row (`id`, `lane`, `class`, `mode`, `severity`, `status`, `permitted_use`, `apply`, `quarantine_checked_utc`) before it leaves, one row per recipient of a broadcast; an unlogged message is a breach counted under `S3`. The `ack` row (`applied`, `disputed`, `not_affected` or `missing`) is written when the lane's handback is read, never by asking for it.
@@ -94,0 +95 @@
+| `v1.1` | C2 `2026-12-12T23:36Z` | `S3`/`S4`/`S5`/`S9`, pace shift | Persistent seats boundary-only; unchecked claims to one audit lane; log-before-send with `ack` rows; stall glance at landings; post-import rebuild recorded separately. | Non-kill mid-turn contacts to persistent seats `0`; `S3` computable from the log alone; stalls flagged within `45m`; no silently skipped rebuild. | C4 |
~~~

### C.4 Custody co-review (errata L172)

1. **Roster: clean, I concur.** Independent evidence: no file in the clean-room lab directory of the contacted thread changed after `2026-12-12T03:33:36Z`, seventeen hours before the `20:34Z` contact, and no quarantined lane is among the logged targets. One gap: the `20:39Z` broadcast lists that thread as a target with no quarantine check on record. The log-before-send hunk makes that field mandatory.
2. **Store: I concur with the hold on `.ee/` sync and with "zero disclosure".** `blind_isolation`, `cass_isolation` and `scrubber` passed at `23:59Z`. The failure is one of 403 session rows whose source file is missing.
3. **It will recur.** `tools/ee/cass_scope.py:190–191` returns `missing_file` before any content scan, and `tools/check_ee.py:306–313` counts every such row as rejected. Any imported session whose file is later rotated therefore fails `restricted_tiering`, and `S6` halts the fleet. Nothing leaks in that event; the row has become unverifiable.
4. **Recommendation.** Keep the letter of §5 now: do not waive the row, trust cached metadata or edit the live database. The fastest compliant recovery is to restore the rotated file at its recorded path, if the rotation kept it, and re-run the check. For Cycle 3, with operator approval because it touches a protected check: record a content hash and the eligibility verdict at import, and report a missing source with a matching record under an unchanged policy hash as verified at import. A custody alarm that fires on routine rotation will be discounted on the day it matters.

## D. Block 4b · `EE Feedback` harvest and one `.ee/` package

**Harvest** `[theorem | independent_audit | finite_test]`. All 50 `ee_feedback` rows of the log: 1 before the cut and 49 since; Astra 29, Carbon 13, Fable 7, Opus 1. I classified them with regular expressions of my own, so the counts are approximate.

| What helped | Notes | What was missing or noisy | Notes |
|---|---|---|---|
| Live errata (Section 0 of the pack) | 43 | Stale index or snapshot | 37 |
| A lead or report from the store | 21 | Latency or budget | 36 |
| A wiki block | 5 | A recent report was missed | 35 |
| | | Wants exact IDs, theorem or file names | 20 |
| | | Older ranked above newer | 13 |
| | | Unrelated noise | 9 |
| | | Empty or truncated pack | 5 |
| | | Wants `trusted_imports/` indexed | 3 |
| | | Scrubber false positive | 1 |

Quoted latencies (23 distinct values) run from 13.1 s to 72.0 s, median about 37 s, with six timeouts. Thirty notes mention `--speed instant`, which the quickstart does not document.

**Diagnosis.**

1. **Write path, the main cause.** The index trails the database whenever a writer runs. Astra reports an export that wrote from 19:17Z to 22:27Z. At `23:40Z` I measured the index 1,465 generations behind (read-only `ee index status`), which fits Astra's finding that the `&&` chain skipped the rebuild after an import timeout. The rebuild took 15.9 s for 17,404 documents at `23:59Z`. The staleness that 37 notes report was a sixteen-second step that did not run.
2. **Read path.** `load_live_errata` scores by substring count and puts the four newest rows after up to four older matches. Identifiers are lost in tokenisation: `L4-R9-INDEX` becomes `index`, `Row 18` becomes `row`, and `(A5)`, `k<=9`, `X^6`, `g=2` give no token at all.
3. **My probe** (the one query I ran): `research_context.py "QM regulator 9m^4 <= R <= 36m^4 refuting universal 36h^4"` at default speed took 54.4 s and returned seven degraded flags and no pack id. The queried erratum (L161) came first, followed by seven unrelated rows, three by word overlap and the four fixed newest: about 12 KB of an 18.7 KB answer. The store did return two leads from the U1–U4 report, exported at `3538233`. The one session item was coordinator status chatter.

**Offline replay** `[theorem | independent_audit | finite_test]`: 17 probes over the live errata file (163 rows), scoring the row selection only.

| Selector | Top row correct | Relevant rows shown | Mean Section 0 size | Newest erratum, queried by its source id |
|---|---|---|---|---|
| Pinned code | 15/17 | 37 | 9,580 chars | position 5 |
| Astra's candidate | 17/17 | 37 | 9,591 chars | position 1 |
| Astra's candidate with amendment A2 | 17/17 | 44 | 9,324 chars | position 1 |

**The package: adopt Astra's read-path candidate with two amendments.** I concur with its bounded budget, the `--speed live` mode, exact IDs above word overlap and best-first ordering. The replay confirms that it fixes the head-of-section failure.

- **A1 · Keep store items when the index is stale.** The candidate drops every store item on `search_index_stale`. A stale index lacks the newest landings, but what it holds is still a valid lead, and Section 0 already overrides superseded items. In my probe both useful leads came from a stale index. Of the 34 notes that report staleness under a narrower pattern, at least 11 credit a store item, and nothing else, as the help (up to 32 on a looser reading). Empty the store sections only on a deadline or a missing pack. On a stale flag print one first line instead: `INDEX STALE: store items may predate the newest landings; Section 0 overrides them`.
- **A2 · Identifier atoms and a newest floor of two.** Normalise `Row 18` to `row18`; keep `(A5)`, `k<=9`, `g=2`, `x^6` as identifiers; keep the two newest rows instead of four. In the replay this shows 44 relevant rows instead of 37 at a slightly smaller size.

~~~python
def ids(s):                                   # replaces ids() inside relevance() of the candidate
    s = re.sub(r"\brows?\s+(\d{1,2})\b", r"row\1", s.lower())
    out = set(re.findall(r"\b(?:[a-z][a-z0-9]*(?:[-_.][a-z0-9]+)+|[a-z]+\d{2,})\b", s))
    out |= {re.sub(r"\s", "", m) for m in re.findall(r"[a-z]\w*\s?(?:<=|>=|=|\^)\s?\d+", s)}
    out |= set(re.findall(r"\([a-z]\d{1,2}\+?\)", s))
    return out
# and: load_live_errata(task, max_rows=8, recent_floor=2)
~~~

- **Quickstart, three lines.** Document `--speed instant`; advise one topic per query; advise quoting the source id of an errata row or the Lean name.

**Predicted effect and review.** By Cycle 4 the newest-erratum probe passes on every sync, the median quoted latency is at most 20 s, and notes reporting "older ranked above newer" fall from 13 to at most 3. Revert A1 if a superseded store item is consumed once. Revert A2 if any of the five healthy retrieval cases of `check_ee.py` changes.

**Not in this package (Cycle 3 candidates).** (i) `export_ee.py` refreshes the index every 500 stored records, so that a long catch-up never leaves it more than minutes behind; writer safety has to be checked first. (ii) The custody record of C.4. (iii) Supersession links from an errata row to the store items it corrects, which the `23:38Z` note asks for; the `corrections` test currently fails on `history_keeps_old`.

## 1. LOAD-BEARING PROVED

Sections 1.1–1.4 are my own derivations of this seat. They are complete on paper and no second reader has seen them; each carries the tag `unchecked`. Section 1.3 overlaps Programm-A §1.1, which I found only in my final sweep; it now says what remains its own.

### 1.1 Row 18 on the draft's first circuit contains abc with a fixed exponent `[implication | unchecked | universal]`

**Statement.** Assume `exists_hyperplane_of_singleBound` (`EffectiveSubspace.lean:61–68`) for `K = ℚ`, `r = 3`, `R = 4`, `n = 1`. Then all coprime integers `a, b > e^{1024}` satisfy `ab ≤ (e·rad(ab(a+b)))^B`, with `B = singleBound 3 4 1 1 = 2^(128^79 · 2^13 · 3^7)`.

**Proof.** Take the forms `X, Y, X+Y, Z`, the point `x = (a, b, ab)`, `c = a+b`, and `T` the set of primes dividing `abc`. Frames: `(X, Y, Z)` at the real place and at primes dividing `ab`; `(X+Y, Y, Z)` at primes dividing `c`. Each is a basis. Since `gcd(a, b) = 1`, the sup norm of `x` is 1 at every prime and `ab` at the real place, so the height of `x` is `log(ab)`. The left side is

`(a·b·ab)/(ab)³ · ∏_{p∣a} |a|_p² · ∏_{p∣b} |b|_p² · ∏_{p∣c} |c|_p = 1/((ab)³·c)`.

Hypothesis `hle` asks for at most `(ab)^{−7/2}`, that is `a + b ≥ √(ab)`, which holds. The four forms have height 0 and the discriminant term vanishes, so `hlt` reads `B·(1 + log rad(abc)) < log(ab)`. If it held, there would be an integer vector `y ≠ 0` with entries of absolute value at most `e^{1024}` (`4³·4² = 1024`) and `y₁a + y₂b + y₃ab = 0`. Reducing modulo `a` gives `a ∣ y₂`, hence `y₂ = 0`; modulo `b` gives `y₁ = 0`; then `y₃ = 0`, a contradiction. So `hlt` fails, which is the claim. ∎

**Remarks.** (i) Prior work: in rank two over `ℚ` this is block B46 of the wiki, kernel-verified with `S₀ = singleBound 2 3 1 0` (`attacks/lean_direct/DirectArrow_Subspace_PolyAbc.lean:717–723`). The implication from Row 18 to polynomial abc is therefore not new; this section adds that the draft's first case in rank three still carries it. The rank-two computation also gives `h(a:b) ≤ B′·(1 + log|disc K| + Σ_{v∈T} log Nv)` for all `T`-units `a, b, a+b` of any number field, uniformly in `T` (unchecked). (ii) The `Z`-leg is a coloop: for every `x = (a, b, z)` with `z ≠ 0` its factors multiply to at least `H(x)^{−1}`, so the draft's first case is the rank-two problem with inflated norms. (iii) The unconditional bounds I know are exponential in a power of the radical (from memory). The closure map's edge `18 → 23` is consistent with this section.

### 1.2 The binary case of D14 has no solution `[theorem | unchecked | class]`

**Statement.** In the binary case of D14 (`m = 2`), for every point `a = (a₁, a₂)` meeting the draft's hypotheses, no nonzero homogeneous `P ∈ O_K[X₁, X₂]` of degree at most `L` vanishes at `a` with log coefficient house at most `4cH`. I read the question as asking for a polynomial in the variables of `a`.

**Proof.** Such a `P` is a multiple of `a₂X₁ − a₁X₂`. By Gelfond's inequality its projective coefficient height is at least `h(a₁:a₂) − L·log 4`, and for integral coefficients the log house bounds that height from above. The hypotheses give `ℓ(F(a)) ≥ H/(4u)` for a form `F` of degree at most `u` and negligible house, hence `Σ_σ log max(|σa₁|, |σa₂|) ≥ dH/(5u²)`; the common ideal factor of `a₁, a₂` has `ℓ ≤ u^{−50}H + 2u^{−6}H`. So `h(a₁:a₂) ≥ H/(6u²)` and the log house of `P` is at least `H/(7u²)`, while `4cH ≤ 4H/L^{10}`. ∎

**Remark.** For three variables Siegel's lemma gives a relation of log house about `2H/L`; the draft's target is smaller by a factor of order `L⁹`, so the whole content of the ternary case is the `E`-th power divisibility.

### 1.3 On isotypic `A`, `OverGround` is its first clause `[implication | unchecked | class]`

**Statement.** Let `A` be isotypic over `K` (isogenous over `K` to a power of a `K`-simple abelian variety) with `dim A ≠ 0`. If the first clause of `OverGround` (`LangSilvermanConjecture.lean:370–372`) holds for an embedding `c`, then so do the second and the third. `Over A ·` is monotone in its bound: `DegreeBelow` is an inequality `… ≤ H` whose witness does not depend on `H` (lines 249–252, 284–286, 367–368).

**Proof.** (a) Every non-torsion `Q ∈ A(K)` satisfies `Generates {Q}`: the Zariski closure of `End_K(A)·Q` is an algebraic subgroup whose identity component is a nonzero abelian subvariety stable under `End_K(A)`, and on an isotypic `A` the only such subvariety is `A`. So the first clause gives `Over A (B·ĥ(Q))`, in particular `1 ≤ B·ĥ(Q)`, for every non-torsion `Q`. (b) Third clause. For `r = 0` the hypothesis `Generates ∅` fails, because the rational torsion is finite. Let `r ≥ 1`, let `P₁, …, P_r` be independent with span `Λ`, and let `m` be the minimum of `ĥ` on `Λ∖0`, attained at `Q`. The matrix in `reg` (line 333) is the Gram matrix of the bilinear form whose quadratic form is `ĥ`. `reg P` is the Gram determinant of `Λ`, so `reg P ≥ (m/γ_r)^r` by the definition of Hermite's constant, and `γ_r ≤ max(1, 2r/π) ≤ r` by Minkowski's convex body theorem. Hence `(B·r)^r·reg P ≥ (B·m)^r ≥ B·m ≥ 1`, and monotonicity turns `Over A (B·m)` into `Over A ((B·r)^r·reg P)`. (c) Second clause. A generating set `{P : ĥ(P) ≤ t}` contains a non-torsion `Q`, because the rational torsion is finite and stable under endomorphisms; `Over A (B·ĥ(Q))` then gives `Over A (B·t)`. ∎

**Prior work, found in the final sweep.** Programm-A §1.1 (its lines 26–40, tagged `independent_audit`) derives the regulator clause in general: vectors realising the successive minima of a generating list still generate, and Minkowski's second theorem gives `r^r·reg P ≥ ∏λ_j²`. In archive terms, with the printed `B`, the third clause follows from the second clause and the point gap of `HeightGap`, on every `A`. Step (b) is therefore a re-derivation, and the regulator clause has no content of its own anywhere. What this section adds is the isotypic case: a single non-torsion point generates, so the first clause supplies both the gap and the sublevel bound. **Remarks.** The printed factor `(B·r)^r` is exactly what the inequality consumes. On the quaternionic orbit lattice `γ₄ = √2` gives `4m⁴ ≤ R` with no unit computation; Programm-A (125) has the constant `π⁴/36`.

### 1.4 The two Dedekind clauses are orders 1 and 2 of a strict hierarchy `[theorem | unchecked | class]`

**Statement.** Let `m` be a function on the divisors `a` of `n`, read as indices of subgroups of `C_n`. (a) `m` is the fixed-dimension profile of a complex representation exactly when `v = μ * m ≥ 0`, and `v(d)` is the mixed first difference of `m` over the primes dividing `d`. (b) Monotonicity is order 1 and the pair law `m(lcm) + m(gcd) ≥ m(a) + m(b)` is order 2, so the two laws suffice exactly when `ω(n) ≤ 2`. This is Astra's cyclic calibration; I re-derived both directions and confirm it. (c) Extension; the case `k = 3` is Astra's example: for every `k ≥ 3` and distinct primes `p₁, …, p_k` dividing `n`, the profile `m(a) = g(#{i : pᵢ ∣ a})` with `g = (0, …, 0, 1, k−1)` has every mixed difference of order at most `k−1` nonnegative at every point, and the order-`k` difference at `p₁⋯p_k` equal to `−1`. No order follows from the lower ones.

**Proof of (c).** For `0 ≤ i ≤ k` one has `g(i) = C(i, k−1) − C(i, k)`, hence `Δ^j g(i) = C(i, k−1−j) − C(i, k−j)`. For `j ≤ k−1` and `i + j ≤ k` this is `0`, `1` or `k−j−1 ≥ 0`; for `j = k` it is `−1`. A mixed difference over `j` of the primes, at a divisor divisible by `s` of them, equals `Δ^j g(s−j)`; differences along other primes or along `pᵢ²` vanish. ∎ A scratch script confirms `k = 3, …, 8`.

**Dictionary.** With `m(H)` the order of `ζ` of the fixed field of `H` at one point, `Quotient` is order 1 and `Compositum` is order 2 (`DedekindConjecture.lean:10–20`). Effectivity of the virtual character `Σ n_χ χ` is all orders. On abelian groups Artin's conjecture is a theorem, so this measures the logical strength of the two clauses and is not an open case.

### 1.5 Checks that agree with landed or drafted claims

- `[theorem | independent_audit | instance]` `22860f2` §1.16, displays (16)–(18): the four units `(1 ± (i+j) ± k)/2` lie in the order, have reduced norm `−1` and are fixed by the involution; `(i+j)² = 2`, `k² = 3`, and the two anticommute; the height ratios give `2|x| + 3|y| ≤ 1`, hence `9m⁴ ≤ R`; AM–GM gives `R ≤ 36m⁴`. A paper check of that subsection only.
- `[counterexample | independent_audit | instance]` D18 kill: `(2+j)(2−j) = 1` and the two images sum to `4Q`, so the parallelogram law excludes a universal `R = 36h⁴`.
- `[theorem | independent_audit | class]` D24 chain: `c` central, `(1±c)E[n]` cyclic also at the prime 2, `C = H₊ ∩ H₋ ⊂ E[2]`, `2T ⊂ H₊ + H₋`, the composite isogeny cyclic when the kernels meet trivially; hence `#T ≤ 4·#C·deg ψ ≤ 8·I_K(E)`.
- `[theorem | independent_audit | finite_test]` Statement comparisons with the unmodified archive: D13 against `EffectiveSubspace.lean:50–68`; D15 against `FourTermEquation.lean:22–27`; D18 against `LangSilvermanConjecture.lean:353–372`; D19 against the Artin and Dedekind files; D23 `rho` and `tau` against `BogomolovMiyaokaYau.lean`; D24 against `TorsionConjecture.lean`.
- `[theorem | independent_audit | finite_test]` Operational measurements in C and D: the log census, the ACK scan, the replay table, the index lag, the file times of the clean-room lab directory, and `git apply --check` on the diff of C.3.

## 2. CONDITIONAL / PARTIAL / NUMERIC

- **Premises at risk** are in table A.1.
- **Conditional on a reading.** Section 1.2 assumes the D14 polynomial lives in the variables of `a`.
- **From memory, not looked up.** Unconditional abc bounds are exponential in a power of the radical. Effective lower bounds for recurrence sequences stop at three dominant roots. Positivity of simple sequences is decidable through order 9. The best exponent for two-torsion in cubic and quartic class groups is about `0.2785`. Uniform cyclic-isogeny bounds beyond `ℚ` need GRH. These recollections carry only the words "open" and "no known method" in B.
- **Finite tests of my own design.** The replay uses 17 probes and answer sets that I chose. The feedback classes are regular-expression counts. Feedback coverage is about 80% of handbacks by a file count, at the threshold.
- **Grades resting on evidence I cannot see.** The seven contacts in `S4`, the timing in `S1` and the content of the two contacts in `S5` come from Astra's delivery receipts.
- **The picture of board lines 9–11** is a reading of the cycle's results, tagged `[conjecture | unchecked | class]`.

## 3. HUNCHES & UNEXPLORED BRIDGES

All `[conjecture | unchecked | class]`.

1. **Effectivity as definiteness.** On each strand the missing inequality says that one quadratic form is definite on primitive classes with a gap uniform in rank. The regulator clause is the one place where uniformity in rank is free (Minkowski).
2. **Orbit regulators in general.** `4m⁴ ≤ R ≤ D²·m⁴` for the maximal order of reduced discriminant `D`; the lower bound is general, the upper one is known for `D = 6`.
3. **Orbit regulators as hyperbolic geometry.** On the discriminant-six family `R/m⁴ = 36/cosh⁴ d`, where `d` is the distance, on the upper half-plane modulo the unit group, from the point fixed by the polarization (CM by `ℚ(√−6)`) to the point of the height form of `P`. The Dirichlet domain is four `(2,4,6)` triangles: the ratio is 36 at its centre and 16 and 9 at its vertices (CM by `ℚ(i)` and `ℚ(√−3)`), which explains both ends of `9m⁴ ≤ R ≤ 36m⁴`. Checked by hand: the area `π/3` and the two distances `arcosh √2` and `arcosh(3/2)/2`.
4. **A Dedekind cone for every group.** For non-abelian groups the gap between the cone of the two clauses and the cone of modules is a linear-programming computation for orders below 60. I expect `A₅` to show it already at order 2.
5. **Ball quotients as the equality case** of the Row 05 display (4): a correct all-strata inequality must be sharp there.
6. **The four-term unit equation** is the first frame where Row 18 says more than the radical bound.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

- No landed claim is refuted by this review.
- **Two draft questions get a negative answer.** D13's first case is not reachable unconditionally short of abc with a fixed exponent, and it is split (Section 1.1). D14's binary case has no solution (Section 1.2).
- **My own corrections during the seat.** (i) My frozen `S6` grade was GREEN; the store check logged at `23:59Z` makes it RED by the letter. (ii) Before the rebuild was timed I planned to propose fewer index rebuilds per sync. At 15.9 s per rebuild the problem is a rebuild that did not run, and I withdrew the idea. (iii) Two of my first fourteen ranking probes had empty answer sets; I replaced them before taking the numbers in D. (iv) I first assigned D22's instance to a rank-three circuit; it is rank four. (v) My final sweep found that Programm-A §1.1 already derives the regulator clause in general. My earlier novelty search had missed it, because that report writes `reg(P)` and I searched for the word. I cut Section 1.3 back to the isotypic case and rewrote board line 5, target T4 and hunch 3. (vi) The same sweep found block B46. Section 1.1 now cites it, and the dissent is stated against that block.
- **One hunk of Astra's candidate that I do not support:** dropping all store items on a stale flag (D, amendment A1).

## 5. DO-NOT-REDO & KILL CRITERIA

- Do not dispatch D13 as an unconditional construction. Kill for any such proof on a rank-three frame: specialise it to `x = (a, b, ab)` over `ℚ`.
- Do not ask for a binary relation in D14.
- Do not make the regulator clause a deliverable of a Row 25 question (Programm-A §1.1), and do not spend an audit on the lower half of `9m⁴ ≤ R` where `4m⁴` is enough.
- Do not accept a sweep argument for Rows 04 and 10 before it has been run on `θ = χ₃ − χ₃′`, and do not use the two Dedekind clauses as a proxy for effectivity once three primes divide the group order.
- Do not send unchecked claims mid-turn to persistent seats. One audit lane, then the verdict.
- Do not empty the store sections of a pack on a stale flag, do not waive a missing session file, and do not run the full `check_ee.py` inside a cut: its idempotence test runs the exporter twice.
- **Kill criteria for this report.** Section 1.1 dies on an arithmetic slip in the one-line product. Section 1.3 dies if a non-torsion point of an isotypic `A` fails `Generates`. Change Δ3 is withdrawn if 1.1 fails. The `v1.1` hunks and the `.ee/` amendments carry their own revert conditions.

## 6. Provenance and disclosures

- **Read in full:** the protocol; the log (63 lines); `GEMINI.md` Rules 1–9; the EE quickstart, `research_context.py`, `export_ee.py`, `check_ee.py` and `cass_scope.py:120–228`; the W21 draft; errata rows L153–L172; Astra's Cycle 2 review (after the freeze); the archive files `EffectiveSubspace`, `TorsionConjecture`, `ArtinHolomorphy`, `DedekindConjecture`, `FourTermEquation`, `ErdosSzemeredi`, and the cited ranges of `LangSilvermanConjecture` and `BogomolovMiyaokaYau`; wiki block B46 and its Lean statement.
- **Read in part:** the U1–U4 report (header, outline, §1.16); quant smasher R2 (outline, §2.1); Closer 2 R3 (outline and excerpts of lines 996–1321); my dream seat (outline, lines 1–30); the Programm-A report (header, §1.1, §1.8 lines 540–562, §1.37 lines 2532–2575, §1.57, and its section headings); the Seat 10 report (lines 1–12).
- **Not read:** the Closer 3 R2, Paid 3 and Paid 4 reports (their errata rows only); `HeightConjecture.lean`; `κ` and `δ` in the Row 05 file.
- **Commands.** One `research_context.py` query, the one the brief permits. Read-only `ee index status`. `git apply --check` on the candidate diff. No `export_ee.py`, no `check_ee.py`, no Lean build. No tracked file was modified and nothing was deleted. The scratch scripts live outside the repository and stay there.
- **Guarded reading.** I read repository text through a line filter that withholds lines matching the standing list of protected words. Five withheld lines (protocol L20 and L54, log lines 12 and 62, errata L172) were shown under a narrower guard after I had counted which word matched. One clause of `GEMINI.md` Rule 8 and a few lines of the EE scope files stayed withheld.
- **One retrieval item** returned by my probe named a file inside a directory that this seat must not open. Nothing in the two excluded directories was opened or read.
- **Independence.** Grades frozen at `00:03Z`; Astra's review opened afterwards. The rank changes, the dissent and Sections 1.1 and 1.2 are mine. Section 1.3 was written before I read Programm-A §1.1, which contains its regulator step. Section 1.4 (c) extends a claim of Astra's that I had read first.
- **Time.** `2026-12-12T23:35Z` to `2026-12-13T00:57Z`, about 80 minutes: over the cap, for the reasons in C.2.
- **Seal.** The `report` digest below is the SHA-256 of this file with that one slot set to 64 zeros. The `inbox` digest is the plain SHA-256 of the entry.

### EE Feedback

- **Helped:** Section 0 put the queried erratum (L161) first, and the store already held two leads from the U1–U4 report, exported at `3538233`.
- **Missing or noisy:** 54.4 s at default speed with seven degraded flags and no pack id; seven of the eight errata rows were unrelated; the one session item was status chatter; the index was 1,465 generations behind the database.

```yaml
completion_record:
  proved: "[implication | unchecked | universal] Row 18 at (r,R,n,K)=(3,4,1,Q) implies ab <= (e*rad(ab(a+b)))^B for coprime a,b > e^1024 (rank two is wiki block B46). [theorem | unchecked | class] The binary case of D14 has no solution. [implication | unchecked | class] On isotypic A the second and third clauses of OverGround follow from the first (the regulator step is already in Programm-A 1.1). [theorem | unchecked | class] The mixed-difference hierarchy on cyclic groups is strict at every order, and Astra's cyclic criterion is confirmed. Paper re-derivations of 9m^4 <= R <= 36m^4 and of the D24 chain."
  open_assumptions: "My reading of the D14 question; the literature recollections listed in Section 2; delivery receipts that only the coordinator can see; the wider V/W grant."
  hunches: "Effectivity as definiteness of one quadratic form with a rank-uniform gap; 4m^4 <= R <= D^2*m^4 for maximal orders; R/m^4 = 36/cosh^4(d) on the discriminant-six family; the four-term unit equation as the first frame beyond the radical bound; a Dedekind cone computable for groups of order below 60."
  refuted: "none new"
  do_not_redo: "Do not dispatch D13 unconditionally or D14 in two variables. Do not steer unchecked claims mid-turn into persistent seats. Do not empty store items on a stale index flag. Do not waive a missing session file."
  gate_c_delta: "0/6 and 0/41 from this review. Gate C stands at 1/6 kernel anchors, with 3/41 paper-closed files at the pin and 5/41 in the working-tree ledger after errata L170. Gate D 0/6 and 0/41."
  research_leverage: "MEDIUM — two mis-posed targets found before dispatch, a reordered first priority, one merged protocol diff and one retrieval package; the mathematics is four short unchecked derivations."
  audit_needed: "Second-family check of Sections 1.1 to 1.4, each under ten lines. Carbon or operator ruling on hunk L63 and on the custody record. Astra concurrence on amendments A1 and A2 and on the pinned-SHA wording."
  next_attack: "Hostile audit of the Row 05 display (4) on one flattened model with the ball-quotient equality test; then the relative circuit theorem T1."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_bedrock_w20_4h_cycle2_reassessment_and_ee_metareview.md 8e104322cbff6f12538bfbfeb1cdadbeb66ca561528802cc15d82012afcf2c79"
    verifier: "none; no standalone verifier was requested, and the scratch checks are listed in Section 6"
    inbox: "wiki/inbox/20261213-070500_fable52-w20_4h-cycle2-reassessment-ee_c2f1.md 2cefd04795df7b57aef23f23c4a3a1210d249b813edd9ec0127799fe1eef6529"
```
