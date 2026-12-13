# Long-Run Steering and the 4-Hourly Tri-Family Reassessment — Fable 5.2 design memo

**Role.** Conceptual, cognitive-ergonomic and structural half of the design; Astra's parallel memo is expected to supply the quantitative calibration. Input for synthesis into `tools/LONG_RUN_STEERING_AND_4H_PROTOCOL.md`. Process memo: no mathematical claims, `Gate C: 0/6`.
**Evidence base (read-only).** Read in full: `GEMINI.md`, `tools/RESEARCH_GOVERNANCE.md`, `tools/MODEL_USAGE_GUIDE.md`, `tools/LANE_COMPLETION_SCHEMA.md`. Read in part: `tools/land_result.py`, `tools/spec_integrity_checklist.md` §5, `attacks/wave-20/ACTIVE_ERRATA.md`, checkpoints and notebooks of the persistent labs, `tools/ee/WORKER_QUICKSTART.md`, `tools/ee/README.md`, the send and queue tool schemas. Not opened: any `web_ui_prompts/` or the private response archive directory. One read-only `tools/research_context.py` probe query was run; no sync and no `ee` write. Astra's memo was read only after this design was complete; two clauses were added afterwards (the idle-thread note in the §2 channels, the timing clause in the ops form) and the seams are listed in 6.2. Every number below is a provisional default.

## 0. The protocol in three lines (also the fallback core `CORE` of §5)

1. **A verified kill with a self-checkable witness is pushed now to every active consumer** (a lane whose current branch rests on the claim).
2. **Everything else waits for the lane's next boundary, by default in a revocable queue.** The default decision per lane per cycle is `NO-OP`.
3. **Blind seats get silence:** content-free operational packets only.

**Model.** A long-running lane holds *durable state* (checkpoints, receipts, notebook), *working state* (the live derivation in context: expensive, partly not yet written down) and *commitment state* (the premises and branch it relies on, pinned at round start). A steer writes to commitment state from outside and is paid for in working state. Because inputs are pinned, an update to `ACTIVE_ERRATA.md` is invisible to a running lane until it next reads the ledger or queries `.ee/`; in between, the packet is the only path. A *boundary* is a point where working state is already on disk: a checkpoint or round end (classes i–ii), a job end (iii), a turn end or rollover (iv).

**Design principles.**
- **P1 Steer on dependency, never on novelty.** No packet unless the sender can quote the lane's own line that consumes the claim. "Eligible" for steering means non-blind and dependency-matched.
- **P2 Errors are asymmetric.** Under-steering wastes bounded, local lane-hours. Over-steering and contagion are correlated across lanes, reach the canon and cannot be unsent. Bias to `NO-OP` for everything except kills.
- **P3 Kills certify by witness, unlocks by audit.** A refutation ships with a minimal counterexample the receiver re-checks in minutes; a new lemma is load-bearing only after cross-family audit.
- **P4 Steer premises and scope, never method.** Method advice is a hunch: it goes, labelled, to the Coach or the next brief.
- **P5 Broadcast verified negatives, address verified positives, withhold hunches.** The errata ledger is the only push broadcast; `.ee/` is pull, tiered and queried on dependency.
- **P6 Prefer revocable actions.** Queue (editable, cancellable, promotable) before steer (irrevocable) before restart (destructive).
- **P7 Observe without disturbing.** The fleet audit reads disk and queue state. A status ping is a steer that carries no information.
- **P8 A pivot is a dispatch.** Changing a lane's objective is a new high-leverage prompt and passes the pre-dispatch cross-family gate; `KEEP` and `ABORT` never need it.

## 1. What breaks: failure modes of steering long-running sessions

| # | Failure | Mechanism | Tell (observable) | Guard |
|---|---|---|---|---|
| F1 | Context thrash (over-steer) | Each injected message forces a re-plan; the newest text dominates attention; the unwritten part of a derivation is dropped | Notebook opens a new topic without closing the last decision; rounds shorten; restatement outgrows new lemmas | ≤ 1 packet per lane per cycle; one claim per packet |
| F2 | Premature abandonment, lame duck | Coordinator text reads as a command even when phrased as FYI: a five-hour estimate is dropped unparked, and a pivot announced early stops investment in the current target | Abandoned branch with no parking note; output thins before the boundary | No mid-turn FYI; `PARK FIRST`; `DO-NOT-DISTURB` list; pivots are queued, never announced early |
| F3 | Homogenization | One broadcast pulls every lane onto the same lemma; errors correlate; no unexposed auditor remains | Several lanes return the same lemma or the same slip | Address, never broadcast; an audit session gets statement and artifacts, never the originator's confidence or other verdicts |
| F4 | Goal drift by accumulation | Small nudges replace the gated launch objective with one nobody approved | Checkpoint "next" no longer matches the launch brief | Packets restrict, kill or unlock inside the launch objective; changing it is a pivot (P8) |
| F5 | Tunnel vision on a killed premise (under-steer) | Pinned inputs hide the erratum; the lane builds on it for hours, then patches instead of abandoning (sunk cost) | Deliverable cites a claim whose errata row predates its round start; an unaudited "repaired variant" | Push kills within 30 min; state the exact scope and the weakest surviving variant; ACK lists dependent results |
| F6 | Duplicate solving, stale target | A lane spends hours on what is closed or deprioritized elsewhere | Two lanes land the same result | Prune at the boundary; keep a near-finished, structurally different proof as an untold independent replication |
| F7 | Hunch contagion | A relayed hunch borrows the coordinator's authority; tags erode with each paraphrase | A `BUILD-ON` packet is later downgraded | The tag travels verbatim with the claim and fixes the permitted verb (§3); hunches are never steered |
| F8 | Paraphrase drift, bare reference | Compression drops a hypothesis, normalization or constant (the errata ledger shows repeated exponent, sign and factor slips); a SHA or path the lane cannot resolve, or resolves on a tree that has moved | The receiver's witness check fails; clarifying stall; invented content | Statement copied from the audited source; witness line as a check digit; self-contained mathematics, provenance as an extra line |
| F9 | Clean-room contamination | Any frontier content, including negative information ("stop X" says X is dead or solved), ends the lane's value as independent evidence and cannot be undone | Any non-operational text in a blind channel | Roster and channel check on every send; ops-only form; a contaminated seat is relabelled, never "cleaned" |
| F10 | Checkpoint corruption | Bytes: an interrupt during a write truncates state. Meaning: one round mixes results under old and new premises | Unparseable checkpoint; results of unclear premise | Restart only after a confirmed parked checkpoint; `STEER-EPOCH` marker in the notebook (§3); fresh directory per round |
| F11 | Steer decay (zombie premise) | Context compaction or a resume drops an applied kill; the dead claim returns hours later | A killed claim reappears after its ACK | The ACK writes the kill into the lane's durable `CONSUMES` line as `DEAD`; on resume, disk beats memory |
| F12 | Ack ambiguity, orphans | Delivery is not absorption; spawned subagents keep building on the dead premise | No ACK by the next checkpoint; subagent output cites the killed claim | Three-line ACK that names subagents re-briefed or cancelled |
| F13 | Pressure transmission | Deadline language pushes a proof lane toward shortcuts and `PROVED-FULL` inflation | Stronger claims with thinner certificates | Packets carry facts and scope; urgency lives only in `APPLY` |
| F14 | Stale or conflicting packets | A queued packet outlives its premise; two senders collide; a wrong channel id | A lane receives contradictory instructions | One sending authority; `supersedes` field; every errata event also sweeps the queues |

## 2. Decision matrix: steer now, queue for a boundary, redirect or cancel, leave alone

Session classes: **(i)** persistent `gpt-6.3-astra` seats (6–12 h turns, self-declared checkpoints); **(ii)** multi-round `max`, Bedrock, Carbon and Opus lanes (boundary = round end); **(iii)** AWS Lean `4.34.1` kernel workers (boundary = job end); **(iv)** Web Pro runs and their continuation or rollover turns (sealed; boundary = turn end).

| Trigger (fires only when; evidence bar) | (i) persistent | (ii) multi-round | (iii) kernel worker | (iv) Web Pro |
|---|---|---|---|---|
| `STOP-IMMEDIATELY / ERRATA-KILL` — a claim the lane consumes gets an errata row, or integrity is breached. Bar: a witness or exact gap the receiver can re-check | Active consumer: `STEER`; `APPLY NOW` if the waste test passes, else `AT-NEXT-CHECKPOINT`. Claim only on a parked branch: `QUEUE` | Active consumer: `STEER`, same test. Otherwise the next round reads the ledger | Mathematical errata do not apply: the kernel is the referee. Cancel only on integrity (statement bytes differ from the archive member, toolchain not `4.34.1`, non-standard axioms or `sorry`). Steer the author lane under (ii) | Central premise dead, over 60 min of run left and artifacts captured: stop and relaunch through the pre-dispatch gate. Otherwise let it finish, correct the queued continuation, discount at audit. Never inject mid-run |
| `DELTA-UNLOCK / HIGH-LEVERAGE LEMMA` — a landed result matches the lane's own declared blocker. Bar: cross-family audited | Matches the active `BLOCKED-ON`: `STEER`, `AT-NEXT-CHECKPOINT`. Otherwise `QUEUE` | `QUEUE` into the next round brief | Enqueue a new job importing the verified module; never touch a running build | Full statement inline in the next continuation prompt |
| `SCOPE-PRUNE / ALREADY-SOLVED-ELSEWHERE` — part of the scope is closed or dead elsewhere. Bar: the closing result is audited | `QUEUE`; `STEER`, `AT-NEXT-CHECKPOINT` only if the pruned part exceeds half the remaining round | `QUEUE` | Cancel queued duplicates; let a running duplicate finish if past half-way | Delete from the queued continuation; do not interrupt |
| `ARCHIVE-TARGET-PIVOT` — Block 1 moved the lane's archive target. Bar: a verified event (landed audited result or errata row) or 2-of-3 families; permanent seats also pass the pre-dispatch gate | `QUEUE` only, as a new round brief with a parking note; never mid-turn | Next round brief | Reorder the job queue; no kills | Next rollover prompt, or retire the conversation after artifact capture |
| `NO-OP / DO-NOT-DISTURB` — none of the above (the default) | Nothing sent; logged as a decision | Same | Same | Same |
| *Any trigger, blind seat* | `NO-OP`. If its sealed premise is dead: let it run, or `SEAL-EARLY` and relaunch unblinded | Same | Not applicable | Continuation built only from its own output, its sealed inputs and ops text |

**Errata verdict → instruction.** `REFUTED` → `ABORT` the dependent branch and switch to the verified replacement. `ERRATUM`, `QUALIFIED`, `GUARD` → `KEEP`, patch the constant or hypothesis, never abandon. `BARRIER`, `NO-GO` → `PIVOT` the method class inside the same goal. `CUSTODY` → no mathematical change. An audited status upgrade of a claim that a lane has fenced as conditional is an unlock: `QUEUE`.

**Waste test (the only licence for `APPLY NOW`).** `waste = minutes to the lane's next boundary × share of its current work that the claim invalidates or unblocks`. Use `APPLY NOW` only if `waste` exceeds the interrupt cost (45 min for class (i), 20 min for class (ii)); otherwise the deferred form. A lane in a commit phase (packaging, final replay, writing its checkpoint) gets the deferred form or the queue, never `APPLY NOW`.

**Channels** (semantics checked against the tool schemas):
- `STEER` = thread send with `mode: steer`, or bridge send with `whenBusy: steer` and the expected turn id. Irrevocable.
- `QUEUE` = `mode: queue` or `whenBusy: queue`. Revocable until delivered: list, edit, cancel, reorder, promote to steer. On an idle thread it starts a turn at once, so it is a dispatch.
- `RESTART` = `mode: restart` or an interrupt. Destructive: only for a whole-lane `ABORT` after a confirmed parked checkpoint, or an integrity breach.
- Never `mode: auto` on a long-running seat: on a running turn it can steer. Always set the busy-mode explicitly.

**Lane-side hook** (class (i); precedent: the Carbon lab's "Steering Hooks"). Three lines refreshed at each checkpoint in the lane's own checkpoint file or notebook entry. Events are matched against hooks, which replaces status pings and makes the packet's `WHY YOU` line mechanical. For class (ii) the completion-record fields `open_assumptions`, `next_attack` and `audit_needed` already serve, and for class (iv) the `CONTINUATION_STATE` block does.

```
CONSUMES: <claims relied on, each with its status tag; killed ones marked DEAD>
BLOCKED-ON: <smallest lemma that would unlock the active branch>
DND: <sub-proofs in flight that must not be interrupted>
```

## 3. Steering packet

One packet carries one claim and one instruction in under 25 lines; a claim that does not fit is a brief and waits for the round boundary. The auditor who refuted or verified the claim writes the lane-independent *claim card* (`CLAIM`, `STATUS`, `PERMITTED USE`, `WITNESS`, `SCOPE`) once, in the audit deliverable. The coordinator adds the *address block* per consumer and is the only sender. Fields follow the receiver's decisions: is it for me, what do I do, can I trust it, how do I check, what do I keep, what do I report. `KEEP` = objective unchanged, apply the named patch or lemma. `PIVOT` = objective or method class changes. `ABORT` = stop the named branch or lane; nothing built on it is load-bearing. `DISPUTED` = the lane continues as before and returns the failed witness; the dispute goes to an audit seat (Coach trigger 4).

```
STEERING PACKET SP-<cycle UTC>-<lane>-<n>          supersedes: <SP-id | none>
TO: <lane> (class i–iv)      TRIGGER: <ERRATA-KILL | DELTA-UNLOCK | SCOPE-PRUNE | TARGET-PIVOT>
INSTRUCTION: <KEEP | PIVOT | ABORT> <object, in the lane's own names>      APPLY: <NOW | AT-NEXT-CHECKPOINT | NEXT-ROUND>
WHY YOU: "<the lane's own line that consumes or is blocked on this claim>"
CLAIM (verbatim from the audited source: quantifiers, hypotheses, normalizations):
  <self-contained statement; no bare SHA, no bare path>
STATUS: <TRIPLE-FAMILY VERIFIED | CROSS-FAMILY AUDITED by <family> | PROVED-FULL [unchecked] | ACTIVE_ERRATA REFUTED | ACTIVE_ERRATA QUALIFIED>
PERMITTED USE: <BUILD-ON | BUILD-ON tagged | TRY-TO-BREAK or FENCED-CONDITIONAL | DO-NOT-USE, replacement: ...>
WITNESS (re-check in ≤ 2 min before acting): <minimal counterexample, the exact gap, or one computed instance>
SCOPE: changed = <exactly this>; NOT changed = <surviving variants, neighbouring claims>
DO-NOT-DISTURB: continue unchanged: <sub-proofs by the lane's own names>. Everything not named above continues unchanged.
PARK FIRST (PIVOT or ABORT): ≤ 5 notebook lines: state, last valid intermediate, next step, why parked.
ACK (≤ 3 lines at application, in notebook and handback): STEER-EPOCH SP-<id> · APPLIED | DISPUTED (witness failed: ...) | NOT-AFFECTED
  · my results that rested on the claim: ... · CONSUMES line updated · subagents re-briefed or cancelled: <n>
QUARANTINE: recipient not on the blind roster; channel id re-read from the roster at send time; shares no thread, scratch
  directory or prompt pipeline with a blind seat; no raw Web UI text. Checked by <sender>, <UTC>.
PROVENANCE (audit trail; nothing above depends on it; omit for sealed seats): <report section | errata row | commit>
```

| Status tag | The receiver may |
|---|---|
| `TRIPLE-FAMILY VERIFIED`, or kernel-verified | `BUILD-ON` freely |
| `CROSS-FAMILY AUDITED` (one family other than the originator) | `BUILD-ON`; dependents carry the tag; fan-out of a `HIGH` or `VERY_HIGH` claim to several lanes waits for the third family |
| `PROVED-FULL [unchecked]` | `TRY-TO-BREAK`, or `FENCED-CONDITIONAL` results in Bucket 2. Never `APPLY NOW` into a discovery lane; its first consumer is an audit seat |
| `ACTIVE_ERRATA REFUTED` | `DO-NOT-USE`; take the row's verified replacement |
| `ACTIVE_ERRATA QUALIFIED`, `ERRATUM`, `GUARD` | Keep working under the stated guard |
| `HUNCH` | Not steerable: Coach or next brief, labelled |

Blind seats receive only the following form, sent by the coordinator after one second seat has read it:

```
OPS PACKET OP-<cycle UTC>-<seat>-<n>      TO: <blind seat>
VERB: <CHECKPOINT-NOW | EXTEND-BUDGET <h> | WRAP-UP-BY <UTC> | SEAL | FORMAT-FIX <schema field>>
CONTAINS: nothing beyond the verb. No mathematics, reason, errata, priority or status of any other lane. Except SEAL, never timed by a frontier event.
QUARANTINE: seat confirmed blind on the roster; verb on the whitelist; second reader <seat>, <UTC>.
```

**Sender checklist** (all seven, or no send):
1. Dependency line quoted from the lane's own text.
2. Statement copied from the audited source, not from memory; witness recomputed, or its receipt cited.
3. Status tag re-read today from the ledger or audit, not from the draft.
4. One claim, one instruction, under 25 lines; no bare SHA or path; no method advice; no deadline or pressure wording.
5. `DO-NOT-DISTURB` names the lane's in-flight sub-proofs; busy-mode explicit; lane not in a commit phase; waste test passed for `APPLY NOW`.
6. Roster and channel id checked; a Claude-family recipient gets plain mathematical prose, nothing pasted from Web UI directories.
7. An irrevocable send has a self-checkable witness or a second family's sign-off; superseded queued packets are cancelled.

## 4. The 4-hourly tri-family reassessment with a built-in self-improvement loop

Kills are event-driven and never wait for the cron; the cycle is the sweep. One pass per seat per block, no rebuttal rounds. Hard cap 60 min; on overrun cut prose, never dispatch (sacrifice order: Block 3 proposals, then Block 1 prose).

| Block | Box | Who | Input (delta only) | Output |
|---|---|---|---|---|
| Step 0 | ≤ 3 min | Coordinator | Errata rows since the last cycle, blind roster, queued packets and continuation prompts | Missed kills sent first; stale queue entries cancelled or edited |
| 1. Scientific and 41-file reassessment | ≤ 25 min | Fable, Carbon and Astra in parallel and independently; the coordinator merges | Completion records landed since the last cycle, errata delta, previous board | Changed board rows, target order, premises-at-risk list |
| 2. Fleet audit and steering dispatch | ≤ 20 min | Astra: classes (iii)–(iv) and all raw Web Pro material. Fable: classes (i)–(ii), conceptual fit and `DO-NOT-DISTURB` boundaries. Carbon: statement exactness and obstruction check. Coordinator: blind seats, the `.ee/` sync and every send | One roster line per lane from disk and hooks; events matched to hooks | One decision per lane, packets, ACK check, synced store |
| 3. Astra + Fable process meta-review | ≤ 10 min, typically 5 | Astra, then Fable | Previous cycle's packet table, ACKs, scorecard counts, worker `EE Feedback` | Grade; at most one protocol diff and one `.ee/` fix, or `NO-DIFF` |

**Block 1 rules.**
- Delta-only and record-only: read completion records and errata rows, not full reports; never re-derive the strategy from scratch.
- Each family writes ≤ 15 lines before seeing the others: (a) at most three rank changes on the 41-file board, each tied to an event; (b) one forced dissent, the strongest objection to the current top target; (c) premises being built on without audit. Lenses: Fable looks for a shared hidden object, two lanes on one wall under two names, a missing conceptual alternative; Carbon for standing obstructions and rival-world countermodels the plan ignores; Astra for exact distance to closure, thresholds and compute feasibility.
- Merge with hysteresis: a rank changes only on a verified event or 2-of-3 agreement; no target moves twice within two cycles; `NO-CHANGE` is the default verdict. A factual contradiction between families goes to the Coach (trigger 4).
- One board, no second ledger. Row: `file | best route | blocking lemma | status tag | owner lane | change`. `Gate C` is restated each cycle: `0/6` unless an unmodified universal anchor is proved. An unaudited claim with two or more consumers goes on the premises-at-risk list and gets an audit seat before anything else is dispatched. Ideas that arise here are hunches for the Coach, not steers.

**Block 2 rules.**
- One roster line per lane from durable evidence only, zero status pings: `lane | class | blind? | branch and CONSUMES | BLOCKED-ON | checkpoint age | est. minutes to boundary | decision`. Each event since the last cycle (errata row, audited result, closure, rank change) is matched to hooks, classified by §2 and becomes a packet or `NO-OP`. Last cycle's ACKs are checked, queued packets are re-validated, cancelled or promoted, and the packet table goes into the cycle report.
- Caps: ≤ 1 packet per lane per cycle; ≤ 3 non-kill mid-turn steers fleet-wide; expect at least 70 % `NO-OP`. If more seems needed it is a wave event for the architect relay, not a spray of packets.
- Shared memory first. `.ee/` is the pull side of steering: a lane that queries at its boundaries picks up errata and audited results with no interruption, so a fresh store lowers the packet count and a stale one spreads superseded leads. The pack's errata section is read live from the repository at query time, so a kill reaches a querying lane even from a stale store; staleness hits the leads. The coordinator starts the sync at Step 0 (`tools/export_ee.py --commit HEAD`, CASS import, index rebuild, `tools/check_ee.py --skip-benchmark`); no packet other than a kill is sent before it passes, so that the store a lane re-queries agrees with the packet it received.
- Every non-blind lane knows the pull path. Launch and round briefs point to `tools/ee/WORKER_QUICKSTART.md`: one targeted `python3 -B tools/research_context.py "<query>" --max-tokens 6000` at round start and before proposing a new lemma or counterexample, `ee search` for quick lookups, `ee journal append "EE_FEEDBACK: ..."` and a two-line `EE Feedback` bullet in the handback. Queries happen at boundaries, not mid-derivation; a pack whose footer reports `degraded` is re-queried once after the sync. A lane whose last handback has no `EE Feedback` bullet gets the pointer in its next brief (`QUEUE`), never as a mid-turn packet.
- Retrieved text carries the status of its repository source and never decides truth: `tier:lead` is at most `PROVED-FULL [unchecked]` until the source says audited; session evidence is `HUNCH` grade. The kill sweep also queries the store for landed reports citing the dead claim (S2). An audit seat does not pull verdicts on the claim under audit before filing its own.
- Blind lanes are audited by the coordinator alone, on operational metadata only (alive, checkpoint age, budget). They get no `.ee/`, no pointer to it, and run with `SI_BLIND_WORKER=1`. Family seats neither read blind directories nor draft for blind seats.
- Audit seats in mid-audit are `DO-NOT-DISTURB` for everything about the claim under audit, except its withdrawal. A stall (no checkpoint movement across two boundaries) is Coach trigger 3; the fleet audit does not improvise method advice. A kernel pass is credited only after its statement bytes are matched against the archive member.

**Block 3: scorecard** (counts from cycle reports, checkpoints, handbacks and the errata ledger; nothing else is discussed).

| # | Signal | Target |
|---|---|---|
| S1 | Kill latency: errata row to packet delivered, per active consumer | ≤ 30 min; none waited for the cron |
| S2 | Stale builds: landed deliverables consuming a claim refuted before their round start | 0 |
| S3 | Packet outcomes: `APPLIED` with visible effect, `NOT-AFFECTED`, `DISPUTED`, no ACK | `NOT-AFFECTED` plus no ACK ≤ 25 % |
| S4 | Interruption load: non-kill mid-turn steers; lanes with ≥ 2 packets; unparked abandonments; median quiet span (time between external messages) of class (i) seats | ≤ 3; 0; 0; ≥ 3 h |
| S5 | Downgrades: `BUILD-ON` packets whose claim was later qualified or refuted | 0 |
| S6 | Quarantine: non-operational contacts with blind seats; `blind_isolation` and `restricted_tiering` checks | 0; pass |
| S7 | Reassessment quality: rank reversals without a verified event; errata on a claim with ≥ 2 consumers that was not on the premises-at-risk list | 0; 0 |
| S8 | Cost and saves: cycle and Block 3 wall minutes; saves (kill before wasted build, unlock that closed a blocker, prune that freed a seat, dead end avoided through `.ee/`) | ≤ 60 and ≤ 10; ≥ 1 save per 24 h |
| S9 | Shared memory: landings not yet in the store when the first non-kill packet is sent; `check_ee.py`; non-blind handbacks with an `EE Feedback` bullet; gaps reported by ≥ 2 lanes still open after one cycle | 0; pass; ≥ 80 %; 0 |

Grade: `GREEN` all in target; `AMBER` one or two out; `RED` S5 or S6 failing, or three or more out. Procedure, one pass each: Astra fills the numbers and may recalibrate one threshold (≤ 3 min). Fable reads the packet table against §1 and names at most one misclassified packet, one failure mode missing from the taxonomy, or one piece of ceremony to delete (≤ 3 min). Each then proposes at most one diff of ≤ 10 lines citing a scorecard row, or `NO-DIFF`. On `GREEN` the only permitted diff is a deletion. On disagreement the status quo stands; an item is carried once, and if raised twice with evidence the coordinator decides.

**`.ee/` pass (inside the same box).** Astra reads the `EE Feedback` bullets and `EE_FEEDBACK` journal entries for coverage and ranking (missing frontier report, erratum ranked below the lead it refutes, budget truncation). Fable reads them for worker usage (when lanes query, whether the pack's epistemic separation is legible, friction). Together they pick at most one fix per cycle to `tools/export_ee.py`, `tools/research_context.py` or the quickstart; a gap reported twice beats a single report, and a mis-ranked erratum is fixed first. Astra also runs one probe query on the newest errata row: it must head the pack's override section, and the footer's `seconds` and `degraded` flags are recorded. The deny rules in `tools/ee/scope.json` are a protected section: tighten at once, loosen only with operator approval and the store rebuild its README prescribes.

**Anti-bureaucracy guardrails.** Output is ≤ 12 lines inside the cycle report: no new file, ledger, metric or gate (a new metric replaces an old one). A cycle with no packets and no errata events gets one line: `no steering events; NO-DIFF`. The first cycle only records the baseline. Two overruns in a row suspend proposals for three cycles (scorecard only). The meta-review never reopens mathematics or priorities.

**Versioned diff rules for `tools/LONG_RUN_STEERING_AND_4H_PROTOCOL.md`.**
1. Header `Protocol vM.m (cycle <UTC>)`; changelog table at the foot, newest first, last ten entries, each `vM.m | cycle | scorecard signal that motivated it | change in ≤ 2 lines | predicted effect and on which signal | review-by (≤ 3 cycles)`.
2. `MINOR`: a threshold, cap, wording or one template field. Needs one out-of-target signal (or is a deletion on `GREEN`) and both Astra and Fable; the coordinator applies it directly.
3. `MAJOR`: trigger taxonomy, channel semantics, sending authority, block structure or a protected section (quarantine, tag table, sender checklist). Needs evidence from two cycles and all three families, or an incident (S5 or S6 failing, a lost checkpoint), which permits immediate tightening.
4. Protected sections tighten by `MINOR` and loosen only by `MAJOR`. The protocol never overrides `GEMINI.md` or the governance charter; on conflict the charter wins.
5. At most one protocol diff per cycle, so that effects are attributable. No cosmetic-only diffs.
6. Every diff is an experiment: if the predicted signal has not moved by review-by, it is reverted automatically; a change reverted twice is closed for the sprint.
7. One in, one out: hard cap 250 lines; at the cap an addition deletes at least as many lines. No `MAJOR` in the last 12 h of a sprint, except incident tightening.

## 5. Failure traps and kill criteria for the protocol itself

The coordinator applies the action at the next cycle without debate; re-promotion needs two consecutive `GREEN` cycles. Ladder: `FULL` → `LITE` (Step 0, sync, one board line per family, packets; no memos, no proposals) → `CORE` (§0 for steering; the reassessment shrinks to one line per family, because suspending it is a charter decision for the operator).

| Red flag | Automatic action |
|---|---|
| Cycle over 60 min twice running (S8) | `LITE` |
| More than 3 non-kill mid-turn steers, or a lane with ≥ 2 packets, twice running; or quiet span under 3 h (S4) | `QUIET` for two cycles: only kills go mid-turn |
| `NOT-AFFECTED` plus no ACK above 40 % over two cycles (S3) | `WHY YOU` must quote the lane verbatim; if still failing, unlocks and prunes go only at boundaries |
| A steered persistent seat shows two checkpoints with an abandoned branch and no new Bucket 1 item | One-cycle shield for that seat: kills only |
| A `BUILD-ON` packet is downgraded (S5) | Kill packets to all consumers at once; unlocks need `TRIPLE-FAMILY VERIFIED` for six cycles; a second event within 24 h ends mid-turn unlocks for the sprint |
| Any non-operational contact with a blind seat, or a failed isolation check (S6) | All dispatch and sync stop until roster, channel map and store are re-verified; the seat is relabelled non-blind; `CUSTODY` row in the errata ledger |
| A lane builds on a superseded lead pulled from the store, or `check_ee.py` fails (S9) | Sync and re-check before any further non-kill dispatch; the erratum must outrank the lead |
| A target's rank reverses twice in three cycles without a verified event (S7) | Board frozen for two cycles |
| A lane loses more than 30 min of work to an interrupt or restart | `RESTART` disabled except after a confirmed parked checkpoint |
| Document over 250 lines, more than one diff per cycle on average over six cycles, or the same change reverted twice | Diff freeze for six cycles |
| Three cycles in a row with no dispatch, steer or rank change at full budget; or no save (S8) in 24 h | `LITE` until an event occurs; then `CORE` if a further 24 h pass without a save |

**Traps the scorecard cannot see.**
- *Action bias.* A cycle that changes something every time. `NO-OP`, `NO-CHANGE` and `NO-DIFF` are the expected majority outcomes.
- *Consensus theatre.* Three families agree because they read the same digest or pulled the same pack. The forced-dissent line is the countermeasure; if it is empty or boilerplate twice, the Coach's next zoom-out is asked to attack the top target.
- *Counting packets.* Only S2 and the saves in S8 measure outcome; the rest measure process. Rising packet counts with flat saves mean the protocol is feeding itself.
- *Coordinator thrash.* Between cycles the coordinator acts only on kills and integrity events; everything else accumulates into the next delta.

## 6. Epistemic buckets for this memo

### 6.1 LOAD-BEARING PROVED (process facts checked by direct read this session; no mathematics)
- Send semantics: `auto` can steer a running turn, `queue` creates a new turn behind the running one, `steer` injects mid-turn, `restart` interrupts; queued messages can be listed, edited, cancelled, reordered and promoted; the bridge's send tool states that acceptance is not completion.
- `tools/land_result.py --preflight` applies the strict five-bucket schema to `.md` files under `attacks/wave-2x/`, `attacks/persistent/` and `attacks/coach_reviews/`, except `CHECKPOINT.md`, `LAB_NOTEBOOK.md`, `MINING_INDEX.md`, `INDEX.md`, `ACTIVE_ERRATA.md`, `NEON_CHECKLIST.md`, `brief_*` and planning traces. A cycle report filed there needs the footer.
- The Astra persistent lab pins plan and errata at round start, freezes earlier rounds and opens a fresh working directory per round. Its Round 8 absorbed a mid-round architectural steer and kept the proved closing lemma apart from the conditional escape. The Carbon lab's checkpoint already publishes ranked "Steering Hooks".
- `.ee/`: the exporter reads the committed tree; `attacks/` reports enter as `tier:lead` and are never promoted automatically; workers may write only journal entries; blind workers are refused by the wrapper under `SI_BLIND_WORKER=1`, with physical clean-room isolation as the real boundary. One probe query on a refuted claim, run while another agent's export was in progress, took 22.6 s and returned the matching errata row first in a live override section, followed by three unrelated rows and one lead; its footer reported degraded flags (assembly over budget, live snapshot unavailable, evidence freshness changed).
- One live data point: the `.ee/` requirement reached this memo as a mid-turn packet during writing. It named the affected blocks and a keep-intact boundary, and cost one short verification read.

### 6.2 CONDITIONAL / PARTIAL (design assumptions and the smallest gate for each)
- Every numeric default (45 and 20 min interrupt cost, 30 min kill latency, caps of 1 and 3, 70 % `NO-OP`, the time boxes, 80 % feedback rate, 250 lines) is uncalibrated. Gate: Astra sets them from the first three scorecards.
- `AT-NEXT-CHECKPOINT` assumes a persistent seat defers applying text it has already read. Gate: one trial on the non-blind lab; the epoch marker must appear at a checkpoint. Hook lines assume lane briefs can be amended at the next round boundary. Block 1 in 25 min assumes a delta digest of completion records exists (reuse the Coach brief builder, or collect by hand for one cycle).
- The Web Pro and kernel-worker cells and the `.ee/` rules are written from governance documents and the quickstart: this seat stays off the Web UI directories and ran one read-only probe query but no sync, so sync duration is unmeasured. Gate: Astra and the coordinator confirm against practice.
- Open decision, default no: whether a blind run's Turn 2 may receive self-contained referee defects on its own Turn 1 text.
- Seams with Astra's memo, as it stood at 19:31 UTC on 12 December. (a) Delivery at an intra-turn checkpoint is a private inbox under a checkpoint-reader contract there and a deferred steer here: trial one seat each and keep whichever shows the epoch marker at a checkpoint. (b) Record: an append-only event log there, the cycle-report table here: keep exactly one. (c) Time: 15 min per cut there is the target; 60 min here is the ceiling that triggers `LITE`. (d) Rule changes: take Astra's bar (one safety failure, or recurrence in two cuts with at least five observations) for `MINOR`. (e) Blind seats: Astra allows neutral status and due time only, which is stricter than the ops form of §3; the stricter rule stands unless coordinator and operator widen it. (f) Packets merge: Astra's attempt guard, expiry and ACK values, with `WHY YOU`, `WITNESS`, `PERMITTED USE`, `PARK FIRST` and `NOT-AFFECTED` from here. Where a number differs take Astra's; where structure differs keep the simpler and record the other as a hunch. Live mid-turn uptake is not guaranteed on every provider: an unconfirmed steer is held for the boundary and dependent use is frozen.

### 6.3 HUNCHES & UNEXPLORED BRIDGES
- Independence is a budget: for each `HIGH` claim, track which audit sessions are still unexposed and spend the last one deliberately. A shared store spends it faster.
- A lane's `DISPUTED` rate may be a better health signal than its `APPLIED` rate: a fleet that never disputes is deferring, not verifying.

### 6.4 FAILED / REFUTED / NEGATIVE REGISTER
none (no mathematical claim was tested; rejected design options are in 6.5)

### 6.5 DO-NOT-REDO & KILL CRITERIA
- Exactly one record of packets and outcomes, never two; no inbox file without a checkpoint-reader contract. The queue, the lanes' own checkpoints and `.ee/` carry the rest.
- No broadcasts except the errata ledger, no status pings, no `auto` sends, no mid-turn FYI, no deadline pressure, no method advice in packets.
- The cron is the sweep, never the kill path. IF a §5 red flag fires THEN its action applies at the next cycle without debate.

## 7. Completion record

```yaml
completion_record:
  proved: "No mathematical claims. Process facts checked by direct read are listed in section 6.1 [process observation | direct read | this repository state]."
  open_assumptions: "All numeric defaults are uncalibrated; deferred-apply steers, hook lines, the 25-minute Block 1 and the sync duration are untested; Web Pro, kernel-worker and .ee/ rules are derived from governance documents, the quickstart and one probe query; one open quarantine decision (referee defects into a blind Turn 2, default no); six seams with Astra's memo are listed in section 6.2."
  hunches: "Independence as a per-claim budget that a shared store spends faster; DISPUTED rate as a health signal."
  refuted: "none"
  do_not_redo: "Exactly one record of packets and outcomes; no inbox file without a checkpoint-reader contract; no broadcasts beyond the errata ledger, status pings, auto-mode sends, mid-turn FYI, deadline pressure or method advice; the cron is the sweep, not the kill path. Protocol kill criteria in section 5."
  gate_c_delta: "0/6"
  research_leverage: "LOW — process design memo; no movement of the mathematical problem space"
  audit_needed: "Astra: calibrate every threshold and confirm the Web Pro, kernel-worker and .ee/ rules against practice. Coordinator: decide the open quarantine question."
  next_attack: "Synthesize with Astra's memo into tools/LONG_RUN_STEERING_AND_4H_PROTOCOL.md v1.0; the first cycle records the scorecard baseline."
  deliverables_sha256:
    report: "attacks/wave-20/fable52_longrun_steering_and_4h_protocol_guide.md 0000000000000000000000000000000000000000000000000000000000000000 (self-referential field; the literal digest is in the hand-off)"
    verifier: "none"
    inbox: "none (no tracked edit by brief)"
```
