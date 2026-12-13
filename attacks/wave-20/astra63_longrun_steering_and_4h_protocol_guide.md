# Long-run steering and four-hour scientific reassessment · proposed v1

Correct a false premise immediately. Preserve the remaining search. Every four hours, decide which exact archive obligation deserves the next unit of effort.
This is a design for the coordinator. No schedule, log, steering action or policy change is activated here. Numerical cutoffs below are trial defaults.

**Source snapshot** All five inspected files match commit `fe1ff447614f79f4ad6b2b264a4e11115b76734d`.
Use `GEMINI.md:5–11`, `tools/RESEARCH_GOVERNANCE.md:57–84` and `tools/MODEL_USAGE_GUIDE.md:13–21,57–63` for operating rules.
Use `tools/LANE_COMPLETION_SCHEMA.md:11–53` and `tools/land_result.py:190–228,323–407` for reports and preflight.
Transport semantics below come from the T3 tool contracts. Per-provider uptake and interruption latency remain untested.

## 1. Bind the target before reading or sending

- The coordinator owns dispatch. Bind each lane alias privately to environment, thread, active run, task if delegated, provider/model/effort, attempt epoch, write set and budget.
- Steward records metered START, checkpoint and END against that attempt. Keep remote job identities separate. Close the meter on actual release.
- **Quarantine first.** Unknown clearance, unsealed blind work, BIG1/6/8 and Wave-21 Group E stay isolated until explicit seal and release.
  Use only approved neutral status and due time. No content reads, tails, packets, errata hints, Coach, mining, EE/CASS, traces or frontier material in either direction.
  Hold affected downstream use outside the blind lane. Route an integrity emergency to the custodian without scientific content. A sealed result still requires audit.
- Keep all Claude-family seats off `web_ui_prompts/` and the private response archive, including indirect transcript reads. Give them vetted, sanitized mathematical extracts only.
- For open lanes index each live subgoal by claim revision, hypotheses and consumers. Read `attacks/wave-20/ACTIVE_ERRATA.md` at every eligible round start.
  On every REFUTED or materially QUALIFIED finding, the designated writer immediately records one scoped row with witness, surviving range and verified replacement if any.
  Freeze dependent use, match direct and transitive consumers, then issue P0 immediately to every affected eligible live consumer. Never wait for the four-hour cut.

## 2. Inspect once, then act on events

Use the prescribed `0 */4 * * *` grid. Record its zone and UTC cuts. Let T be the starting grid boundary and Wₖ = (T+4(k−1)h, T+4kh].
Label a partial first interval. Deduplicate delayed wakes by cut. Freeze the baseline at the cut and carry late evidence forward by ID.
Between cuts use native completion, checkpoint, failure, Spot and errata notifications. Follow a delegate's `next`. No progress pings, status loops or extra watchers.

1. At a cut or relevant errata alarm, read the latest authorized, complete local or AWS manifest once. Check owner, epoch, sequence, time and artifact hashes.
   Capture `goal, current hypothesis, dependency revisions, last new lemma/witness or failed test, units done/total, next falsifier, due UTC, budget end`.
   Prefer a signed-off checkpoint to transcript inference. If evidence is absent, mark the hypothesis unknown.
2. Only for a remaining open question on a cleared top-level thread, take one bounded `t3_thread_read` at that cut or alarm.
   Use `{threadId,view:"activity",limit:6,maxCharsPerItem:600,runLimit:1}` plus environment when linked. First read the newest page.
   Save the highest seen position, then use `afterPosition` with that cursor and advance to returned `nextPosition`. Flag gaps or truncation. Never chase pages for liveness.
   Match local items to activeRunId and expected provider. An inherited or old message proves nothing about this attempt.
   Avoid child tails that could mark a final result delivered. Use owner receipts and native wakes. Never poll a running delegate with `task_status`.
3. Compute elapsed = cut − START, age = cut − last valid checkpoint (START before the first), and remaining = budget end − cut.
   For promised interval I use grace g = min(15 min, I/4). Fresh through due+g, late thereafter, stale after due+g+I or an explicit failure.
   A first checkpoint due at 12h can be on time at hour four. Report missing clocks, skew, bad hashes or unknown cadence as UNKNOWN. File mtime alone proves no progress.
   Late → inspect existing receipts. Stale → recovery review. Two completed rounds with unchanged obstruction and no new test → Coach challenge.
   Compare units and obstruction with the prior snapshot. New negative witnesses count as progress. Silence alone never kills a search.

## 3. Choose the transition

| Current state and event | Coordinator action | Required evidence for next state |
|---|---|---|
| RUNNING, urgent eligible delta | Send one scoped mid-turn packet | STEERED only on matching receipt, APPLIED only on checkpoint evidence |
| RUNNING, later useful delta | Hold one merged packet for a named safe point | CHECKPOINT when owner publishes the matching manifest |
| CHECKPOINT inside a live turn | Owner consumes the agreed handoff, or steer on the checkpoint event | Resume same attempt after validating the guard |
| ROUND ENDED, authorized continuation | Revalidate budget, scope, pins and errata, then start next round | New run receipt and START |
| STOP REQUESTED | Fence writes and dependent work, retain the last good state | STOPPED only after terminal and independent job evidence |
| STOPPED or Spot loss | Reconcile ownership, resume trusted work in a new epoch | New START referencing previous sequence and hash |
| SEALED or END | Preserve immutable outputs and reconcile Steward | Audit separately, no automatic follow-up |

**Mid-turn.** Use `t3_thread_send({environmentId,threadId,mode:"steer",message:packet,clientRequestId:STEER_ID})` on the bound environment.
Omit `freshContext:true` and `outputSchema`. Both preclude steering. Avoid `auto` and `restart`. A send has no run-ID precondition.
Include the attempt guard in the body. Check delivery, runId, messageId and any new taskId. A finished child can start a fresh task.
On wrong run, queued, started, restarted, rejection or ambiguous delivery, record the actual result, fence stale instructions and reconcile before any retry.
Treat only matching `steered` as transport success. No receipt guarantees a model read it or changed a running command.

- **Astra persistent** uses `gpt-6.3-astra` with `reasoningEffort:"persistent"`. Amend one dependency. Keep the 6–12h notebook, budget and checkpoint clock.
- **Astra max** uses `reasoningEffort:"max"` on the assigned Codex route. Preserve current controls. Put new experiments and replay cases in the next round.
- **Bedrock Fable 5.2** (`effort:"max"`) and **Carbon** (official Antigravity route) get the same explicit steer for urgent corrections. Preserve unaffected cases.
  Effort is a model option. T3 gives no portable provider-specific guarantee of live injection. If unsupported, hold the packet for handoff and freeze affected use.
- **Opus 5.5** gets changed audit scope and exact affected quantifiers. Withhold other verdicts until independent review is complete.

**Boundary.** A file checkpoint does not end a T3 turn. For an agreed checkpoint reader, publish one immutable, addressed packet in its private inbox.
The owner reads it once at the named safe point. Without that contract, retain it centrally for a native checkpoint or end event. Never edit the worker's notebook.
Use `t3_thread_send({threadId,mode:"queue",message:brief})` only for an authorized new turn, which can start immediately if idle. For an existing owned queued turn use
`t3_queue({threadId,action:"edit",queuedRunId,text:mergedBrief})` preserving its original task. If it left the queue, reclassify and avoid a duplicate send.
A queued correction can be promoted with `action:"promote_to_steer",queuedRunId,targetRunId` while both bindings still hold.

**Hard stop.** First preserve the latest durable checkpoint if safe. Freeze work based on invalid output. Check affected jobs, descendants and authority.
- Top-level only → `t3_thread_interrupt({threadId,runId,reason:STEER_ID})`. Omitting `runId` targets the newest running turn. Idle has no active run.
- Delegate only → `task_cancel({taskId,reason:STEER_ID})`. This can stop queued turns, descendants, later child runs and PR watches. Never interrupt its child thread.
- Requested ≠ terminal. Use the terminal event, reconcile queued work and verify detached jobs independently. A completed result survives the cancellation race.
- After release, redirect a trusted top-level thread with an explicit new turn and resume bundle. Use `freshContext:true` only for a deliberate context reset.
  For an authorized replacement or recheck use a fresh `delegate_task` with pinned route and effort, new task ID and validated lineage. Follow its returned `next`.
  Preserve the interrupted attempt. Restart from scratch only for unavailable, corrupt, untrusted or necessarily fresh state. Record why. Quarantine needs a clean environment.

## 4. Steering Packet v1

One subgoal per packet. Retain the ID through acknowledgment. New evidence gets a new revision. Expiry ends delivery authority. Errata stand until superseded.
The following filled example is a synthetic arithmetic test of the format. Replace every fixture value before use.

```text
STEERING PACKET v1
STEER_ID: W01-L07-E2-S03
SEVERITY: P0-KILL
QUARANTINE_CHECK: PASSED (non-blind)
TARGET: L07 / epoch 2 / run alias R7 / branch B / claim C4 rev1 / expires after CP3
GUARD: On mismatch ignore the action and record STALE. Recheck the current errata before reuse.
EPISTEMIC_STATUS: B4 [conjecture | refuted | class] for C4 rev1
EVIDENCE: Test replay R2. For integer n >= 1, C4 asserts n^2 >= 2n. At n=1, 1 < 2.
AFFECTED_SUBGOAL: B, step 4, lower bound at n=1 in the sum starting at 1.
REPLACEMENT: B1 [theorem | independent_audit | class] test replay R3. For integers n>=2, n^2-2n=n(n-2)>=0.
ACTION: Withdraw C4 there. Split off n=1 exactly and apply the replacement only to the remaining terms.
NON_INTERFERENCE: Keep other branches, checks, files, quota and clock intact. No new jobs or onward dispatch.
ACK: At next checkpoint or END record ID, ADOPT/PARTIAL/DECLINE/STALE/BLOCKED, reason and changed artifact or test.
```

For scientific packets require the schema v2 bucket and `[logical_type | verification_status | validity_scope]`, exact assumptions, normalization, witness and replay binding.
Tag replacements separately. Only audited B1 is usable as a premise. A verified implication still needs its antecedent. A finite test stays finite.
B2/B3 can request one falsification test with the missing lemma explicit. B4/B5 bound exclusions. Never fan out an unverified result.
Require independent cross-family verification before multi-branch reliance, HIGH/VERY_HIGH adoption or ledger promotion.

| SEVERITY | Trigger and disposition |
|---|---|
| P0-KILL | Verified refutation, material scope correction or confirmed integrity danger. Invalidate only affected uses immediately. For operational danger use OPS with incident evidence. |
| P1-UNLOCK | Audited B1 removes the current blocker. Show the exact substitution, the next discriminating test and the conservative minutes recoverable before handoff. |
| P2-BOUNDARY | A later pivot, weaker lead or test-only idea. Merge into one handoff. Recheck relevance at release. |
| NO-OP | No decision change, duplicate, insufficient relevance or quarantine. Log reason only. Never send a packet or assert clearance. |

- P1 mid-turn requires avoidable minutes ≥ max(30, 2 × switch cost), raised to max(90, 3 × switch cost) for persistent.
  Use the smaller of remaining booked branch time and time to handoff, less unavoidable work. Estimate switch cost from comparable checkpoint replays. Unknown → boundary.
- At most one non-P0 mid-turn attempt per lane per rolling 4h, three fleet-wide per cut interval. Hold while an earlier non-P0 is unacknowledged.
  Deduplicate by lane, epoch, subgoal, claim revision and action. P0 bypasses quotas on messages, never quarantine or resource caps. No acknowledgment chasing.
- Hard-stop only for imminent unauthorized loss, disclosure or write collision, **or** if all remaining branches depend on a verified kill,
  steering demonstrably failed and ≥60 booked minutes remain before safe handoff (≥120 for persistent). Document all three facts. Missing ACK alone is insufficient.
  Prefer isolating one failed shard. A priority change goes to the next round. No automatic replacement of stopped work.

## 5. Keep writes and remote work disjoint

- One writer per `lane/epoch` directory. One coordinator controls shared files, errata, index and landings. Pin inputs by commit plus hashes of live overrides.
  Workers never switch the shared checkout, stage siblings, change another lane's files or refresh a live worker tree in place. Reserve disjoint paths before dispatch.
  Serialize handoffs. On changed pins, unexpected staged files or a path collision, hold that handoff and reconcile ownership. Never reset another writer's state.
- Stage authorized AWS Spot jobs under fresh `lane/epoch/job/shard` roots. Isolate writable build trees. Pin Lean 4.34.1, dependencies, archive, source, script, seed and command.
  Address a changed hypothesis to the job owner. Finish or quarantine the affected shard, then submit the revised input hash under a new epoch. Never patch a live kernel job.
  Persist scripts early and save immutable JSON progress per completed shard. Flush files, atomically rename on the same filesystem and publish a hashed completion manifest last.
  Mirror verified checkpoints to approved storage surviving Spot loss. Record the last durable sequence, input hashes, completed ranges, next range and resume command privately.
- On loss, verify job identity, final state and durable hashes before reassigning. Fence the old epoch at ingest. Accept each input-hash/range once.
  Resume only missing ranges in a fresh directory. An SSH timeout or a T3 stop leaves remote execution unknown. No speculative copies or automatic On-Demand fallback.
  Heavy replay stays remote within authorized limits. No unscheduled `.lake` builds. Never overwrite failed attempts or run destructive cleanup.
- Rehash the exact handoff and run `python3 -B tools/land_result.py --preflight --files <report> --expect-sha256 <report>=<hex>`.
  Require zero privacy, attribution and whitespace issues, one final newline, wiki math success, five sections and all ten v2 fields.
  Preflight checks five YAML keys and only reminds on errata. Manually verify the rest, the actual errata row and the mathematical replay.

## 6. Web Pro and scientific intake

- For staggered 5.6-Pro and 6-Pro, inspect authorized queue receipts only. No mid-flight injection or browser refresh loop.
  On a kill, freeze downstream use immediately and replace the next eligible unsent brief. Preserve the original receipt. Blind continuations remain sealed.
- The Web operator verifies profile, account, model, queue position and parent turn. Inline every premise, formula, domain, normalization, witness and requested test.
  Never rely on a reference, link, digest, repository or prior attachment. Require `=== CONTINUATION_STATE ===` with claims, hunches, negatives, do-not-redo, A–E kills and Gate C.
  Capture every visible artifact in the collection turn, hash it and set mode `0400`. Mark missing artifacts and hold affected reliance.
- Route 6-Pro and scheduled external drops through Astra 6.3 max first for hostile replay, mutation outcomes, five buckets and v2 tags.
  Split scheduled external intake across authorized parallel max workers by independent source. Use separate-family verification for promotions and consequential reuse.
  Keep the 6h/12h source schedule independent. Reprioritize its backlog here. Submit no new high-leverage prompt through a continuation shortcut.

## 7. Minimal append-only record and scorecard

Proposed private `attacks/wave-20/steering_and_reassessment_log.jsonl`. Coordinator alone appends, outside publication and blind contexts.
Use one UTF-8 JSON object per event. Reuse Steward receipts by opaque alias. Never include account data, hostnames, raw thread IDs, traces or sealed content.
Required envelope and example decision follow. Use UTC, minutes, integer counts, null for unknown, and unique event IDs.

```json
{"id":"01.17","utc":"2026-01-01T04:02:00Z","cut":1,"v":1,"lane":"L07","epoch":2,"event":"decision","data":{"action":"NO-OP","why":"on_plan","evidence":"CP2","owner":"L07","next_test":"T4","due":"2026-01-01T08:00:00Z"}}
```

Use the fields below inside `data`. For fleet events set lane and epoch to null. Append corrections with `supersedes`. Never rewrite history.
- `snapshot` → family, clearance, state, start, due, interval, last_cp, seq, progress_ref, budget_end, job_ref. Blind rows carry neutral fields only.
- `decision` → action, why, evidence, owner, next_test, due. One per roster entry per cut, including holds, closures and NO-OP.
- `packet` → steer_id, severity, claim_rev, channel, guarded_packet_ref, sha256, ack_due, avoid_min, switch_min. Record before dispatch and retain the exact packet privately.
- `delivery` → steer_id, receipt_ref, outcome, run_match. `ack` → steer_id, disposition, cp_ref, change_ref, verified. Include failures and expirations.
- `stop` → steer_id, resource_class, job_ref, planned_end, safe_point, actual_stop, recovery_min, verdict, evidence. `incident` → kind, scope, evidence, disposition.
- `review` → cut_utc, start, end, coverage, scorecard, file_set_ref, anchors, ranked_targets, three_verdicts, process_votes, decision, next_version, hashes, owner, rollback.

Astra and Fable independently score the same sanitized snapshot per cut. Split by family and channel. Keep counts and unknowns. Empty denominator → N/A.
- `urgent_coverage` = affected eligible consumers with a documented P0 disposition / all affected eligible consumers. Break out steered, queued, blocked and missed.
- `steer_adoption_rate` = verified ADOPT by deadline / unique attempted P0–P2 packets due in W. Require a changed artifact or test.
  Fix due at the next promised checkpoint or earlier planned END. Include missing, partial, declined, stale and failed when due. List pending and undated separately.
- `false_interrupt_rate` = independently overturned / adjudicated hard stops among attempts actually stopped in W. List pending and restate on adjudication.
  Overturn for wrong target, unsound premise or avoidable whole-lane stop under §4. Count a mere request separately.
- `compute_hours_saved_by_kills` is an estimate per resource class. For stops in W use [actual stop, min(prebooked end, original safe point)).
  Union positive intervals per resource for upheld kills only. Deduct restart and redo minutes for all stops once, then divide by 60. Missing inputs → unknown.
  Allow negative net. Separate seat-hours, worker-hours and any reused capacity. No inferred billing reduction or credit for an unconfirmed remote stop.
  Example → 80 minutes avoided before the booked handoff less 20 minutes replay gives 1 estimated worker-hour. A T3 cancel with unknown job state gives no estimate.
- `drift_incidents` counts distinct lane/epoch/claim deviations from the approved goal or scope, including renewed use after correction. Deduplicate repeated observations.
- `checkpoint_freshness` = on-time by §2 / running lanes owing checkpoints. Break out pre-first, late, stale and unknown. Score Web by due receipts separately.
- `quarantine_violations == 0` is mandatory. Count confirmed prohibited transfers, flag unknown exposure separately, isolate on suspicion and invalidate compromised blindness.
- `reassessment_overhead_minutes` = elapsed wall minutes from audit start through decision, parallel reviews counted once. Target ≤15. Record overruns and incomplete votes.
- `unmodified_41file_delta` = |Cₖ| − |Cₖ₋₁|. List added and revoked files. C contains only files with **all** original obligations independently discharged.
  Match all 41 member hashes to the pinned `attacks/wave-15r/statements_only.tar`. Require unchanged types and hypotheses, exact consumers, Lean 4.34.1 kernel replay and transitive axiom audit.
  No placeholders, circular imports of the target proof, new axioms or weakened specifications. Without comparable evidence report baseline or UNKNOWN.
  Report Gate C separately at 0/6 until an unconditional exact universal anchor is independently verified. Equivalences, partial lemmas and finite tests alone earn zero.

## 8. Improve the process every run

1. Fable proposes the strongest surviving construction. Carbon supplies a rival model or obstruction. Astra estimates the cost of the decisive test and exact kill condition.
   Rank first by direct relevance to an open archive obligation, then by verified leverage, then by time to a discriminating result. Name one owner and next test per choice.
2. Separately, **both Astra and Fable must assess both steering and reassessment**. Each records KEEP or one concrete rule diff, event IDs, expected effect and rollback.
   Reconcile counts. Astra tests the change on the worst failure. Fable checks lost discovery time, a healthy counterexample and whether the ranking would change.
3. Exchange once. Each accepts or vetoes the other's proposed edit against the same frozen data. Carbon flags mathematical or quarantine hazards. No iterative debate.
   A change needs one verified safety failure or recurrence in two consecutive cuts with ≥5 relevant observations combined. Contain incidents immediately regardless of sample size.
4. Require explicit Astra and Fable approval of the same text, no invariant conflict, a target metric, a guard metric and a reversal condition. Otherwise KEEP vN with reason.
   At most one reversible edit per cut. Prefer safety, then the larger affected cohort. A tie, disputed data or missing vote means KEEP. Defer unvetted pivots.
5. Only the authorized coordinator edits `tools/LONG_RUN_STEERING_AND_4H_PROTOCOL.md` after ratification. Preflight, log both hashes and activate vN+1 next cut.
   Without edit authority, log PROPOSED only. Preserve live contracts. Revert by a new version immediately on safety regression or after two comparable cuts below target.
   Example trial → if persistent P1 adoption falls below 1/2 twice, test 120 minutes. Require adoption ≥1/2 and zero missed urgent corrections.

## 9. First T+4h checklist, then every cut

- [ ] **00–02** Claim the cut once, record version and clock, freeze the roster, baseline, current errata revisions and authorized meter limits. Carry open receipts forward.
  Reconcile 2 persistent Astra, 8 Codex max, 3 Carbon, 3–4 Bedrock Fable max and 1 Opus against actual START/END. Map AWS jobs and both Web queues separately.
  `tools/MODEL_USAGE_GUIDE.md:16` states ≤4 Astra lanes. Verify bucket scope and any current Steward override before expansion. Observed occupancy grants no launch authority.
- [ ] **02–05** Apply quarantine first. Join each eligible lane to goal, current hypothesis, evidence, due time and resource owner. Check AWS durability and Web capture gaps.
  Record missing seats and orphan jobs. Inspect only unresolved tails under §2. Broadcast newly verified corrections immediately even during review.
- [ ] **05–08** Freeze the scorecard. Compare the 41-file set and six anchors. Rank archive blockers, frontier drops, persistent work and queued continuations together.
  Map next-window time to 80% discovery, 10% structural bridges and 10% consolidation. Protect permanent discovery seats. Check quota and subscription-first pacing.
- [ ] **08–12** Collect the three scientific judgments and both process reviews in parallel, then cross-check once. Record missing input honestly.
  Require all three families before high-leverage multi-hour launches. For a new wave run Astra → Fable → Carbon over the full plan, prior memos and scrubbed traces.
- [ ] **12–15** Decide continue, steer, hold, redirect, resume or close for every entry. Reconcile receipts, deadlines and stop authority. Ratify one rule or KEEP.
  Log coverage as decided/rostered plus unknowns, owners, next falsifiers and next cut. Defer unfinished review to native events. End without polling.

## LOAD-BEARING PROVED
No mathematical result is claimed. The cited contracts specify the available actions.

## CONDITIONAL / PARTIAL / NUMERIC
Thresholds are proposals. First-cut checkpoint receipts and independent stop adjudication are needed to calibrate them.

## HUNCHES & UNEXPLORED BRIDGES
None.

## FAILED / REFUTED / NEGATIVE REGISTER
None.

## DO-NOT-REDO & KILL CRITERIA
If clearance or attempt binding is unknown, withhold scientific content. If a kill lacks scoped evidence, preserve the branch.

The report digest is detached in the handback to avoid self-reference.

```yaml
completion_record:
  proved: "none"
  open_assumptions: "Live provider uptake and cutoff calibration need first-cut evidence."
  hunches: "none"
  refuted: "none"
  do_not_redo: "If binding fails, hold. Never count a transport receipt as adoption."
  gate_c_delta: "0/6"
  research_leverage: "LOW — operational design only"
  audit_needed: "Cross-check first-cut coverage, adoption and stop evidence."
  next_attack: "Apply the checklist at the first authorized reassessment."
  deliverables_sha256: {}
```
