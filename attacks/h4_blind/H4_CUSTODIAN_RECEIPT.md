# H4 custodian · local pre-seed freeze · 2026-12-12

Protocol `803fc2c` (supplied pin), `H4_PROTOCOL_SPEC.md` SHA-256 `940f394def53ba01a0c458d1890ffd2686b69092a270d8cd9179b7b45a226668`.

| Object | SHA-256 |
|---|---|
| `h4_custodian.py` | `0c7af8397bb94b9122ce6534c4b70ade65e0407e331e10026bd92162222db51f` |
| bytes(Share_B) | `6a9d264b63cf576bf9dba16a653d41821716c553a58241fb1a369f80c1191020` |
| ascii_hex(Share_B), lowercase, no newline | `aa10e9c75e90d62105838ab5ab479f6229fcd974934c6cf2d492de08729628e0` |

Share B: one fresh 32-byte CSPRNG value, stored **raw**, exclusive local creation, 0600, size and readback verified. Both raw commitments are pinned in the generator. No Git operation; commit only the script and this receipt, never the secret. No reveal or production draw. Privacy scan of these two artifacts: **0 hits** (share material, credential patterns, private paths and email addresses).

**Scope certification.** I did not read Share A or compute any modular space, coefficient matrix, kernel, LP or short frame at any level 120–800. Only elementary eligibility there: 116 inputs, 2,907 triples, 6 eligible levels, 29 ordered pairs. No real selection, Lean, build-cache access, network or database. A workspace index search incidentally surfaced historical congruence metadata in range, not H4 certificates. This certifies zero in-range modular computation in this run, not blanket absence of historical metadata.

## Offline self-test

`uv run --offline --with sympy python3 -B attacks/h4_blind/h4_custodian.py --selftest` · Python 3.14.6, SymPy 1.14.0 · **PASS**, 2.9215 s internal, 3.097 s shell elapsed. Times below are reconstruction including signed orbit deletion. No production timing is claimed.

| N | I | B | D | M0 | base K0 | M1 | s | tested through | seconds |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | 72 | 12 | 3 | 24 | 3 | 94 | 4 | 94 | 0.0032 |
| 42 | 96 | 16 | 5 | 32 | 3 | 146 | 4 | 146 | 0.0058 |
| 66 | 144 | 24 | 9 | 48 | 4 | 267 | 4 | 267 | 0.0315 |
| 114 | 240 | 40 | 17 | 80 | 5 | 553 | 4 | 1,000 | 0.1356 |

Full cuspidal plus symbols with bad-prime operators; rank certified through Sturm. Signed row checked at every index. At M0, `[a; rref(C)]` matched the independent `7f00b8d` calibration construction (all old copies), and image-HNF responses and primal/dual distances matched the reference. Working reference checker SHA-256 `c3e7ed39ba9451c1911af4e7e0a7c4f63c5d9d64fa4ac6de4c6560247ab793c3`.

Toy-only XOR, tagged selection, deterministic masking/replay and in-memory JSON scoring on 30/42/66, **each window**: Mode 1 5/5 positive, 3/3 chain refutations; Mode 2 5/5 positive with exact diagnostics. The two triples at each of 30 and 42 share one new line; 66 contributes one triple. At 30 the rank-2 chain threshold is 3: both actual caps were rejected for chain issuance, and K=2 used only in that toy batch. Its positive witnesses also passed the original caps. Production never substitutes caps or merges orbits.

**53 negative controls rejected** including bad commitments, tampered challenges, wrong caps, false positives, accepted decoys, non-strict or unrelated duals, bad Farkas leaves, wrong rank/row space, a late-column change and false diagnostics. Formal boxes exercise Mass, Real Cancellation and Integral Lifting; timeouts are Operational. Optional projection and covering claims were checked independently of deployment.

## Handoff

Use `--help` for the two JSON array schemas and proof conventions. `K_0` and `K_1` in the unmasked draw are the **actual caps**, not the base K0 in the table. The three output files belong in a private empty directory. Release only the appropriate challenge file per mode. Lock the first submission by its byte hash before Mode 2. The sealed manifest binds both challenge byte streams. Scoring reports deployment separately from missing or rejected diagnostics; exit 0 means pass, 1 a failed deployment or false diagnostic, 2 invalid input/setup. No solver freeze, release or blind-credit adjudication is made here.
