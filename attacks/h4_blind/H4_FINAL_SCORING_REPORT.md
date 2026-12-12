# H4 Blind Two-Window Short Integral Hecke Frames — Final Custodian Scoring & Full Disclosure

**Date:** 2026-12-12  
**Protocol pin:** [H4_PROTOCOL_SPEC.md](H4_PROTOCOL_SPEC.md) (`803fc2c`, SHA-256 `940f394def53ba01a0c458d1890ffd2686b69092a270d8cd9179b7b45a226668`)  
**Frozen custodian pin:** [h4_custodian.py](h4_custodian.py) (`e529b90`, SHA-256 `0c7af8397bb94b9122ce6534c4b70ade65e0407e331e10026bd92162222db51f`; receipt [H4_CUSTODIAN_RECEIPT.md](H4_CUSTODIAN_RECEIPT.md))

---

## Executive Verdict

**BOTH MODES AND BOTH WINDOWS PASS OFFICIAL FROZEN CUSTODIAN SCORING (`exit 0`, `"ok": true`).**

| Mode | Scope | Window 0 ($M_0=\max(2B,4D)$, $K^{(0)}=s(N)K_0$) | Window 1 ($M_1=\lceil N^{4/3}\rceil$, $K^{(1)}=s(N)$) | Operational failures | Law retired? | Custodian exit |
|---|---|---|---|---:|---|---:|
| **Mode 1** (Masked, strictly blind) | `16` real + `8` synthetic chain decoys | **`8/8` real pass + `4/4` decoy reject** (`deployment_pass: true`) | **`8/8` real pass + `4/4` decoy reject** (`deployment_pass: true`) | `0` | `false` | **`0`** |
| **Mode 2** (Unmasked arithmetic, isolated from Mode 1 & keys) | `16` real Frey targets + full Sol diagnostics | **`8/8` real pass**, `8/8` complete diagnostics (`4/8` exact minima, `0` rejected) | **`8/8` real pass**, `8/8` complete diagnostics (`6/8` exact minima, `0` rejected) | `0` | `false` | **`0`** |

- **Zero of six universal Gate C anchors closed (`0/6`).** Per [H4_PROTOCOL_SPEC.md](H4_PROTOCOL_SPEC.md#L89), a finite blind pass on $N \in [120, 800]$ does **not** prove a uniform asymptotic modular-degree bound $m_f \ll_\varepsilon N^{2+\varepsilon}$ or close `ANCHOR-AXD` / `ANCHOR-ABC`. It establishes that both explicit two-window subpower formulations survive pre-registered cryptographic falsification on unseen levels, while providing exact diagnostic data on real separation $D_f / S_f$, primitive-response recovery $|a\cdot u|/r_M = 1$, rounding loss, and Sol's weighted projection residual.

---

## 1. Full Cryptographic Disclosure (Two-Share XOR Draw & SHA-256 Audit Trail)

Both 256-bit shares were independently generated and committed by SHA-256 on Git **before** either share was revealed (`Share A` in `803fc2c`, `Share B` in `e529b90`). Both mode submissions were locked read-only and hashed **before** custodian scoring.

| Object | Value / Size | Verified SHA-256 | Pre-Seed Commitment Match |
|---|---:|---|---|
| **Share A** (32 bytes, hex) | `5d36a0d36f5a0172dabdcec6965c0906e0181cc62c8b3217777a9ba3ee80617f` | bytes: `dab11f2328b9c0e0326ccfb015a7abb6cbaba4f550393a2b9e23e9405797f035` | Exact match (`803fc2c`) |
| `ascii_hex(Share_A)` (64 bytes, no newline) | — | `21190aea96a0e74007c4a891bc3b6d0e756740f2b2b8f85fce083eba2f756590` | Exact match (`803fc2c`) |
| **Share B** (32 bytes, hex) | `24c91b31f10e56d10f5a92023f73d5f28b5bc86b5fe5dac502cff1dbf6f0d3d5` | bytes: `6a9d264b63cf576bf9dba16a653d41821716c553a58241fb1a369f80c1191020` | Exact match (`e529b90`) |
| `ascii_hex(Share_B)` (64 bytes, no newline) | — | `aa10e9c75e90d62105838ab5ab479f6229fcd974934c6cf2d492de08729628e0` | Exact match (`e529b90`) |
| **XOR Seed** (`Share_A ⊕ Share_B`, hex) | `79ffbbe29e5457a3d5e75cc4a92fdcf46b43d4ad736ee8d275b56a781870b2aa` | bytes: `a263bf56738aa97fa96579a48d6dd7e86d46422edcd39ac1193431f5b835dde2` | Deterministic replay via `h4_custodian.py --draw` |
| `masked_challenge.json` | `21,073,842` B | `cf4f8c8a333edd55bd4a814746643f069c775d18ca907c5bd8dfa6855d70eae1` | Manifest-verified by custodian |
| `unmasked_challenge.json` | `682` B | `468bb0713e5345d0981c9798509807f3c50e5c9f14f980db5ce577d0d86a7bda` | Manifest-verified by custodian |
| `custodian_sealed_keys.json` | `20,114,959` B | `4ebf931156c0fc6f34ce41088ad1df2fca65b593f32b9b309cf391621fee91f0` | Sealed keys for `--score-mode1/2` |
| `mode1_submission.json` (locked prior to Mode 2) | `144,772` B | `38f2d1c8d3f2d8c190a7e4bc17500e43396242080b06479e9a8874ec52bfd6e2` | Verified by `--score-mode1` |
| `mode1_solver.py` | — | `3e87be6082cddff7a4d22da573c3ac72fcd77c8d38896108f5b412a64c77ae78` | Runtime `4.40 s` |
| `mode2_submission.json` (locked prior to scoring) | `55,656,049` B | `d45cca9d51eb20cd63e36731084d441d6005491a73436999878c7e690c49b0af` | Verified by `--score-mode2` |
| `mode2_solver.py` | — | `20caf4bc927895874484d4bed749a9510f0509d441aeecf266ff4204874d48b0` | Runtime `151 s` (offloaded compute) |
| `mode1_score.json` | `2,164` B | `2369b79881ba4df61499cc9970268247b2c80f38bfc7a14e78b3ed295ded5d71` | Custodian exit `0` |
| `mode2_score.json` | `70,433` B | `1c819ad8927ac74b4f832f49158e1c8b263a102897e802ab930fcb4da39d9276` | Custodian exit `0` |

**Protocol Deviation Note (Transparency Disclosure):** During Mode 2 execution, the operator explicitly mandated moving heavy CPU jobs to a remote ephemeral compute VM ahead of a scheduled mains power outage. Accordingly, `mode2_solver.py` and `unmasked_challenge.json` were transferred to and executed on that compute VM (`151 s`), and the resulting `mode2_submission.json` was transferred back with identical SHA-256. This is a documented operational exception to the literal no-network wording in [H4_PROTOCOL_SPEC.md](H4_PROTOCOL_SPEC.md#L52); strict mathematical isolation was preserved throughout (Mode 2 never accessed `masked_challenge.json`, `mode1_submission.json`, `custodian_sealed_keys.json`, `Share A`, or `Share B`, and raw secret shares remained strictly local).

---

## 2. Deterministic Unseen Draw (`N ∈ [120, 800]`)

From the `6` eligible squarefree even levels and `29` eligible matched pairs (`e5c5c5a`), the XOR seed deterministically drew `4` levels and `1` matched pair (high-$q$ vs. low-$q$ control) per level:

| Draw order | $N$ | High-$q$ triple $(a,b,c)$ | Control triple $(a',b',c')$ | $s(N)$ | Window 0 $(M_0, K^{(0)})$ | Window 1 $(M_1, K^{(1)})$ |
|---:|---:|---|---|---:|---|---|
| 1 | `210` | `(5, 1024, 1029)` | `(7, 128, 135)` | `4` | `(192, 28)` | `(1249, 4)` |
| 2 | `690` | `(23, 2025, 2048)` | `(96, 529, 625)` | `8` | `(576, 96)` | `(6098, 8)` |
| 3 | `330` | `(25, 704, 729)` | `(9, 55, 64)` | `8` | `(288, 72)` | `(2281, 8)` |
| 4 | `714` | `(289, 6272, 6561)` | `(9, 119, 128)` | `8` | `(576, 96)` | `(6382, 8)` |

---

## 3. Mode 1 — Masked Blind Discrimination (`24 / 24` Perfect)

Mode 1 received only secret-masked $(C_{\mathrm{masked}}, a_{\mathrm{masked}}, K^{(w)})$ in randomized order (`12` instances per window = `8` real + `4` chain decoys) with zero level, triple, or label metadata.

- **Window 0 (`12` instances):** `8/8` `real_pass` (`706a2da2…`, `d51beaf2…`, `7250c184…`, `e7c54fce…`, `0ab053c9…`, `7b4af393…`, `93ac2b7d…`, `b7958617…`) and `4/4` `decoy_reject` (`4e7fc002…`, `341c9fb6…`, `0133e099…`, `d8a6f241…`) via strict dual refutations.
- **Window 1 (`12` instances):** `8/8` `real_pass` (`6c132678…`, `f82577cc…`, `558b558f…`, `b9bfe988…`, `b71521bd…`, `b9d06212…`, `9ade456a…`, `c07dbf66…`) and `4/4` `decoy_reject` (`d7da7dbb…`, `c8826d00…`, `96b902e5…`, `62c79bc7…`) via strict dual refutations.
- **Total:** `16/16` real witnesses verified (`Cu = 0`, `||u||_∞ ≤ K^{(w)}`, `a·u ≠ 0`), `8/8` synthetic chain decoys certified infeasible, `0` false positives, `0` false negatives, `0` timeouts.

---

## 4. Mode 2 — Unmasked Arithmetic & Verified Sol Diagnostics (`16 / 16` Primitive Pass)

Every single one of the `16` real instances achieved **exact primitive response** $|a\cdot u| / r_M = 1$, exact LP primal/dual equality verified over $\mathbb Q$, verified covering-radius lower bound `1/2`, and verified weighted projection residual statistics (`0` rejected diagnostics). Decimal values below are rounded from exact rationals stored in `mode2_score.json`.

### Window 0 ($M_0 = \max(2B, 4D)$, $K^{(0)} = s(N)\lceil \sqrt{M_0}/2 \rceil$)

| $N$ | Triple | $r_M$ | $S_f$ | $D_f$ | $D_f/S_f$ | $t_f$ | $\kappa_f^{(1)}$ | $\kappa_f^{(1)} - r_M/D_f$ | $t_f D_f / r_M$ | $\|R\|_2^2$ | $\|R\|_\infty$ | $\sqrt{M_0/2}\,\|R\|_2^2/\|R\|_\infty$ |
|---:|---|---:|---:|---:|---:|---|---|---|---|---:|---:|---:|
| `210` | `(5, 1024, 1029)` | `96` | `793` | `668.266` | `0.84271` | `1` | `1` | `0.8563` | `6.9611` | `13.852` | `1.0119` | `134.121` |
| `210` | `(7, 128, 135)` | `48` | `737` | `576.880` | `0.78274` | `1` | `1` | `0.9168` | `12.0183` | `10.198` | `0.9529` | `104.864` |
| `330` | `(25, 704, 729)` | `192` | `1,324` | `1,103.104` | `0.83316` | `1` | `1` | `0.8259` | `5.7453` | `22.902` | `1.3041` | `210.739` |
| `330` | `(9, 55, 64)` | `32` | `1,142` | `920.407` | `0.80596` | `1` | `1` | `0.9652` | `28.7627` | `14.039` | `1.0323` | `163.197` |
| `690` | `(23, 2025, 2048)` | `1,792` | `3,599` | `2,777.225` | `0.77167` | `[1, 4]` | `[1, 4]` | `[0.3548, 3.3548]` | `[1.5498, 6.1992]` | `34.446` | `1.3365` | `437.395` |
| `690` | `(96, 529, 625)` | `384` | `3,543` | `2,777.132` | `0.78384` | `[1, 2]` | `[1, 2]` | `[0.8617, 1.8617]` | `[7.2321, 14.4642]` | `34.585` | `1.2824` | `457.674` |
| `714` | `(289, 6272, 6561)` | `3,840` | `4,161` | `3,005.229` | `0.72224` | `[2, 3]` | `[2, 3]` | `[0.7222, 1.7222]` | `[1.5652, 2.3478]` | `38.000` | `1.4155` | `455.595` |
| `714` | `(9, 119, 128)` | `192` | `4,311` | `3,302.563` | `0.76608` | `[1, 2]` | `[1, 2]` | `[0.9419, 1.9419]` | `[17.2008, 34.4017]` | `48.065` | `1.6823` | `484.871` |

### Window 1 ($M_1 = \lceil N^{4/3} \rceil$, $K^{(1)} = s(N)$)

| $N$ | Triple | $r_M$ | $S_f$ | $D_f$ | $D_f/S_f$ | $t_f$ | $\kappa_f^{(1)}$ | $\kappa_f^{(1)} - r_M/D_f$ | $t_f D_f / r_M$ | $\|R\|_2^2$ | $\|R\|_\infty$ | $\sqrt{M_1/2}\,\|R\|_2^2/\|R\|_\infty$ |
|---:|---|---:|---:|---:|---:|---|---|---|---|---:|---:|---:|
| `210` | `(5, 1024, 1029)` | `96` | `12,318` | `12,239.090` | `0.99359` | `1` | `1` | `0.9922` | `127.4905` | `166.511` | `2.6478` | `1,571.520` |
| `210` | `(7, 128, 135)` | `48` | `11,768` | `11,737.869` | `0.99744` | `1` | `1` | `0.9959` | `244.5389` | `149.414` | `2.2760` | `1,640.528` |
| `330` | `(25, 704, 729)` | `192` | `28,508` | `28,438.963` | `0.99758` | `1` | `1` | `0.9932` | `148.1196` | `289.942` | `2.8493` | `3,436.531` |
| `330` | `(9, 55, 64)` | `32` | `24,752` | `24,736.218` | `0.99936` | `1` | `1` | `0.9987` | `773.0068` | `217.781` | `2.0970` | `3,507.322` |
| `690` | `(23, 2025, 2048)` | `1,792` | `120,903` | `120,903.000` | `1.00000` | `1` | `1` | `0.9852` | `67.4682` | `771.883` | `2.8474` | `14,968.364` |
| `690` | `(96, 529, 625)` | `384` | `121,871` | `121,821.320` | `0.99959` | `1` | `1` | `0.9968` | `317.2430` | `749.275` | `2.8460` | `14,537.495` |
| `714` | `(289, 6272, 6561)` | `3,840` | `149,385` | `148,202.077` | `0.99208` | `[1, 2]` | `[1, 2]` | `[0.9741, 1.9741]` | `[38.5943, 77.1886]` | `899.303` | `2.7096` | `18,748.558` |
| `714` | `(9, 119, 128)` | `192` | `150,831` | `150,713.059` | `0.99922` | `[1, 2]` | `[1, 2]` | `[0.9987, 1.9987]` | `[784.9639, 1569.9277]` | `1,090.788` | `3.1129` | `19,794.299` |

### Matched High-$q$ Minus Control Contrasts (Observational Only)

| $N$ | $\Delta r_M$ | W0 $\Delta D_f$ | W0 $\Delta(D_f/S_f)$ | W0 $\Delta t_f$ | W1 $\Delta D_f$ | W1 $\Delta(D_f/S_f)$ | W1 $\Delta t_f$ |
|---:|---:|---:|---:|---|---:|---:|---|
| `210` | `+48` | `+91.386` | `+0.05997` | `[0, 0]` | `+501.221` | `-0.00385` | `[0, 0]` |
| `330` | `+160` | `+182.697` | `+0.02720` | `[0, 0]` | `+3,702.745` | `-0.00178` | `[0, 0]` |
| `690` | `+1,408` | `+0.093` | `-0.01217` | `[-1, 3]` | `-918.320` | `+0.00041` | `[0, 0]` |
| `714` | `+3,648` | `-297.334` | `-0.04384` | `[0, 2]` | `-2,510.982` | `-0.00714` | `[-1, 1]` |

---

## 5. Dual-List Audit (List B — Certified vs. List A — Open Global Gaps)

### List B — Verified & Certified Facts
1. **End-to-end cryptographic integrity:** Both pre-seed share commitments (`803fc2c`, `e529b90`), deterministic draw replay, challenge manifests, submission locks, and official custodian scorers (`--score-mode1`, `--score-mode2`) verified with `exit 0` and `"ok": true`.
2. **Perfect Mode-1 blind discrimination (`24/24`):** `16/16` real deleted systems yielded exact integer witnesses under secret masking; `8/8` synthetic chain decoys were rigorously refuted by exact dual certificates.
3. **Perfect Mode-2 arithmetic pass (`16/16` primitive):** Every target achieved $|a\cdot u|/r_M = 1$ with exact rational LP and HNF certificates.
4. **Sharp Window-1 concentration:** At $M_1 = \lceil N^{4/3} \rceil$, $D_f / S_f \in [0.99208, 1.00000]$ across all `8` unseen Frey curves (with exact $D_f = S_f = 120,903$ at `N=690`, `(23, 2025, 2048)`), $t_f = \kappa_f^{(1)} = 1$ on `6/8` targets and $\le 2$ on all `8/8`, and Sol's weighted projection diagnostic keeps $\|R\|_\infty \in [2.097, 3.113]$ while $\sqrt{M_1/2}\|R\|_2^2/\|R\|_\infty$ scales up to `19,794`.
5. **First nontrivial real-distance threshold in the blind draw:** At `N=714`, `(289, 6272, 6561)` in Window 0 ($r_M = 3,840 > D_f \approx 3,005.229$), $\lceil r_M / D_f \rceil = 2$ and $t_f, \kappa_f^{(1)} \in [2, 3] \ll K^{(0)} = 96$ (additive rounding loss $\in [0.722, 1.722]$).

### List A — Open Obstructions & Gate C Status
1. **No asymptotic proof:** Finite success on `N ≤ 714` does not prove either subpower window law for all squarefree $N$. Recall that higher-weight tests (`28c7f5e`) already refuted any universal factor-2 rounding law (max exact rounding overhead `542`).
2. **Real-distance gap at $\beta = 1/3$:** The proved analytical real-distance bound (`28c7f5e`) gives $D_f(N^{4/3}) \gg_\varepsilon N^{7/4 - \varepsilon}$, leaving a $1/4$ exponent gap below the empirical $D_f(M_1) \approx S_f(M_1) \asymp N^2$ observed here (the proved sharp $M^{3/2}$ threshold currently requires $\beta = 2/3$ generally, $\beta = 1/2$ at prime level).
3. **Integral lifting / covering-radius chasm:** Bounding $\operatorname{covrad}_\infty(\Lambda_0)$ (or finding a weight-2 squarefree Frey counterexample to $t_f \le s(N)$ at large $N$ / high $q$) remains completely open.
4. **Six-anchor Gate C ([STRENGTH_LEDGER.md](../../STRENGTH_LEDGER.md)):** **`0/6` universal anchors closed** (`ABC`, `AXD`, `ERH`, `ARTIN`, `DED`, `GEOM` all open).
