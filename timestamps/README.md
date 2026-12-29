# Public cryptographic timestamps

Each manifest identifies a public Git commit, its tree and the SHA-256 digest of every tracked file. The UTC column records when the tool created the bundle. Each signed token carries its own time.

1. **RFC 3161.** A granted token binds the manifest digest to the issuing authority’s signed time. `verified` means `openssl ts -verify` succeeded against pinned CA roots (including `certs/freetsa_cacert.crt` for FreeTSA).
2. **OpenTimestamps.** `calendar_pending` means calendar submission only; `bitcoin_attested` means an upgraded proof carries a Bitcoin block header attestation (stored append-only in `manifest.txt.upgraded.ots` when upgraded after initial submission).
3. **Software Heritage.** The original receipt records the Save Code Now request. Follow-up archival status is recorded append-only in `verification_events.jsonl` or `software_heritage_snapshot.json`.

## Wiki Pass v24

[Manifest](20261212T190133Z_7c5b875/manifest.txt) for public commit `7c5b875e52cd8a8838e12be7f33e3b407bcce180` · SHA-256 `d4c693745929be55969698b286c8e103cf6a36da0f2d83fc99b28834e014b62f`

- DigiCert signed at **2026-12-12 19:01:36 UTC** and Sectigo at **19:01:37 UTC**. Both tokens verified against the manifest and the original query. Sectigo’s signing certificate list uses the cross-signed R46 certificate chained to the USERTrust RSA Certification Authority. The additional FreeTSA endpoint returned HTTP 500.
- All four calendar submissions succeeded. The [detached proof](20261212T190133Z_7c5b875/manifest.txt.ots) contains four pending attestations. Bitcoin confirmation remains outstanding in this bundle.
- [Save Code Now request 2754346](https://archive.softwareheritage.org/api/1/origin/save/2754346/) completed a full visit. The [snapshot](https://archive.softwareheritage.org/api/1/snapshot/54843fa59eae0442528cd03fbac8dbc412346825/) records this exact revision on `main`. The [saved branch mapping](20261212T190133Z_7c5b875/software_heritage_snapshot.json) supplements the original pending receipt.

## Bundle index

| Bundle | Public Commit | Stamped UTC | Manifest SHA-256 | RFC 3161 (DigiCert / Sectigo / FreeTSA) | OpenTimestamps | Software Heritage |
|---|---|---|---|---|---|---|
| [`20261210T222727Z_bcaa2c0`](20261210T222727Z_bcaa2c0/summary.json) | `bcaa2c0` | `2026-12-10T22:27:27Z` | `1eb55295e9bb4d7f...` | `verified` / `absent` / `absent` | `bitcoin_attested` | `archived` |
| [`20261210T223657Z_b9dd6bd`](20261210T223657Z_b9dd6bd/summary.json) | `b9dd6bd` | `2026-12-10T22:36:57Z` | `aacd316875180e84...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261211T042824Z_0a0458a`](20261211T042824Z_0a0458a/summary.json) | `0a0458a` | `2026-12-11T04:28:24Z` | `8808b873d948a346...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261211T080956Z_d5d2a18`](20261211T080956Z_d5d2a18/summary.json) | `d5d2a18` | `2026-12-11T08:09:56Z` | `1e3895c62a9797f1...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261211T113137Z_f513503`](20261211T113137Z_f513503/summary.json) | `f513503` | `2026-12-11T11:31:37Z` | `3a068638aefff7ef...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261211T140618Z_b26bd82`](20261211T140618Z_b26bd82/summary.json) | `b26bd82` | `2026-12-11T14:06:18Z` | `9d66b7c739f32a88...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261211T180456Z_9687d0e`](20261211T180456Z_9687d0e/summary.json) | `9687d0e` | `2026-12-11T18:04:56Z` | `5e50c92483e4e9e0...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261211T230811Z_1a13809`](20261211T230811Z_1a13809/summary.json) | `1a13809` | `2026-12-11T23:08:11Z` | `3d31c8bc486d3bb0...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261212T064034Z_9ff74d7`](20261212T064034Z_9ff74d7/summary.json) | `9ff74d7` | `2026-12-12T06:40:34Z` | `66287045f1429711...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261212T101513Z_42a72cf`](20261212T101513Z_42a72cf/summary.json) | `42a72cf` | `2026-12-12T10:15:13Z` | `2b0b4a14a4aa7eaf...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261212T182731Z_d9606e8`](20261212T182731Z_d9606e8/summary.json) | `d9606e8` | `2026-12-12T18:27:31Z` | `499b64eecbad5310...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261212T190133Z_7c5b875`](20261212T190133Z_7c5b875/summary.json) | `7c5b875` | `2026-12-12T19:01:33Z` | `d4c693745929be55...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261213T025222Z_0c1c2b7`](20261213T025222Z_0c1c2b7/summary.json) | `0c1c2b7` | `2026-12-13T02:52:22Z` | `ad480f7e2187d43d...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261214T070716Z_b33710a`](20261214T070716Z_b33710a/summary.json) | `b33710a` | `2026-12-14T07:07:16Z` | `9bdfa740e6eed1b8...` | `verified` / `verified` / `absent` | `bitcoin_attested` | `archived` |
| [`20261215T004412Z_3d60c78`](20261215T004412Z_3d60c78/summary.json) | `3d60c78` | `2026-12-15T00:44:12Z` | `9e1a34232ca6a47e...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261215T043621Z_78b6bb4`](20261215T043621Z_78b6bb4/summary.json) | `78b6bb4` | `2026-12-15T04:36:21Z` | `d8844280cbfe47bd...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261217T060458Z_511ee1c`](20261217T060458Z_511ee1c/summary.json) | `511ee1c` | `2026-12-17T06:04:58Z` | `bf42226408de754f...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261217T061819Z_471f692`](20261217T061819Z_471f692/summary.json) | `471f692` | `2026-12-17T06:18:19Z` | `3b0db24299808b76...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261217T093037Z_7fc42ea`](20261217T093037Z_7fc42ea/summary.json) | `7fc42ea` | `2026-12-17T09:30:37Z` | `25344ff1aaabfaba...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261218T144025Z_c86b541`](20261218T144025Z_c86b541/summary.json) | `c86b541` | `2026-12-18T14:40:25Z` | `4c528ac6c907292c...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261218T191143Z_77dbd61`](20261218T191143Z_77dbd61/summary.json) | `77dbd61` | `2026-12-18T19:11:43Z` | `b1eecdb86c6560d9...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261218T232201Z_e588b3a`](20261218T232201Z_e588b3a/summary.json) | `e588b3a` | `2026-12-18T23:22:01Z` | `4e8647566d6c4a18...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261219T040831Z_29958d6`](20261219T040831Z_29958d6/summary.json) | `29958d6` | `2026-12-19T04:08:31Z` | `5a60e3fea06c33f1...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261219T081334Z_ecb0157`](20261219T081334Z_ecb0157/summary.json) | `ecb0157` | `2026-12-19T08:13:34Z` | `797b8c64987c69c8...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261219T162728Z_b34811a`](20261219T162728Z_b34811a/summary.json) | `b34811a` | `2026-12-19T16:27:28Z` | `049fccb4639375a5...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261219T203424Z_641cadf`](20261219T203424Z_641cadf/summary.json) | `641cadf` | `2026-12-19T20:34:24Z` | `15d1132eee1c9538...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261220T004254Z_5c79b91`](20261220T004254Z_5c79b91/summary.json) | `5c79b91` | `2026-12-20T00:42:54Z` | `f3de88f9560043cd...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261220T044316Z_bc76e26`](20261220T044316Z_bc76e26/summary.json) | `bc76e26` | `2026-12-20T04:43:16Z` | `66e03054332fed79...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261220T084256Z_a8ed978`](20261220T084256Z_a8ed978/summary.json) | `a8ed978` | `2026-12-20T08:42:56Z` | `2d5cade23987b95f...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261220T124327Z_e83a4fc`](20261220T124327Z_e83a4fc/summary.json) | `e83a4fc` | `2026-12-20T12:43:27Z` | `2505185f72236ef9...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261220T164304Z_b3c2c85`](20261220T164304Z_b3c2c85/summary.json) | `b3c2c85` | `2026-12-20T16:43:04Z` | `c0efa9e04fa39dc4...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261220T204524Z_a85e40a`](20261220T204524Z_a85e40a/summary.json) | `a85e40a` | `2026-12-20T20:45:24Z` | `fc377d1da1caf110...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261221T004525Z_984dfa1`](20261221T004525Z_984dfa1/summary.json) | `984dfa1` | `2026-12-21T00:45:25Z` | `4ff2dc6b1d9c804c...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261221T043800Z_4377c87`](20261221T043800Z_4377c87/summary.json) | `4377c87` | `2026-12-21T04:38:00Z` | `728b4d48072e3ef0...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261221T105401Z_6303f1d`](20261221T105401Z_6303f1d/summary.json) | `6303f1d` | `2026-12-21T10:54:01Z` | `ef3c114d56e2de25...` | `verified` / `verified` / `verified` | `bitcoin_attested` | `archived` |
| [`20261226T102514Z_0f01572`](20261226T102514Z_0f01572/summary.json) | `0f01572` | `2026-12-26T10:25:14Z` | `76a5d86356eea169...` | `verified` / `verified` / `verified` | `calendar_pending` | `accepted` |
| [`20261226T114326Z_006c398`](20261226T114326Z_006c398/summary.json) | `006c398` | `2026-12-26T11:43:26Z` | `02ee99ebca66cf13...` | `verified` / `verify_failed` / `verified` | `calendar_pending` | `accepted` |
| [`20261226T151210Z_8e95913`](20261226T151210Z_8e95913/summary.json) | `8e95913` | `2026-12-26T15:12:10Z` | `73838b919752eaf8...` | `verified` / `verify_failed` / `verified` | `calendar_pending` | `accepted` |
| [`20261226T155729Z_07ed679`](20261226T155729Z_07ed679/summary.json) | `07ed679` | `2026-12-26T15:57:29Z` | `5e27e28e2039bb03...` | `verified` / `verify_failed` / `verified` | `calendar_pending` | `accepted` |
| [`20261226T201529Z_fe0b87c`](20261226T201529Z_fe0b87c/summary.json) | `fe0b87c` | `2026-12-26T20:15:29Z` | `f887e65b3cb67242...` | `verified` / `verify_failed` / `verified` | `calendar_pending` | `accepted` |
| [`20261227T001204Z_75f51c2`](20261227T001204Z_75f51c2/summary.json) | `75f51c2` | `2026-12-27T00:12:04Z` | `4d8a09e56b8fe90d...` | `verified` / `verify_failed` / `verified` | `calendar_pending` | `accepted` |
| [`20261229T075554Z_c099144`](20261229T075554Z_c099144/summary.json) | `c099144` | `2026-12-29T07:55:54Z` | `839a7b057f6960e7...` | `verified` / `verify_failed` / `verified` | `calendar_pending` | `accepted` |
