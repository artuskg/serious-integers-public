# Public cryptographic timestamps

Each manifest identifies a public Git commit, its tree and the SHA-256 digest of every tracked file. The UTC column records when the tool created the bundle. Each signed token carries its own time.

1. **RFC 3161.** A granted token binds the manifest digest to the issuing authority’s signed time. The table lists each authority’s response separately.
2. **OpenTimestamps.** A calendar receipt is pending until a Bitcoin attestation is available. Use `ots upgrade` on a working copy and `ots verify` to check the Bitcoin proof.
3. **Software Heritage.** The original receipt records the Save Code Now request. The service reports the resulting visit and archived revision separately.

## Wiki Pass v24

[Manifest](20261212T190133Z_7c5b875/manifest.txt) for public commit `7c5b875e52cd8a8838e12be7f33e3b407bcce180` · SHA-256 `d4c693745929be55969698b286c8e103cf6a36da0f2d83fc99b28834e014b62f`

- DigiCert signed at **2026-12-12 19:01:36 UTC** and Sectigo at **19:01:37 UTC**. Both tokens verified against the manifest and the original query. Sectigo’s signing certificate list uses the cross-signed R46 certificate chained to the USERTrust RSA Certification Authority. The additional FreeTSA endpoint returned HTTP 500.
- All four calendar submissions succeeded. The [detached proof](20261212T190133Z_7c5b875/manifest.txt.ots) contains four pending attestations. Bitcoin confirmation remains outstanding in this bundle.
- [Save Code Now request 2754346](https://archive.softwareheritage.org/api/1/origin/save/2754346/) completed a full visit. The [snapshot](https://archive.softwareheritage.org/api/1/snapshot/54843fa59eae0442528cd03fbac8dbc412346825/) records this exact revision on `main`. The [saved branch mapping](20261212T190133Z_7c5b875/software_heritage_snapshot.json) supplements the original pending receipt.

## Bundle index

| Bundle | Public Commit | Stamped UTC | Manifest SHA-256 | RFC 3161 (DigiCert / Sectigo / FreeTSA) | OpenTimestamps | Software Heritage |
|---|---|---|---|---|---|---|
| [`20261210T222727Z_bcaa2c0`](20261210T222727Z_bcaa2c0/summary.json) | `bcaa2c0` | `2026-12-10T22:27:27Z` | `1eb55295e9bb4d7f...` | `ok` / `n/a` / `error` | `4 calendars` | `accepted` |
| [`20261210T223657Z_b9dd6bd`](20261210T223657Z_b9dd6bd/summary.json) | `b9dd6bd` | `2026-12-10T22:36:57Z` | `aacd316875180e84...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261211T042824Z_0a0458a`](20261211T042824Z_0a0458a/summary.json) | `0a0458a` | `2026-12-11T04:28:24Z` | `8808b873d948a346...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261211T080956Z_d5d2a18`](20261211T080956Z_d5d2a18/summary.json) | `d5d2a18` | `2026-12-11T08:09:56Z` | `1e3895c62a9797f1...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261211T113137Z_f513503`](20261211T113137Z_f513503/summary.json) | `f513503` | `2026-12-11T11:31:37Z` | `3a068638aefff7ef...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261211T140618Z_b26bd82`](20261211T140618Z_b26bd82/summary.json) | `b26bd82` | `2026-12-11T14:06:18Z` | `9d66b7c739f32a88...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261211T180456Z_9687d0e`](20261211T180456Z_9687d0e/summary.json) | `9687d0e` | `2026-12-11T18:04:56Z` | `5e50c92483e4e9e0...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261211T230811Z_1a13809`](20261211T230811Z_1a13809/summary.json) | `1a13809` | `2026-12-11T23:08:11Z` | `3d31c8bc486d3bb0...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261212T064034Z_9ff74d7`](20261212T064034Z_9ff74d7/summary.json) | `9ff74d7` | `2026-12-12T06:40:34Z` | `66287045f1429711...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261212T101513Z_42a72cf`](20261212T101513Z_42a72cf/summary.json) | `42a72cf` | `2026-12-12T10:15:13Z` | `2b0b4a14a4aa7eaf...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261212T182731Z_d9606e8`](20261212T182731Z_d9606e8/summary.json) | `d9606e8` | `2026-12-12T18:27:31Z` | `499b64eecbad5310...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
| [`20261212T190133Z_7c5b875`](20261212T190133Z_7c5b875/summary.json) | `7c5b875` | `2026-12-12T19:01:33Z` | `d4c693745929be55...` | `ok` / `ok` / `error` | `4 calendars` | `accepted` |
