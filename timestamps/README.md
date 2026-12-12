# Public Cryptographic Timestamps (`serious-integers-public`)

Each directory below holds an independent 3-layer timestamp bundle proving the exact Git commit SHA, tree SHA, and file-by-file SHA-256 manifest of `artuskg/serious-integers-public` existed no later than the recorded UTC time:

1. **OpenTimestamps (`.ots`):** Bitcoin blockchain Merkle proof (zero-trust; verify offline with `ots verify manifest.txt.ots` after upgrading once Bitcoin confirms).
2. **RFC 3161 (`.tsr`):** Signed X.509 timestamp tokens from DigiCert and FreeTSA (inspect with `openssl ts -reply -in manifest.txt.digicert.tsr -text`).
3. **Software Heritage (`software_heritage_receipt.json`):** Independent Inria/UNESCO Save Code Now archival receipt for `https://github.com/artuskg/serious-integers-public`.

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
