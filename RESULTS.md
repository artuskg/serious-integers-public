<!-- Generated deterministically by tools/render_results.py from results.jsonl. Do not hand-edit. -->
# Numbered results ledger

[Overview](README.md) · [Status by statement](STATUS.md) · [Reproduce three worked examples](REPRODUCE.md) · [Working claim register](CLAIMS.md) · [Machine index](llms.txt) · [Schema](schema/result-v1.schema.json)

Every entry below carries a permanent identifier (`SI-Rxxxx` for results, `SI-Pxxxx` for declared external premises). Display labels (`evidence`, `review`, `conditional_on`, `audit_state`, `closure_credit`) are computed strictly from pinned receipts and verified by `tools/verify_archive.py`. Withdrawn, superseded, and refuted entries retain their permanent IDs and history.

- **Disclosure policy:** Audit entries record model family names only (`Astra`, `Fable`, `Carbon`, `Opus`, or `Human`). Internal AI review is not independent human peer review.
- **Kernel verification policy:** `Kernel verified · publicly replayable` requires a public replay package reproducible from a clean clone; `Kernel verified · private receipt` records an internal kernel replay whose full replay bundle is not yet packaged publicly.
- **Working register:** Export-cleared claims that have not yet passed all numbered-result promotion gates remain indexed in [CLAIMS.md](CLAIMS.md) and [STATUS.md](STATUS.md).

## Current ledger state

No individual statement has been assigned a permanent `SI-Rxxxx` number yet while promotion receipts (statement-hash audit pins, prior-art checks, and triviality records) are backfilled. Starting with zero numbered entries is intentional: no display badge is minted without pinned receipts.

For verifiable worked examples available right now, see [REPRODUCE.md](REPRODUCE.md) and the full working claim register in [CLAIMS.md](CLAIMS.md).
