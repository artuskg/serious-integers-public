#!/usr/bin/env python3
"""Deterministic, stdlib-only renderer for the public Research Archive.

Reads `results.jsonl`, derives every epistemic display field strictly from pinned
evidence (never trusting hand-edited badges), and renders:
  - `RESULTS.md`: generated numbered results & premises ledger
  - `llms.txt`: concise machine-readable index
  - `data/results.json`: normalized JSON catalogue for static portals

Use `--check` in CI to assert byte-identical regeneration with zero drift.
"""
from __future__ import annotations

import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import sys

STANDARD_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ALLOWED_FAMILIES = frozenset({"Astra", "Fable", "Carbon", "Opus", "Human"})
SECTION_ORDER = (
    "Unconditional results",
    "Conditional results",
    "Negative results, obstructions & counterexamples",
    "Reproductions & audits",
    "External imports",
    "Declared external premises (SI-P)",
    "Withdrawn, refuted & superseded history",
)
GENERATED_BANNER = "<!-- Generated deterministically by tools/render_results.py from results.jsonl. Do not hand-edit. -->\n"


def compute_statement_sha256(statement: str, hypotheses: list[str], exclusions: list[str]) -> str:
    """Canonical SHA-256 digest binding statement, hypotheses, and exclusions."""
    payload = json.dumps(
        {
            "exclusions": list(exclusions),
            "hypotheses": list(hypotheses),
            "statement": statement,
        },
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    ).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def load_results_jsonl(path: Path) -> list[dict[str, object]]:
    """Load `results.jsonl`; fail closed if the canonical ledger file is missing."""
    if not path.is_file():
        raise FileNotFoundError(f"Missing canonical ledger file: {path}")
    raw = path.read_text(encoding="utf-8")
    records: list[dict[str, object]] = []
    for lineno, line in enumerate(raw.splitlines(), 1):
        if not line.strip():
            continue
        obj = json.loads(line)
        if not isinstance(obj, dict):
            raise ValueError(f"{path}:{lineno}: expected JSON object")
        records.append(obj)
    return records


def load_gates(root: Path) -> dict[str, set] | None:
    """Load `data/gates.json` if present so closure_credit is identical across build and verify."""
    gpath = root / "data" / "gates.json"
    if not gpath.is_file():
        return None
    raw = json.loads(gpath.read_text(encoding="utf-8"))
    return {
        "anchors": set(raw.get("anchors", [])),
        "c_anchors": set(raw.get("c_anchors", [])),
        "d_anchors": set(raw.get("d_anchors", [])),
        "kernel": {int(x) for x in raw.get("kernel", [])},
        "paper_only": {int(x) for x in raw.get("paper_only", [])},
        "conditional": {int(x) for x in raw.get("conditional", [])},
        "d_files": {int(x) for x in raw.get("d_files", [])},
    }


def compute_derived(
    record: dict[str, object],
    by_id: dict[str, dict[str, object]],
    gates: dict[str, set[int]] | None = None,
    root: Path | None = None,
) -> dict[str, object]:
    """Compute all public display fields solely from pinned evidence.

    This function never reads `record['derived']`. A status can only be earned
    by pinned evidence; missing or stale receipts lower the computed label.
    """
    kind = str(record["kind"])
    statement_sha = str(record["statement_sha256"])
    expected_sha = compute_statement_sha256(
        str(record["statement"]),
        list(record.get("hypotheses", [])),
        list(record.get("exclusions", [])),
    )
    digest_ok = statement_sha == expected_sha

    audits = list(record.get("audits", []))
    current_passing = [
        a for a in audits
        if a.get("statement_sha256") == statement_sha and a.get("outcome") == "passed"
    ]
    stale_audits = [
        a for a in audits
        if a.get("statement_sha256") != statement_sha
    ]
    current_referees = [
        a for a in current_passing
        if a.get("role") in {"ai_referee", "human_external"}
    ]

    if kind == "premise":
        audit_state = "current"
    elif not digest_ok or (stale_audits and not current_referees):
        audit_state = "statement_changed_since_audit"
    elif current_referees:
        audit_state = "current"
    else:
        audit_state = "unverified"

    human_reviewed = any(a.get("role") == "human_external" for a in current_passing)
    ai_families = sorted({
        str(a["family"])
        for a in current_passing
        if a.get("family") in (ALLOWED_FAMILIES - {"Human"})
    })
    if kind == "premise":
        review_label = "Declared premise (not claimed proved here)"
    elif human_reviewed:
        review_label = "Human external review"
    elif current_referees and ai_families:
        plural = "family" if len(ai_families) == 1 else "families"
        review_label = f"Internal AI review ({len(ai_families)} {plural}: {', '.join(ai_families)})"
    else:
        review_label = "Unreviewed"

    lean = dict(record.get("lean", {}))
    replay_mode = str(lean.get("replay_mode", "none"))
    raw_axioms = lean.get("axioms")
    axioms_valid = isinstance(raw_axioms, list) and all(isinstance(x, str) for x in raw_axioms)
    lean_axioms = set(raw_axioms) if axioms_valid else set()
    public_files_ok = True
    if replay_mode == "publicly_replayable":
        public_files_ok = bool(lean.get("receipt_path"))
        if public_files_ok and root is not None:
            lean_file = str(lean.get("file", ""))
            rec_file = str(lean.get("receipt_path", ""))
            public_files_ok = (
                bool(lean_file)
                and (root / lean_file).is_file()
                and bool(rec_file)
                and (root / rec_file).is_file()
            )
    lean_clean = (
        replay_mode in {"publicly_replayable", "private_receipt"}
        and axioms_valid
        and bool(lean.get("declaration"))
        and bool(lean.get("file"))
        and bool(lean.get("toolchain"))
        and bool(lean.get("receipt_sha256"))
        and lean_axioms <= STANDARD_LEAN_AXIOMS
        and public_files_ok
    )
    spec_ok = any(
        a.get("role") in {"spec_alignment", "ai_referee", "human_external"}
        for a in current_passing
    )
    evidence_items = list(record.get("evidence", []))
    has_script = any(e.get("kind") == "script" for e in evidence_items)

    if kind == "premise":
        evidence_label = "Premise"
    elif lean_clean and spec_ok and digest_ok:
        evidence_label = (
            "Kernel verified · publicly replayable"
            if replay_mode == "publicly_replayable"
            else "Kernel verified · private receipt"
        )
    elif has_script and audit_state == "current":
        evidence_label = "Checked certificate"
    elif audit_state == "current":
        evidence_label = "Paper argument"
    else:
        evidence_label = "Pending"

    # Transitive conditionality over `requires` plus declared hypotheses.
    cond: list[str] = []
    for hyp in record.get("hypotheses", []):
        h = str(hyp).strip()
        if h and h.lower() != "none":
            cond.append(h)

    visited: set[str] = set()
    queue: deque[str] = deque(str(r) for r in record.get("requires", []))
    while queue:
        dep = queue.popleft()
        if dep in visited:
            continue
        visited.add(dep)
        target = by_id.get(dep)
        if target is None:
            cond.append(f"unresolved:{dep}")
            continue
        t_kind = str(target.get("kind", ""))
        t_life = str(target.get("lifecycle", {}).get("state", "active"))
        t_sha = str(target.get("statement_sha256", ""))
        t_ref = any(
            a.get("statement_sha256") == t_sha
            and a.get("outcome") == "passed"
            and a.get("role") in {"ai_referee", "human_external"}
            for a in target.get("audits", [])
        )
        if t_kind == "premise" or t_life != "active" or not t_ref:
            cond.append(dep)
        for t_hyp in target.get("hypotheses", []):
            th = str(t_hyp).strip()
            if th and th.lower() != "none":
                cond.append(f"{dep}:{th}")
        t_dep_rev = str(target.get("dependency_review", "unknown"))
        if t_kind != "premise" and t_dep_rev != "complete":
            cond.append(f"{dep}:dependency_review:{t_dep_rev}")
        for sub in target.get("requires", []):
            if str(sub) not in visited:
                queue.append(str(sub))

    dep_rev = str(record.get("dependency_review", "unknown"))
    if kind != "premise" and dep_rev != "complete":
        cond.append(f"dependency_review:{dep_rev}")
    conditional_on = sorted(dict.fromkeys(cond))

    lifecycle_state = str(record.get("lifecycle", {}).get("state", "active"))
    triviality_state = str(record.get("triviality", {}).get("state", "pending"))
    scope = str(record.get("scope", ""))
    rows = list(record.get("rows", []))

    closure_credit = "none"
    if (
        gates is not None
        and lifecycle_state == "active"
        and kind in {"theorem", "equivalence"}
        and scope == "universal"
        and triviality_state == "passed"
        and len(rows) == 1
    ):
        row = int(rows[0])
        if row in gates.get("d_files", set()) and evidence_label.startswith("Kernel verified"):
            closure_credit = f"Gate D whole-file (Row {row:02d})"
        elif row in gates.get("kernel", set()) and evidence_label.startswith("Kernel verified"):
            closure_credit = f"Gate C kernel whole-file (Row {row:02d})"

    provenance = str(record.get("provenance", "original"))
    if lifecycle_state in {"refuted", "withdrawn", "superseded"}:
        section = "Withdrawn, refuted & superseded history"
    elif kind == "premise":
        section = "Declared external premises (SI-P)"
    elif kind in {"counterexample", "obstruction"}:
        section = "Negative results, obstructions & counterexamples"
    elif provenance == "reproduction":
        section = "Reproductions & audits"
    elif provenance == "external_import":
        section = "External imports"
    elif conditional_on:
        section = "Conditional results"
    else:
        section = "Unconditional results"

    return {
        "audit_state": audit_state,
        "closure_credit": closure_credit,
        "conditional_on": conditional_on,
        "evidence_label": evidence_label,
        "review_label": review_label,
        "section": section,
    }


def render_results_md(records: list[dict[str, object]]) -> str:
    """Render `RESULTS.md` deterministically from normalized records."""
    lines = [
        "# Numbered results ledger",
        "",
        "[Overview](README.md) · [Status by statement](STATUS.md) · [Reproduce three worked examples](REPRODUCE.md) · [Working claim register](CLAIMS.md) · [Machine index](llms.txt) · [Schema](schema/result-v1.schema.json)",
        "",
        "Every entry below carries a permanent identifier (`SI-Rxxxx` for results, `SI-Pxxxx` for declared external premises). "
        "Display labels (`evidence`, `review`, `conditional_on`, `audit_state`, `closure_credit`) are computed strictly from pinned receipts "
        "and verified by `tools/verify_archive.py`. Withdrawn, superseded, and refuted entries retain their permanent IDs and history.",
        "",
        "- **Disclosure policy:** Audit entries record model family names only (`Astra`, `Fable`, `Carbon`, `Opus`, or `Human`). Internal AI review is not independent human peer review.",
        "- **Kernel verification policy:** `Kernel verified · publicly replayable` requires a public replay package reproducible from a clean clone; `Kernel verified · private receipt` records an internal kernel replay whose full replay bundle is not yet packaged publicly.",
        "- **Working register:** Export-cleared claims that have not yet passed all numbered-result promotion gates remain indexed in [CLAIMS.md](CLAIMS.md) and [STATUS.md](STATUS.md).",
        "",
    ]

    if not records:
        lines.extend([
            "## Current ledger state",
            "",
            "No individual statement has been assigned a permanent `SI-Rxxxx` number yet while promotion receipts (statement-hash audit pins, prior-art checks, and triviality records) are backfilled. "
            "Starting with zero numbered entries is intentional: no display badge is minted without pinned receipts.",
            "",
            "For verifiable worked examples available right now, see [REPRODUCE.md](REPRODUCE.md) and the full working claim register in [CLAIMS.md](CLAIMS.md).",
            "",
        ])
        return GENERATED_BANNER + "\n".join(lines)

    by_section: dict[str, list[dict[str, object]]] = {s: [] for s in SECTION_ORDER}
    for rec in records:
        sec = str(rec["derived"]["section"])
        by_section.setdefault(sec, []).append(rec)

    lines.extend([
        "## Index",
        "",
        "| ID | Rev | Title | Kind | Provenance | Evidence | Review | Audit state | Closure credit | Lifecycle |",
        "| --- | ---: | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for rec in records:
        d = rec["derived"]
        rid = rec["id"]
        anchor = str(rid).lower()
        lines.append(
            f"| [`{rid}`](#{anchor}) | {rec['revision']} | {rec['title']} | `{rec['kind']}` | `{rec['provenance']}` | "
            f"{d['evidence_label']} | {d['review_label']} | `{d['audit_state']}` | {d['closure_credit']} | `{rec['lifecycle']['state']}` |"
        )
    lines.append("")

    for sec in SECTION_ORDER:
        group = by_section.get(sec, [])
        if not group:
            continue
        lines.extend([f"## {sec}", ""])
        for rec in group:
            d = rec["derived"]
            rid = rec["id"]
            rows_str = ", ".join(f"Row {r:02d}" for r in rec["rows"]) if rec["rows"] else "General / cross-row"
            cond_str = "; ".join(d["conditional_on"]) if d["conditional_on"] else "None declared"
            lines.extend([
                f"### {rid}",
                "",
                f"**{rec['title']}** (`rev {rec['revision']}` · source `{rec['source_claim']}` rev `{rec['source_revision']}` · `{rows_str}`)",
                "",
                f"- **Statement:** {rec['statement']}",
                f"- **Statement SHA-256:** `{rec['statement_sha256']}`",
                f"- **Evidence:** {d['evidence_label']} · **Review:** {d['review_label']} · **Audit state:** `{d['audit_state']}`",
                f"- **Provenance:** `{rec['provenance']}` · **Scope:** `{rec['scope']}` · **Closure credit:** {d['closure_credit']}",
                f"- **Conditional on:** {cond_str}",
                f"- **Lifecycle:** `{rec['lifecycle']['state']}`"
                + (f" — {rec['lifecycle']['reason']}" if rec["lifecycle"].get("reason") else ""),
            ])
            if rec.get("exclusions"):
                lines.append(f"- **Exclusions:** {'; '.join(rec['exclusions'])}")
            if rec.get("evidence"):
                link_parts = []
                for e in rec["evidence"]:
                    epath = str(e["path"])
                    if e.get("span"):
                        q = "?plain=1" if epath.endswith(".md") else ""
                        frag = f"{q}#L{e['span']['start']}-L{e['span']['end']}"
                        link_parts.append(f"[`{epath}#L{e['span']['start']}-L{e['span']['end']}`]({epath}{frag})")
                    else:
                        link_parts.append(f"[`{epath}`]({epath})")
                lines.append(f"- **Pinned evidence:** {', '.join(link_parts)}")
            if rec.get("errata"):
                lines.append(f"- **Errata:** {', '.join(rec['errata'])}")
            lines.append("")

    return GENERATED_BANNER + "\n".join(lines).rstrip() + "\n"


def render_llms_txt(records: list[dict[str, object]]) -> str:
    """Render concise machine-readable `llms.txt` index."""
    lines = [
        "# Serious Integers — Research Archive",
        "",
        "> Machine-readable index for the Serious Integers public research archive.",
        "> License: MIT + NO CLAUDE License (MITNC-1.0) for original files; third-party upstream files retain their original licenses (see LICENSE).",
        "",
        "## Core pages",
        "- [README.md](README.md): Overview, generated gate status, and orientation.",
        "- [STATUS.md](STATUS.md): Whole-statement status across all 41 frozen Lean statements.",
        "- [RESULTS.md](RESULTS.md): Generated numbered results ledger (`SI-Rxxxx` / `SI-Pxxxx`).",
        "- [REPRODUCE.md](REPRODUCE.md): Three worked reproducible examples.",
        "- [CLAIMS.md](CLAIMS.md): Working claim register linked to exact source spans.",
        "- [METHODS.md](METHODS.md): Epistemic labels, review methodology, and limits.",
        "- [VERIFY.md](VERIFY.md): Verification and reproduction guide.",
        "- [timestamps/README.md](timestamps/README.md): 3-layer cryptographic timestamp bundles.",
        "- [LICENSE](LICENSE): Licensing terms and third-party notices.",
        "",
        "## Machine-readable artifacts",
        "- [results.jsonl](results.jsonl): Canonical newline-delimited JSON numbered results.",
        "- [data/results.json](data/results.json): Normalized JSON array with computed evidence labels.",
        "- [schema/result-v1.schema.json](schema/result-v1.schema.json): JSON Schema for result records.",
        "- [schema/release-v1.schema.json](schema/release-v1.schema.json): JSON Schema for immutable release manifests.",
        "- [tools/render_results.py](tools/render_results.py): Deterministic stdlib-only renderer (`--check`).",
        "- [tools/verify_archive.py](tools/verify_archive.py): Independent stdlib-only integrity verifier (`--self-test`).",
        "",
        f"## Numbered entries ({len(records)})",
    ]
    if not records:
        lines.append("- None admitted yet; see CLAIMS.md and REPRODUCE.md.")
    else:
        for rec in records:
            d = rec["derived"]
            lines.append(
                f"- {rec['id']} (rev {rec['revision']}): {rec['title']} "
                f"[{d['evidence_label']} | {d['audit_state']} | {rec['lifecycle']['state']}]"
            )
    lines.append("")
    return "\n".join(lines)


def build_outputs(root: Path, gates: dict[str, set[int]] | None = None) -> dict[str, bytes]:
    """Compute exact bytes for `RESULTS.md`, `llms.txt`, and `data/results.json`."""
    resolved_gates = gates if gates is not None else load_gates(root)
    records = load_results_jsonl(root / "results.jsonl")
    by_id = {str(r["id"]): r for r in records}
    normalized: list[dict[str, object]] = []
    for rec in records:
        copy = dict(rec)
        copy["derived"] = compute_derived(copy, by_id, gates=resolved_gates, root=root)
        normalized.append(copy)
    return {
        "RESULTS.md": render_results_md(normalized).encode("utf-8"),
        "llms.txt": render_llms_txt(normalized).encode("utf-8"),
        "data/results.json": (json.dumps(normalized, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8"),
    }


def write_or_check(root: Path, *, check: bool = False, gates: dict[str, set[int]] | None = None) -> int:
    outputs = build_outputs(root, gates=gates)
    drifts: list[str] = []
    for rel, content in outputs.items():
        target = root / rel
        if check:
            if not target.is_file() or target.read_bytes() != content:
                drifts.append(rel)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
    if check:
        if drifts:
            print(f"DRIFT detected in generated archive files: {', '.join(drifts)}", file=sys.stderr)
            return 1
        print(f"OK render_results --check: {len(outputs)} generated files match byte-for-byte")
        return 0
    print(f"Rendered {', '.join(sorted(outputs))}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("."), help="Public archive root directory")
    parser.add_argument("--check", action="store_true", help="Fail if generated files differ from disk")
    args = parser.parse_args()
    return write_or_check(args.root.resolve(), check=args.check)


if __name__ == "__main__":
    sys.exit(main())
