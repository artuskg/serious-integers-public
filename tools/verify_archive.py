#!/usr/bin/env python3
"""Independent stdlib-only integrity verifier and mutation self-test for the public Research Archive.

Blocking checks implemented (zero external dependencies):
  1. Schema & permanent identifier integrity (unique IDs, monotonic revision, no deleted/re-pointed IDs vs previous tag).
  2. Derived status verification (recomputed labels must equal recorded/displayed labels; no hand-raised badges).
  3. Cryptographic hash pins (statement_sha256 and pinned evidence/receipt files or spans).
  4. Zero drift (byte-identical regeneration of RESULTS.md, llms.txt, data/results.json, plus README vs STATUS agreement).
  5. Optional CHECKSUMS.sha256 exact coverage of tracked files.
  6. Hand-written page guard (README status numbers live only inside GENERATED_STATUS markers).
  7. Generic public secret/privacy scan (no private denylist digests published).
  8. Timestamp bundle sanity check (manifest SHA-256 and OTS v1 header/digest match).
  9. `--self-test` negative mutation suite (verifies every seeded bad input is rejected).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import render_results as rr

ID_RE = re.compile(r"^[A-Z]{2,8}-[RP][0-9]{4}$")
CLAIM_RE = re.compile(r"^CLM-[A-Z0-9]+(?:-[A-Z0-9]+)*-[0-9]+$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
DATE_RE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}$")
OTS_MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"

KINDS = {"theorem", "implication", "equivalence", "obstruction", "counterexample", "premise"}
SCOPES = {"universal", "class", "instance", "finite_test"}
PROVENANCES = {"original", "informed", "external_import", "reproduction"}
DEP_REVIEWS = {"complete", "partial", "unknown"}
AUDIT_ROLES = {"originator", "ai_referee", "spec_alignment", "human_external"}
AUDIT_OUTCOMES = {"passed", "qualified", "refuted", "pending"}
REPLAY_MODES = {"publicly_replayable", "private_receipt", "none"}
LIFECYCLES = {"active", "superseded", "refuted", "withdrawn"}
PRIOR_ART_STATES = {"passed", "known_literature", "pending", "not_applicable"}
TRIVIALITY_STATES = {"passed", "narrower_statement", "pending", "not_applicable"}
PROJECT_RE = re.compile(r"^[A-Z]{2,8}$")
EVIDENCE_KINDS = {"proof", "script", "receipt", "lean", "erratum"}

GENERIC_SECRET_PATTERNS = (
    ("aws_access_key", re.compile(r"\bAKIA[0-9A-Z]{16}\b")),
    ("private_key_pem", re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----")),
    ("local_home_path", re.compile(r"(?:^|[\s(`'\"])/" + r"(?:Users|home)/[A-Za-z0-9._-]+/")),
    ("ec2_instance_id", re.compile(r"\bi-[0-9a-f]{17}\b")),
    ("openai_resp_id", re.compile(r"\bresp_[0-9a-f]{20,}\b")),
)


def _safe_rel_file(root: Path, rel: str) -> Path:
    parts = PurePosixPath(rel).parts
    if not parts or rel.startswith("/") or ".." in parts or ".git" in parts:
        raise ValueError(f"Unsafe relative path: {rel!r}")
    resolved_root = root.resolve()
    target = (resolved_root / rel).resolve()
    if not target.is_relative_to(resolved_root):
        raise ValueError(f"Path escapes archive root: {rel!r}")
    return target


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _verify_pinned_file(root: Path, rel: str, expected_sha256: str, span: dict | None = None) -> str | None:
    try:
        target = _safe_rel_file(root, rel)
    except ValueError as exc:
        return str(exc)
    if not target.is_file():
        return f"Missing pinned file: {rel}"
    raw = target.read_bytes()
    if span is not None:
        start, end = int(span["start"]), int(span["end"])
        lines = raw.splitlines(keepends=True)
        if start < 1 or end < start or end > len(lines):
            return f"Invalid span {start}-{end} for {rel} ({len(lines)} lines)"
        actual = _sha256_bytes(b"".join(lines[start - 1 : end]))
    else:
        actual = _sha256_bytes(raw)
    if actual != expected_sha256:
        return f"SHA-256 mismatch at {rel}: got {actual}, expected {expected_sha256}"
    return None


def validate_record_schema(rec: dict[str, object]) -> list[str]:
    errors: list[str] = []
    req = {
        "schema_version", "id", "revision", "project", "source_claim", "source_revision",
        "kind", "scope", "title", "statement", "hypotheses", "exclusions",
        "statement_sha256", "rows", "provenance", "upstream_pins", "prior_art",
        "triviality", "requires", "dependency_review", "audits", "lean",
        "lifecycle", "evidence", "errata", "derived",
    }
    missing = req - set(rec.keys())
    extra = set(rec.keys()) - req
    if missing:
        errors.append(f"{rec.get('id', '?')}: missing fields {sorted(missing)}")
    if extra:
        errors.append(f"{rec.get('id', '?')}: unexpected fields {sorted(extra)}")
    if errors:
        return errors

    rid = str(rec["id"])
    if rec["schema_version"] != "result-v1":
        errors.append(f"{rid}: schema_version must be 'result-v1'")
    if not ID_RE.fullmatch(rid):
        errors.append(f"{rid}: invalid permanent id format")
    if type(rec["revision"]) is not int or rec["revision"] < 1:
        errors.append(f"{rid}: revision must be positive int")
    if not isinstance(rec["project"], str) or not PROJECT_RE.fullmatch(rec["project"]):
        errors.append(f"{rid}: invalid project")
    if not CLAIM_RE.fullmatch(str(rec["source_claim"])):
        errors.append(f"{rid}: invalid source_claim")
    if type(rec["source_revision"]) is not int or rec["source_revision"] < 1:
        errors.append(f"{rid}: source_revision must be positive int")
    if rec["kind"] not in KINDS:
        errors.append(f"{rid}: invalid kind {rec['kind']!r}")
    if rec["scope"] not in SCOPES:
        errors.append(f"{rid}: invalid scope {rec['scope']!r}")
    if not isinstance(rec["title"], str) or not rec["title"].strip():
        errors.append(f"{rid}: empty title")
    if not isinstance(rec["statement"], str) or not rec["statement"].strip():
        errors.append(f"{rid}: empty statement")
    if not isinstance(rec["rows"], list) or len(set(rec["rows"])) != len(rec["rows"]) or not all(
        type(r) is int and 1 <= r <= 41 for r in rec["rows"]
    ):
        errors.append(f"{rid}: invalid rows")
    if rec["provenance"] not in PROVENANCES:
        errors.append(f"{rid}: invalid provenance {rec['provenance']!r}")
    if rec["dependency_review"] not in DEP_REVIEWS:
        errors.append(f"{rid}: invalid dependency_review")
    if not SHA256_RE.fullmatch(str(rec["statement_sha256"])):
        errors.append(f"{rid}: invalid statement_sha256")

    pa = rec["prior_art"]
    if (not isinstance(pa, dict) or not (set(pa) <= {"state", "date", "receipt", "note"})
            or pa.get("state") not in PRIOR_ART_STATES or not DATE_RE.fullmatch(str(pa.get("date", "")))):
        errors.append(f"{rid}: invalid prior_art")
    tr = rec["triviality"]
    if (not isinstance(tr, dict) or not (set(tr) <= {"state", "date", "receipt", "note"})
            or tr.get("state") not in TRIVIALITY_STATES or not DATE_RE.fullmatch(str(tr.get("date", "")))):
        errors.append(f"{rid}: invalid triviality")
    for pin in rec["upstream_pins"]:
        if (not isinstance(pin, dict) or not (set(pin) <= {"source", "commit", "license", "note"})
                or not pin.get("source") or not isinstance(pin.get("commit"), str) or len(pin["commit"]) < 7):
            errors.append(f"{rid}: invalid upstream_pins entry")

    lc = rec["lifecycle"]
    if (not isinstance(lc, dict) or not (set(lc) <= {"state", "reason", "superseded_by", "erratum_ref"})
            or lc.get("state") not in LIFECYCLES):
        errors.append(f"{rid}: invalid lifecycle")
    lean = rec["lean"]
    if (not isinstance(lean, dict)
            or not (set(lean) <= {"replay_mode", "declaration", "file", "toolchain", "axioms", "receipt_path", "receipt_sha256"})
            or lean.get("replay_mode") not in REPLAY_MODES):
        errors.append(f"{rid}: invalid lean object")
    elif lean.get("receipt_sha256") and not SHA256_RE.fullmatch(str(lean["receipt_sha256"])):
        errors.append(f"{rid}: invalid lean.receipt_sha256")

    for ev in rec["evidence"]:
        if (not isinstance(ev, dict) or not (set(ev) <= {"path", "span", "sha256", "kind"})
                or not ev.get("path") or not SHA256_RE.fullmatch(str(ev.get("sha256", "")))):
            errors.append(f"{rid}: invalid evidence entry")
        elif ev.get("kind") is not None and ev["kind"] not in EVIDENCE_KINDS:
            errors.append(f"{rid}: invalid evidence kind {ev['kind']!r}")

    for a in rec["audits"]:
        if not isinstance(a, dict) or not (set(a) <= {"role", "family", "outcome", "date", "statement_sha256", "receipt_path", "receipt_sha256"}):
            errors.append(f"{rid}: unexpected key in audit entry")
            continue
        if a.get("role") not in AUDIT_ROLES:
            errors.append(f"{rid}: invalid audit role {a.get('role')!r}")
        if a.get("family") not in rr.ALLOWED_FAMILIES:
            errors.append(f"{rid}: audit family must be a family name only, got {a.get('family')!r}")
        if a.get("outcome") not in AUDIT_OUTCOMES:
            errors.append(f"{rid}: invalid audit outcome {a.get('outcome')!r}")
        if not DATE_RE.fullmatch(str(a.get("date", ""))):
            errors.append(f"{rid}: invalid audit date")
        if not SHA256_RE.fullmatch(str(a.get("statement_sha256", ""))):
            errors.append(f"{rid}: invalid audit statement_sha256")

    der = rec["derived"]
    if not isinstance(der, dict) or set(der) != {"evidence_label", "review_label", "conditional_on", "audit_state", "closure_credit", "section"}:
        errors.append(f"{rid}: invalid derived object")

    return errors


def _extract_gate_counts(text: str) -> dict[str, str]:
    found: dict[str, str] = {}
    m_ka = re.search(
        r"(?:kernel-compiled count is|Gate C\s*·\s*kernel[^|\n]*\|)\s*\*\*(\d+/6)\*\*",
        text,
        re.I,
    )
    if m_ka:
        found["gate_c_kernel_anchors"] = m_ka.group(1)
    m_k = re.search(
        r"(?:kernel-compiled count is[^\n]*?|Gate C\s*·\s*kernel[^|\n]*\|[^|\n]*\|)\s*\*\*(\d+/41)\*\*",
        text,
        re.I,
    )
    if m_k:
        found["gate_c_kernel_files"] = m_k.group(1)
    m_p = re.search(
        r"(?:inclusive paper tally is[^\n]*?|Gate C\s*·\s*inclusive paper[^|\n]*\|[^|\n]*\|)\s*\*\*(\d+/41)\*\*",
        text,
        re.I,
    )
    if m_p:
        found["gate_c_paper_files"] = m_p.group(1)
    m_da = re.search(r"Gate D[^\n]*?\*\*(\d+/6)\*\*", text, re.I)
    if m_da:
        found["gate_d_anchors"] = m_da.group(1)
    m_d = re.search(r"Gate D[^\n]*?\*\*(\d+/41)\*\*", text, re.I)
    if m_d:
        found["gate_d_files"] = m_d.group(1)
    return found


def verify_readme_status_agreement(root: Path) -> list[str]:
    """Ensure README and STATUS exist, markers are intact, and both anchor & file counts match."""
    errors: list[str] = []
    readme_p = root / "README.md"
    status_p = root / "STATUS.md"
    if not readme_p.is_file():
        errors.append("Missing required README.md")
    if not status_p.is_file():
        errors.append("Missing required STATUS.md")
    if errors:
        return errors
    readme = readme_p.read_text(encoding="utf-8")
    status = status_p.read_text(encoding="utf-8")
    begin_tag = "<!-- BEGIN:GENERATED_STATUS -->"
    end_tag = "<!-- END:GENERATED_STATUS -->"
    if begin_tag not in readme or end_tag not in readme:
        errors.append("README.md missing GENERATED_STATUS marker block")
        return errors
    before, rest = readme.split(begin_tag, 1)
    block, after = rest.split(end_tag, 1)
    outside = before + "\n" + after
    if re.search(r"\|\s*\*\*Gate C\b", outside):
        errors.append("README.md contains hand-written Gate C table outside GENERATED_STATUS markers")
    r_counts = _extract_gate_counts(block)
    s_counts = _extract_gate_counts(status)
    for key in (
        "gate_c_kernel_anchors",
        "gate_c_kernel_files",
        "gate_c_paper_files",
        "gate_d_anchors",
        "gate_d_files",
    ):
        if key not in r_counts or key not in s_counts:
            errors.append(
                f"Could not extract {key} from README.md ({r_counts.get(key)}) or STATUS.md ({s_counts.get(key)})"
            )
        elif r_counts[key] != s_counts[key]:
            errors.append(
                f"Documentation drift between README.md ({r_counts[key]}) and STATUS.md ({s_counts[key]}) on {key}"
            )
    return errors


def verify_generic_secrets(root: Path) -> list[str]:
    """Generic public secret & host-path scan (never embeds private denylists)."""
    errors: list[str] = []
    scan_targets = [
        root / "README.md",
        root / "STATUS.md",
        root / "RESULTS.md",
        root / "REPRODUCE.md",
        root / "results.jsonl",
        root / "llms.txt",
        root / "data" / "results.json",
    ]
    for p in scan_targets:
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8", errors="ignore")
        rel = p.relative_to(root).as_posix()
        for label, pat in GENERIC_SECRET_PATTERNS:
            if pat.search(text):
                errors.append(f"Generic secret/privacy hit ({label}) in {rel}")
    return errors


def verify_timestamps_offline(root: Path) -> list[str]:
    """Offline structural + digest verification for bundled timestamp directories."""
    errors: list[str] = []
    ts_root = root / "timestamps"
    if not ts_root.is_dir():
        return errors
    for sp in sorted(ts_root.glob("*/summary.json")):
        bdir = sp.parent
        summary = json.loads(sp.read_text(encoding="utf-8"))
        mpath = bdir / "manifest.txt"
        if not mpath.is_file():
            errors.append(f"timestamps/{bdir.name}: missing manifest.txt")
            continue
        actual = _sha256_bytes(mpath.read_bytes())
        expected = summary.get("manifest_sha256")
        if actual != expected:
            errors.append(f"timestamps/{bdir.name}: manifest.txt SHA-256 mismatch")
        for ots_name in ("manifest.txt.ots", "manifest.txt.upgraded.ots"):
            op = bdir / ots_name
            if not op.is_file():
                continue
            raw = op.read_bytes()
            if not raw.startswith(OTS_MAGIC):
                errors.append(f"timestamps/{bdir.name}/{ots_name}: invalid OTS magic")
                continue
            pos = len(OTS_MAGIC) + 2  # version(1) + op_sha256(0x08)
            if len(raw) < pos + 32 or raw[pos : pos + 32].hex() != expected:
                errors.append(f"timestamps/{bdir.name}/{ots_name}: OTS digest mismatch")
    return errors


def verify_checksums_file(root: Path, *, required: bool = False) -> list[str]:
    cpath = root / "CHECKSUMS.sha256"
    if not cpath.is_file():
        return ["Missing CHECKSUMS.sha256"] if required else []
    errors: list[str] = []
    listed: dict[str, str] = {}
    for lineno, line in enumerate(cpath.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not m:
            errors.append(f"CHECKSUMS.sha256:{lineno}: malformed line")
            continue
        digest_hex, rel = m.groups()
        listed[rel] = digest_hex
        err = _verify_pinned_file(root, rel, digest_hex)
        if err:
            errors.append(f"CHECKSUMS.sha256: {err}")
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(root).as_posix()
        if rel.startswith(".git/") or rel == "CHECKSUMS.sha256":
            continue
        if rel not in listed:
            errors.append(f"CHECKSUMS.sha256 missing file: {rel}")
    return errors


def verify_archive(
    root: Path,
    *,
    prev_results: Path | None = None,
    require_checksums: bool = False,
) -> list[str]:
    """Run all blocking public archive integrity checks and return error list."""
    root = root.resolve()
    errors: list[str] = []

    gates = rr.load_gates(root)
    try:
        records = rr.load_results_jsonl(root / "results.jsonl")
    except FileNotFoundError as exc:
        return [str(exc)]
    seen_ids: dict[str, dict[str, object]] = {}
    for rec in records:
        errors.extend(validate_record_schema(rec))
        rid = str(rec.get("id", ""))
        if rid in seen_ids:
            errors.append(f"Duplicate permanent ID: {rid}")
        seen_ids[rid] = rec

    if prev_results is not None:
        if not prev_results.is_file():
            errors.append(f"Explicit --prev-results file not found: {prev_results}")
        else:
            prev_recs = rr.load_results_jsonl(prev_results)
            for old in prev_recs:
                oid = str(old["id"])
                if oid not in seen_ids:
                    errors.append(f"Permanent ID removed since previous release: {oid}")
                    continue
                cur = seen_ids[oid]
                if int(cur["revision"]) < int(old["revision"]):
                    errors.append(f"Permanent ID revision regressed: {oid}")
                if str(cur["source_claim"]) != str(old["source_claim"]):
                    errors.append(f"Permanent ID re-pointed to different source_claim: {oid}")

    for rec in records:
        rid = str(rec["id"])
        expected_stmt_sha = rr.compute_statement_sha256(
            str(rec["statement"]),
            list(rec.get("hypotheses", [])),
            list(rec.get("exclusions", [])),
        )
        if str(rec["statement_sha256"]) != expected_stmt_sha:
            errors.append(f"{rid}: statement_sha256 does not match statement/hypotheses/exclusions")

        computed = rr.compute_derived(rec, seen_ids, gates=gates, root=root)
        if rec.get("derived") != computed:
            errors.append(
                f"{rid}: derived status mismatch (recorded={rec.get('derived')}, computed={computed})"
            )

        for ev in rec.get("evidence", []):
            err = _verify_pinned_file(root, str(ev["path"]), str(ev["sha256"]), ev.get("span"))
            if err:
                errors.append(f"{rid} evidence: {err}")
        for au in rec.get("audits", []):
            if au.get("receipt_path") and au.get("receipt_sha256"):
                err = _verify_pinned_file(root, str(au["receipt_path"]), str(au["receipt_sha256"]))
                if err:
                    errors.append(f"{rid} audit receipt: {err}")
        lean = rec.get("lean", {})
        if lean.get("replay_mode") == "publicly_replayable":
            if not lean.get("file"):
                errors.append(f"{rid} lean: publicly_replayable requires lean.file")
            else:
                try:
                    lf = _safe_rel_file(root, str(lean["file"]))
                    if not lf.is_file():
                        errors.append(f"{rid} lean: missing public Lean file {lean['file']}")
                except ValueError as exc:
                    errors.append(f"{rid} lean: {exc}")
            if not lean.get("receipt_path") or not lean.get("receipt_sha256"):
                errors.append(f"{rid} lean: publicly_replayable requires receipt_path and receipt_sha256")
            else:
                err = _verify_pinned_file(root, str(lean["receipt_path"]), str(lean["receipt_sha256"]))
                if err:
                    errors.append(f"{rid} lean receipt: {err}")
            if not isinstance(lean.get("axioms"), list):
                errors.append(f"{rid} lean: publicly_replayable requires explicit axioms list")
        elif lean.get("receipt_path") and lean.get("receipt_sha256"):
            err = _verify_pinned_file(root, str(lean["receipt_path"]), str(lean["receipt_sha256"]))
            if err:
                errors.append(f"{rid} lean receipt: {err}")

    # Zero-drift check on rendered outputs.
    outputs = rr.build_outputs(root, gates=gates)
    for rel, expected_bytes in outputs.items():
        target = root / rel
        if not target.is_file() or target.read_bytes() != expected_bytes:
            errors.append(f"Generated file drift or missing: {rel}")

    errors.extend(verify_readme_status_agreement(root))
    errors.extend(verify_generic_secrets(root))
    errors.extend(verify_timestamps_offline(root))
    errors.extend(verify_checksums_file(root, required=require_checksums))
    return errors


def _sample_valid_fixture(base: Path) -> dict[str, object]:
    proof_p = base / "attacks" / "demo_proof.md"
    proof_p.parent.mkdir(parents=True, exist_ok=True)
    proof_bytes = b"Line 1: proof body\nLine 2: QED\n"
    proof_p.write_bytes(proof_bytes)
    proof_sha = _sha256_bytes(proof_bytes)

    stmt = "For every n >= 1, 2n is even."
    hyps = ["none"]
    excls = ["n = 0"]
    stmt_sha = rr.compute_statement_sha256(stmt, hyps, excls)

    rec: dict[str, object] = {
        "schema_version": "result-v1",
        "id": "SI-R0001",
        "revision": 1,
        "project": "SI",
        "source_claim": "CLM-DEMO-1",
        "source_revision": 1,
        "kind": "theorem",
        "scope": "universal",
        "title": "Demo parity theorem",
        "statement": stmt,
        "hypotheses": hyps,
        "exclusions": excls,
        "statement_sha256": stmt_sha,
        "rows": [1],
        "provenance": "original",
        "upstream_pins": [],
        "prior_art": {"state": "passed", "date": "2026-12-26"},
        "triviality": {"state": "passed", "date": "2026-12-26"},
        "requires": [],
        "dependency_review": "complete",
        "audits": [
            {
                "role": "originator",
                "family": "Fable",
                "outcome": "passed",
                "date": "2026-12-26",
                "statement_sha256": stmt_sha,
            },
            {
                "role": "ai_referee",
                "family": "Astra",
                "outcome": "passed",
                "date": "2026-12-26",
                "statement_sha256": stmt_sha,
            },
        ],
        "lean": {"replay_mode": "none"},
        "lifecycle": {"state": "active"},
        "evidence": [{"path": "attacks/demo_proof.md", "sha256": proof_sha, "kind": "proof"}],
        "errata": [],
        "derived": {},
    }
    rec["derived"] = rr.compute_derived(rec, {"SI-R0001": rec})
    (base / "results.jsonl").write_text(json.dumps(rec, sort_keys=True) + "\n", encoding="utf-8")
    (base / "STATUS.md").write_text(
        "# Research status\n\n"
        "The kernel-compiled count is **1/6** anchors and **2/41** files. "
        "The inclusive paper tally is **3/41** files. Gate D stands at **0/6** anchors and **0/41** files.\n",
        encoding="utf-8",
    )
    (base / "README.md").write_text(
        "# Demo\n\n"
        "<!-- BEGIN:GENERATED_STATUS -->\n"
        "| Evidence | Canonical anchors | Whole files |\n"
        "| --- | --- | --- |\n"
        "| **Gate C · kernel** | **1/6** | **2/41** |\n"
        "| **Gate C · inclusive paper** | **1/6** | **3/41** |\n"
        "| **Gate D** | **0/6** | **0/41** |\n"
        "<!-- END:GENERATED_STATUS -->\n",
        encoding="utf-8",
    )
    rr.write_or_check(base, check=False)
    return rec


def run_mutation_self_tests() -> list[str]:
    """Run negative mutation controls verifying every seeded failure mode is caught."""
    failures: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        # Control 0: Clean fixture MUST PASS.
        base_dir = root / "clean"
        base_dir.mkdir()
        rec = _sample_valid_fixture(base_dir)
        errs = verify_archive(base_dir)
        if errs:
            return [f"Clean self-test fixture unexpectedly failed: {errs}"]

        def expect_fail(name: str, mutator) -> None:
            d = root / name
            d.mkdir()
            cur = _sample_valid_fixture(d)
            prev = mutator(d, cur)
            got = verify_archive(d, prev_results=prev)
            if not got:
                failures.append(f"Mutation control '{name}' was NOT rejected!")

        # Mutation 1: Hand-raised badge (Paper argument -> Kernel verified · publicly replayable)
        def m_raised(d: Path, cur: dict) -> None:
            cur["derived"]["evidence_label"] = "Kernel verified · publicly replayable"
            (d / "results.jsonl").write_text(json.dumps(cur, sort_keys=True) + "\n", encoding="utf-8")

        # Mutation 2: Broken evidence file hash
        def m_hash(d: Path, cur: dict) -> None:
            (d / "attacks" / "demo_proof.md").write_text("tampered\n", encoding="utf-8")

        # Mutation 3: Removed permanent ID vs previous release
        def m_removed_id(d: Path, cur: dict) -> Path:
            prev = d.parent / "prev_results.jsonl"
            prev.write_text(json.dumps(cur, sort_keys=True) + "\n", encoding="utf-8")
            (d / "results.jsonl").write_text("", encoding="utf-8")
            rr.write_or_check(d, check=False)
            return prev

        # Mutation 4: Statement edited after audit (with recomputed statement_sha256, stale audit)
        def m_stale_audit(d: Path, cur: dict) -> None:
            cur["statement"] = "For every n >= 0, 2n is even."
            cur["statement_sha256"] = rr.compute_statement_sha256(
                cur["statement"], cur["hypotheses"], cur["exclusions"]
            )
            (d / "results.jsonl").write_text(json.dumps(cur, sort_keys=True) + "\n", encoding="utf-8")

        # Mutation 5: Planted private-looking local path token
        def m_secret(d: Path, cur: dict) -> None:
            p = d / "README.md"
            planted = "/" + "Users" + "/example/secret.txt"
            p.write_text(p.read_text(encoding="utf-8") + f"\nSee {planted}\n", encoding="utf-8")

        # Mutation 6: Documentation drift (README 1/41 vs STATUS 2/41)
        def m_drift(d: Path, cur: dict) -> None:
            p = d / "README.md"
            p.write_text(p.read_text(encoding="utf-8").replace("**2/41**", "**1/41**"), encoding="utf-8")

        expect_fail("raised_badge", m_raised)
        expect_fail("broken_hash", m_hash)
        expect_fail("removed_id", m_removed_id)
        expect_fail("stale_audit", m_stale_audit)
        expect_fail("planted_secret", m_secret)
        expect_fail("readme_status_drift", m_drift)

    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("."), help="Public archive root directory")
    parser.add_argument("--prev-results", type=Path, default=None, help="Previous release results.jsonl for permanence check")
    parser.add_argument("--require-checksums", action="store_true", help="Fail if CHECKSUMS.sha256 is absent")
    parser.add_argument("--self-test", action="store_true", help="Also run 6 negative mutation controls")
    args = parser.parse_args()

    errors = verify_archive(
        args.root,
        prev_results=args.prev_results,
        require_checksums=args.require_checksums,
    )
    if args.self_test:
        errors.extend(run_mutation_self_tests())
    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    print(f"OK verify_archive: all checks passed (self_test={args.self_test})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
