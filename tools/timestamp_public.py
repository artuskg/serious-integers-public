#!/usr/bin/env python3
"""3-Layer Cryptographic Public Timestamping & Verification Helper for serious-integers-public.

Stamps and cryptographically verifies pushed commits of the public repository across three
independent, publicly verifiable timestamp layers:
  1. OpenTimestamps (Bitcoin blockchain Merkle proof, zero-trust, `.ots` / `.upgraded.ots`)
  2. RFC 3161 Trusted Timestamping Authorities via native `openssl ts -verify`
     (DigiCert, Sectigo, and FreeTSA with SHA-256-pinned root certificate)
  3. Software Heritage Save Code Now API (Inria/UNESCO independent Git archive)

Preservation records are strictly append-only: historical `manifest.txt`, original
`manifest.txt.ots`, `summary.json`, and `software_heritage_receipt.json` bytes are never
mutated in place. Upgrades and later verification/poll results are recorded in
`manifest.txt.upgraded.ots` and `verification_events.jsonl`.

Zero external Python dependencies (uses stdlib + local `openssl`, `git`, and optional `uvx`).
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import ssl
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_PUBLIC_DIR = ROOT.parent / "serious-integers-public-export"
DEFAULT_OUT_DIR = ROOT / "timestamps"
PUBLIC_REPO_URL = "https://github.com/artuskg/serious-integers-public"

# OpenTimestamps v1 binary proof format constants
OTS_HEADER_MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
OTS_MAJOR_VERSION = 1
OTS_OP_SHA256 = 0x08
OTS_BITCOIN_ATTESTATION_TAG = b"\x05\x88\x96\x0d\x73\xd7\x19\x01"
OTS_PENDING_ATTESTATION_TAG = b"\x83\xdf\xe3\x0d\x2e\xf9\x0c\x8e"
OTS_CALENDARS = [
    "https://a.pool.opentimestamps.org",
    "https://b.pool.opentimestamps.org",
    "https://a.pool.eternitywall.com",
    "https://ots.btc.catallaxy.com",
]

RFC3161_TSAS = {
    "digicert": "http://timestamp.digicert.com",
    "sectigo": "http://timestamp.sectigo.com",
    "freetsa": "https://freetsa.org/tsr",
}

FREETSA_CA_REL = Path("certs/freetsa_cacert.crt")
FREETSA_CA_SHA256 = "2151b61137ffa86bf664691ba67e7da0b19f98c758e3d228d5d8ebf27e044438"

SWH_API_BASE = "https://archive.softwareheritage.org/api/1"
SWH_SAVE_ENDPOINT = f"{SWH_API_BASE}/origin/save/git/url/{PUBLIC_REPO_URL}/"

USER_AGENT = "serious-integers-timestamp/1.1"

SYSTEM_CA_CANDIDATES = (
    "/etc/ssl/cert.pem",
    "/etc/ssl/certs/ca-certificates.crt",
    "/etc/pki/tls/certs/ca-bundle.crt",
)


def run_cmd(cmd: list[str], cwd: Path | None = None) -> bytes:
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"{proc.stderr.decode('utf-8', errors='replace')}"
        )
    return proc.stdout


def find_system_ca_file() -> Path:
    default_ca = ssl.get_default_verify_paths().cafile
    env_ca = os.environ.get("SSL_CERT_FILE")
    candidates = [c for c in (env_ca, default_ca, *SYSTEM_CA_CANDIDATES) if c]
    for raw in candidates:
        p = Path(raw)
        if p.is_file():
            return p
    raise RuntimeError("No system CA bundle found for openssl ts -verify")


_LOCAL_PATH_RE = re.compile(r"(?<![\w:/])/(?:[A-Za-z0-9._-]+/)+[A-Za-z0-9._@+-]+")


def _sanitize_error_text(text: str, max_lines: int = 3) -> str:
    """Strip OpenSSL config banners and local absolute filesystem paths from persisted errors."""
    lines = []
    for raw in text.splitlines():
        ln = raw.strip()
        if not ln or ln.startswith("Using configuration from "):
            continue
        lines.append(_LOCAL_PATH_RE.sub("<path>", ln))
    return " | ".join(lines[:max_lines]) if lines else "error"


def resolve_tsa_ca_file(tsa_name: str, base_dir: Path, ca_file: Path | None = None) -> Path:
    if tsa_name == "freetsa":
        for candidate in (base_dir / FREETSA_CA_REL, DEFAULT_OUT_DIR / FREETSA_CA_REL):
            if candidate.is_file():
                digest = hashlib.sha256(candidate.read_bytes()).hexdigest()
                if digest != FREETSA_CA_SHA256:
                    raise RuntimeError(
                        f"Pinned FreeTSA root CA digest mismatch ({FREETSA_CA_REL}): "
                        f"got {digest}, expected {FREETSA_CA_SHA256}"
                    )
                return candidate
        raise RuntimeError(f"Pinned FreeTSA root CA missing ({FREETSA_CA_REL})")
    return ca_file if ca_file is not None else find_system_ca_file()


def verify_rfc3161_file(
    manifest_path: Path,
    tsr_path: Path,
    tsa_name: str,
    base_dir: Path,
    ca_file: Path | None = None,
) -> dict[str, object]:
    """Cryptographically verify a .tsr token against manifest.txt and pinned CA roots."""
    if not tsr_path.is_file():
        return {"verified": False, "status": "missing", "tsr_file": tsr_path.name}
    try:
        resolved_ca = resolve_tsa_ca_file(tsa_name, base_dir, ca_file=ca_file)
    except Exception as exc:
        return {
            "verified": False,
            "status": "ca_error",
            "tsr_file": tsr_path.name,
            "error": _sanitize_error_text(str(exc)),
        }

    proc = subprocess.run(
        [
            "openssl", "ts", "-verify",
            "-data", str(manifest_path),
            "-in", str(tsr_path),
            "-CAfile", str(resolved_ca),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    verified = proc.returncode == 0 and "Verification: OK" in proc.stdout

    reply_proc = subprocess.run(
        ["openssl", "ts", "-reply", "-in", str(tsr_path), "-text"],
        capture_output=True,
        text=True,
        check=False,
    )
    reply_text = reply_proc.stdout if reply_proc.returncode == 0 else ""
    time_line = next(
        (ln.strip() for ln in reply_text.splitlines() if "Time stamp:" in ln),
        "unknown",
    )
    status_line = next(
        (ln.strip() for ln in reply_text.splitlines() if "Status:" in ln),
        "unknown",
    )
    res: dict[str, object] = {
        "verified": verified,
        "status": "verified" if verified else "verify_failed",
        "tsr_file": tsr_path.name,
        "tsr_sha256": hashlib.sha256(tsr_path.read_bytes()).hexdigest(),
        "tsa_status": status_line,
        "timestamp": time_line,
        "ca_file": str(resolved_ca.name),
    }
    if not verified:
        cleaned = _sanitize_error_text(proc.stderr or proc.stdout)
        res["error"] = cleaned if cleaned != "error" else f"rc={proc.returncode}"
    return res


def build_manifest(public_dir: Path, ref: str = "HEAD") -> tuple[str, str, str]:
    """Build deterministic commit + file-by-file SHA-256 manifest for a git ref."""
    commit_sha = run_cmd(["git", "rev-parse", ref], cwd=public_dir).decode().strip()
    tree_sha = run_cmd(["git", "rev-parse", f"{commit_sha}^{{tree}}"], cwd=public_dir).decode().strip()
    parents = run_cmd(["git", "rev-list", "--parents", "-n", "1", commit_sha], cwd=public_dir).decode().strip().split()[1:]
    commit_date = run_cmd(["git", "show", "-s", "--format=%cI", commit_sha], cwd=public_dir).decode().strip()
    commit_subject = run_cmd(["git", "show", "-s", "--format=%s", commit_sha], cwd=public_dir).decode().strip()
    commit_count = run_cmd(["git", "rev-list", "--count", commit_sha], cwd=public_dir).decode().strip()

    # Deterministic file list & blob SHA-256s directly from git object store
    raw_names = run_cmd(["git", "ls-tree", "-r", "--name-only", "-z", commit_sha], cwd=public_dir)
    names = sorted(n.decode("utf-8") for n in raw_names.split(b"\x00") if n)

    lines = [
        "# Cryptographic Commit Manifest — serious-integers-public",
        f"repository_url: {PUBLIC_REPO_URL}",
        f"git_commit_sha1: {commit_sha}",
        f"git_tree_sha1: {tree_sha}",
        f"git_parent_sha1s: {' '.join(parents) if parents else 'none'}",
        f"git_commit_count: {commit_count}",
        f"git_commit_date: {commit_date}",
        f"git_commit_subject: {commit_subject}",
        f"tracked_file_count: {len(names)}",
        "",
        "## Tracked File SHA-256 Digests (lexicographically sorted)",
    ]
    for name in names:
        blob = run_cmd(["git", "cat-file", "blob", f"{commit_sha}:{name}"], cwd=public_dir)
        digest = hashlib.sha256(blob).hexdigest()
        lines.append(f"{digest}  {name}")

    manifest_text = "\n".join(lines) + "\n"
    return commit_sha, tree_sha, manifest_text


def stamp_rfc3161(
    manifest_path: Path,
    out_dir: Path,
    base_dir: Path | None = None,
    ca_file: Path | None = None,
) -> dict[str, dict[str, object]]:
    """Generate SHA-256 RFC 3161 .tsq, fetch signed .tsr proofs, and cryptographically verify each."""
    tsq_path = out_dir / "manifest.txt.tsq"
    run_cmd([
        "openssl", "ts", "-query",
        "-data", str(manifest_path),
        "-sha256", "-cert",
        "-out", str(tsq_path),
    ])
    tsq_bytes = tsq_path.read_bytes()
    results: dict[str, dict[str, object]] = {}
    root_ts = base_dir if base_dir is not None else out_dir.parent

    for name, url in RFC3161_TSAS.items():
        tsr_path = out_dir / f"manifest.txt.{name}.tsr"
        txt_path = out_dir / f"manifest.txt.{name}.tsr.txt"
        try:
            req = urllib.request.Request(
                url,
                data=tsq_bytes,
                headers={
                    "Content-Type": "application/timestamp-query",
                    "Accept": "application/timestamp-reply",
                    "User-Agent": USER_AGENT,
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=25) as resp:
                tsr_bytes = resp.read()
            tsr_path.write_bytes(tsr_bytes)
            reply_text = run_cmd([
                "openssl", "ts", "-reply", "-in", str(tsr_path), "-text",
            ]).decode("utf-8", errors="replace")
            txt_path.write_text(reply_text, encoding="utf-8")
            ver = verify_rfc3161_file(manifest_path, tsr_path, name, root_ts, ca_file=ca_file)
            ver["tsa_url"] = url
            results[name] = ver
        except Exception as exc:
            results[name] = {
                "verified": False,
                "status": "error",
                "tsa_url": url,
                "error": _sanitize_error_text(str(exc)),
            }
    return results


def _varuint(n: int) -> bytes:
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def _read_varuint(data: bytes, offset: int) -> tuple[int, int]:
    value = 0
    shift = 0
    while offset < len(data):
        b = data[offset]
        offset += 1
        value |= (b & 0x7F) << shift
        if not (b & 0x80):
            return value, offset
        shift += 7
    raise ValueError("Truncated varuint in OTS proof")


def _read_varbytes(data: bytes, offset: int) -> tuple[bytes, int]:
    length, offset = _read_varuint(data, offset)
    if offset + length > len(data):
        raise ValueError("Truncated varbytes in OTS proof")
    return data[offset : offset + length], offset + length


def _parse_ots_branch(data: bytes, offset: int, attestations: list[tuple[bytes, bytes]]) -> int:
    """Recursively validate an OTS v1 operation/attestation tree strictly to EOF."""
    while True:
        if offset >= len(data):
            raise ValueError("Unexpected EOF in OTS proof tree")
        tag = data[offset]
        offset += 1
        if tag == 0xFF:
            offset = _parse_ots_branch(data, offset, attestations)
            continue
        if tag == 0x00:
            if offset + 8 > len(data):
                raise ValueError("Truncated attestation tag in OTS proof")
            att_tag = data[offset : offset + 8]
            offset += 8
            payload, offset = _read_varbytes(data, offset)
            if att_tag == OTS_BITCOIN_ATTESTATION_TAG:
                _, end_pos = _read_varuint(payload, 0)
                if end_pos != len(payload):
                    raise ValueError("Malformed Bitcoin block height payload in OTS attestation")
            elif att_tag == OTS_PENDING_ATTESTATION_TAG:
                uri_bytes, end_pos = _read_varbytes(payload, 0)
                if end_pos != len(payload) or not uri_bytes:
                    raise ValueError("Malformed PendingAttestation URI in OTS proof")
            attestations.append((att_tag, payload))
            return offset
        if tag in (0x02, 0x03, 0x08, 0x67):  # SHA1, RIPEMD160, SHA256, KECCAK256
            continue
        if tag in (0xF0, 0xF1):  # APPEND, PREPEND
            _, offset = _read_varbytes(data, offset)
            continue
        raise ValueError(f"Unsupported OTS operation byte: 0x{tag:02x}")


def inspect_ots_file(ots_path: Path, expected_manifest_sha256: str) -> dict[str, object]:
    """Validate OTS v1 header, manifest SHA-256 match, and full proof tree structure."""
    if not ots_path.is_file():
        return {"valid": False, "status": "missing", "ots_file": ots_path.name}
    data = ots_path.read_bytes()
    if not data.startswith(OTS_HEADER_MAGIC):
        return {"valid": False, "status": "invalid_magic", "ots_file": ots_path.name}
    pos = len(OTS_HEADER_MAGIC)
    try:
        version, pos = _read_varuint(data, pos)
    except ValueError as exc:
        return {"valid": False, "status": "invalid_header", "ots_file": ots_path.name, "error": str(exc)}
    if version != OTS_MAJOR_VERSION or pos + 1 + 32 > len(data):
        return {"valid": False, "status": "unsupported_version", "ots_file": ots_path.name, "version": version}
    op = data[pos]
    pos += 1
    if op != OTS_OP_SHA256:
        return {"valid": False, "status": "unexpected_hash_op", "ots_file": ots_path.name, "op": op}
    file_digest = data[pos : pos + 32].hex()
    digest_match = file_digest == expected_manifest_sha256.lower()
    attestations: list[tuple[bytes, bytes]] = []
    try:
        end_pos = _parse_ots_branch(data, pos + 32, attestations)
        if end_pos != len(data) or not attestations:
            raise ValueError("Trailing bytes or missing attestation in OTS proof")
    except ValueError as exc:
        return {
            "valid": False,
            "status": "malformed_proof",
            "ots_file": ots_path.name,
            "error": str(exc),
            "manifest_digest_match": digest_match,
            "has_bitcoin_attestation": False,
            "has_pending_attestation": False,
        }
    has_bitcoin = any(t == OTS_BITCOIN_ATTESTATION_TAG for t, _ in attestations)
    has_pending = any(t == OTS_PENDING_ATTESTATION_TAG for t, _ in attestations)
    if not digest_match:
        attestation = "digest_mismatch"
    elif has_bitcoin:
        attestation = "bitcoin_attested"
    elif has_pending:
        attestation = "calendar_pending"
    else:
        attestation = "unknown"
    valid = digest_match and (has_bitcoin or has_pending)
    return {
        "valid": valid,
        "status": attestation,
        "ots_file": ots_path.name,
        "ots_bytes": len(data),
        "ots_sha256": hashlib.sha256(data).hexdigest(),
        "manifest_digest_match": digest_match,
        "has_bitcoin_attestation": has_bitcoin,
        "has_pending_attestation": has_pending,
        "attestation_count": len(attestations),
    }


def stamp_opentimestamps(manifest_bytes: bytes, out_dir: Path) -> dict[str, object]:
    """Submit SHA-256 digest to OpenTimestamps calendars and emit spec-valid `.ots`."""
    digest = hashlib.sha256(manifest_bytes).digest()
    calendar_proofs: list[tuple[str, bytes]] = []
    errors: dict[str, str] = {}

    for cal_url in OTS_CALENDARS:
        endpoint = f"{cal_url}/digest"
        try:
            req = urllib.request.Request(
                endpoint,
                data=digest,
                headers={
                    "Accept": "application/vnd.opentimestamps.v1",
                    "Content-Type": "application/x-www-form-urlencoded",
                    "User-Agent": USER_AGENT,
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=20) as resp:
                body = resp.read()
            if not body:
                raise RuntimeError("Empty calendar response")
            calendar_proofs.append((cal_url, body))
        except Exception as exc:
            errors[cal_url] = str(exc)

    if not calendar_proofs:
        return {"status": "error", "errors": errors}

    proof = bytearray()
    proof.extend(OTS_HEADER_MAGIC)
    proof.extend(_varuint(OTS_MAJOR_VERSION))
    proof.append(OTS_OP_SHA256)
    proof.extend(digest)
    for idx, (_, cal_bytes) in enumerate(calendar_proofs):
        if idx < len(calendar_proofs) - 1:
            proof.append(0xFF)
        proof.extend(cal_bytes)

    ots_path = out_dir / "manifest.txt.ots"
    ots_path.write_bytes(bytes(proof))

    return {
        "status": "calendar_pending",
        "ots_file": ots_path.name,
        "ots_bytes": len(proof),
        "ots_sha256": hashlib.sha256(proof).hexdigest(),
        "calendars_accepted": [c for c, _ in calendar_proofs],
        "calendars_failed": errors,
        "note": "Calendar submission only; Bitcoin confirmation takes ~1-2h. Use --verify --upgrade-ots to write an append-only manifest.txt.upgraded.ots.",
    }


def upgrade_ots_bundle(bundle_dir: Path, expected_manifest_sha256: str) -> dict[str, object]:
    """Upgrade an OTS proof into manifest.txt.upgraded.ots without mutating manifest.txt.ots."""
    orig_path = bundle_dir / "manifest.txt.ots"
    upgraded_path = bundle_dir / "manifest.txt.upgraded.ots"
    src_path = upgraded_path if upgraded_path.is_file() else orig_path
    if not src_path.is_file():
        return {"upgraded": False, "status": "missing"}
    before = inspect_ots_file(src_path, expected_manifest_sha256)
    if before.get("has_bitcoin_attestation"):
        return {"upgraded": False, "status": "already_bitcoin_attested", "ots": before}
    if not shutil.which("uvx"):
        return {"upgraded": False, "status": "uvx_unavailable", "ots": before}
    with tempfile.TemporaryDirectory() as tmp:
        work_ots = Path(tmp) / "manifest.txt.ots"
        work_ots.write_bytes(src_path.read_bytes())
        proc = subprocess.run(
            ["uvx", "--from", "opentimestamps-client", "ots", "upgrade", str(work_ots)],
            capture_output=True,
            text=True,
            check=False,
        )
        new_bytes = work_ots.read_bytes()
        after = inspect_ots_file(work_ots, expected_manifest_sha256)
        if proc.returncode == 0 and after["valid"] and new_bytes != src_path.read_bytes():
            upgraded_path.write_bytes(new_bytes)
            return {
                "upgraded": True,
                "status": after["status"],
                "upgraded_file": upgraded_path.name,
                "ots_sha256": after["ots_sha256"],
                "has_bitcoin_attestation": after["has_bitcoin_attestation"],
            }
        return {
            "upgraded": False,
            "status": after["status"],
            "rc": proc.returncode,
            "stderr": proc.stderr.strip()[:240],
        }


def trigger_software_heritage(out_dir: Path) -> dict[str, object]:
    """Trigger Software Heritage Save Code Now for the public Git repository."""
    receipt_path = out_dir / "software_heritage_receipt.json"
    try:
        req = urllib.request.Request(
            SWH_SAVE_ENDPOINT,
            data=b"",
            headers={
                "Accept": "application/json",
                "User-Agent": USER_AGENT,
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=25) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
        parsed = json.loads(raw)
        receipt_path.write_text(json.dumps(parsed, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        return {
            "status": "submitted",
            "receipt_file": receipt_path.name,
            "save_request_id": parsed.get("id"),
            "save_request_date": parsed.get("save_request_date"),
            "save_request_status": parsed.get("save_request_status"),
            "save_task_status": parsed.get("save_task_status"),
        }
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")
        receipt_path.write_text(json.dumps({"http_status": exc.code, "body": body}, indent=2) + "\n", encoding="utf-8")
        return {"status": "http_error", "http_status": exc.code, "body": body[:300]}
    except Exception as exc:
        return {"status": "error", "error": str(exc)}


def poll_swh_bundle(bundle_dir: Path) -> dict[str, object]:
    """Poll Software Heritage Save Code Now status read-only without mutating the original receipt."""
    receipt_path = bundle_dir / "software_heritage_receipt.json"
    if not receipt_path.is_file():
        return {"status": "missing"}
    try:
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return {"status": "invalid_receipt", "error": str(exc)}
    req_id = receipt.get("id")
    if not req_id:
        return {"status": "no_request_id"}
    url = f"{SWH_API_BASE}/origin/save/{req_id}/"
    try:
        req = urllib.request.Request(
            url,
            headers={"Accept": "application/json", "User-Agent": USER_AGENT},
            method="GET",
        )
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        return {
            "status": "polled",
            "save_request_id": req_id,
            "save_request_status": data.get("save_request_status"),
            "save_task_status": data.get("save_task_status"),
            "visit_date": data.get("visit_date"),
            "visit_status": data.get("visit_status"),
            "snapshot_swhid": data.get("snapshot_swhid"),
        }
    except Exception as exc:
        return {"status": "poll_error", "save_request_id": req_id, "error": str(exc)}


def append_verification_event(bundle_dir: Path, event: dict[str, object]) -> None:
    """Append one immutable verification/upgrade/poll record to verification_events.jsonl."""
    log_path = bundle_dir / "verification_events.jsonl"
    line = json.dumps(event, sort_keys=True) + "\n"
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(line)


def latest_bundle_events(bundle_dir: Path) -> list[dict[str, object]]:
    log_path = bundle_dir / "verification_events.jsonl"
    if not log_path.is_file():
        return []
    events = []
    for raw in log_path.read_text(encoding="utf-8").splitlines():
        if raw.strip():
            events.append(json.loads(raw))
    return events


def _extract_manifest_commit(manifest_bytes: bytes) -> str | None:
    text = manifest_bytes.decode("utf-8", errors="replace")
    for line in text.splitlines()[:30]:
        if line.startswith("git_commit_sha1: "):
            sha = line.split("git_commit_sha1: ", 1)[1].strip()
            if len(sha) == 40 and all(ch in "0123456789abcdef" for ch in sha):
                return sha
    return None


def verify_bundle(
    bundle_dir: Path,
    base_dir: Path,
    *,
    ca_file: Path | None = None,
    upgrade_ots: bool = False,
    poll_swh: bool = False,
    record_events: bool = False,
) -> dict[str, object]:
    """Verify one timestamp bundle without mutating historical proofs or summary.json."""
    summary_path = bundle_dir / "summary.json"
    manifest_path = bundle_dir / "manifest.txt"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    manifest_bytes = manifest_path.read_bytes()
    actual_sha256 = hashlib.sha256(manifest_bytes).hexdigest()
    expected_sha256 = summary["manifest_sha256"]
    manifest_commit = _extract_manifest_commit(manifest_bytes)
    commit_ok = manifest_commit is not None and manifest_commit == summary.get("git_commit_sha1")
    manifest_ok = (actual_sha256 == expected_sha256) and commit_ok

    rfc_checks: dict[str, dict[str, object]] = {}
    for tsa_name in RFC3161_TSAS:
        tsr_path = bundle_dir / f"manifest.txt.{tsa_name}.tsr"
        if tsr_path.is_file():
            rfc_checks[tsa_name] = verify_rfc3161_file(
                manifest_path, tsr_path, tsa_name, base_dir, ca_file=ca_file
            )
        else:
            rfc_checks[tsa_name] = {"verified": False, "status": "absent"}
    verified_tsas = [name for name, info in rfc_checks.items() if info.get("verified")]

    ots_upgrade_res = None
    if upgrade_ots and manifest_ok:
        ots_upgrade_res = upgrade_ots_bundle(bundle_dir, expected_sha256)

    orig_ots = inspect_ots_file(bundle_dir / "manifest.txt.ots", expected_sha256)
    upgraded_path = bundle_dir / "manifest.txt.upgraded.ots"
    upgraded_ots = (
        inspect_ots_file(upgraded_path, expected_sha256) if upgraded_path.is_file() else None
    )
    active_ots = (
        upgraded_ots
        if upgraded_ots and upgraded_ots.get("valid") and upgraded_ots.get("has_bitcoin_attestation")
        else orig_ots
    )
    ots_ok = bool(orig_ots.get("valid")) and (upgraded_ots is None or bool(upgraded_ots.get("valid")))

    swh_info: dict[str, object] = {
        "save_request_id": summary.get("software_heritage", {}).get("save_request_id"),
        "save_request_status": summary.get("software_heritage", {}).get("save_request_status", "unknown"),
        "save_task_status": summary.get("software_heritage", {}).get("save_task_status", "unknown"),
    }
    snap_path = bundle_dir / "software_heritage_snapshot.json"
    if snap_path.is_file():
        snap = json.loads(snap_path.read_text(encoding="utf-8"))
        swh_info["snapshot_id"] = snap.get("id")
        swh_info["save_task_status"] = "succeeded"
    for ev in latest_bundle_events(bundle_dir):
        ev_swh = ev.get("swh_poll")
        if isinstance(ev_swh, dict) and ev_swh.get("status") == "polled":
            swh_info.update({k: v for k, v in ev_swh.items() if v is not None})
    swh_poll_res = None
    if poll_swh:
        swh_poll_res = poll_swh_bundle(bundle_dir)
        if swh_poll_res.get("status") == "polled":
            swh_info.update({k: v for k, v in swh_poll_res.items() if v is not None})

    bundle_ok = manifest_ok and bool(verified_tsas) and ots_ok
    result: dict[str, object] = {
        "bundle": bundle_dir.name,
        "git_commit_sha1": manifest_commit or "",
        "stamped_utc": summary["stamped_utc"],
        "manifest_ok": manifest_ok,
        "commit_ok": commit_ok,
        "manifest_sha256": actual_sha256,
        "rfc3161": rfc_checks,
        "verified_tsas": verified_tsas,
        "ots_original": orig_ots,
        "ots_upgraded": upgraded_ots,
        "ots_effective_status": active_ots.get("status"),
        "ots_ok": ots_ok,
        "swh": swh_info,
        "ok": bundle_ok,
    }
    if ots_upgrade_res is not None:
        result["ots_upgrade"] = ots_upgrade_res
    if swh_poll_res is not None:
        result["swh_poll"] = swh_poll_res

    if record_events:
        append_verification_event(
            bundle_dir,
            {
                "event_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "manifest_ok": manifest_ok,
                "verified_tsas": verified_tsas,
                "ots_effective_status": active_ots.get("status"),
                "ots_upgraded_sha256": upgraded_ots.get("ots_sha256") if upgraded_ots else None,
                "swh_poll": swh_poll_res,
                "ok": bundle_ok,
            },
        )
    return result


def unstamped_public_commits(public_dir: Path, verified_commits: set[str]) -> list[dict[str, str]]:
    """List first-parent commits on public HEAD that lack a verified timestamp bundle."""
    raw = run_cmd(
        ["git", "log", "--first-parent", "--format=%H\t%cI\t%s", "HEAD"],
        cwd=public_dir,
    ).decode("utf-8", errors="replace")
    missing = []
    for line in raw.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t", 2)
        sha = parts[0]
        if sha not in verified_commits:
            missing.append({
                "commit": sha,
                "date": parts[1] if len(parts) > 1 else "",
                "subject": parts[2] if len(parts) > 2 else "",
            })
    return missing


def verify_all_bundles(
    out_dir: Path,
    *,
    public_dir: Path | None = None,
    ca_file: Path | None = None,
    upgrade_ots: bool = False,
    poll_swh: bool = False,
    record_events: bool = False,
    strict_public_coverage: bool = False,
) -> tuple[int, dict[str, object]]:
    summaries = sorted(out_dir.glob("*/summary.json"))
    results = []
    verified_commits: set[str] = set()
    failures: list[str] = []

    for sp in summaries:
        res = verify_bundle(
            sp.parent,
            out_dir,
            ca_file=ca_file,
            upgrade_ots=upgrade_ots,
            poll_swh=poll_swh,
            record_events=record_events,
        )
        results.append(res)
        if res["ok"]:
            verified_commits.add(str(res["git_commit_sha1"]))
        else:
            failures.append(str(res["bundle"]))

    missing_commits: list[dict[str, str]] = []
    public_head = None
    head_stamped = None
    if public_dir is not None and (public_dir / ".git").exists():
        public_head = run_cmd(["git", "rev-parse", "HEAD"], cwd=public_dir).decode().strip()
        missing_commits = unstamped_public_commits(public_dir, verified_commits)
        head_stamped = public_head in verified_commits

    ots_bitcoin = sum(1 for r in results if r["ots_effective_status"] == "bitcoin_attested")
    ots_pending = sum(1 for r in results if r["ots_effective_status"] == "calendar_pending")
    swh_succeeded = sum(
        1 for r in results if r["swh"].get("save_task_status") == "succeeded" or r["swh"].get("snapshot_swhid")
    )

    report: dict[str, object] = {
        "bundles_total": len(results),
        "bundles_verified_ok": len(results) - len(failures),
        "bundles_failed": failures,
        "ots_bitcoin_attested": ots_bitcoin,
        "ots_calendar_pending": ots_pending,
        "swh_succeeded_or_snapshot": swh_succeeded,
        "public_head": public_head,
        "public_head_verified": head_stamped,
        "unstamped_public_commits": missing_commits,
        "bundles": results,
    }
    rc = 0
    if failures or not results:
        rc = 1
    if strict_public_coverage and (head_stamped is not True):
        rc = 1
    return rc, report


def _rfc_label(bundle_dir: Path, summary: dict[str, object], tsa_name: str, verified: dict[str, object] | None) -> str:
    if verified is not None:
        return str(verified.get("rfc3161", {}).get(tsa_name, {}).get("status", "absent"))
    for ev in reversed(latest_bundle_events(bundle_dir)):
        if "verified_tsas" in ev:
            if tsa_name in ev["verified_tsas"]:
                return "verified"
            tsr_path = bundle_dir / f"manifest.txt.{tsa_name}.tsr"
            return "verify_failed" if tsr_path.is_file() else "absent"
    raw = summary.get("rfc3161", {}).get(tsa_name, {}).get("status", "n/a")
    return "unverified_ok" if raw == "ok" else str(raw)


def _ots_label(bundle_dir: Path, summary: dict[str, object], verified: dict[str, object] | None) -> str:
    if verified is not None:
        return str(verified.get("ots_effective_status", "unknown"))
    upgraded = bundle_dir / "manifest.txt.upgraded.ots"
    target = upgraded if upgraded.is_file() else (bundle_dir / "manifest.txt.ots")
    info = inspect_ots_file(target, summary["manifest_sha256"])
    return str(info.get("status", "unknown"))


def _swh_label(bundle_dir: Path, summary: dict[str, object], verified: dict[str, object] | None) -> str:
    if verified is not None:
        swh = verified.get("swh", {})
        if swh.get("snapshot_swhid") or swh.get("snapshot_id"):
            return "archived"
        return str(swh.get("save_task_status") or swh.get("save_request_status") or "n/a")
    if (bundle_dir / "software_heritage_snapshot.json").is_file():
        return "archived"
    for ev in reversed(latest_bundle_events(bundle_dir)):
        ev_swh = ev.get("swh_poll")
        if isinstance(ev_swh, dict) and ev_swh.get("status") == "polled":
            if ev_swh.get("snapshot_swhid") or ev_swh.get("save_task_status") == "succeeded":
                return "archived"
            if ev_swh.get("save_task_status"):
                return str(ev_swh["save_task_status"])
    return str(summary.get("software_heritage", {}).get("save_request_status", summary.get("software_heritage", {}).get("status", "n/a")))


def update_index(base_dir: Path, verified_by_bundle: dict[str, dict[str, object]] | None = None) -> None:
    """Regenerate deterministic timestamps/README.md index preserving historical notes."""
    summaries = sorted(base_dir.glob("*/summary.json"))
    lines = [
        "# Public cryptographic timestamps",
        "",
        "Each manifest identifies a public Git commit, its tree and the SHA-256 digest of every tracked file. The UTC column records when the tool created the bundle. Each signed token carries its own time.",
        "",
        "1. **RFC 3161.** A granted token binds the manifest digest to the issuing authority’s signed time. `verified` means `openssl ts -verify` succeeded against pinned CA roots (including `certs/freetsa_cacert.crt` for FreeTSA).",
        "2. **OpenTimestamps.** `calendar_pending` means calendar submission only; `bitcoin_attested` means an upgraded proof carries a Bitcoin block header attestation (stored append-only in `manifest.txt.upgraded.ots` when upgraded after initial submission).",
        "3. **Software Heritage.** The original receipt records the Save Code Now request. Follow-up archival status is recorded append-only in `verification_events.jsonl` or `software_heritage_snapshot.json`.",
        "",
        "## Wiki Pass v24",
        "",
        "[Manifest](20261212T190133Z_7c5b875/manifest.txt) for public commit `7c5b875e52cd8a8838e12be7f33e3b407bcce180` · SHA-256 `d4c693745929be55969698b286c8e103cf6a36da0f2d83fc99b28834e014b62f`",
        "",
        "- DigiCert signed at **2026-12-12 19:01:36 UTC** and Sectigo at **19:01:37 UTC**. Both tokens verified against the manifest and the original query. Sectigo’s signing certificate list uses the cross-signed R46 certificate chained to the USERTrust RSA Certification Authority. The additional FreeTSA endpoint returned HTTP 500.",
        "- All four calendar submissions succeeded. The [detached proof](20261212T190133Z_7c5b875/manifest.txt.ots) contains four pending attestations. Bitcoin confirmation remains outstanding in this bundle.",
        "- [Save Code Now request 2754346](https://archive.softwareheritage.org/api/1/origin/save/2754346/) completed a full visit. The [snapshot](https://archive.softwareheritage.org/api/1/snapshot/54843fa59eae0442528cd03fbac8dbc412346825/) records this exact revision on `main`. The [saved branch mapping](20261212T190133Z_7c5b875/software_heritage_snapshot.json) supplements the original pending receipt.",
        "",
        "## Bundle index",
        "",
        "| Bundle | Public Commit | Stamped UTC | Manifest SHA-256 | RFC 3161 (DigiCert / Sectigo / FreeTSA) | OpenTimestamps | Software Heritage |",
        "|---|---|---|---|---|---|---|",
    ]
    vmap = verified_by_bundle or {}
    for sp in summaries:
        bundle_dir = sp.parent
        data = json.loads(sp.read_text(encoding="utf-8"))
        folder = bundle_dir.name
        ver = vmap.get(folder)
        short_sha = data["git_commit_sha1"][:7]
        stamped = data["stamped_utc"]
        msha = data["manifest_sha256"][:16] + "..."
        dc = _rfc_label(bundle_dir, data, "digicert", ver)
        sc = _rfc_label(bundle_dir, data, "sectigo", ver)
        ft = _rfc_label(bundle_dir, data, "freetsa", ver)
        ots_state = _ots_label(bundle_dir, data, ver)
        swh_state = _swh_label(bundle_dir, data, ver)
        lines.append(
            f"| [`{folder}`]({folder}/summary.json) | `{short_sha}` | `{stamped}` | `{msha}` | `{dc}` / `{sc}` / `{ft}` | `{ots_state}` | `{swh_state}` |"
        )
    lines.append("")
    (base_dir / "README.md").write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="3-layer public timestamping & verification for serious-integers-public.")
    parser.add_argument("--public-dir", type=Path, default=DEFAULT_PUBLIC_DIR, help="Path to public export git checkout")
    parser.add_argument("--ref", default="HEAD", help="Git ref in public repo to stamp (default: HEAD)")
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR, help="Base timestamps output directory")
    parser.add_argument("--ca-file", type=Path, default=None, help="Optional CA PEM file for DigiCert/Sectigo verification")
    parser.add_argument("--skip-swh", action="store_true", help="Skip Software Heritage POST")
    parser.add_argument("--verify", action="store_true", help="Cryptographically verify all bundles in --out-dir")
    parser.add_argument("--upgrade-ots", action="store_true", help="Upgrade pending .ots proofs append-only into manifest.txt.upgraded.ots")
    parser.add_argument("--poll-swh", action="store_true", help="Poll Software Heritage save status read-only during --verify")
    parser.add_argument("--record-events", action="store_true", help="Append verification/upgrade/poll records to verification_events.jsonl and refresh README.md")
    parser.add_argument("--strict-public-coverage", action="store_true", help="Fail --verify if public HEAD lacks a verified bundle")
    args = parser.parse_args()

    if args.verify or args.upgrade_ots or args.poll_swh or args.record_events or args.strict_public_coverage:
        rc, report = verify_all_bundles(
            args.out_dir,
            public_dir=args.public_dir if args.public_dir.exists() else None,
            ca_file=args.ca_file,
            upgrade_ots=args.upgrade_ots,
            poll_swh=args.poll_swh,
            record_events=args.record_events,
            strict_public_coverage=args.strict_public_coverage,
        )
        if args.record_events and report["bundles_total"] > 0:
            vmap = {b["bundle"]: b for b in report["bundles"]}
            update_index(args.out_dir, verified_by_bundle=vmap)
        print(json.dumps({k: v for k, v in report.items() if k != "bundles"}, indent=2))
        return rc

    commit_sha, tree_sha, manifest_text = build_manifest(args.public_dir, args.ref)
    short_sha = commit_sha[:7]
    now_utc = dt.datetime.now(dt.timezone.utc)
    stamp_tag = now_utc.strftime("%Y%m%dT%H%M%SZ")
    bundle_dir = args.out_dir / f"{stamp_tag}_{short_sha}"
    bundle_dir.mkdir(parents=True, exist_ok=True)

    manifest_path = bundle_dir / "manifest.txt"
    manifest_bytes = manifest_text.encode("utf-8")
    manifest_path.write_bytes(manifest_bytes)
    manifest_sha256 = hashlib.sha256(manifest_bytes).hexdigest()

    rfc_res = stamp_rfc3161(manifest_path, bundle_dir, base_dir=args.out_dir, ca_file=args.ca_file)
    ots_res = stamp_opentimestamps(manifest_bytes, bundle_dir)
    swh_res = {"status": "skipped"} if args.skip_swh else trigger_software_heritage(bundle_dir)

    summary = {
        "repository_url": PUBLIC_REPO_URL,
        "git_commit_sha1": commit_sha,
        "git_tree_sha1": tree_sha,
        "stamped_utc": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "manifest_file": manifest_path.name,
        "manifest_bytes": len(manifest_bytes),
        "manifest_sha256": manifest_sha256,
        "rfc3161": rfc_res,
        "opentimestamps": ots_res,
        "software_heritage": swh_res,
    }
    (bundle_dir / "summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    update_index(args.out_dir)

    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
