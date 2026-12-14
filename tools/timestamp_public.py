#!/usr/bin/env python3
"""3-Layer Cryptographic Public Timestamping Helper for serious-integers-public.

Stamps a pushed commit of the public repository with three independent,
publicly verifiable timestamp layers:
  1. OpenTimestamps (Bitcoin blockchain Merkle proof, zero-trust, `.ots`)
  2. RFC 3161 Trusted Timestamping Authorities via native `openssl ts`
     (DigiCert + FreeTSA instant X.509 `.tsr` proofs)
  3. Software Heritage Save Code Now API (Inria/UNESCO independent Git archive)

Zero external Python dependencies (uses stdlib + local `openssl` and `git`).
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import subprocess
import sys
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

SWH_SAVE_ENDPOINT = (
    "https://archive.softwareheritage.org/api/1/origin/save/git/url/"
    f"{PUBLIC_REPO_URL}/"
)

USER_AGENT = "serious-integers-timestamp/1.0"


def run_cmd(cmd: list[str], cwd: Path | None = None) -> bytes:
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"{proc.stderr.decode('utf-8', errors='replace')}"
        )
    return proc.stdout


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


def stamp_rfc3161(manifest_path: Path, out_dir: Path) -> dict[str, dict[str, str]]:
    """Generate SHA-256 RFC 3161 .tsq and fetch signed .tsr proofs from public TSAs."""
    tsq_path = out_dir / "manifest.txt.tsq"
    run_cmd([
        "openssl", "ts", "-query",
        "-data", str(manifest_path),
        "-sha256", "-cert",
        "-out", str(tsq_path),
    ])
    tsq_bytes = tsq_path.read_bytes()
    results: dict[str, dict[str, str]] = {}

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
            time_line = next(
                (ln.strip() for ln in reply_text.splitlines() if "Time stamp:" in ln),
                "unknown",
            )
            status_line = next(
                (ln.strip() for ln in reply_text.splitlines() if "Status:" in ln),
                "unknown",
            )
            results[name] = {
                "status": "ok",
                "tsa_url": url,
                "tsr_file": tsr_path.name,
                "tsr_sha256": hashlib.sha256(tsr_bytes).hexdigest(),
                "tsa_status": status_line,
                "timestamp": time_line,
            }
        except Exception as exc:
            results[name] = {
                "status": "error",
                "tsa_url": url,
                "error": str(exc),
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

    # Assemble OpenTimestamps v1 proof binary:
    # magic + version(1) + op_sha256(0x08) + 32-byte digest + forked calendar ops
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
        "status": "ok",
        "ots_file": ots_path.name,
        "ots_bytes": len(proof),
        "ots_sha256": hashlib.sha256(proof).hexdigest(),
        "calendars_accepted": [c for c, _ in calendar_proofs],
        "calendars_failed": errors,
        "note": "Pending Bitcoin block confirmation (~1-2h); run `ots upgrade` + `ots verify` to lock offline Bitcoin header proof.",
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
            "status": "ok",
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


def update_index(base_dir: Path) -> None:
    """Regenerate deterministic timestamps/README.md index from summary.json receipts."""
    summaries = sorted(base_dir.glob("*/summary.json"))
    lines = [
        "# Public Cryptographic Timestamps (`serious-integers-public`)",
        "",
        "Each directory below holds an independent 3-layer timestamp bundle proving the exact Git commit SHA, tree SHA, and file-by-file SHA-256 manifest of `https://github.com/artuskg/serious-integers-public` existed no later than the recorded UTC time:",
        "",
        "1. **OpenTimestamps (`.ots`):** Bitcoin blockchain Merkle proof (zero-trust; verify offline with `ots verify manifest.txt.ots` after upgrading once Bitcoin confirms).",
        "2. **RFC 3161 (`.tsr`):** Signed X.509 timestamp tokens from DigiCert and FreeTSA (inspect with `openssl ts -reply -in manifest.txt.digicert.tsr -text`).",
        "3. **Software Heritage (`software_heritage_receipt.json`):** Independent Inria/UNESCO Save Code Now archival receipt for `https://github.com/artuskg/serious-integers-public`.",
        "",
        "| Bundle | Public Commit | Stamped UTC | Manifest SHA-256 | RFC 3161 (DigiCert / Sectigo / FreeTSA) | OpenTimestamps | Software Heritage |",
        "|---|---|---|---|---|---|---|",
    ]
    for sp in summaries:
        data = json.loads(sp.read_text(encoding="utf-8"))
        folder = sp.parent.name
        short_sha = data["git_commit_sha1"][:7]
        stamped = data["stamped_utc"]
        msha = data["manifest_sha256"][:16] + "..."
        dc = data["rfc3161"].get("digicert", {}).get("status", "n/a")
        sc = data["rfc3161"].get("sectigo", {}).get("status", "n/a")
        ft = data["rfc3161"].get("freetsa", {}).get("status", "n/a")
        ots_cals = len(data["opentimestamps"].get("calendars_accepted", []))
        swh = data["software_heritage"].get("save_request_status", data["software_heritage"].get("status", "n/a"))
        lines.append(
            f"| [`{folder}`]({folder}/summary.json) | `{short_sha}` | `{stamped}` | `{msha}` | `{dc}` / `{sc}` / `{ft}` | `{ots_cals} calendars` | `{swh}` |"
        )
    lines.append("")
    (base_dir / "README.md").write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="3-layer public timestamping for serious-integers-public.")
    parser.add_argument("--public-dir", type=Path, default=DEFAULT_PUBLIC_DIR, help="Path to public export git checkout")
    parser.add_argument("--ref", default="HEAD", help="Git ref in public repo to stamp (default: HEAD)")
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR, help="Base timestamps output directory")
    parser.add_argument("--skip-swh", action="store_true", help="Skip Software Heritage POST")
    parser.add_argument("--upgrade-ots", action="store_true", help="Upgrade all pending .ots proofs in --out-dir via uvx opentimestamps-client")
    args = parser.parse_args()

    if args.upgrade_ots:
        ots_files = sorted(args.out_dir.glob("*/*.ots"))
        for f in ots_files:
            proc = subprocess.run(
                ["uvx", "--from", "opentimestamps-client", "ots", "upgrade", str(f)],
                capture_output=True, text=True, check=False,
            )
            print(f"{f.parent.name}/{f.name}: rc={proc.returncode} {proc.stdout.strip()} {proc.stderr.strip()}")
        return 0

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

    rfc_res = stamp_rfc3161(manifest_path, bundle_dir)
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
