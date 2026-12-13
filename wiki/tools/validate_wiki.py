#!/usr/bin/env python3
"""Validate the wiki and, with --math, run its canonical mathematical checks."""
import argparse
import json
import math
import os
import re
import subprocess
import sys
from datetime import datetime
from functools import lru_cache
from importlib.util import find_spec
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CHECK_TIMEOUT = 120
SLUG = re.compile(r"[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*")
NAME = re.compile(rf"\d{{8}}-\d{{6}}_{SLUG.pattern}_{SLUG.pattern}_[a-fA-F0-9]{{4}}\.md")
PAGES = tuple(s + ".md" for s in (
    "00-executive-synthesis", "01-lean-forensics-catalog", "02-hard-filters-refuted",
    "03-diophantine-engine", "04-q-habiro-jets", "05-bounded-relations-log",
    "06-hyperbolicity-and-H2", "07-artin-and-converse", "08-josebrox-repo-audit",
    "09-open-problems-queue", "10-verified-building-blocks", "11-spec-tests-and-proof-attacks",
))
LEVELS = {"read", "computed", "derived", "inferred", "conjecture", "lean-direct", "lean-helper"}
TYPES = {"new_theorem", "verification", "refutation", "correction",
         "open_question", "credence_update", "repo_mining"}
TAG = re.compile(r"\[(read|computed|derived|inferred|conjecture|lean-direct|lean-helper)\]")
LINK = re.compile(r"\[[^\]\n]*\]\(\s*(?:<([^>\n]+)>|([^\s)]+))(?:\s+[\"'][^\n]*?[\"'])?\s*\)")


@lru_cache(maxsize=512)
def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def target(raw, directory, current=None):
    parts = urlsplit(raw)
    if parts.scheme in {"https", "http", "mailto"}:
        return
    if parts.scheme or parts.netloc:
        raise ValueError(f"unsupported local destination {raw}")
    path = (directory / unquote(parts.path)).resolve() if parts.path else current
    if path is None or not path.exists():
        raise ValueError(f"missing destination {raw}")
    fragment = unquote(parts.fragment)
    if not fragment:
        return
    span = re.fullmatch(r"L(\d+)(?:-L?(\d+))?", fragment)
    if span:
        start, end = int(span[1]), int(span[2] or span[1])
        if not 1 <= start <= end <= len(lines(path)):
            raise ValueError(f"line range outside source: {raw}")
    elif path.suffix == ".md":
        anchors = set()
        for line in lines(path):
            if re.match(r"^#{1,6} ", line):
                heading = re.sub(r"[^\w\- ]", "", line.lstrip("# ").lower()).replace(" ", "-")
                slug = heading
                i = 0
                while slug in anchors:
                    i += 1
                    slug = f"{heading}-{i}"
                anchors.add(slug)
        if fragment not in anchors:
            raise ValueError(f"missing heading: {raw}")


def timestamp(value):
    when = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
    if when.utcoffset() is None:
        raise ValueError("timestamp needs a UTC offset")


def run_check(label, command, check_timeout, **kwargs):
    try:
        return subprocess.run(command, text=True, capture_output=True, timeout=check_timeout, **kwargs)
    except subprocess.TimeoutExpired as exc:
        raise ValueError(f"{label} timed out after {check_timeout:g}s") from exc


def entry(data, directory, check_timeout=DEFAULT_CHECK_TIMEOUT):
    match = re.match(r"\A---\n(.*?)\n---\n(.+)\Z", data, re.S)
    if not match or not match[2].strip():
        raise ValueError("expected YAML frontmatter followed by a contribution")
    try:
        import yaml
    except ImportError:
        # This Mac ships Psych with Ruby. No installation or network needed.
        script = ("require 'yaml'; require 'json'; require 'date'; "
                  "puts JSON.generate(YAML.safe_load(STDIN.read, permitted_classes: [Date, Time]))")
        result = run_check("YAML frontmatter parser", ["ruby", "-e", script], check_timeout, input=match[1])
        if result.returncode:
            raise ValueError("invalid YAML frontmatter")
        meta = json.loads(result.stdout)
    else:
        try:
            meta = yaml.safe_load(match[1])
        except yaml.YAMLError as exc:
            raise ValueError("invalid YAML frontmatter") from exc
    check = {"contributor", "timestamp", "target_pages", "claim_type", "evidence_level", "sources"}
    if not isinstance(meta, dict) or not check.issubset(meta):
        raise ValueError("missing required protocol fields")
    if not isinstance(meta["contributor"], str) or not meta["contributor"].strip():
        raise ValueError("empty contributor")
    timestamp(meta["timestamp"])
    if meta["claim_type"] not in TYPES or meta["evidence_level"] not in LEVELS:
        raise ValueError("unknown claim type or evidence level")
    pages = meta["target_pages"]
    # A pending proposal may introduce a page. Ledger rows, by contrast, must
    # name actual pages touched in the finished pass.
    if not isinstance(pages, list) or not pages or not all(isinstance(p, str) and
            (p == "INDEX.md" or re.fullmatch(r"\d{2,}-[a-zA-Z0-9]+(?:-[a-zA-Z0-9]+)*\.md", p))
            for p in pages):
        raise ValueError("invalid target_pages")
    if not isinstance(meta["sources"], list) or not meta["sources"]:
        raise ValueError("sources must be a nonempty list")
    for source in meta["sources"]:
        if not isinstance(source, str) or not source.strip():
            raise ValueError("invalid source")
        target(source, directory)
    return meta, match[2]


def markdown(path, data, canonical=False):
    block, fence = [], None
    for number, line in enumerate([*data.splitlines(), ""], 1):
        delimiter = re.match(r"^\s*(`{3,}|~{3,})", line)
        if delimiter:
            if not fence:
                fence = delimiter[1]
            elif delimiter[1].startswith(fence):
                fence = None
            continue
        if fence:
            continue
        visible = re.sub(r"`[^`\n]+`|(?<!\\)\$[^$\n]+(?<!\\)\$", "", line)
        for match in LINK.finditer(visible):
            target(match[1] or match[2], path.parent, path)
        if not canonical:
            continue
        is_row = line.startswith("|")
        if line.strip() and not line.startswith("#"):
            block.append(line)
        if block and (not line.strip() or is_row):
            claim = " ".join(block)
            block = []
            if claim.startswith(("See also ", "| Topic ", "| File ", "| Model ", "| Index ", "|---")):
                continue
            if not TAG.search(claim) or not re.search(r"\]\((?:\.\./\.\./|https?://)", claim):
                raise ValueError(f"claim near line {number} needs an evidence tag and source link")
    if fence:
        raise ValueError("unclosed Markdown fence")


def visible_files(directory):
    return sorted(p for p in directory.iterdir() if not p.name.startswith(".") and p.name != "README.md")


def math_checks(check_timeout=DEFAULT_CHECK_TIMEOUT):
    if find_spec("sympy") is None:
        raise ValueError("--math requires a Python environment with SymPy")

    def run(label, args):
        result = run_check(label, [sys.executable, "-B", *args], check_timeout, cwd=ROOT.parent,
                           env={**os.environ, "PYTHONOPTIMIZE": "0"})
        if result.returncode:
            raise ValueError(f"{label} failed:\n{result.stderr or result.stdout}")
        return result.stdout.rstrip()

    # Only the reviewed canonical page and the explicitly named fixtures run.
    page = ROOT / "pages" / PAGES[-1]
    source = page.read_text(encoding="utf-8")
    blocks = list(re.finditer(r"^(?P<fence>~{3,}|`{3,})python[ \t]*\n(.*?)^(?P=fence)[ \t]*$",
                              source, re.M | re.S))
    if not blocks:
        raise ValueError(f"no Python checks in {page.name}")
    for block in blocks:
        line = source.count("\n", 0, block.start()) + 1
        run(f"{page.name}:{line}", ["-c", block[2]])
    run("Wave 5 carbon check", ["attacks/checks/webui_audit_w5_05_07_08_carbon_check.py"])
    run("arithmetic framework", ["history/external_drops/arithmetic_framework_checks.py"])
    print(run("B13 elliptic quartics", [str(ROOT / "tools" / "check_elliptic_quartics.py")]))
    print(f"OK: {len(blocks) + 1} attack checks (including Wave 5), arithmetic framework and B13 SymPy certificate passed")


def validate(run_math=False, check_timeout=DEFAULT_CHECK_TIMEOUT):
    if not math.isfinite(check_timeout) or check_timeout <= 0:
        raise ValueError("--check-timeout must be a finite positive number of seconds")
    lock = ROOT / ".curator.lock"
    if lock.exists():
        raise ValueError("curator lock present; validate a released pass")
    pages = sorted((ROOT / "pages").glob("*.md"))
    index = (ROOT / "INDEX.md").read_text(encoding="utf-8")
    for name in PAGES:
        if not (ROOT / "pages" / name).is_file() or f"](pages/{name})" not in index:
            raise ValueError(f"canonical page missing from disk or index: {name}")
    for path in [*pages, ROOT / "INDEX.md", ROOT / "PROTOCOL.md", *ROOT.glob("inbox/README.md")]:
        try:
            markdown(path, path.read_text(encoding="utf-8"), path in pages)
        except ValueError as exc:
            raise ValueError(f"{path.name}: {exc}") from exc
    intake = {}
    for name in ("inbox", "archive_inbox"):
        directory = ROOT / name
        snapshot = visible_files(directory)
        intake[name] = {p.name for p in snapshot}
        for path in snapshot:
            if not path.is_file() or not NAME.fullmatch(path.name):
                raise ValueError(f"invalid entry filename: {path.name}")
            try:
                _, body = entry(path.read_text(encoding="utf-8"), directory, check_timeout)
                markdown(path, body)
            except ValueError as exc:
                raise ValueError(f"{path.name}: {exc}") from exc
    archived = intake["archive_inbox"]
    pending = intake["inbox"]
    logged = set()
    ledger = ROOT / "ledger" / "merge_log.jsonl"
    for n, line in enumerate(ledger.read_text(encoding="utf-8").splitlines(), 1):
        try:
            row = json.loads(line)
            timestamp(row["ts"])
            name = row["inbox_file"]
            if not NAME.fullmatch(name) or name in logged:
                raise ValueError("duplicate or invalid inbox_file")
            for field in ("curator", "summary"):
                if not isinstance(row[field], str) or not row[field].strip():
                    raise ValueError(f"empty {field}")
            touched = row["pages_updated"]
            if not isinstance(touched, list) or not touched or not set(touched) <= {"INDEX.md", *(p.name for p in pages)}:
                raise ValueError("invalid pages_updated")
            logged.add(name)
        except (KeyError, TypeError, ValueError) as exc:
            raise ValueError(f"merge_log.jsonl:{n}: {exc}") from exc
    if logged != archived or pending & archived:
        raise ValueError(f"ledger/archive/inbox mismatch: {sorted((logged ^ archived) | (pending & archived))}")
    lean = ROOT.parent / "statements_only" / "statements_only"
    files = {p.name for p in lean.glob("*.lean")}
    catalog = "\n".join(lines(ROOT / "pages" / PAGES[1]))
    listed = re.findall(r"^\| File \|.*$", catalog, re.M)
    names = re.findall(r"^\| \[([^\]]+\.lean)\]\(", catalog, re.M)
    if not listed or len(files) != 41 or len(names) != 41 or set(names) != files:
        raise ValueError("catalog must contain one inventory row per Lean file")
    if run_math:
        math_checks(check_timeout)
    if lock.exists():
        raise ValueError("another curator started; rerun after release")
    print(f"OK: {len(pages)} pages, {len(files)} Lean inventory rows, 0 broken internal links, "
          f"{len(logged)} valid ledger/archive pairs, {len(pending)} pending, curator lock absent")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--math", action="store_true", help="also run the exact Python/SymPy checks")
    parser.add_argument("--check-timeout", type=float, default=DEFAULT_CHECK_TIMEOUT,
                        help="wall-clock seconds per subprocess check (default: 120)")
    args = parser.parse_args()
    try:
        validate(run_math=args.math, check_timeout=args.check_timeout)
    except (ValueError, OSError, TypeError) as error:
        sys.exit(f"validation failed: {error}")
