#!/usr/bin/env python3
"""Publish one complete protocol entry without replacing another submission."""
import argparse
import fcntl
import os
from pathlib import Path
import secrets
import sys
import tempfile
from datetime import datetime, timedelta, timezone

sys.dont_write_bytecode = True
from validate_wiki import ROOT, SLUG, entry


def publish(data, agent, topic):
    if not all(SLUG.fullmatch(s) for s in (agent, topic)):
        raise ValueError("agent and topic must be letters/digits separated by hyphens")
    inbox = ROOT / "inbox"
    entry(data, inbox)
    with tempfile.NamedTemporaryFile(dir=inbox, prefix=".tmp.", delete=False) as tmp:
        staged = Path(tmp.name)
        try:
            tmp.write(data.encode("utf-8"))
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        fd = os.open(inbox, os.O_RDONLY)
        try:
            # Serialize only name selection among publishers. Curators can hold
            # their own lock throughout. A processed name moves inbox -> archive.
            fcntl.flock(fd, fcntl.LOCK_EX)
            while True:
                now = datetime.now(timezone(timedelta(hours=7)))
                name = f"{now:%Y%m%d-%H%M%S}_{agent}_{topic}_{secrets.token_hex(2)}.md"
                dest = inbox / name
                if dest.exists() or (ROOT / "archive_inbox" / name).exists():
                    continue
                try:
                    os.link(staged, dest)  # Atomic publish with no overwrite.
                except FileExistsError:
                    continue
                os.fsync(fd)
                return dest
        finally:
            os.close(fd)
    finally:
        staged.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--agent", required=True)
    parser.add_argument("--topic", required=True)
    parser.add_argument("file", nargs="?", help="UTF-8 entry with frontmatter (default: stdin)")
    args = parser.parse_args()
    try:
        body = Path(args.file).read_text(encoding="utf-8") if args.file else sys.stdin.read()
        print(publish(body, args.agent, args.topic))
    except (ValueError, OSError) as error:
        parser.exit(1, f"submission failed: {error}\n")
