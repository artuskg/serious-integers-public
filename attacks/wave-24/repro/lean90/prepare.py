"""Verify and restore a selected source set. No compiler or network access."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXTERNAL = "external/OAI/NumberTheory/Vojta/Statements.lean"


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def restore(key, item, interface):
    path = item["path"]
    if path == EXTERNAL:
        require(interface is not None, "Supply the exact external statement interface via --interface")
        src = interface
    else:
        src = (ROOT / path).resolve()
        require(src.is_relative_to(ROOT), "Source outside the repository")
    raw = src.read_bytes()
    require(digest(raw) == item["stored"], "Stored digest mismatch for " + path)
    lines = (raw.decode("utf-8").removesuffix("\n") + "\n" * item["lf"]).split("\n")
    for index, suffix in item["suffixes"].items():
        require(re.fullmatch(r"[ \t]+", suffix), "Unexpected line suffix")
        lines[int(index)] += suffix
    data = "\n".join(lines).encode("utf-8")
    require(digest(data) == key, "Original digest mismatch for " + path)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("batch", help="One exact identifier from order.tsv, or ALL for verification only")
    parser.add_argument("--interface", type=Path)
    parser.add_argument("--out", type=Path, help="New directory for this batch only")
    args = parser.parse_args()
    with (HERE / "order.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    index = json.loads((HERE / "sources.json").read_bytes())
    require({r["original_sha256"] for r in rows} == set(index), "Unreferenced or missing sources")
    if args.batch == "ALL":
        require(args.out is None, "Choose one independent batch to materialize")
    else:
        rows = [r for r in rows if r["batch"] == args.batch]
    require(rows, "Unknown batch")
    data, seen, counts = {}, set(), {}
    for r in rows:
        batch, module, key = r["batch"], r["module"], r["original_sha256"]
        counts[batch] = counts.get(batch, 0) + 1
        require(counts[batch] == int(r["ordinal"]), "Build order mismatch")
        require(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", module), "Unexpected module name")
        require((batch, module) not in seen, "Duplicate local module")
        seen.add((batch, module))
        if key not in data:
            data[key] = restore(key, index[key], args.interface)
    if args.out is not None:
        out = args.out.resolve()
        require(not out.is_relative_to(ROOT), "Choose a directory outside the repository")
        out.mkdir(mode=0o700, parents=False, exist_ok=False)
        for r in rows:
            target = out / (r["module"].replace(".", "/") + ".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(data[r["original_sha256"]])
            require(digest(target.read_bytes()) == r["original_sha256"], "Written source differs")
    print(f"Verified {len(rows)} entries in {len(counts)} batches, {len(data)} distinct source digests.")


if __name__ == "__main__":
    main()
