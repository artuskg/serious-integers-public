#!/usr/bin/env python3
"""Check the E6 deformation argument directly on all small frame supports."""
import argparse
from collections import Counter
from itertools import combinations

import numpy as np


def root_model():
    cartan = 2*np.eye(6, dtype=int)
    for i, j in [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]:
        cartan[i, j] = cartan[j, i] = -1
    basis = np.eye(6, dtype=int)
    roots, pending = set(), [basis[0]]
    while pending:
        v = pending.pop()
        if tuple(v) in roots:
            continue
        roots.add(tuple(v))
        for w in basis:
            pending.append(v - (v @ cartan @ w)*w)
    lines = np.array(sorted(v for v in roots if v > tuple(-x for x in v)))
    if len(lines) != 36:
        raise ValueError("incomplete reflection orbit")
    return cartan, lines


def obligations(cartan, lines):
    grams = lines @ cartan @ lines.T
    classes = {}
    for block in combinations(range(len(lines)), 4):
        if all(grams[i, j] == 0 for i, j in combinations(block, 2)):
            b = lines[list(block)]
            classes.setdefault(tuple((b.T @ b).ravel()), []).append(block)
    obligations = [set() for _ in lines]
    for sets in classes.values():
        for block in sets:
            for i in block:
                obligations[i].update(other for other in sets if other != block)
    return obligations


def search(obligations):
    # A removed line forces a hit on all its alternative frames.
    seen, solutions = set(), set()

    def visit(missing, todo):
        if missing in seen:
            return
        seen.add(missing)
        if not todo:
            solutions.add(missing)
            return
        if len(missing) == 8:
            return
        freq = Counter(i for frame in todo for i in frame)
        frame = min(todo, key=lambda f: sum(freq[i] for i in f))
        for i in frame:
            add = missing | {i}
            visit(add, {f for f in todo | obligations[i] if add.isdisjoint(f)})

    visit(frozenset([0]), obligations[0])
    return solutions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    cartan, lines = root_model()
    solutions = search(obligations(cartan, lines))
    if not solutions or {len(s) for s in solutions} != {8}:
        raise ValueError("unexpected small support or vacuous search")
    for deleted in solutions:
        keep = set(range(len(lines))) - deleted
        both = {tuple(u) for i in keep for u in (lines[i], -lines[i])}
        score = Counter(sum(tuple(lines[i]+u) in both for u in both) for i in keep)
        if score != {12: 16, 16: 12}:
            raise ValueError((deleted, score))
    # The projective orbit of a terminal fundamental weight realizes the bound.
    weights, pending = set(), [np.eye(6, dtype=int)[0]]
    while pending:
        w = pending.pop()
        if tuple(w) in weights:
            continue
        weights.add(tuple(w))
        for i in range(6):
            pending.append(w-w[i]*cartan[i])
    projective = {max(w, tuple(-t for t in w)) for w in weights}
    if len(projective) != 27:
        raise ValueError("sharp orbit size mismatch")
    print("PASS: every small deletion allowed by all frame equations"
          " breaks line transitivity; terminal orbit attains the bound")


if __name__ == "__main__":
    main()
