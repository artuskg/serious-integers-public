#!/usr/bin/env python3
"""Compare incidence, pairwise relations and cocycle detection modulo three."""
import argparse
from itertools import product


def rank3(rows):
    basis = {}
    for row in rows:
        vector = [x % 3 for x in row]
        for i in range(len(vector)):
            pivot = vector[i]
            if not pivot:
                continue
            if i not in basis:
                basis[i] = [(pivot*x) % 3 for x in vector]
                break
            vector = [(x-pivot*y) % 3 for x, y in zip(vector, basis[i])]
    return len(basis)


def relation_test():
    forms = [a for a in product(range(3), repeat=4) if any(a)]
    reps = [a for a in forms if next(i for i in a if i) == 1]
    width = len(reps)
    pos = {}
    for i, a in enumerate(reps):
        pos[a] = i, 1
        pos[tuple(-x % 3 for x in a)] = i, -1

    def delta(row, f, c):
        if f in pos:
            index, sign = pos[f]
            row[index] += c*sign

    def incidence():
        for x in reps:
            for t in (0, 1):
                row = [0]*width
                for f in forms:
                    if sum(a*b for a, b in zip(x, f)) % 3 == t:
                        delta(row, f, 1)
                yield row

    def pairs():
        for i, f in enumerate(forms):
            for h in forms[i:]:
                row = [0]*width
                delta(row, tuple((x+y) % 3 for x, y in zip(f, h)), 1)
                delta(row, f, -1)
                delta(row, h, -1)
                yield row

    def evaluations_hold(row):
        return not any(sum(c*f[j] for c, f in zip(row, reps)) % 3 for j in range(4))

    if width-rank3(incidence()) != 36 or width-rank3(pairs()) != 4:
        raise ValueError("incorrect distinction between incidence and linearity")
    if rank3(reps) != 4 or not all(evaluations_hold(row) for row in pairs()):
        raise ValueError("linear evaluations do not span the additive kernel")


def scalar_failure():
    # A length-three Jordan block for a group of order three.
    def act(v):
        a, b, c = v
        return ((a+b) % 3, (b+c) % 3, c)

    values = set()
    for v in product(range(3), repeat=3):
        if not any((x+y+z) % 3 for x, y, z in zip(v, act(v), act(act(v)))):
            values.add(v[-1])
    if values != {0}:
        raise ValueError("a cocycle lifted the nonzero fixed-form character")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    relation_test()
    scalar_failure()
    print("PASS: incidence is strictly weaker, and the nonscalar obstruction survives")
