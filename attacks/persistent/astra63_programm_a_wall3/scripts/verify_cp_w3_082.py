#!/usr/bin/env python3
"""Degree-one witnesses for a quintic specialization, from direct point counts."""
from sys import argv


def trace(q, z):
    squares = [0]*q
    for y in range(q):
        squares[y*y % q] += 1
    return q - sum(squares[(x**3 - 3*x + 2*z) % q] for x in range(q))


def projective_order(a, q, p):
    # First exponent for which the companion action fixes every projective line.
    perm = [(a - q*pow(i, -1, p)) % p if i else p for i in range(p)] + [a % p]
    if len(set(perm)) != p+1:
        raise RuntimeError("singular Frobenius")
    points = list(range(p+1))
    current = perm
    for d in range(1, p+2):
        if current == points:
            return sum(i == j for i, j in enumerate(perm)), d
        current = [perm[i] for i in current]
    raise RuntimeError("impossible order")


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    points = [(19, 6), (29, 11), (29, 15), (31, 8)]
    for q, z in points:
        if (7*(z**5+z)-1) % q or not ((5*z**4+1)*(z*z-1)) % q:
            raise RuntimeError(f"singular or missing lift {q, z}")
    traces = [trace(q, z) for q, z in points]
    if traces != [1, -4, -9, -3]:
        raise RuntimeError(f"trace mismatch {traces}")
    for p, i, want in [(43, 1, [(2, 42), (0, 44)]),
                       (47, 2, [(0, 16), (2, 46)]),
                       (59, 3, [(0, 10), (2, 58)])]:
        got = [projective_order(traces[j], points[j][0], p) for j in (0, i)]
        if got != want:
            raise RuntimeError(f"projective witnesses at {p}: {got}")
    print("The quintic residue lifts force split and nonsplit projective elements of order above five.")


if __name__ == "__main__":
    main()
