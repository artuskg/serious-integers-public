#!/usr/bin/env python3
"""Two independent phases on one elliptic curve, and a finite affine stress test."""
import argparse
from math import prod
from sympy import Matrix, isprime

P = 257
PLACES = (17, 19)
R = prod(PLACES)
Q = 23
B = 2 * (1 + R**P)


def witness(offsets, q=Q):
    if not all(isprime(l) for l in (*PLACES, q, P)):
        raise ValueError("nonprime parameter")
    discr = -16 * (-108 + 27*B*B)
    if not discr % P or not discr % q:
        return "bad"
    radicands = [3 + u + (B-2)//(u*u) for u in offsets]
    # Outcomes at q depend on the actual point field, not just the cubic.
    if any(pow(d, (q-1)//2, q) != 1 for d in radicands):
        return "degree"
    trace = q - sum((y*y-x*x*x+3*x-B) % q == 0 for x in range(q) for y in range(q))
    if pow(trace*trace-4*q, (P-1)//2, P) != P-1:
        return "image"
    phase_rows = []
    for l in PLACES:
        if discr % l**P or not discr % l**(P+1):
            return "period"
        row = []
        for u, d in zip(offsets, radicands):
            # Smooth non-node or the first annulus at the double root.
            if u % l:
                row.append(0)
            elif u % (l*l) and d % l == 3:
                row.append(1)
            else:
                return "annulus"
        phase_rows.append(row)
    if not Matrix(phase_rows).det() % P:
        return "phase"
    return trace, phase_rows


def affine_rank(trace, rows, scalar, depth):
    # Homogeneous coordinates for two points, at level p^3.
    modulus = P**3
    def affine(a, b, c, d, t):
        return Matrix([[a,b,0,0,t[0]], [c,d,0,0,t[1]],
                       [0,0,a,b,t[2]], [0,0,c,d,t[3]], [0,0,0,0,1]])
    s = affine(scalar, 0, 0, scalar, [2,13,5,7])
    f = affine(0, -Q, 1, trace, [23,17,4,19])
    out = []
    for j, (u, v) in enumerate(rows):
        h = affine(1, depth, 0, 1, [u+(j+3)*depth,0,v-5*depth,0])
        comm = s*h*s.inv_mod(modulus)*h.inv_mod(modulus) % modulus
        conj = f*comm*f.inv_mod(modulus) % modulus
        if any(a[:4, :4] != Matrix.eye(4) for a in (comm, conj)):
            raise ValueError("linear contaminant")
        out.extend([a[:4,4] for a in (comm, conj)])
    return bool(Matrix.hstack(*out).det() % P)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    data = witness(PLACES)
    if isinstance(data, str) or data[0] != -6 or not affine_rank(*data, 2, P):
        raise ValueError(data)
    if args.self_test:
        if witness((17,17)) != "phase" or witness(PLACES, 7) != "degree":
            raise ValueError("dependent phases or wrong residue field accepted")
        if affine_rank(*data, 1+P, P):
            raise ValueError("scalar one modulo p supplied full rank")
    print("Independent Tate components and the degree-one Frobenius witness passed.")


if __name__ == "__main__":
    main()
