#!/usr/bin/env python3
"""Quadratic costs of half fibres from the full moving-branch image."""
from collections import Counter
from sys import argv


def sign_mask(n):
    m = int(n<0)
    a = abs(n)
    for i in range(2,abs(n)+1):
        while a%i==0:
            a //= i
            m ^= 1<<i
    return m


def orbit_sizes(A):
    n = len(A)
    out = []
    for subset in range(1,1<<n):
        basis = {}
        for i,a in enumerate(A):
            row = 0
            for j,b in enumerate(A):
                if subset>>j&1:
                    row ^= 1<<(20+j) if i==j else sign_mask(b-a)
            while row:
                f = row.bit_length()
                if f not in basis:
                    basis[f] = row
                    break
                row ^= basis[f]
        out.append(1<<len(basis))
    return out


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    S = orbit_sizes((1,6,9,10))
    U = orbit_sizes((1,2,3,4))
    if S[7]!=2 or Counter(S)!={16:11,8:3,2:1}:
        raise RuntimeError("loss of the distinguished half over degree two")
    if Counter(U)!={16:10,8:5}:
        raise RuntimeError("unintended quadratic half in the comparison quartet")
    print("The half over the branch ten is quadratic. The consecutive "
          "quartet has no half of nonzero two-torsion below degree eight.")


if __name__=="__main__":
    main()
