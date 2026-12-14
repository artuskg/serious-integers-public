#!/usr/bin/env python3
"""Hodge intersections by direct Gauss-Manin transport, independently of residues."""
import sys
import numpy as np


def hodge(g, p, e, a):
    # P(x) = x(x-1)...(x-2g+1), y^2=(x-z)P(x), z=a+t.
    n = 2*g
    P = np.array([1], dtype=np.int64)
    for root in range(n):
        P = np.convolve(P, [-root, 1]) % p
    # Matrix of P(z) * nabla on x^i dx/y using d(y/(x-z)).
    # z powers are represented by the second array axis in Q[i,j]=[x^i t^j].
    zpow = np.zeros((n+1, e), dtype=np.int64)
    zpow[0, 0] = 1
    for i in range(1, n+1):
        zpow[i] = a*zpow[i-1] % p
        zpow[i, 1:] = (zpow[i, 1:] + zpow[i-1, :-1]) % p
    denom = (P @ zpow) % p
    Q = np.zeros((n, e), dtype=np.int64)
    for i in range(n):
        Q[i, 0] = (i+1)*P[i+1]
        Q[i] -= P[i+1:] @ zpow[:n-i]
    Q %= p
    C = np.zeros((e, n, n), dtype=np.int64)
    for j in range(n):
        for i in range(n):
            num = np.convolve(zpow[j], Q[i])[:e]
            if j > i:
                num += np.convolve(denom, zpow[j-i-1])[:e]
            C[:, i, j] = (num * pow(2, -1, p)) % p
    # denom * U' = U * C, U(0)=1, Hodge = first g columns.
    U = np.zeros_like(C)
    U[0] = np.eye(n, dtype=np.int64)
    for s in range(e-1):
        rhs = sum(U[j] @ C[s-j] for j in range(s+1))
        for i in range(1, s+1):
            rhs -= int(denom[i])*(s-i+1)*U[s-i+1]
        U[s+1] = (rhs * pow((s+1)*int(denom[0]), -1, p)) % p
    # Lower block of first columns times inverse of their upper block.
    graph = U[:, g:, :g].copy()
    for i in range(1, e):
        graph[i] -= sum(graph[i-j] @ U[j, :g, :g] for j in range(1, i+1))
        graph[i] %= p
    return graph


def rank(A, p):
    R = A.copy()
    k = 0
    for j in range(R.shape[1]):
        piv = np.flatnonzero(R[k:, j] % p)
        if len(piv):
            i = k + int(piv[0])
            R[[i, k]] = R[[k, i]]
            R[k] = (R[k]*pow(int(R[k, j]), -1, p)) % p
            R[k+1:] = (R[k+1:] - R[k+1:, j:j+1]*R[k]) % p
            k += 1
    return k


def exponents(g, p, e, a, zeta, speed):
    if pow(zeta, e, p) != 1 or zeta == 1:
        raise ValueError("wrong inertia")
    F = hodge(g, p, e, a)
    blocks = np.zeros((e*g, e*g), dtype=np.int64)
    for i in range(1, e//speed+1):
        shift = i*speed
        for j in range(e-shift):
            k = j + shift
            blocks[k*g:(k+1)*g, j*g:(j+1)*g] = (
                F[i]*(pow(zeta, shift, p)-1)) % p
    # Rank increments modulo t^n count Smith valuations strictly below n.
    lengths = [rank(blocks[:n*g, :n*g], p) for n in range(e+1)]
    return [i for i, count in enumerate(np.diff(lengths, n=2), 1)
            for _ in range(int(count))]


def main():
    if sys.argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    for args, want in [
        ((3, 31, 6, 9, 5, 1), [1, 3, 5]),
        ((3, 29, 4, 10, 28, 1), [1, 3]),
        ((2, 41, 8, 7, 9, 2), [2, 6]),
        ((2, 41, 8, 7, 40, 2), []),
    ]:
        got = exponents(*args)
        if got != want:
            raise RuntimeError(f"horizontal Hodge orders {args}: {got} versus {want}")
    print("Gauss-Manin transport detects the odd orders, truncation and the fixed square branch.")


if __name__ == "__main__":
    main()
