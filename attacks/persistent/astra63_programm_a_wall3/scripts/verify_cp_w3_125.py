#!/usr/bin/env python3
"""Optimize the first extra dyadic length on full residual subspaces."""
from collections import defaultdict
from itertools import product
from sys import argv

from sympy import factorint


def spaces(n):
    data = {frozenset([0]):()}
    for v in range(1,1<<n):
        for S,B in list(data.items()):
            if v not in S:
                data.setdefault(S.union(x^v for x in S),B+(v,))
    ret = defaultdict(list)
    for B in data.values():
        ret[len(B)].append(B)
    return ret


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def optimize(A):
    n = len(A)
    primes = {}
    def bit(a):
        if a not in primes:
            primes[a] = 1<<(n+len(primes))
        return primes[a]
    def chi(t):
        return sum(bit(p) for p,e in factorint(t).items() if e%2)
    table = [[chi(a-b) if i!=j else 1<<i for j,b in enumerate(A)]
             for i,a in enumerate(A)]
    def pairing(u,v):
        z = 0
        for i,j in product(range(n),repeat=2):
            if u>>i&1 and v>>j&1:
                z ^= table[i][j]
        return z
    pair = {(i,j):pairing(i,j) for i,j in product(range(1,1<<n),repeat=2)}
    sub = spaces(n)
    ans = [n+1]*3
    witness = None
    for d in range(1,n+1):
        for U,V in product(sub[d],sub[n+1-d]):
            c = rank(pair[t] for t in product(U,V))
            if c<ans[0]:
                ans[0] = c
                witness = U,V
            if d==1:
                ans[1] = min(ans[1],c)
            if d==n:
                ans[2] = min(ans[2],c)
    return ans,witness


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    for A in [(1,2,3,4),(1,6,9,10),(-67599,-46655,1,38026,82945,1656370)]:
        costs,witness = optimize(A)
        target = [3,3,3] if A[1]==2 else ([1,1,2] if A[1]==6 else [1,2,2])
        if costs!=target:
            raise RuntimeError((A,costs,witness))
        if len(A)==6 and witness!=((4,8,16,32),(1,2,4)):
            raise RuntimeError("the interior cut changed")
    print("The consecutive quartet costs degree eight on every lattice. "
          "An interior cut in genus three reduces the least degree to two.")


if __name__=="__main__":
    main()
