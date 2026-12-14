#!/usr/bin/env python3
"""Compute mixed torsion costs on cyclotomic units and paired quartets."""
from collections import defaultdict
from itertools import product
from sys import argv

from sympy import kronecker_symbol
from sympy.ntheory.modular import crt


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



def chars(A,S,wrong=False):
    primes=[2,3,5,7,13,19,29]
    moduli=[8]+primes[1:]
    units = []
    for p,d in zip(primes,moduli):
        if p in S:continue
        for v in ([3,5] if p==2 else [next(k for k in range(2,p) if pow(k,(p-1)//2,p)==p-1)]):
            units.append(int(crt(moduli,[v if t==d else 1 for t in moduli])[0]))
    def chi(h):
        if wrong:
            for p in S:
                while h%p==0:h//=p
        return sum((1<<j) for j,u in enumerate(units) if kronecker_symbol(h,u)==-1)
    return [[chi(a-b) if i!=j else 1<<(12+i) for j,b in enumerate(A)] for i,a in enumerate(A)]

def cases(A,S,wrong=False):
    X = chars(A,S,wrong)
    pair = {}
    for u,v in product(range(1,16),repeat=2):
        t = 0
        for i,j in product(range(4),repeat=2):
            if u>>i&1 and v>>j&1:t^=X[i][j]
        pair[u,v] = t
    VS=spaces(4)
    patterns=set()
    for h in range(1,5):
        for U,D in product(VS[h],VS[5-h]):
            basis={}
            for key in product(U,D):
                f = pair[key]
                while f:
                    k = f.bit_length()
                    if k not in basis:
                        basis[k]=f;break
                    f ^= basis[k]
            t = sum(j>12 for j in basis)
            patterns.add((t,tuple(sorted(v for j,v in basis.items() if j<=12))))
    return (min(t+len(B) for t,B in patterns),
            min(t+s+rank(B+C) for t,B in patterns for s,C in patterns))


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    A = (1,4,11,30)
    P = (3,5,7,13,19,29)
    if cases(A,())!=(4,5) or cases(A,(3,))!=(3,4) or cases(A,P)!=(3,4):
        raise RuntimeError("wrong mixed first-gain indices")
    if cases(A,P,True)!=(2,3):
        raise RuntimeError("the unsigned-prime substitution went undetected")
    print("Direct characters on the permitted units give the common "
          "dyadic cost and distinguish the unsigned-prime error.")


if __name__=="__main__":
    main()
