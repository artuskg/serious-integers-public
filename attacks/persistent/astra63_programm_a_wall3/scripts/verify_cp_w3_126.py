#!/usr/bin/env python3
"""Test dyadic layer costs with unrestricted reduction of the multiplier."""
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


def forms(x,y):
    a = b = 0
    for i,j in product(range(4),repeat=2):
        if x>>i&1 and y>>j&1:
            s,t = sorted([i,j])
            a ^= 1<<(s+t*(t+1)//2)
            b ^= int(i>j)
    return a,b


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    V = spaces(4)
    coeff = {k:forms(*k) for k in product(range(1,16),repeat=2)}
    compatible = {k:sum(1<<t for t in range(1024) if (a&t).bit_count()%2==b)
                  for k,(a,b) in coeff.items()}
    rectangles = []
    for d,e in product(range(1,5),repeat=2):
        if d+e<=4:
            continue
        for U,D in product(V[d],V[e]):
            mask = (1<<1024)-1
            for key in product(U,D):
                mask &= compatible[key]
            if mask:
                diag = [x&y for x,y in product(U,D)]
                if rank(diag)<2*(d+e-4)-1:
                    raise RuntimeError("deficient first layer")
                rectangles.append((U,D,mask,diag,d+e-4))
    end_case = False
    for (u,v,x,f,k),(a,b,y,h,m) in product(rectangles,repeat=2):
        if not x&y or rank(u+a)>len(a) or rank(b+v)>len(v):
            continue
        cost = rank(f+h)+rank(coeff[t][0] for t in product(u,b))
        if cost<2*(k+m)-1:
            raise RuntimeError("deficient later layer")
        if len(u)==len(b)==1 and cost==3:
            end_case = True
    if not end_case:
        raise RuntimeError("missing sharp two-line degeneration")
    A = (1,1-16**2,1-25**2,1-65**2)
    bits = {}
    def chi(t):
        return sum(bits.setdefault(p,1<<(4+len(bits)))
                   for p,e in factorint(t).items() if e%2)
    rows = []
    for j,b in enumerate(A):
        rows.append(1 if not j else chi(A[0]-b))
        u = 2 if j==1 else chi(A[1]-b)
        v = 4 if j==2 else chi(A[2]-b)
        rows.append(u^v)
    if rank(rows)!=3 or rank([x&15 for x in rows])!=3:
        raise RuntimeError("attaining surface has changed degree or multiplier")
    print("The residual rectangles and nested surface flags obey the "
          "dyadic bound. The two selected halves cost degree eight.")


if __name__=="__main__":
    main()
