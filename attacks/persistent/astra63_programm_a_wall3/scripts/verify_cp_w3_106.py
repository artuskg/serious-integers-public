#!/usr/bin/env python3
"""Optimize two distinct symplectic factors with a shared multiplier."""
from itertools import product
from math import isqrt
from sys import argv

from sympy import primerange


def options(p,b,limit):
    # Build the attaining lattice with elementary plane depths as even
    # as possible. Use its discriminant-kernel index and extra-vector orbit.
    r = 0
    while True:
        s,extra = divmod(r,2)
        q,t = divmod(s,b)
        depths = [q]*(b-t)+[q+1]*t
        l = depths.count(0)
        price = p**((2*b+1)*s)
        for j in range(l+1,b+1):
            price = price*(p**(2*j)-1)//p**(2*j)
        if extra:
            price *= p**(2*b)-(p**(2*b-2*l) if l else 0)
        if price > limit:
            break
        level = max(depths)
        yield p**r,price,(p-1)*p**(level-1) if level else 1
        r += 1


def masks(bound,independent):
    result = [(1,1,1)]
    for p in primerange(2,isqrt(bound+1)+1):
        new = []
        for (a,u,j),(b,v,k) in product(options(p,1,bound),options(p,2,bound)):
            if a*b == 1:
                continue
            cost = u*v*(j*k if independent else max(j,k))
            for e,x,y in result:
                if cost*e <= bound:
                    new.append((cost*e,a*x,b*y))
        result.extend(new)
    return result


def peak(data,bound,d):
    return max((x**d[0]*y**d[1],-e,x,y) for e,x,y in data if e<=bound)


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    bound = 100000
    data = masks(bound,False)
    wrong = masks(bound,True)
    if peak(data,bound,(1,2)) != (5184,-86400,4,36):
        raise RuntimeError("incorrect global bounded-degree maximum")
    def need(candidates):
        return min((e,x,y) for e,x,y in candidates if (x*y*y)%729 == 0)
    if need(data) != (11520,9,9) or need(wrong) != (23040,9,9):
        raise RuntimeError("failed to separate the shared determinant")
    if peak(data,30,(1,2)) != (16,-30,1,4):
        raise RuntimeError("the minimal changed-lattice plane disappeared")
    print("The mixed maximum uses torsion at both two and three. "
          "Charging independent multipliers doubles the degree for 729.")


if __name__ == "__main__":
    main()
