#!/usr/bin/env python3
"""Compare projective Thomae products to finite cluster integration."""
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from sys import argv

from sympy import factorint


def det(a,b):
    return abs(a[0]*b[1]-a[1]*b[0])


def order(n,p):
    v = 0
    while n%p==0:
        v += 1
        n //= p
    return v


def test(A):
    n = len(A)
    g = n//2-1
    edges = {(i,j):det(a,A[j]) for i,a in enumerate(A) for j in range(i)}
    values = [prod(v for (i,j),v in edges.items() if (i in S)==(j in S))
              for S in combinations(range(n),g+1) if 0 in S]
    divisor = gcd(*values)
    seen = set()
    for p in factorint(prod(edges.values())):
        total = sum(order(t,p) for t in edges.values())
        expected = Fraction(g*total,2*g+1)-order(divisor,p)
        cluster_weight = 0
        for k in range(1,max(order(t,p) for t in edges.values())+1):
            parts = {}
            q = p**k
            for x,y in A:
                key = (0,x*pow(y,-1,q)%q) if y%p else (1,y*pow(x,-1,q)%q)
                parts[key] = 1+parts.get(key,0)
            for s in parts.values():
                if s>1:
                    seen.add(s)
                    a = s//2
                    cluster_weight += Fraction(a*(g+1-a-s%2),2*g+1)
        if expected!=cluster_weight:
            raise RuntimeError(("unbalanced local partition",p,expected,cluster_weight))
    return sorted(seen),max(values)//divisor


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    A = [(1,0),(0,1),(1,1),(1,3),(1,9),(4,1)]
    B = [(1,0),(0,1)]+[(2**i,1) for i in range(8)]
    if test(A)!=([2,3],528) or test(B)!=(list(range(2,9)),590490000):
        raise RuntimeError("the primitive Thomae coordinates or cluster sizes changed")
    print("Primitive products reproduce both nested and disjoint projective "
          "clusters, including the branch at infinity.")


if __name__=="__main__":
    main()
