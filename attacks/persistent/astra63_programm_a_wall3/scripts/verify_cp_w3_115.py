#!/usr/bin/env python3
"""Integral commutator and squaring tests for conjugate dyadic slots."""
from itertools import combinations
from sys import argv

from sympy import Matrix, diag, eye


def layer_rank(words,modulus):
    basis = {}
    for w in words:
        a = w-eye(w.rows)
        if any(x%modulus for x in a):
            raise RuntimeError("a word is outside the asserted congruence layer")
        z = sum((int(x)//modulus%2)<<j for j,x in enumerate(a))
        while z:
            k = z.bit_length()
            if k not in basis:
                basis[k] = z
                break
            z ^= basis[k]
    return len(basis)


def geometry(n):
    e = eye(n)
    form = Matrix(n,n,lambda j,k: 1 if j<k else (-1 if k<j else 0))
    vectors = [e[:,j] for j in range(n)]
    shears = [e+2*v*(form*v).T for v in vectors]
    basis = []
    while vectors:
        u,v,*tail = vectors
        if (u.T*form*v)[0]!=1:
            raise RuntimeError("pair is not primitive")
        basis.extend((u,v))
        vectors = [w+(v.T*form*w)[0]*u-(u.T*form*w)[0]*v for w in tail]
    change = Matrix.hstack(*basis)
    a = change*diag(*([1,-1]*(n//2)))*change.inv()
    if a.T*form*a != -form or any(x%2 for x in a-e):
        raise RuntimeError("missing multiplier minus one at level two")
    return shears,a


def comm(x,y):
    return x*y*x.inv()*y.inv()


def test(n,m):
    shears,a = geometry(n)
    single = [diag(*[s if x==i else eye(n) for x in range(m)])
              for i in range(m) for s in shears]
    pairs = [s*single[j%n].inv() for j,s in enumerate(single) if j>=n]
    if layer_rank(pairs,2)!=n*(m-1):
        raise RuntimeError("missing direction in the norm kernel")
    plain = [s*s for s in pairs]
    plain += [comm(u,v) for i in range(m)
              for u,v in combinations(single[n*i:n*i+n],2)]
    dim = m*n*(n+1)//2
    if layer_rank(plain,4)!=dim-n:
        raise RuntimeError("the paired square deficit changed")
    anti = diag(*([a]*m))
    words = plain+[comm(anti,s) for s in single]
    if layer_rank(words,4)!=dim or layer_rank([w*w for w in words],8)!=dim:
        raise RuntimeError("isolated symplectic directions do not lift")


if __name__ == "__main__":
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    test(4,3)
    test(6,2)
    print("Paired squares miss diagonal directions. Multiplier commutators "
          "recover the full layers modulo eight and sixteen.")
