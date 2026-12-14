#!/usr/bin/env python3
"""Test exact image indices by counting constrained lifts through level sixteen."""
from itertools import combinations, product
from sys import argv

import numpy as np
from sympy import factorint, kronecker_symbol
from sympy.ntheory.modular import crt


def residues(A,C):
    edges = [a-b for a,b in combinations(A,2)]
    odds = sorted({p for d in edges for p in factorint(abs(d)) if p>2})
    vals = [[1] if C%p==0 else [1,next(x for x in range(2,p) if pow(x,(p-1)//2,p)>1)]
            for p in odds]
    for mu in (1,3,5,7):
        signs=set()
        for w in product(*vals):
            x=int(crt([8]+odds,[mu]+list(w))[0])
            signs.add(tuple(int(kronecker_symbol(int(d),x)) for d in edges))
        yield mu,signs


def encode(B):
    i,j=np.triu_indices(4,1)
    return (B[:,i,j]%2)@(1<<np.arange(6))


def lifts():
    J=np.kron(np.eye(2,dtype=int),np.array([[0,1],[-1,0]]))
    R=((np.arange(65536)[:,None]>>np.arange(16))&1).reshape(-1,4,4)
    linear=encode(R.transpose(0,2,1)@J+J@R)
    result={}
    for e in (0,1,2):
        demand=np.array([2,2+int(e==2),2,2])[:,None]+np.array([int(e>0),0,0,0])
        final=np.bincount(linear[(R*(demand>=4)).sum(axis=(1,2))==0],minlength=64)
        for mu in (1,5):
            ok=(linear==encode(((mu-1)//4*J)[None])[0]) & ((R*(demand>=3)).sum(axis=(1,2))==0)
            G=np.eye(4,dtype=int)+4*R[ok]
            B=G.transpose(0,2,1)@J@G
            result[e,mu]=sum(int(final[encode((B-t*J)//8)].sum()) for t in (mu,mu+8))
    return result


def test_lattices():
    # Exponents of Lambda in T, in the order e1,e2,f1,f2.
    for a,D in [(1,[5,1,-4,0]),(0,[2,1,-2,-1]),(-3,[2,-1,-5,-2])]:
        D=np.array(D)
        for bits in product((0,1),repeat=4):
            v=np.array(bits)
            if not v.any():continue
            G=np.diag([5,5,1,1])
            if v[2:].any():
                for i,j,k in product((0,1),repeat=3):
                    B=np.array([[i,j],[j,k]])
                    if not ((B@v[2:]-v[:2])%2).any():
                        G[:2,2:]=4*B
                        break
            else:
                G=np.diag([1,1,5,5])
            err=G-np.eye(4,dtype=int)
            if np.any(err@v%8) or np.any(err%(4<<np.maximum(0,D[None,:]-D[:,None]))):
                raise RuntimeError(("simultaneous congruences",a,v))
            J=np.block([[np.zeros((2,2),int),np.eye(2,dtype=int)],
                        [-np.eye(2,dtype=int),np.zeros((2,2),int)]])
            if not np.array_equal(G.T@J@G,5*J):
                raise RuntimeError("multiplier five failed")


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    test_lattices()
    counts=lifts()
    Q=(1,4,11,30)
    for A,C,expected in [((1,2,3,4),1,(7,11,12)),(Q,1,(11,15,17)),(Q,5,(11,15,16))]:
        U=dict(residues(A,C))
        # Independent diagonal choices and unrestricted next two tangent layers.
        total=sum(map(len,U.values()))*16*2**21
        for e,power in enumerate(expected):
            fixed=sum(counts[e,mu] for mu in (1,5) if (1,)*6 in U[mu])
            if (1<<power)*fixed!=total:
                raise RuntimeError((A,C,e,total,fixed))
    print("Cyclotomic residues and level-sixteen lifts distinguish the extra "
          "factor at the boundary. The two-lattice multiplier survives odd lengths.")


if __name__=="__main__":
    main()
