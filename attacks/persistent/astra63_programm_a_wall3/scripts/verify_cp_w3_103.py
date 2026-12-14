#!/usr/bin/env python3
"""Check a coupled lattice against all projection orders and a minimax LP."""
from itertools import combinations, permutations
from sys import argv

from scipy.optimize import linprog
from sympy import Matrix, Rational


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    a,b,c,d,u,v,w = [Matrix.eye(7)[i,:] for i in range(7)]
    rows = [[a,b,c,d+v],[b+c,d,u+v],[v,w],[v+w]]
    blocks = [Matrix.vstack(*r) for r in rows]
    sizes = (2,2,3,1)
    indices = set(range(4))
    whole = Matrix.vstack(*blocks)
    def corank(s):
        rest = [blocks[i] for i in sorted(indices-set(s))]
        return 7-(Matrix.vstack(*rest).rank() if rest else 0)
    support = {s:Rational(corank(s),sum(sizes[i] for i in s))
               for k in range(1,5) for s in combinations(sorted(indices),k)}
    payoff = set()
    for order in permutations(indices):
        # Kernel bases are recomputed after each projection.
        kernel = Matrix.eye(7)
        losses = [0]*4
        for i in order:
            null = (blocks[i]*kernel).nullspace()
            losses[i] = kernel.cols-len(null)
            if not null:
                break
            kernel = kernel*Matrix.hstack(*null)
        payoff.add(tuple(losses))
    lp = linprog([0,0,0,0,-1],A_ub=[[-a for a in s]+[1] for s in payoff],
                 b_ub=[0]*len(payoff),A_eq=[list(sizes)+[0]],b_eq=[1],
                 method="highs")
    N = [4,4,1,1]
    gram = sum((block.T*block/q for block,q in zip(blocks,N)),Matrix.zeros(7))
    best = max(support.values())
    if whole.rank() != 7 or best != Rational(5,4):
        raise RuntimeError("wrong maximal supported rank density")
    if [s for s in support if support[s] == best] != [(0,1)]:
        raise RuntimeError("missing the unique coupled obstruction")
    if not lp.success or abs(lp.fun+float(best)) > 1e-10:
        raise RuntimeError("projection game has a different value")
    if max(abs(x-y) for x,y in zip(lp.x,[.25,.25,0,0,1.25])) > 1e-9:
        raise RuntimeError("wrong worst allocation of log exponents")
    if gram.det() != Rational(39,2048):
        raise RuntimeError("incorrect polarized lattice volume")
    print("Independent projection orders and the support ranks both "
          "identify the first two types as the unique worst subset.")


if __name__ == "__main__":
    main()
