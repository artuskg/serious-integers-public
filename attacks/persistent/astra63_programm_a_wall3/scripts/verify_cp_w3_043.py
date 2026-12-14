#!/usr/bin/env python3
"""A signed septimic orbit at a split pole and exact Bernoulli matrix tests."""
import argparse
import subprocess
from itertools import product

import numpy as np

CODE = r"""
q=5; p=11; f=x^3+x^2+q^(2*p); g=prod(i=1,7,x-q^i)+q^29;
shape(l)={
  my(D=factormod(g,l));
  if(vecmax(D[,2])!=1,error("inseparable test"));
  return(vecsort(vector(matsize(D)[1],i,poldegree(D[i,1]))))
};
if(shape(7)!=[7] || shape(41)!=[2,5],error("wrong permutation witnesses"));
l=315421;
if(!isprime(l) || (poldisc(f)*poldisc(g))%l==0 || valuation(polresultant(f,g),l)!=1,error("sign witness"));
D=factorpadic(g,q,22);
if(matsize(D)[1]!=7,error("nonsplit abscissae"));
roots=vector(7,i,-polcoef(D[i,1],0)/polcoef(D[i,1],1));
if(!vecmin(vector(7,i,issquare(subst(f,x,roots[i])))),error("missing ordinate"));
print(vecsort(vector(7,i,valuation(roots[i],q))))
"""


def matrix_check():
    # Finite Fourier moments on a truncated grid with unequal weights.
    points = np.array(list(product(range(6), repeat=2)))
    q = 13
    phases = np.array([(1, 1), (1, -1), (0, 5), (3, 1)])
    weights = np.array([17, 29, 23, 37], dtype=np.int64)
    r = ((points[:, None, :] - points[None, :, :]) @ phases.T) % q
    gram = (q*q - 6*r*(q-r)) @ weights
    denom = q*q*int(sum(weights))
    moment = sum(int(t)**2 for t in gram.flat)
    floor = q**4*len(points)**2*int(weights @ weights)
    if 5*moment < floor:
        raise ValueError("second moment fell below the frequency contribution")
    if sum(int(t)**3 for t in gram.flat) < 0:
        raise ValueError("negative full cubic moment")
    # Removing the diagonal invalidates positivity of the cubic moment.
    a = np.arange(1, 13)
    if sum(int(q*q - 6*t*(q-t))**3 for t in a) >= 0:
        raise ValueError("diagonal-free negative control lost")
    if max(gram[i, j] for i in range(len(points)) for j in range(i)) >= denom:
        raise ValueError("configuration fails to separate rows")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    job = subprocess.run(["gp", "-fq"], input=CODE, text=True,
                         capture_output=True, timeout=50, check=True)
    if job.stderr or job.stdout.strip() != "[1, 2, 3, 4, 5, 6, 7]":
        raise ValueError((job.stdout, job.stderr))
    matrix_check()
    print("PASS: full signed septimic action and distinct pole orders,"
          " with diagonal-sensitive spectral moments")


if __name__ == "__main__":
    main()
