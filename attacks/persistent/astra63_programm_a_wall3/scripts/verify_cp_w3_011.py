#!/usr/bin/env python3
"""Find the sharp row obstruction and distinguish ambient from cyclic rank."""
import argparse
from itertools import product
from fractions import Fraction as F


def require(ok, label):
    if not ok:
        raise ValueError(label)


def experiment(p, m, L):
    weights = [F(p*p+i)+F((i**3+2*i+1) % p, p) for i in range(1, p)]
    total = sum(weights)
    # Compute signed window energies separately for all nontrivial residues.
    energies = []
    for d in range(p):
        phases = [F((i*d) % p, p) for i in range(1, p)]
        energies.append(sum(w*(t*t-t+F(1, 6)) for t, w in zip(phases, weights))/(2*total))
    require(max(energies[1:]) < 0, "a nontrivial character becomes positive")
    v = [L**j for j in range(m)]
    radius = L+1
    critical = None
    for b in product(range(-radius, radius+1), repeat=m):
        norm = sum(x*x for x in b)
        if not norm or norm > L*L+1:
            continue
        r = sum(x*y for x, y in zip(b, v)) % p
        if energies[r] > F(norm, 12*L*L):
            raise ValueError("small row defeats the abstract height")
        if not r:
            critical = min(critical or norm, norm)
    require(critical == L*L+1, "non-sharp first kernel row")
    require(F(critical, 24*L*L) < energies[0], "false factor-two improvement unseen")
    return critical


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    cases = [(37, 2, 6), (67, 3, 4), (83, 4, 3)]
    critical = [experiment(*case) for case in cases]
    # The sparse phase pattern does not promise any gain for an unrelated lift.
    p = 67
    v = (1, 4, 16)
    perturbed = [tuple((i*v[j]+int(i == j+1)) % p for j in range(3)) for i in range(1, p)]
    a, b, c = perturbed[:3]
    det = a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    require(det % p, "rank-increasing perturbation missed")
    print("Shortest squared costs for the radix kernel rows:", critical)
    print("The phase rank can become full by changing only the initial windows.")


if __name__ == "__main__":
    main()
