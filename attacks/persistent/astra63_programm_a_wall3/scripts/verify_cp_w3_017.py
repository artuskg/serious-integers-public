#!/usr/bin/env python3
"""Test the two Pell labels against field discriminants and ideal factorization."""
import argparse
from math import gcd, prod
from subprocess import run
from sympy import factorint, isprime

B = 1727


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sf(a):
    return prod(int(q) for q, e in factorint(a).items() if e % 2)


def inspect(v, w):
    P, Q = 1728*v*v-1, 1728*B*w*w+1
    X, U = B*w*w-v*v, 2*abs(v*w)
    require((X+1) % B == 0, "nonintegral V")
    V = (X+1)//B
    poly = f"x^2-({1728*U})*x+({1728*V-1})"
    program = f"""
F={poly};
k=nfinit(F);a=Mod(-({X})+({B*U})*x,F);
t=idealfactor(k,a);
print(k.disc);
print(Vec(t[,2]));
"""
    gp = run(["gp", "-fq"], input=program, text=True, capture_output=True, check=True)
    require(not gp.stderr, gp.stderr)
    D, powers = gp.stdout.splitlines()
    return (sf(P//B), sf(Q)), int(D), powers, gcd(P, Q)


def main():
    # A single split prime of exact order six. No prime-window asymptotic is tested.
    require(isprime(559549), "prime witness")
    labels, D, orders, g = inspect(1678643, 10071810)
    require(g == 1 and orders == "[6]" and D == prod(labels),
            "cubic generator or pole multiplicity")
    require(labels == (13*107*2026940303, 94033*3219369554398897),
            "assignment of the two squarefree factors")
    first = inspect(1, 18)
    later = inspect(47741189, 18)
    require(first[:2] == later[:2] and first[2] == "[2]" and later[2] == "[2, 2, 2]"
            and first[3] == later[3] == 1, "fixed-field recurrence")
    labels, D, _, g = inspect(1728, 65)
    require(g == 37 and prod(labels) == 37**2*D, "missed shared ramification")
    print("Exact split sixth power, recurrent Pell labels, and a common-prime failure reproduced.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    main()
