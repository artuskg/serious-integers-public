#!/usr/bin/env python3
"""Realize a nonsaturated projection kernel on a product of elliptic curves."""
from argparse import ArgumentParser
from subprocess import run

PROGRAM = r"""
E=ellinit([1,2,0,3,0]); P=[1,2]; T=[0,0]; zero=[0];
print([ellcard(E,5),ellcard(E,19),ellorder(E,P),ellorder(E,T)]);
project(V)=elladd(E,V[1],ellmul(E,V[2],7));
W=[ellsub(E,T,ellmul(E,P,7)),P];
U=vector(2,i,ellmul(E,W[i],2));
print([project(W),project(U)]);
G=ellheightmatrix(E,[P,U[1]])+ellheightmatrix(E,[zero,U[2]]);
print(bestappr(G/ellheight(E,P),1000));
print(bestappr(matdet(G)/(G[2,2]*ellheight(E,P)),1000))
"""


def main():
    gp = run(["gp", "-fq"], input=PROGRAM, text=True, capture_output=True, check=True)
    if gp.stderr:
        raise ValueError(gp.stderr)
    rows = gp.stdout.strip().splitlines()
    if rows[:2] != ["[4, 26, 0, 2]", "[[0, 0], [0]]"]:
        raise ValueError(("order of the image torsion and actual kernel", rows))
    if rows[2:] != ["[1, -14; -14, 200]", "1/50"]:
        raise ValueError(("height pairing and perpendicular contribution", rows))
    print("An elliptic product realizes a nonsaturated kernel of index two "
          "and a perpendicular height of one fiftieth of the first height.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    main()
