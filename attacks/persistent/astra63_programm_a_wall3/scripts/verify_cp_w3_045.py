#!/usr/bin/env python3
"""Recompute the sharp isogeny example from the classical modular polynomial."""
import argparse
import ast
import subprocess

PROGRAM = r"""
M=polmodular(5);
P=subst(M,x,4101);
print(apply(z->valuation(z,5),Vecrev(subst(P,y,y+1))));
print(valuation(poldisc(P),5));
print(polisirreducible(P*Mod(1,2)));
K=nfinit(P);
print(valuation(K.disc,5));
print(apply(q->[q.e,q.f,idealval(K,y-1,q),idealval(K,K.diff,q)],idealprimedec(K,5)));
W=subst(M,x,4096);
print(apply(z->valuation(z,5),Vecrev(subst(W,y,y+1))));
"""


def check():
    res = subprocess.run(["gp", "-fq", "-s", "64000000"], input=PROGRAM,
                         capture_output=True, text=True, check=True, timeout=45)
    if res.stderr:
        raise ValueError(res.stderr)
    shifted, poly_d, irr, field_d, places, other = map(
        ast.literal_eval, res.stdout.splitlines())
    if not irr or shifted != [2, 1, 1, 1, 1, 1, 0] or poly_d != 7:
        raise ValueError("claimed modular specialization does not match")
    if field_d != 5 or sorted(places) != [[1, 1, 1, 0], [5, 1, 1, 5]]:
        raise ValueError("maximal-order different or uniformizer failed")
    if other != [5, 2, 1, 1, 1, 1, 0]:
        raise ValueError("nearby lift did not change the Newton polygon")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true", required=True)
    ap.parse_args()
    check()
    print("PASS: quintic local uniformizer, different and nearby lift distinguished")
