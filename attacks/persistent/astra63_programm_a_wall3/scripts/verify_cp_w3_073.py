#!/usr/bin/env python3
"""A degree-five fibre, along with all of its two- and three-isogenous targets."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
b=37*41*43;
R=(x-1)^5-b;
{
  forprime(l=2,3,
    P=polresultant(R,polmodular(l,0,x,y),x);
    if(!polisirreducible(P),error("target degree drop"));
    K=nfinit([P,[37,41,43]]); J=Mod(y,P);
    for(i=1,3,q=[37,41,43][i]; S=idealprimedec(K,q);
      print([l,q,vecsort(vector(#S,j,[S[j].e,S[j].f,idealval(K,K.diff,S[j]),
                                  idealval(K,J,S[j]),idealval(K,J-1728,S[j])]))])
    )
  )
}
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    output = run(["gp", "-fq", "-s", "128000000"], text=True, input=GP,
                 check=True, capture_output=True)
    if output.stderr.strip():
        raise RuntimeError(output.stderr)
    data = [literal_eval(s) for s in output.stdout.splitlines()]
    profiles = {(2, 37): [3], (2, 41): [3], (2, 43): [3],
                (3, 37): [2, 2], (3, 41): [4], (3, 43): [2, 2]}
    for degree, prime, local in data:
        want = [[5, f, 4, 0, 0] for f in profiles.pop((degree, prime))]
        if local != want:
            raise RuntimeError(f"target {degree} at {prime}: {local} versus {want}")
    if profiles:
        raise RuntimeError(f"absent prime profiles: {profiles}")
    print("The isogenous target fields retain the full tame index despite different residue splittings.")


if __name__ == "__main__":
    main()
