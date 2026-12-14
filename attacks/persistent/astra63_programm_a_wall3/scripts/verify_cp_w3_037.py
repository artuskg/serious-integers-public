#!/usr/bin/env python3
"""p-maximal discriminants in elliptic torsion and nonconstant point fields."""
import argparse
import subprocess
from fractions import Fraction as F

GP = r"""
testfield(f,p)={
  my(N,D,places);
  if(!polisirreducible(f),error("unexpected splitting over Q"));
  f=pollead(f)^(poldegree(f)-1)*subst(f,x,x/pollead(f));
  N=nfinit([f,[p]],4);
  if(#N==2,N=N[1]);
  places=idealprimedec(N,p);
  for(i=1,#places,
    my(r=places[i]);
    print(r.e," ",r.f," ",idealval(N,N.diff,r))
  );
  print("--")
};
E=ellinit([Mod(t,t^2-5),1]);
testfield(polresultant(lift(elldivpol(E,5)),t^2-5,t),5);
E=ellinit([0,1]);
testfield(elldivpol(E,5),5);
[a,b]=ellxn(E,5);
testfield(5*a-b,5);
testfield(((1+x)^25-1)^2-5,5);
"""


def local_fields():
    r = subprocess.run(["gp", "-fq", "-s", "160000000"], input=GP, text=True,
                       capture_output=True, timeout=90, check=True)
    if "***" in r.stderr:
        raise ValueError(r.stderr)
    return [sorted(tuple(map(int, row.split())) for row in block.splitlines())
            for s in r.stdout.split("--") if (block := s.strip())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    moving, constant, pointing, unit = local_fields()
    if moving != [(4, 1, 3), (20, 1, 27)]:
        raise ValueError(("deformed supersingular torsion", moving))
    if constant != [(12, 1, 11)]:
        raise ValueError(("constant supersingular torsion", constant))
    if pointing != [(25, 1, 37)] or unit != [(50, 1, 125)]:
        raise ValueError(("point divisions", pointing, unit))
    # Recover absolute differents after the indicated quadratic tame steps.
    def double_tame(place):
        e, _, d = place
        return F(2*d+1, 2*e)
    threshold = 1 + F(1, 2) - F(1, 4)
    if not (double_tame(constant[0]) < threshold
            <= F(moving[-1][2], moving[-1][0]) < 1 + F(1, 2)):
        raise ValueError("jet-dependent separation failed")
    if double_tame(pointing[0]) != F(3, 2):
        raise ValueError("marked lower endpoint missed")
    print("PASS: supersingular deformation detected, constant family excluded,"
          " marked-point and higher Kummer endpoints attained")


if __name__ == "__main__":
    main()
