#!/usr/bin/env python3
"""Split Tate types with identical component counts and different local defects."""
import argparse
import subprocess

GP = r"""
{
  for(i=1,2,
    t=[1,6][i]; aa=[0,0,0,-12,16+t*5^5];
    E=ellinit(aa); Ep=ellinit(aa,O(5^20));
    red=elllocalred(E,5);
    if(red[2]!=9 || red[4]!=5 || ellap(E,5)!=1,error("expected split I5"));
    per=Ep.tate[3];
    if(valuation(per,5)!=5 || valuation(per/5^5-t,5)<2,error("Tate unit"));
    roots=polrootspadic(elldivpol(E,5),5,15);
    if(#roots!=[2,0][i],error("wrong residual fixed space"));
    for(j=1,#roots,
      rhs=roots[j]^3-12*roots[j]+aa[5];
      if(!issquare(rhs),error("abscissa does not lift")));
    print("unit ",t," mod 25: rational nonzero 5-torsion abscissae ",#roots));
  print("SPLIT")
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq"], input=GP, text=True,
                          capture_output=True, check=True)
    if proc.stderr.strip() or proc.stdout.splitlines() != [
            "unit 1 mod 25: rational nonzero 5-torsion abscissae 2",
            "unit 6 mod 25: rational nonzero 5-torsion abscissae 0", "SPLIT"]:
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())


if __name__ == "__main__":
    main()
