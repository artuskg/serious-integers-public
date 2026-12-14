#!/usr/bin/env python3
"""Probe an actual I_12 component law and the exceptional nodal shift."""
import argparse
import ast
import subprocess

CODE = r"""
b=1727;be=34018023216385;E=ellinit([3*b,2*b^2*be]);
pnt(i)={
  my(X=-b*be+7^i,Y=sqrt(X^3+3*b*X+2*b^2*be+O(7^140)));
  if(lift(Y/7^i+O(7))!=3,Y=-Y);
  return([X,Y])
};
U=pnt(2);V=pnt(4);
u=sqrt(-b+O(7^26));if(lift(u+O(7))!=3,u=-u);
red=elllocalred(E,7);print([red[1],red[2],red[4]]);
{
for(i=1,4,
  Q=[U,V,elladd(E,U,V),ellsub(E,U,V)][i];
  zz=vector(6,j,ellmul(E,Q,j)[1]+b*be);
  if(vecmin(apply(z->padicprec(z,7),zz))<16,error("precision"));
  print(apply(z->valuation(z,7),zz))
)
}
print(apply(a->valuation(1-(U[1]-a)/(V[1]-a),7),[0,u,-u]));
"""


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", required=True, action="store_true")
    ap.parse_args()
    p = subprocess.run(["gp", "-fq"], input=CODE, capture_output=True,
                       text=True, check=True, timeout=30)
    if p.stderr:
        raise ValueError(p.stderr)
    reduction, *rows, shifts = map(ast.literal_eval, p.stdout.splitlines())
    if reduction != [1, 16, 12] or shifts != [2, -2, 2]:
        raise ValueError(("model or nodal shift", reduction, shifts))
    observed = [[min(6, max(0, t)) for t in row] for row in rows]
    expected = [[min(j*r % 12, -j*r % 12) for j in range(1, 7)] for r in (2, 4, 6, 2)]
    if observed != expected:
        raise ValueError(("phase distances differ from the group law", rows))
    print("PASS: split multiplicative component distances and loss at the nodal shift")
