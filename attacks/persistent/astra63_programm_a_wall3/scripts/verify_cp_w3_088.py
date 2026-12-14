#!/usr/bin/env python3
"""Find the two branches in each local field and test residual irreducibility."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
P=17*(x^2+x*((x^2-4)*(x^2-16))^2)-1;
if(!polisirreducible(P),error("base field split"));
R=polredbest(P,1);
K=nfinit(R[1]); z=R[2];
J=[1+1/(z-2),1+1/(z-4)];
{for(i=1,2,
 q=[67,271][i]; L=idealprimedec(K,q);
 for(k=1,#L,
  w=L[k]; if(w.f>1,next);
  print([q,w.e,lift(nfmodpr(K,z,w)),vector(2,j,[nfeltval(K,J[j],w),nfeltval(K,J[j]-1728,w)])])
 )
)}
{forprime(q=5,83,
 if(q==17,next);
 T=polrootsmod(P,q);
 for(k=1,#T,
  a=T[k];
  if(!subst(deriv(P),x,a) || a==2 || a==4,next);
  js=[1+1/(a-2),1+1/(a-4)];
  if(prod(i=1,2,js[i]*(js[i]-1728))==0,next);
  print([q,lift(a),vector(2,i,c=js[i]/(1728-js[i]);ellap(ellinit([3*c,2*c]),q))])
 )
)}
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    proc = run(["gp", "-fq", "-s", "128000000"], input=GP,
               capture_output=True, text=True, check=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    data = [literal_eval(line) for line in proc.stdout.splitlines()]
    valuations = {(q, r): (e, values) for q, e, r, values in
                  (row for row in data if len(row) == 4)}
    units = [0, 0]
    for q, root, pos in [(67, 2, 0), (271, 4, 1)]:
        pattern = [units, units]
        pattern[pos] = [-1, -1]
        if valuations.get((q, root)) != (1, pattern):
            raise RuntimeError(f"missing isolated pole over {q}")
        if valuations.get((q, q - root)) != (1, [units, units]):
            raise RuntimeError(f"missing canceling branch over {q}")
    traces = [row for row in data if len(row) == 3]
    for i in range(2):
        for p in (2, 3, 67, 271):
            def irreducible(q, a):
                if p == 2:
                    return a % 2 == 1
                return pow(a*a-4*q, (p-1)//2, p) == p-1
            if not any(q != p and irreducible(q, t[i]) for q, _, t in traces):
                raise RuntimeError(f"no irreducible Frobenius for curve {i+1}, p={p}")
    print("The degree-nine fibre has paired branches at 67 and 271. "
          "Frobenius excludes lines at both pole primes and at two and three.")


if __name__ == "__main__":
    main()
