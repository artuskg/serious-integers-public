#!/usr/bin/env python3
"""Optimize the exact division budget and detect the winner by good reduction."""
from ast import literal_eval
from functools import lru_cache
from math import gcd, isqrt, lcm
from subprocess import run
from sys import argv

GP = r"""
P=17*(x^2+x*((x^2-4)*(x^2-16))^2)-1;
places=[[607,429],[1583,699]];
{for(k=1,#places,
 q=places[k][1]; a=Mod(places[k][2],q);
 if(!isprime(q)||subst(P,x,a)||!subst(deriv(P),x,a),error("bad lift"));
 js=[1+1/(a-2),1+1/(a-4)];
 if(!prod(i=1,2,js[i]*(js[i]-1728)),error("bad model"));
 print(vector(2,i,c=js[i]/(1728-js[i]);ellgroup(ellinit([3*c,2*c]))))
)}
"""


@lru_cache(None)
def units(n):
    return sum(gcd(i, n) == 1 for i in range(n))


def optimize(e):
    choices = []
    for v in range(1, isqrt(2*e)+1):
        primitive = sum(gcd(i,j,v) == 1 for i in range(v) for j in range(v))
        for u in range(1, v+1):
            if v % u == 0 and e % (primitive*u*units(u)) == 0:
                choices.append((u,v,primitive*u))
    return max((u*v*w*x, (u,v), (w,x))
               for u,v,c in choices for w,x,d in choices
               if e % (c*d*units(lcm(u,w))) == 0)


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    target, _, _ = optimize(1152)
    if target != 96:
        raise RuntimeError(f"changed optimum {target}")
    proc = run(["gp", "-fq"], text=True, capture_output=True,
               input=GP, check=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    rows = [literal_eval(row) for row in proc.stdout.splitlines()]
    for first, second in rows:
        if first[1] % 2 or first[0] % 6 or second[1] % 2 or second[0] % 4:
            raise RuntimeError("missing local torsion frames")
    bounds = [gcd(*(row[i][0]*row[i][1] for row in rows)) for i in range(2)]
    if bounds != [12, 8] or bounds[0]*bounds[1] != target:
        raise RuntimeError(f"reduction bound {bounds} misses optimum")
    print("The degree-1152 optimum is attained by unequal torsion shapes. "
          "Good reductions at 607 and 1583 give the matching upper bound.")


if __name__ == "__main__":
    main()
