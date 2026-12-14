#!/usr/bin/env python3
"""Test the 4-division formula by direct doubling of reduced divisors."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""{test(q,z)=
 my(A=[2,4,6,8,z],F=Mod(1,q)*prod(k=1,5,x-A[k]),cnt=vector(16),P=Mod(1,q));
 for(h=0,q-1,for(l=0,q-1,
  my(u=P*(x^2+h*x+l),r=F%u,r0=lift(polcoef(r,0)),r1=lift(polcoef(r,1)));
  if(poldegree(gcd(F,u)),next);
  for(a=0,q-1,for(b=0,q-1,
   if((b^2-l*a^2-r0)%q || (2*a*b-h*a^2-r1)%q,next);
   my(v=P*(a*x+b),w=v+u*lift(Mod((F-v^2)\u,u)/Mod(2*v,u)),m=(F-w^2)\u^2);
   if(poldegree(m)<1 || w%m,next);
   my(id=0);
   for(j=1,5,if(!subst(m,x,A[j]),id=bitxor(id,if(j==5,15,2^(j-1)))));
   if(!id,error("unlabelled torsion divisor"));
   cnt[id+1]++;
  ))
 ));
 print([q,z,cnt])
};
test(13,7)
test(17,13)
test(19,5)
test(23,3)
test(23,20)
test(43,31)
test(47,17)
"""


def kernel(q,z,transpose):
    roots = [2,4,6,8,z]
    def chi(t):
        return int(pow(t,(q-1)//2,q) == q-1)
    matrix = [[chi(b-a) if i!=j else sum(chi(a-t) for t in roots if t!=a)%2
               for j,b in enumerate(roots)] for i,a in enumerate(roots)]
    if transpose:
        matrix = list(zip(*matrix))
    return {v for v in range(1,16)
            if all(sum(row[j] for j in range(4) if v>>j&1)%2==0
                   for row in matrix)}


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    proc = run(["gp","-fq"],input=GP,capture_output=True,text=True,check=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    signatures = {}
    for line in proc.stdout.splitlines():
        q,z,divisors = literal_eval(line)
        if (z*z-101)%q:
            raise RuntimeError("not a branch of the marked field")
        actual = {v for v,n in enumerate(divisors) if n}
        if actual!=kernel(q,z,False) or any(n not in (0,16) for n in divisors):
            raise RuntimeError(f"divisor halves at {q},{z} yield {actual}")
        signatures[q,z] = actual
    if signatures[23,3]!={6} or signatures[23,20]!={3}:
        raise RuntimeError("conjugate marked branches were merged")
    if all(v == kernel(q,z,True) for (q,z),v in signatures.items()):
        raise RuntimeError("the transpose was not detected")
    print("Direct divisor doubling separates the two branches at 23 "
          "and detects reversal of the ordered root differences.")


if __name__ == "__main__":
    main()
