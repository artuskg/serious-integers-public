#!/usr/bin/env python3
"""Principal-ideal obstruction and nonsplit Frobenius cover in degree nine."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
P=17*(x^2+x*((x^2-4)*(x^2-16))^2)-1;
T=-polrecip(P);
default(factor_proven,1);
exterior(A)={
  my(N=binomial(9,4),u=Mod(x,A)^12,L=polsym(charpoly(u),4*N),
     f=vector(5),s=matrix(4,N),g,F,d);
  for(i=1,N,
    g=[1,0,0,0,0];
    for(k=1,4,
      g[k+1]=sum(h=1,k,(-1)^(h-1)*g[k-h+1]*L[h*i+1])/k;
      s[k,i]=g[k+1])
  );
  f[1]=x-1;
  for(k=1,4,
    d=binomial(9,k); F=vector(d+1); F[1]=1;
    for(i=1,d,F[i+1]=-sum(h=1,i,F[i-h+1]*s[k,h])/i);
    f[k+1]=Pol(F));
  return(f)
};
pair(C)={
  my(A=subst(T,x,x-C),q=abs(polcoef(A,0)),u=Mod(-C,q),
     tr=vector(2),D=vector(2),a,c,F);
  if(!isprime(q),error("nonprime norm"));
  for(i=1,2,
    a=1+u/(1-2*i*u);
    if(!a || a==1728,error("bad reduction"));
    c=a/(1728-a);
    tr[i]=ellap(ellinit([3*c,2*c]),q);
    D[i]=x^2-trace(Mod(x,x^2-tr[i]*x+q)^12)*x+q^12);
  print([C,q,tr]);
  F=exterior(A);
  return(matrix(2,5,i,k,norm(subst(F[k],x,Mod(x,D[i])))))
};
M0=pair(0); M2=pair(2);
G=matrix(2,5,i,k,gcd(M0[i,k],M2[i,k]));
S=prod(i=1,2,prod(k=1,5,G[i,k]));
if(S==0,error("degenerate resultant"));
print(Vec(factor(S)[,1]));
U=6*poldisc(T)*17*15179761*S;
{for(i=1,2,
  A=1+(1-2*i)*x; B=1-2*i*x;
  U*=polresultant(T,A*B*(A-1728*B))
)}
candidates=Vec(factor(abs(U))[,1]);
print(candidates)

places=[[89,61],[89,73],[103,37],[233,167]];
{for(k=1,#places,
  q=places[k][1]; a=Mod(places[k][2],q);
  if(!isprime(q) || subst(P,x,a) || !subst(deriv(P),x,a),error("bad lift"));
  js=[1+1/(a-2),1+1/(a-4)];
  if(!prod(i=1,2,js[i]*(js[i]-1728)),error("bad model"));
  print([q,lift(a),vector(2,i,c=js[i]/(1728-js[i]);ellap(ellinit([3*c,2*c]),q))])
)}
"""


def nonsplit(q, trace, p):
    if q == p:
        return False
    if p == 2:
        return trace % 2 == 1
    return pow(trace*trace - 4*q, (p-1)//2, p) == p - 1


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    output = run(["gp", "-fq", "-s", "256000000"], input=GP,
                 capture_output=True, text=True, check=True)
    if output.stderr.strip():
        raise RuntimeError(output.stderr)
    left, right, obstruction, candidates, *probes = [
        literal_eval(line) for line in output.stdout.splitlines()]
    if [left, right] != [[0, 17, [6, 6]], [2, 15179761, [1346, 242]]]:
        raise RuntimeError("principal-place traces changed")
    if obstruction != [2, 3, 7, 13, 17, 43, 67, 73]:
        raise RuntimeError(f"wrong resultant support {obstruction}")
    if probes != [[89, 61, [5, 10]], [89, 73, [-10, 6]],
                  [103, 37, [4, 19]], [233, 167, [11, -14]]]:
        raise RuntimeError(f"Frobenius table changed {probes}")
    for p in candidates:
        for i in range(2):
            if not any(nonsplit(q, traces[i], p) for q, _, traces in probes):
                raise RuntimeError(f"no witness for residual prime {p} on curve {i+1}")
    print("Principal-ideal resultants and the local exclusions are covered "
          "by the displayed nonsplit Frobenius table.")


if __name__ == "__main__":
    main()
