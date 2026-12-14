#!/usr/bin/env python3
"""Genus-two order, finite point classes and irreducible Frobenius powers."""
from ast import literal_eval
from subprocess import run
from sys import argv


GP = r"""{addD(A,B,F)=
 my(a=A[1],u=A[2],b=B[1],v=B[2],g=gcdext(a,b),k=gcdext(g[3],u+v),d=k[3],
    c=(a*b)\(d*d),w=(k[1]*(g[1]*a*v+g[2]*b*u)+k[2]*(u*v+F))\d);
 c=c/pollead(c);w=w%c;
 while(poldegree(c)>2,c=(F-w^2)\c;c=c/pollead(c);w=(-w)%c);
 [c,w]
};
{mulD(A,n,F)=
 my(R=[x^0*Mod(1,257),x*0*Mod(1,257)]);
 while(n,if(n%2,R=addD(R,A,F));n=n\2;if(n,A=addD(A,A,F)));
 R
};
{test(Z)=
 my(q=257,one=Mod(1,q),pr=[3,5,7,11]);
 for(t=1,#Z,
 my(z=Z[t],F=one*(x-z)*prod(k=1,4,x-k),X=vector(2,j,one*(1-6*(2+j)^2*z*z*(1+j*z))),Y=vector(2,j,subst(F,x,X[j])));
 if(!Y[1]||!Y[2]||!issquare(Y[1])||!issquare(Y[2]),next);
 my(H=hyperellcharpoly(F),H2=charpoly(Mod(x,H)^2),N=subst(H,x,1),P=vector(2,j,[x-X[j],sqrt(Y[j])]));
 my(Q=List(),S=List());
 forprime(p=3,101,if(polisirreducible(H*Mod(1,p))&&polisirreducible(H2*Mod(1,p)),listput(S,p)));
 for(i=1,#pr,my(p=pr[i]);if(valuation(N,p)==1,
  my(U=mulD(P[1],N/p,F),V=mulD(P[2],N/p,F),R=-1);
  if(poldegree(U[1])==0,if(poldegree(V[1])>0,R=p),
     for(j=0,p-1,if(mulD(U,j,F)==V,R=j;break)));
  if(R>=0,if(poldegree(mulD(U,p,F)[1])>0||poldegree(mulD(V,p,F)[1])>0,error("torsion projection"));listput(Q,[p,R]))));
 print([z,Vec(Q),Vec(S)]);
 )
};
test([6,11,35,53,57,58,63,77,114])
"""


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    res=run(["gp","-fq","-s","56000000"],input=GP,text=True,capture_output=True,check=True)
    if res.stderr.strip():
        raise RuntimeError(res.stderr)
    data={}
    covered=set()
    for line in res.stdout.splitlines():
        z,point,passes=literal_eval(line)
        data[z]=dict(point)
        covered.update(passes)
    primes={x for x in range(3,102,2) if all(x%d for d in range(2,int(x**0.5)+1))}
    if covered!=primes:
        raise RuntimeError(("failed linear residue",primes-covered))
    # The value p indicates the row (0,1). Otherwise k indicates (1,k).
    # At each p one axis and one row off the axis make signs immaterial.
    for p,a,b in [(3,57,58),(5,53,6),(7,53,35),(11,6,11)]:
        if data[a][p] not in (0,p) or data[b][p] in (0,p):
            raise RuntimeError(("lost a direction",p,a,b))
    print("The finite point classes force odd saturation through eleven. "
          "Frobenius powers certify the residual tests through 101.")


if __name__=="__main__":
    main()
