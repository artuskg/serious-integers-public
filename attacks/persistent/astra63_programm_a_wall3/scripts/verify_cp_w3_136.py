#!/usr/bin/env python3
"""Check local primitivity and geometric simplicity for the explicit septic."""
from subprocess import run
from sys import argv

GP = r"""{addD(A,B,F)=
 my(a=A[1],u=A[2],b=B[1],v=B[2],g=gcdext(a,b),k=gcdext(g[3],u+v),d=k[3],
    c=(a*b)\(d*d),w=(k[1]*(g[1]*a*v+g[2]*b*u)+k[2]*(u*v+F))\d);
 c=c/pollead(c);w=w%c;
 while(poldegree(c)>2,c=(F-w^2)\c;c=c/pollead(c);w=(-w)%c);
 [c,w]
};
{mulD(A,n,F,q)=
 my(R=[x^0*Mod(1,q),x*0*Mod(1,q)]);
 while(n,if(n%2,R=addD(R,A,F));n=n\2;if(n,A=addD(A,A,F)));
 R
};
{certificate()=
 my(G=(1-x-6*x^2*(1+x))*(1+x)*prod(i=1,3,1+(6/i)*x^2*(1+x)),
 T=8+16*x^2-4*x^3-204*x^4-540*x^5-1105*x^6,
 B=2^32*5*7*23*73*109,L=10^30+57,f=(64*L^2*x^7+16*B*L*T+B^2*((T^2-64*G)\x^7))/64);
 if(valuation(subst(f,x,1),223)!=1||subst(deriv(f),x,1)%223==0,error("missing unit collision"));
 my(data=[[19,11,[23]],[43,40,[]],[53,44,[11,19]],[61,28,[5]],
   [79,29,[17]],[101,86,[7]],[113,67,[3,13]],[173,87,[31]],
   [173,158,[29]],[179,31,[37]],[433,254,[41]]],seen=List(),ords=List());
 for(i=1,#data,
   my(q=data[i][1],z=Mod(data[i][2],q),F=(x-z)*prod(k=1,4,x-k),X=1-6*z^2*(1+z),Y=subst(F,x,X));
   if(subst(f,x,z)||!subst(deriv(f),x,z)||!Y||!issquare(Y),error("failed place"));
   my(H=hyperellcharpoly(F),N=subst(H,x,1));
   if(q==19||q==43,listput(ords,N));
   if(q==43,if(!polisirreducible(Mod(1,3)*H)||!polisirreducible(Mod(1,3)*charpoly(Mod(x,H)^2)),error("three-test failed")));
   for(j=1,#data[i][3],my(p=data[i][3][j]);
     if(valuation(N,p)!=1,error("wrong p-part"));
     my(U=mulD([x-X,sqrt(Y)],N/p,F,q));
     if(poldegree(U[1])==0||poldegree(mulD(U,p,F,q)[1])>0,error("odd projection lost"));
     listput(seen,p)));
 if(Vec(ords)!=[368,2224]||Set(seen)!=primes([3,41]),error("incomplete odd coverage"));
 my(roots=[93,90],V=vector(2,i,my(z=Mod(roots[i],107),X=1-6*z^2*(1+z));
    if(subst(f,x,z)||!subst(deriv(f),x,z),error("bad pair"));
    [vector(4,k,kronecker(lift(z)-k,107)),vector(4,k,kronecker(lift(X)-k,107))]));
 if(V[1][1]!=V[2][1]||V[1][2][2]*V[2][2][2]!=-1,error("half-point collision"));
 print("septic point certificate")
};
certificate()
"""


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    ans=run(["gp","-fq","-s","96000000"],input=GP,text=True,capture_output=True,check=True)
    if ans.stderr.strip() or ans.stdout.strip()!="septic point certificate":
        raise RuntimeError(ans.stderr or ans.stdout)
    print("The septic point survives halving modulo torsion and every odd "
          "local test through 41. The level-three simplicity certificate passes.")


if __name__=="__main__":
    main()
