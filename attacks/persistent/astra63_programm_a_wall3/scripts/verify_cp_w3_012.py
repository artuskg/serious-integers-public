#!/usr/bin/env python3
"""Simultaneous contact and coefficient cost in an actual quadratic window."""
from subprocess import run
import argparse


GP = r"""
b=1727; h=49;
xy=[[34265408,5181],[47666928,12089],[67251108,12089],[94959096,12089],[134345058,12089],[190631442,12089]];
ii=Mod(z,z^2+b);
g=prod(j=1,#xy,xy[j][1]+ii*xy[j][2])^14;
u=abs(polcoef(lift(g),1)); r=-polcoef(lift(g),0);
f=t^2-1728*u*t+1728*(r+1)/b-1;
be=Mod(t,f);
qs=vector(6,i,xy[i][1]^2+b*xy[i][2]^2);
L=prod(i=1,6,qs[i]^(2*min(i,7-i)));
x0=-b*(be+L/h);
F(v)=[polcoef(lift(v),0),polcoef(lift(v),1)]~;
tp(v)=trace(v)>0 && norm(v)>0;
ev(v,x)=v[1]+v[2]*x;
arch(a)={my(c=1-a*x0^3); return(trace((c*x0^3)^2)<1/10^32)};
test()={
 my(N=h^6,Q=1,s=Mod(0,1),q,w,w1,w2,tau,M,G,J,v,base,cand,a,aa,cc,sol=0);
 if(!polisirreducible(f) || !tp(x0^6-be^2) || !tp(x0^2-1),return("wrong archimedean chamber"));
 for(i=1,6,
   q=qs[i]; tau=76+i;
   if(!isprime(q) || q<=2^(49+i) || q>=2^(50+i),return("prime"));
   w1=lift(Mod(r,q)/(b*u)); w2=(1728*u-w1)%q;
   if(w2==w1,return("collision"));
   w=polhensellift(f,[t-w2,t-w1],q,tau);
   s=chinese(s,Mod(-polcoef(w[1],0),q^tau)); Q*=q^tau
 );
 M=[Q,-lift(s);0,1];
 J=(x0*h)^12;
 G=matrix(2,2,i,j,trace(J*be^(i+j-2)));
 M=N*M*qflllgram(M~*G*M,1);
 v=F(Q/x0^3);
 base=lift(Mod(v,N));
 base[1]+=N*((-base[1]-base[2]*lift(s))*lift(1/Mod(N,Q))%Q);
 cand=base+M*round(M^(-1)*(v-base));
 for(i=0,6,for(j=0,6,
   aa=cand+M*[i,j]~;
   if(gcd(ev(aa,1728*u-lift(s)),Q)==1,sol=1;break(2))
 ));
 if(!sol || ev(aa,lift(s))%Q!=0,return("exact local allocation"));
 a=ev(aa,be)/Q; cc=1-a*x0^3;
 if(denominator(F(Q*cc/h^3))!=1 || denominator(F(Q*a/h^3))!=1,return("denominator loss"));
 if(!arch(a),return("archimedean loss"));
 if(arch(a+N),return("integral translate erroneously cheap"));
 if(ev(aa+[N,0]~,lift(s))%Q==0,return("opposite prime undetected"));
 if(sum(i=1,6,valuation(norm(x0+b*be),qs[i]))!=2*sum(i=1,6,2*min(i,7-i)),return("wrong nodal chamber"));
 return("ok")
};
print(test())
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    data = run(["gp", "-fq", "-s", "240M"], input=GP, text=True, capture_output=True,
               check=True, timeout=180)
    if data.stderr or data.stdout.strip() != "ok":
        raise RuntimeError((data.stdout[-200:], data.stderr[-500:]))
    print("The adaptive cubic attains simultaneous deep contact and the coefficient floor. Integral and opposite-prime perturbations separate the costs.")


if __name__ == "__main__":
    main()
