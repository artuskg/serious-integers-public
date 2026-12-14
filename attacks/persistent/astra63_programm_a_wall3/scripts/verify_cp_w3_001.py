#!/usr/bin/env python3
"""Recover the residual norms in a real quadratic field, using PARI/GP."""
import argparse
import subprocess


GP = r"""
default(realprecision,80);
b=1727;p=7;
xy=[[33555611,114],[47457961,132],[67114675,126],[94909013,12],[134218987,24],[189814571,12]];
ii=Mod(z,z^2+b);
a0=prod(j=1,#xy,xy[j][1]+xy[j][2]*ii)^(2*p);
X=-polcoef(lift(a0),0);U=abs(polcoef(lift(a0),1));V=(X+1)/b;
q=vector(#xy,j,xy[j][1]^2+b*xy[j][2]^2);
D=(1728*U)^2-4*(1728*V-1);
be=Mod(t,t^2-1728*U*t+1728*V-1);
L=prod(j=1,p-1,q[j]^(2*min(j,p-j)));
A=3*b;B=2*b^2*be;
dn(v)=lcm(denominator(trace(v)),denominator(norm(v)));
E=ellinit([A,B]);
multi(v,m)={my(T=ellxn(E,m));subst(T[1],x,v)/subst(T[2],x,v)};
fracpart(v)=v*(1-v);
price(i,m)=2*p*(m^2*fracpart(i/p)-fracpart(frac(m*i/p)));
wt(m)=p/2*sum(i=1,p-1,log(q[i])*(1/6-fracpart(frac(i*m/p))));
outside(v)={my(w=v);forprime(l=2,157,if((6*b)%l==0,w/=l^valuation(w,l)));return(w)};
/* Independently evaluate squared division polynomials using the short cubic. */
sqdiv(v,m)={
 my(c=4*(v^3+A*v+B),d=3*v^4+6*A*v^2+12*B*v-A^2,
 e=2*(v^6+5*A*v^4+20*B*v^3-5*A^2*v^2-4*A*B*v-8*B^2-A^3));
 if(m==2,return(c));if(m==3,return(d^2));return((e*c^2-d^3)^2)
};
test()={
 my(w=-b*(be+L/49),mn=10^9,mx=0,t0,ratio,extra,est,dup,h);
 if(denominator(V)!=1 || D<=0 || issquare(D) || issquare(b*D),return("field"));
 for(i=1,p-1,if(!isprime(q[i]) || q[i]<=2^(p^2+i) || q[i]>=2^(p^2+i+1)
    || gcd(q[i],6*b*(2+1728*X))!=1,return("window")));
 if(dn(w)!=7^4 || gcd(7,A*norm(be)*prod(i=1,p-1,q[i]))!=1,return("formal"));
 forprime(m=2,5,
  t0=multi(w,m);ratio=dn(t0)/dn(w);
  extra=abs(norm(sqdiv(w,m)))*dn(w)^(m^2-1)/prod(i=1,p-1,q[i]^price(i,m));
  if(outside(extra)!=outside(ratio),return("residual"));
  est=(log(ratio)/4+wt(m)-wt(1))/(m^2-1);
  mn=min(mn,est);mx=max(mx,est));
 /* Rational height approximation from homogeneous duplication, no torsion formulas. */
 dup=w;
 for(k=1,4,dup=(dup^4-2*A*dup^2-8*B*dup+A^2)/(4*(dup^3+A*dup+B)));
 h=(log(dn(dup))+log(max(1,max(abs(trace(dup)),abs(norm(dup))))))/(4*4^4);
 if(abs(mx-h)>1 || mn<456 || mx>458,return("scale"));
 return("ok")
};
print(test())
"""


def replay(program, expected):
    data = subprocess.run(["gp", "-fq", "-s", "120M"], input=program, text=True,
                          capture_output=True, check=True)
    if data.stderr or data.stdout.strip() != expected:
        raise RuntimeError((expected, data.stdout[-200:], data.stderr[-400:]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    replay(GP, "ok")
    if args.self_test:
        for old, new, reason in [
            ("dn(w)^(m^2-1)", "dn(w)^(m^2)", "residual"),
            ("2*p*(m^2*fracpart", "p*(m^2*fracpart", "residual"),
            ("log(ratio)/4", "log(ratio)/2", "scale"),
            ("33555611,114", "33555611,115", "window"),
        ]:
            if GP.count(old) != 1:
                raise ValueError(old)
            replay(GP.replace(old, new), reason)
    print("Quadratic residuals and duplication benchmark agree.")


if __name__ == "__main__":
    main()
