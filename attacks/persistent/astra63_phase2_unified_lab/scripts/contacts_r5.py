#!/usr/bin/env python3
"""Exact inverse at the simple cofactor of the eighth-order lift."""
from verify_r3 import gp,ck,dump
from fractions import Fraction as F

REC=r'''
coef(j)=prod(i=0,j-1,16*i+1)/(16^j*j!);
run()={my(q=1+t^16/16,R=t*sum(j=0,7,coef(j)*q^j),c=113*coef(7),g=(1+R^16/16)\q^8,H=vector(7,i,(derivn(R,i)/i!)\q^(8-i)),U=0,T=t,ans=List(),V,b,h,D,s,W,z,p=1000000007);
 if(deriv(R)!=c*q^7||1+R^16/16!=g*q^8||poldegree(g)!=1680||polcoef(g,0)!=1||H[1]!=c,error("base"));
 for(i=1,7,if(H[i]*q^(8-i)*(i!) !=derivn(R,i)||poldegree(H[i])!=15*(i-1),error("Taylor")));
 for(j=1,7,
   V=sum(i=2,j,H[i]*U^i);b=(R*coef(j)*q^(8*(j-1))-polcoef(V,j,x))/c;
   if(poldegree(b,t)!=128*j-15||polcoef(b,1,t)!=coef(j),error("degree"));
   U+=b*x^j;T+=q*b*g^j;
   s=4*j+valuation(j!,2);h=vecmin(vector(113*j,k,valuation(polcoef(T,1+16*k),2)+(32+s)*(1+16*k)-32));
   if(poldegree(T)!=1+1808*j||polcoef(T,1)!=sum(i=0,j,coef(i)),error("slope"));
   D=denominator(content(T));D=D/2^valuation(D,2);if(D%2==0||valuation(polcoef(T,1),2)!=-s||h<1,error("parity"));
   listput(ans,[j,poldegree(b),poldegree(T),s,h,D]));
 if(!isprime(p)||poldegree(T*Mod(1,p))!=12657||poldegree(g*Mod(1,p))!=1680,error("reduction"));
 W=deriv(T*Mod(1,p))\((g*Mod(1,p))^7);
 if(poldegree(W)!=896||deriv(T*Mod(1,p))!=W*(g*Mod(1,p))^7,error("critical divisor"));
 z=Mod(T*Mod(1,p),W);if(poldegree(gcd(W,lift(subst(R,t,z)^32-256)))>0,error("residual contact"));
 return([Vec(ans),[p,poldegree(W),lift(pollead(W))]]);}
print(run())
'''

def run():
    V,W=gp(REC);ck(len(V)==7 and W[:2]==[1000000007,896] and W[2]>0,'depth')
    for j,(i,d,u,s,p,D) in enumerate(V,1):
        ck(i==j and d==128*j-15 and u==1+1808*j and p>=1 and D%2==1,'parity')
        ck(s==4*j+sum(j//2**k for k in range(1,4)),'slope')
    u=V[-1][2];v=F(112*u+7*1680,113*u*16)
    ck(v==F(29778,476747) and F(903,14464)<v<F(1,16)<F(9,128),'gain')
    return {'steps':V,'critical':W,'loss':[v.numerator,v.denominator],'total_degree':113*u}
if __name__=='__main__':
    a=run();print(a);dump('r5partial/contacts.json',a)
