#!/usr/bin/env python3
"""Print the two lists of depth-four collision classes and affordable sample denominators."""
from verify_r2 import collision_certificate, best, sy, ck, gcd, load

def classify(a,b,pol):
    ck(min(a,b)>0 and b%2==1 and gcd(a,b)==1,'positive primitive inputs, odd second summand')
    z=sy.Rational(-a,b);k2=int(pol[2].eval(z)*b**16);out=[]
    for p,roots in [(337,(-155,156)),(2129,(-757,-211,212,758))]:
        if b%p==0 or not any((a+r*b)%p==0 for r in roots):continue
        k=0;m=k2
        while not m%p:k+=1;m//=p
        ck(k>=2,'rational collision')
        out.append((p,k,(k+1)//2,best(k,2,[(1,2),(k-1,2)])))
    return out

if __name__=='__main__':
    pol=collision_certificate()
    for p in (337,2129):
        P=sy.prod(pol).set_modulus(p);print(p,'multiple roots',sorted(sy.gcd(P,P.diff()).ground_roots()))
    print('a,b: prime, v(G2), uniform exponent, saturated exponent')
    for a,b,*_ in load('contacts_r2.json')['triples']+[[155,1],[757,1],[211,1],[1,1]]:print(a,b,classify(a,b,pol))

# Independent dyadic calculation: make a terminal uniformizer by Bezout and
# directly take the discriminant of its Eisenstein polynomial. No global nfinit.
from verify_r2 import gp, F, ceildiv, reject, FAILS
UNIF=r'''
check2(a,b,k)={
 my(H=b*y+a,B=2*(1+u^2),A=(1-u)^2,d,P,D,q,r,s,J,out=List());
 for(n=1,4,d=poldegree(H,y);H=polresultant(u^4+y-1,sum(j=0,d,polcoef(H,j,y)*A^j*B^(d-j)),u);H=H/content(H);
    P=subst(H,y,x^4);D=4*2^n;q=6*2^n-6+k;r=lift(1/Mod(q,D));s=(q*r-1)/D;
    J=polresultant(P,x^r-2^s*t,x);J=J/pollead(J,t);
    if(poldegree(J,t)!=D||valuation(polcoef(J,0,t),2)!=1||vecmin(vector(D,i,valuation(polcoef(J,i-1,t),2)))<1,error("not Eisenstein"));
    listput(out,[D,q,valuation(poldisc(J,t),2)]));return(Vec(out));
}
'''
def dyadic(y,k):
    out=[]
    for n,(D,q,r) in enumerate(y,1):
        ck(D==4*2**n and q==6*2**n-6+k and k%2==1,'root order')
        ck(r==(n+3)*D-1,'different');e=(r+q)//D;ck(e==n+3+q//D,'denominator');out.append([e,e-ceildiv(k,D)])
    return out
if __name__=='__main__':
    data=[(a,b,((a*(a+b))&-(a*(a+b))).bit_length()-1) for a,b,*_ in load('contacts_r2.json')['triples']]
    odd=[v for v in data if v[2]%2];r=gp(UNIF+'print(['+','.join('check2(%d,%d,%d)'%v for v in odd)+'])\n');ck(len(r)==len(odd))
    for (a,b,k),z in zip(odd,r):print('dyadic',a,b,k,'[max exponent, extra bits]',dyadic(z,k))
    y=[w[:] for w in r[0]];y[1][-1]-=1;reject('omit-wild-bit',dyadic,y,odd[0][2]);print('rejected',FAILS)
