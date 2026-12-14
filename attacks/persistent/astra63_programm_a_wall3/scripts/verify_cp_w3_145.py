#!/usr/bin/env python3
"""Compute full ramification lists of trinomials with prescribed genus quotient."""
from ast import literal_eval
from math import factorial
from subprocess import run
from sys import argv

GP=r"""{family(m,E)=
 my(k=#E,p=nextprime(m+1),t=nextprime(2*m+1),u=4*m,Q=vector(k,j,while(1,u=nextprime(u+1);if((u-1)%(2*m)==0,break));u),P=prod(i=1,k,Q[i]^(m/E[i])));
 my(q=1,gr=0);
 if(!k,while(1,u=nextprime(u+1);if((u-1)%m==0,q=u;break));gr=znprimroot(q));
 my(a=lift(chinese([Mod(1,m*p),Mod(-m,t)/(m-1),Mod(q,q^2)])),b=lift(Mod(P,t)/(m-1)));
 if((b+P*(a+1))%t^2==0,b+=t);
 my(L=lift(chinese([Mod(p,p^2),Mod(1,P*m*a/q),Mod(b,t^2),if(q>1,-1/gr,Mod(0,1))])),
    f=x^m+P*a*x^(m-1)+L*P^(m-1),B=nfinit(f),V=factor(abs(B.disc))[,1]);
 print([m,p,t,Vec(Q),E,polgalois(f)[1],vector(#V,i,[V[i],apply(s->s.e,idealprimedec(B,V[i]))])])
};
family(3,[3,3])
family(4,[4,4,4])
family(6,[2,3,6])
family(5,[])
"""


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    r=run(["gp","-fq","-s","192000000"],input=GP,text=True,capture_output=True,check=True)
    if r.stderr.strip():
        raise RuntimeError(r.stderr)
    cases={}
    for line in r.stdout.splitlines():
        m,p,t,Q,E,order,places=literal_eval(line)
        if order!=factorial(m):
            raise RuntimeError(("Galois group",m,order))
        T=dict(places)
        if sorted(T[p])!=[1,m-1] or T[t].count(2)!=1 or max(T[t])!=2:
            raise RuntimeError(("inertia cycle",m))
        if any(1 not in es for q,es in places if q not in Q):
            raise RuntimeError("unexpected genus prime")
        for q,e in zip(Q,E):
            if set(T[q])!={e} or (q-1)%(2*e):
                raise RuntimeError(("prescribed ramification",q,T[q]))
        cases[m]=E
    if cases!={3:[3,3],4:[4,4,4],6:[2,3,6],5:[]}:
        raise RuntimeError("incomplete mixed tests")
    print("Symmetric Galois groups and the complete field discriminant "
          "supports certify the mixed, full-order and trivial genus quotients.")


if __name__=="__main__":
    main()
