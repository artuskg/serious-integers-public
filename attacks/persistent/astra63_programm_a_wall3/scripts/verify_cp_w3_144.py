#!/usr/bin/env python3
"""Compare inertia, intersection and infinity with certified class groups."""
from ast import literal_eval
from itertools import product
from math import gcd,prod
from subprocess import run
from sys import argv


GP=r"""{for(i=1,3,
 my(f=[x^3-1729,x^4-65,x^2+23][i],B=bnfinit(f,1),D=factor(abs(B.disc))[,1]);
 if(!bnfcertify(B),error("uncertified class group"));
 if(i==1,for(j=1,3,my(p=[7,13,19][j],L=polcompositum(f,polsubcyclo(p,3))[1]);
    if(poldegree(L)!=9||abs(nfdisc(L))!=abs(B.disc)^3,error("cubic unramified factor failed"))));
 if(i==2,my(L=polcompositum(f,polcyclo(5))[1],C=nfinit(L));
    if(poldegree(L)!=16||abs(C.disc)!=abs(B.disc)^4||C.r1!=0,error("real ramification not isolated")));
 print([B.disc,B.cyc,B.r1,vector(#D,j,[D[j],apply(t->t.e,idealprimedec(B,D[j]))])])
)}
"""


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    r=run(["gp","-fq","-s","192000000"],input=GP,text=True,capture_output=True,check=True)
    if r.stderr.strip():
        raise RuntimeError(r.stderr)
    data=[literal_eval(v) for v in r.stdout.splitlines()]
    if [v[1] for v in data]!=[[18,3,3],[2,2],[3]]:
        raise RuntimeError("unexpected certified groups")
    for d,(disc,group,real,factors) in enumerate(data):
        X=[]
        for p,es in factors:
            if 1 in es:continue
            if any(e%p==0 for e in es):
                raise RuntimeError("unresolved wild index")
            X.append((p,gcd(p-1,*es)))
        G=list(product(*(range(n) for p,n in X)))
        if d in (1,2):  # Quadratic intersection, product of Legendre symbols
            G=[v for v in G if sum(v)%2==0]
        before=len(G)
        if real:
            def conj(v):
                return tuple((x+(p-1)//2)%n for x,(p,n) in zip(v,X))
            G={min(v,conj(v)) for v in G}
        if (before,len(G))!=[(27,27),(8,4),(1,1)][d]:
            raise RuntimeError(("wrong genus contribution",disc,X))
        if prod(group)%len(G):
            raise RuntimeError("genus field exceeds ordinary class quotient")
    print("Certified class groups separate the cyclotomic contribution, "
          "the quadratic intersection and the real-place correction.")


if __name__=="__main__":
    main()
