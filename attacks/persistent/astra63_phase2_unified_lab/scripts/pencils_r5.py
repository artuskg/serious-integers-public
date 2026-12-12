#!/usr/bin/env python3
"""Two nested Frey pencils, the Tate model, and its order-three quotient."""
from math import gcd,prod
from fractions import Fraction as Q
import sympy as S
from verify_r3 import gp,ck,ROOT,dump

PAIRS=[(p,j) for p in [3,5,7,11,13,17,19,23,29,31] for j in range(2)]
GP=r'''
fre(U,V)={my(s=if(U%4==3,1,-1),E=ellinit([1,(s*(V-U)-1)/4,0,-U*V/16,0]),T=ellglobalred(E));
 if(E.disc*256!=(U*V*(U+V))^2||T[2][1]!=1||!issquarefree(T[1]),error("Frey"));return([T[1],E.disc]);}
one(p,j)={my(t=p^4,F=if(j,t-2,2*t-1),C=t-1,A=-F^4,B=if(j,16*t^2*C,-16*t*C),G=abs(A+8*B),D=if(j,t^2+4*C,1-4*t*C),H=A^2-20*A*B-8*B^2,U=A*(A+8*B)^3,V=-64*B*(A-B)^3,M=3*A,R=A^2*(A-B),T=ellinit([M,0,R,0,0]),J=ellinit([M,0,R,-5*M*R,-R*(M^3+7*R)]),Z,fac);
 if(ellorder(T,[0,0])!=3||T.j*V!=-1728*U||T.disc!=27*A^8*B*(A-B)^3||T.c4!=9*A^3*(A+8*B),error("Tate"));
 Z=ellinit(ellisogeny(T,[0,0],1));if(J.j!=Z.j||J.disc!=R*(M^3-27*R)^3,error("isogeny"));
 fac=vector(5,i,my(W=factor(abs([C,F,G,D,H][i])));if(!prod(jj=1,matsize(W)[1],isprime(W[jj,1])),error("proof"));vector(matsize(W)[1],ii,Vec(W[ii,])));
 return([p,j,[A,B,D,H,U,V,H^2],[M,R,-5*M*R,-R*(M^3+7*R)],fac,fre(U,V),fre(if(j,F^2,1),4*C*if(j,1,t)),ellglobalred(T)[1],ellglobalred(J)[1],vector(2,l,Vec(elllocalred(T,l+1))[1..2])]);}
'''.replace('Vec(elllocalred(T,l+1))[1..2]','vecextract(elllocalred(T,l+1),"1..2")')
def inputs(p,j):
    t=p**4;C=t-1;F=(t-2 if j else 2*t-1);A=-F**4;B=(16*t*t*C if j else -16*t*C)
    D=(t*t+4*C if j else 1-4*t*C);G=abs(A+8*B);H=A*A-20*A*B-8*B*B
    return C,F,G,D,H,A,B,A*(A+8*B)**3,-64*B*(A-B)**3

def test(row):
    p,j,terms,tate,fac,(n,df),(s,ds),na,nb,loc=row;C,F,G,D,H,A,B,U,V=inputs(p,j);t=p**4;M=3*A;R=A*A*(A-B)
    ck(S.isprime(p) and p>2 and j in (0,1) and terms==[A,B,D,H,U,V,H*H] and tate==[M,R,-5*M*R,-R*(M**3+7*R)],'model')
    ck(U+V==H**2 and gcd(U,V)==1 and A-B==-D**2 and 3*2**8==gcd(B,3*2**8),'primitive')
    ck(G==abs((F*F+16*(t*t if j else 1))**2-288*(t**4 if j else 1)),'quartic norm')
    u=F**2 if j else 1;v=4*C*(1 if j else t);ck(u+v==(t**2 if j else F**2),'small')
    ck(df*256==(U*V*(U+V))**2 and ds*256==(u*v*(u+v))**2,'discriminants')
    rad=[];ck(len(fac)==5,'factors')
    for a,z in zip(fac,[C,F,G,D,H]):
        ck(all(e>=1 and S.isprime(l) for l,e in a) and sorted(set(l for l,e in a))==[l for l,e in a] and prod(l**e for l,e in a)==abs(z),'prime split')
        rad.append(prod(l for l,e in a))
    ck(all(gcd(x,y)==1 for i,x in enumerate([p]+rad) for y in ([p]+rad)[:i]),'disjoint')
    ck(n==p*prod(rad) and s==p*prod(rad[:2]),'Frey conductors')
    h=S.multiplicity(3,B);a3=max(2,5-h);pred=p*rad[0]*rad[3]*3**(a3-1)*prod(l**2 for l,e in fac[1] if e%3)
    ck(na==nb==pred and gcd(na,G*H)==1 and loc[0]==[1,4+S.multiplicity(2,B)] and loc[1][0]==a3,'isogeny support')
    ck(all(l%8 in [1,7] for l,e in fac[2]) and all(l%12 in (1,11) for l,e in fac[4]),'classes')
    return [p,j,n,s,na,[abs(z)//r for z,r in zip([C,F,G,D,H],rad)]]

def generate():
    out=[]
    for p,j in PAIRS:
        v=gp(GP+f'print(one({p},{j}))\n');print(test(v),flush=True);out.append(v)
        dump('r5partial/pencils.json',out)
    return out

def identities():
    p=S.symbols('p');w=S.symbols('w');z=S.symbols('z')
    for j in range(2):
        C,F,G,D,H,A,B,U,V=inputs(p,j);G=-A-8*B
        ck(S.expand(U+V-H**2)==S.expand(A-B+D**2)==0,'degree 64')
        ck(S.expand(F**2-((p**8-4*C) if j else (1+4*p**4*C)))==0,'degree 8')
        ck(S.degree(U,p)==64 and S.degree(H,p)==32 and S.degree(G,p)==16,'degrees')
        v=(2-(1+w)*p**4 if j else 2*p**4-1-w)
        ck(S.expand(S.resultant(w**4+32*w**2-32,v,w)-G)==0,'norm')
        Qp=S.Poly(p*C*F*G*D*H,p);ck(Qp.degree()==65 and Qp.sqf_part().degree()==65,'radical')
    ck(S.expand(S.resultant(w**4+1,z**4-2*w,w)-(z**16+16))==0,'cyclotomic')
    return [[int(Q(13-8*j,n*64-13+8*j).numerator),int(Q(13-8*j,n*64-13+8*j).denominator)] for n in [64,22] for j in range(2)]
if __name__=='__main__':
    print(identities());generate()
