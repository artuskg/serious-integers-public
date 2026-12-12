#!/usr/bin/env python3
"""Coprime second contacts on the polynomial lift, verified with exact modular digits."""
from fractions import Fraction as F
from math import prod,factorial,gcd
from hashlib import sha256
from sympy import primerange
from verify_r3 import ROOT,ck,reject
import json

def ca(j):return F(prod(16*i+1 for i in range(j)),16**j*factorial(j))
def stamp(x):return sha256(x.to_bytes((x.bit_length()+7)//8,'big')).hexdigest()
C=[ca(j) for j in range(8)];U=17*ca(8).numerator;T=2**32*U

def values(v,m):
    t=T*v%m;q=(1+pow(t,16,m)*pow(16,-1,m))%m
    a=sum(c.numerator*pow(c.denominator,-1,m)*pow(q,j,m) for j,c in enumerate(C))%m
    return q,(pow(t*a,16,m)+16)%m

def check_exact(v,l,k):
    t=T*v;q=t**16//16+1
    r=t*sum(c*q**j for j,c in enumerate(C));ck(r.denominator==1 and r%2==1,'integral')
    r=int(r);c=r**16+16
    ck(gcd(q,l*U)==1 and v%2 and l**k<=v<6*l**k,'independence')
    a,b=divmod(c,q**8*l**k);ck(not b and gcd(a,q*l)==1,'simultaneous orders')
    return [l,k,v,stamp(q),stamp(r),stamp(a)]

def second(mutate=False):
    out=[]
    for p in primerange(17,2000):
        if T%p==0:continue
        z=next((v for v in range(1,p) if (lambda w:w[0]!=0 and w[1]==0)(values(v,p))),None)
        if not z:continue
        x=z;P=p
        for k in range(1,9):
            f=values(x,P*p)[1];d=((values(x+P,P*p)[1]-f)//P)%p
            ck(d and f%P==0,'simple');digit=(-f//P*pow(d,-1,p))%p
            if k in (7,8):
                j=next(i for i in range(1,6) if i!=digit and (x+i*P)%2)
                v=x+j*P;out.append(check_exact(v,p,k))
                if mutate and len(out)<=2:reject('second-contact-'+str(k),check_exact,v,p,15-k)
            x+=P*digit;P*=p
        if len(out)==10:break
    ck(len(out)==10 and F(112*8+7,8*113*16)==F(903,14464) and F(451,7232)<F(903,14464)<F(9,128),'combined exponent')
    print('simultaneous k=7,8 primes',[z[0] for z in out[::2]],flush=True)
    return out
if __name__=='__main__':
    (ROOT/'contacts_r4.json').write_text(json.dumps(second(),separators=(',',':'))+'\n')
