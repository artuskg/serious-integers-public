"""Norm field, Pell spacing and repeat sieve checks for the two moving problems."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,prod
import json
import sympy as sp
from verify_r3 import ck

ROOT=Path(__file__).resolve().parents[1]
def run():
    x=sp.Symbol('x');f=sp.Poly(x**16+16,x,domain=sp.QQ)
    v=x**4/2
    root=v-v**3
    # root^2=2 and z=x^2/root is a primitive sixteenth root.
    z=x**2*root/2
    def red(g):return sp.Poly(g,x,domain=sp.QQ).rem(f)
    ck(f.is_irreducible and red(root**2-2).is_zero and red(z**2-v).is_zero and red(z**8+1).is_zero,'field')
    D=int(f.discriminant())
    ck(abs(D)==2**124,'discriminant')
    split=[]
    for p in sp.primerange(3,25000):
        # Root counting via gcd with Frobenius, independent of the segmented native search.
        a=sp.Poly(x**16+16,x,modulus=p)
        b=sp.Poly(pow(-16,p//16,p)*x**(p%16)-x,x,modulus=p)
        k=int(a.gcd(b).degree())
        ck(k in (0,16) and (k==16)==(p%16==1 and pow(-16,(p-1)//16,p)==1),'split')
        if k:split.append(int(p))
    # Simultaneously test extraction d*rad(d)|f and the total local mobile charge.
    rows=[]
    for r in range(3,102,2):
        c=r**16+16
        ds={int(p):int(e) for p,e in sp.factorint(c).items()}
        ck(all(p%16==1 and pow(-16,(p-1)//16,p)==1 for p in ds),'admissible')
        y=prod(p**(e//2) for p,e in ds.items());s=c//y**2
        R=prod(p**(e-1) for p,e in ds.items())
        radR=prod(p for p,e in ds.items() if e>=2)
        ck(c%(R*radR)==0 and s>=17 and s%16==1 and y%8 in (1,7),'norm')
        ck(all(0<=7*e-8+gcd(8,e)<=8*(e-1) for e in ds.values()),'charge')
        rows.append([r,s,y,R,radR])
    # Pell determinant identity and eight-per-cofactor arithmetic.
    a,b,u,w,S=sp.symbols('a b u w S')
    val=sp.expand((b*u-a*w)*(b*u+a*w)*S-16*(b*b-a*a))
    ck(sp.expand(val-b*b*(S*u*u-a*a-16)+a*a*(S*w*w-b*b-16))==0,'determinant')
    y8=sorted(set(t%8 for t in range(16) if t*t%16==1))
    ck(y8==[1,7] and (F(4)-F(1,4))**2<17 and 4**4==2**8,'spacing')
    # The short modulus exponent count is independent of the size of a smooth cofactor.
    regimes=[]
    for a in (F(1,3),F(1,10),F(1,32)):
        d=1-a
        ck(2*a<=d and a<=d and d>=F(2,3),'cutoff')
        regimes.append([str(a),str(d),str(1-a),str(F(9,8)-a),str(F(69,16)-4*a)])
    ell=463297;r=67121;c=r**16+16
    s=c//ell**2
    ck(s*ell**2==c and s%16==1 and r**9<ell**8 and ell**128>c**9,'unit budget')
    return dict(discriminant=D,split=split,cofactors=rows,signs=y8,
                regimes=regimes,witness=[r,ell,s],spacing=[4,4,8,2**20])
if __name__=='__main__':
    v=run();(ROOT/'density_r8.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
    print(len(v['split']),v['regimes'],[w for w in v['cofactors'] if w[2]>1])
