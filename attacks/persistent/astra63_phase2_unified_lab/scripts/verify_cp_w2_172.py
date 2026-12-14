"""Match the displaced-frequency indexing to literal primitive residues and kernel classes."""
from math import gcd,prod,isqrt
from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def sf_odd(n):
    v=max(j for j in range(1,isqrt(n)+1) if n%(j*j)==0)
    b=n//(v*v)
    return b//gcd(b,2)


def verify():
    for r,l,q in product((1,2,3,5),(1,3,5,7,9,15),(1,2,3,4,7,9,10)):
        den=r*r*l
        H=13
        lhs=Counter()
        rhs=Counter()
        for j in range(den):
            if gcd(j,l)!=1: continue
            for a in range(-H,q+H+1):
                if gcd(a,q)!=1: continue
                h=q*j-a*den
                if h and abs(h)<=H:
                    lhs[a%q,h,j]+=1
        for a in range(q):
            if gcd(a,q)!=1: continue
            for h in range(-H,H+1):
                if h==0: continue
                j,e=divmod(a*den+h,q)
                if e!=0 or gcd(j,l)!=1: continue
                check(h%gcd(q,r*r)==0,'forced offset multiple')
                rhs[a,h,j%den]+=1
        check(lhs==rhs,'lifted periodic offset bijection')
    for q in (2,3,7,10,12,15,45,63,81,91):
        for H in (17,51,111):
            brute=Counter()
            grouped=Counter()
            for h in range(-H,H+1):
                if not h: continue
                b=sf_odd(abs(h))
                if q%b==0:
                    brute[h,b]+=1
            for b in range(1,q+1,2):
                if q%b or sf_odd(b)!=b: continue
                for u in range(1,isqrt(H//b)+1):
                    for v in (-2,-1,1,2):
                        h=v*b*u*u
                        if abs(h)<=H:
                            grouped[h,b]+=1
            check(brute==grouped,'both signed odd square classes')
    for r,e,c,q,x,y,t in product((3,7),(1,5),(1,2),(3,7),(4,9),(4,6),(3,5)):
        # X=x^2, Y=y, R=r. Square both continuous mass factors.
        A=F(y*y,x*x*r*r)
        M=F(x*x,e*c*c)
        mass2=F(t*t*y*y,x**8*r*r)*F(c*c,e*e)*M/(A*e*c*c)
        check(mass2==F(t*t,x**4*e**4*c*c),'exact denominator and scale')

# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("flip offset sign", "j,e=divmod(a*den+h,q)", "j,e=divmod(a*den-h,q)"),
        ("require extra units", "gcd(j,l)!=1: continue\n                check(h", "gcd(j,den)!=1: continue\n                check(h"),
        ("discard even offsets", "(-2,-1,1,2)", "(-1,1)"),
        ("allow nonsquarefree classes", "if q%b or sf_odd(b)!=b", "if q%b"),
        ("lose c scale", "M=F(x*x,e*c*c)", "M=F(x*x,e*c)"),
    ])
    print("PASS CP-W2-172 finite controls")
