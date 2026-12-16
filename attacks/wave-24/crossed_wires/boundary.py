"""Literal scopes, two-difference positive example, and exclusion controls."""
from fractions import Fraction as F
from itertools import product,permutations
from math import prod,isqrt
from jets import Q, chi, rref, require, verify, evalpoly, contract, compare


def two_differences():
    # Construct GRS directly from the printed z,omega,theta. Order c so
    # c'=2 acts by z -> -z in the first half. The high bit negates t.
    z,w,h = Q(F(4,13)),Q(F(5,13)),Q(F(-28,15),F(-13,45))
    y = [z,1/z,-z,-1/z]
    R = [1,w,1,w]
    S = [p/(1+x) for x,p in zip(y,[h,h,1,1])]
    ratio = [s/r for s,r in zip(S,R)]
    T = [a*a for a in ratio]
    def cross(x):
        a,b,c,d=x
        return (a-c)*(b-d)/((a-d)*(b-c))
    require(len(set(T))==4 and cross(T)==cross(y),'cross-ratio')
    # y=(a+b*T)/(c+d*T). Even span R {1,y} = R/(c+d*T) {1,T}.
    piv,rr = rref([[1,t,-r,-r*t] for t,r in zip(T,y)])
    j, = set(range(4))-set(piv)
    coeff = [Q(1)]*4
    for i,k in enumerate(piv):
        coeff[k] = -rr[i][j]
    a,b,c,d=coeff
    require(a*d!=b*c,'Mobius')
    t=[r*sign for sign in (1,-1) for r in ratio]
    rho=[R[x%4]/(c+d*t[x]**2) for x in range(8)]
    require(len(set(t))==8 and all(rho),'lift')
    W=[[sum(rho[x]*t[x]**k*chi(x,j) for x in range(8))/8 for k in range(4)] for j in range(8)]
    cols=[]
    for cl in [(0,1),(2,3),(4,6),(5,7)]:
        piv,rr=rref([W[j] for j in range(8) if j not in cl])
        j,=set(range(4))-set(piv)
        H=[Q(1)]*4
        for i,k in enumerate(piv):
            H[k]=-rr[i][j]
        h0=evalpoly(H,Q(2))
        v=[sum(p*q for p,q in zip(row,H))/h0 for row in W]
        require({i for i,z in enumerate(v) if z}==set(cl),'pair support')
        cols.append({j:v[j] for j in cl})
    u=[1/(r-2) for r in t]
    row={x:(r,r**3/(rho[x]*prod(r-s for s in u if r!=s))) for x,r in enumerate(u)}
    verify(3,cols,[(5,row)])


def check_gauge():
    # Pa has four different nonzero column directions in dimension three.
    # The invisible column at 0 cannot become monomial by any single gauge.
    a={0:[(i,0,1) for i in range(3)]}
    a.update({i:[(i-1,0,1)] for i in range(1,4)})
    c={i:a[i] for i in (1,2,3)}
    b={i:[(int(i>0),0,1)] for i in range(4)}
    d={i:[(int(i>0),0,1 if i==0 else -1)] for i in range(4)}
    require(compare(contract(2,(a,b,c,d)),3,2),'gauge')
    print('invisible column example PASS')


def table_scope():
    numbers = {F(i,j) for i,j in product(range(1,13),repeat=2)}
    solutions = set()
    for u,v in product(numbers,repeat=2):
        sigma=u*u+v*v+u**-2+v**-2
        if isqrt(sigma.numerator)**2==sigma.numerator and isqrt(sigma.denominator)**2==sigma.denominator:
            solutions.add((u,v))
    trivial={(u,v) for u,v in product(numbers,repeat=2) if 1 in (u,v)}
    orbit={(i,j) for u,v in product([F(4,7),F(7,4)],[F(3,5),F(5,3)]) for i,j in permutations((u,v))}
    require(solutions==trivial|orbit,'small square search')
    print('sigma square at height <=12:',len(orbit),'admissible,',len(trivial),'excluded')


if __name__=='__main__':
    check_gauge()
    table_scope()
    two_differences()


def sharpness():
    for N in (1,2,3,4,16):
        # B=1 and A=1 included. z=0 allowed with z^0=1.
        t0=F(-2)
        tau=[1/(F(x)-t0) for x in range(N)]
        for B in range(1,N+1):
            A=N+1-B
            w=[t**(B-1)/prod(t-s for s in tau if t!=s) for t in tau]
            for k,j in product(range(2*A-1),range(B)):
                c=sum(w[x]*tau[x]**k*(x/t0)**j for x in range(N))
                if k<A:
                    require(c==int(k==A-1),'Vandermonde')
    print('Vandermonde endpoint and interior tests PASS')


def nonreal_coeff():
    from descent import etale,mul
    omega=etale(2,-1)
    z=[Q(2,3),Q(1,-2),Q(-1,1),Q(4,1)]
    value=prod(z)
    require(value.i,'expected imaginary component')
    def on_leg(x,j):
        return {(0,)*4:x.r,tuple(int(i==j) for i in range(4)):x.i}
    out=omega
    for j,x in enumerate(z):
        out=mul(out,on_leg(x,j),2,-1)
    require(out==mul(omega,on_leg(value,0),2,-1),'coefficient lift')
    print('scalar product ->',value,'lift PASS')


if __name__=='__main__':
    sharpness()
    nonreal_coeff()
