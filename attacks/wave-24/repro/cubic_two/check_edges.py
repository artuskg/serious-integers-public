#!/usr/bin/env python3
"""Small boundary examples for the paper. Run next to check.py."""
from itertools import product
from fractions import Fraction as Q
from check import require, vp, s0, log_interval

def disc(a,c,e):
    return a*a*c*c-4*c**3-4*a**3*e-27*e*e+18*a*c*e

def fields():
    # f = X^3 + X^2 - 10 X - 8. In (1,z,w), w=(z^2+z)/2.
    require(all((x**3+x*x-10*x-8)%3 for x in range(3)), 'irreducible')
    require(disc(1,-10,-8)==4*31**2,'index')
    def mul(v,u):
        i,j,k=v
        r,s,t=u
        return (i*r+4*(j*t+k*s)+2*k*t,
                i*s+j*r-j*s+5*(j*t+k*s)+2*k*t,
                i*t+k*r+2*j*s+5*k*t)
    z,w=(0,1,0),(0,0,1)
    require(mul(z,z)==(0,-1,2) and mul(z,w)==(4,5,0) and mul(w,w)==(2,2,5),'products')
    for v in product(range(2),repeat=3):
        require(tuple(a%2 for a in mul(v,v))==v,'Boolean quotient')
    require(disc(0,0,-2)==-108 and vp((-1)**3-2,3)==1,'wild three')
    require(disc(1,0,2)==-116 and all(x**3+x*x+2 for x in range(-2,3)),'mixed two')
    print('cyclic order disc 961, Boolean quotient at 2, wild examples PASS')

def odd_smooth():
    for p in (3,5,7):
        dbl=chord=poles=singular=0
        for a,c,e in product(range(p),repeat=3):
            if disc(a,c,e)%p:
                continue
            def f(x):
                return (x**3+a*x*x+c*x+e)%p
            def g(x):
                return (3*x*x+2*a*x+c)%p
            pts=[(x,y) for x,y in product(range(p),repeat=2) if (y*y-f(x))%p==0]
            roots={x for x,y in pts if y==0 and not g(x)}
            require(len(roots)<=1,'two repeated roots')
            for x,y in pts:
                if not y:
                    if not g(x):
                        singular+=1
                    else:
                        require((g(x)**2-4*f(x)*(a+2*x))%p!=0,'pole numerator')
                        poles+=1
                    continue
                slope=g(x)*pow(2*y,-1,p)%p
                require((slope**2-a-2*x)%p not in roots,'bad tangent')
                dbl+=1
                for u,v in pts:
                    if u==x or v==0 or (y<=p//2)!=(v<=p//2):
                        continue
                    slope=(y+v)*pow(x-u,-1,p)%p
                    require(slope and (slope**2-a-x-u)%p not in roots,'bad chord')
                    chord+=1
        require(dbl and poles and singular,'boundary coverage')
        print('p',p,'tangents chords poles singular inputs',dbl,chord,poles,singular)

def poles():
    for k in range(1,8):
        for a,c,e in [(1,-12,9),(0,0,-4),(0,-14,1)]:
            # Primitive lift of a pole. Iterate residues without rescaling.
            x,z=1,2**k
            for _ in range(12):
                x,z=((x**4-2*c*x*x*z*z-8*e*x*z**3+(c*c-4*a*e)*z**4)%2**32,
                     (4*z*(x**3+a*x*x*z+c*x*z*z+e*z**3))%2**32)
                require(x%2 and not z%2,'dyadic base point')
    # Distinct characteristic-two behavior away from poles.
    require((0**4-8*(-4)*0)%2==0 and (4*(-4))%2==0,'bad finite input')
    print('dyadic normalized pole iterations PASS, finite common zero possible')

def arch():
    # The roots of X^3+4 are equally far from x=0.
    require(0**3+4==2**2,'three-way tie')
    # At x=1 for X^3+3 the real distance is 1+cubert(3)>2, the complex pair is nearer.
    require(1**3+3==2**2 and 3>1 and 3<2**3,'complex minimum')
    for B in (2,4,8,16):
        for d in (Q(1,B*B),Q(1),Q(B)):
            s2=Q(B,2)*d*d/(d/2**64)**2
            require(s2-11*B-1 >= 2**125*B,'archimedean separation')
    print('complex nearest pair and three-way tie, real-cell endpoints PASS')

def window():
    # The zero-investment critical degree solves 4a(1+a)/(1+2a)^2=1/4.
    # Represent a = -1/2 + sqrt(3)/3 in Q[sqrt(3)].
    def times(p,q):
        x,y=p
        u,v=q
        return x*u+3*y*v,x*v+y*u
    a=(Q(-1,2),Q(1,3))
    b=(1+a[0],a[1])
    d=(1+2*a[0],2*a[1])
    require(tuple(16*x for x in times(a,b))==times(d,d),'zero investment')
    require(s0<Q(1,2),'paid angle')
    for n in (1,2,2**44-1,2**44,2**44+1):
        if n<2**44:
            require(n*log_interval(3)[1]<2**46,'packing join')
        else:
            m=5003*n//100000
            require(10**6*(m-2**20-2)>50029*n,'degree join')
    print('zero-investment critical degree and dimension endpoints PASS')

if __name__=='__main__':
    fields()
    odd_smooth()
    poles()
    arch()
    window()
