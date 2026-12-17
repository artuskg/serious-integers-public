#!/usr/bin/env python3
"""Exact arithmetic companion. Python >=3.10, standard library, no input files."""
import sys
from fractions import Fraction as Q
from math import isqrt, factorial
from itertools import product
from collections import defaultdict

def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

def log_interval(z):
    """log2 positive rational, lower and upper, by range reduction."""
    z = Q(z)
    require(z > 0, 'log argument')
    k = 0
    while z < 1:
        z *= 2
        k -= 1
    while z > 2:
        z /= 2
        k += 1
    def ln(x):
        w = Q(x-1, x+1)
        s = sum(2*w**j/j for j in range(1,72,2))
        return s, s + 2*w**73/(73*(1-w*w))
    lo, hi = ln(z)
    d, e = ln(Q(2))
    return k+lo/e, k+hi/d

def entropy(a, b):
    # a <= x <= b < 1
    c, d = log_interval(1+a)[0], log_interval(1+b)[1]
    e, f = log_interval(a)[0], log_interval(b)[1]
    require(e <= f < 0 and c > 0, 'interval signs')
    return (1+a)*c-a*f, (1+b)*d-b*e

def bracket(lo, hi, digits):
    m = 10**digits
    j = int(lo*m)
    require(Q(j,m) < lo <= hi < Q(j+1,m), 'strict decimal enclosure')
    return f'({j}/{m},{j+1}/{m})'

def literature():
    m = 10**30
    z = isqrt(m*m//3)
    require(3*z*z < m*m < 3*(z+1)**2, 'sqrt')
    a,b = Q(z,m)-Q(1,2), Q(z+1,m)-Q(1,2)
    u,v = entropy(a,b)
    require(0 < u <= v < 1, 'feedback denominator')
    g,h = 1/(6*(1-u)), 1/(6*(1-v))
    require(Q('0.278433742656') < g <= h < Q('0.278433742657'), 'comparator')
    print('H',bracket(u,v,12),'comparison',bracket(g,h,12))

s0 = Q(5,12)+Q(1,65536)
r = Q(2902,10000)
T = 2**19

def sphere():
    a,b = Q(5003,100000),Q(50029,10**6)
    n,L = 2**44,2**20
    require((a-b)*n > L+3 and a*n > L+3, 'floor and window')
    w = 4*(1-Q(1,L))**2*b*(1+b)/(1+2*a)**2
    require(w > (s0+Q(1,65536))**2, 'eigenvalue')
    require(w > (s0+(1-s0)/65536)**2, 'diagonal ratio')
    require(0 < s0 < Q(1,2) and 2*n < 2**46 and 16 < 2**46, 'join')
    u,v = entropy(a,a)
    require(v < Q('0.29015') < r, 'entropy series')
    require(105003**105003 < (1<<29015)*100000**100000*5003**5003, 'entropy integer')
    def d(i,N):
        return -Q(i*(i-1),2*(2*i+N-4))
    for N in [5,7,n,n+1]:
        for i in [1,2,3,15,int(a*N)+1]:
            require(d(i,N)-d(i+1,N) == Q(i*(i+N-3),(2*i+N-4)*(2*i+N-2)), 'recurrence')
    print('sphere entropy',bracket(u,v,12),'eigenvalue squared margin',w-(s0+Q(1,65536))**2)
    print('ratio <',65536,'join',n,'PASS')

def costs(change):
    # Bound square-root terms above by rationals, D >= 1
    require(1+2*4*Q(7,4)*2+32+192*Q(7,4) < 512, 'projection')
    require(729 < 2**10 and 2**650000+10 < 2**700000, 'packing')
    U = 2**650000
    l = 2**600000
    require(U >= 6*(l+1) and Q(1,3)+Q(3,U) <= Q(335,1000), 'shell limits')
    require(3*(3*l+1)*2**65 <= 2**71*(l+1), 'real cells')
    require(T*2**T + 7 <= l and T*2**T*600002 <= l, 'small primes')
    require(12*l+14+3*l <= 16*l, 'stars and bars')
    require(r*(4*T+21*l) <= 7*l, 'rank overhead')
    # Bound both logs by log2(U)+1; a single linear majorant in log2(U)
    require((2**46+73+9+1+2*(650000+1)+Q(1,4))*T < 2*U, 'fixed terms')
    require(9+28+7+6 == 50 and Q(1,6)+Q(1,36)==Q(7,36), 'total')
    mult = 2 if change=='double' else 1
    target = Q('0.27398759') if change=='shave' else Q(137,500)
    c = Q(1,6)+Q(mult,36)+50*Q(335,1000)/T
    price = c/(1-r)
    slack = (1-r)*target-c
    print('dyadic copies',mult,'target',target,'slope',price,'pre-division slack',slack)
    require(slack>0, 'nonpositive exponent margin')
    require(Q('0.273987591623') < price < Q('0.273987591624'), 'slope bracket')
    require(slack==Q(12987137,1474560000000), 'margin')
    print('post-division slack',target-price,'PASS')

def vp(x,p):
    if not x:
        raise ValueError('zero valuation argument')
    if isinstance(x,Q):
        return vp(x.numerator,p)-vp(x.denominator,p)
    k = 0
    while not x%p:
        x //= p
        k += 1
    return k

def local():
    # Component pairs (ramification index, residue degree), including unramified fields
    types = [((1,1),)*3, ((1,1),(1,2)), ((1,3),), ((2,1),(1,1)), ((3,1),)]
    counts = []
    for typ in types:
        count = 0
        for h in product(range(10),repeat=len(typ)):
            ds = [Q(2*k,e) for (e,f),k in zip(typ,h) for _ in range(e*f)]
            if min(ds)>=2:
                continue
            m = sum(f*k for (e,f),k in zip(typ,h))
            z = max(ds)
            require(sum(ds)==2*m and -(-z//1)>=m, 'nearest')
            count += 1
        counts.append(count)
    # alpha=4(3-cuberoot(2)), norm=1600.
    require(4**3*(3**3-2)==40**2 and vp(40,2)==3 and max([2,2,2])<3,'imprimitive')
    # alpha=2-cuberoot(4) in Q(cuberoot(2)), index 2 at the power basis
    require(2**3-4==2**2 and (27*4**2)==4*(27*2**2), 'index')
    print('primitive tuples by type',counts,'imprimitive (2,2,2) fails m=3')
    pairs = excluded = 0
    for p in [3,5,7,11]:
        for A,J,K in product(range(p),repeat=3):
            roots = [z for z in range(1,p) if z*z%p==A]
            pts = [(z,u) for z in range(p) for u in range(1,p) if (u*u-A*z*z-J*z-K)%p==0]
            for (z,u),(w,v) in product(pts,repeat=2):
                if z==w or (u<=p//2)!=(v<=p//2):
                    continue
                s=(u+v)*pow(z-w,-1,p)%p
                require(s!=0,'unit slope')
                pairs+=1
                if s*s%p==A:
                    excluded+=1
                    for a in roots:
                        def bit(x,y):
                            return (2*a*y-2*A*x-J)%p==0
                        require(bit(z,u)!=bit(w,v),'conic separation')
                    require(roots,'square root')
    require(excluded>0,'conic bit not exercised')
    print('conic ordered pairs',pairs,'equal slopes squared excluded',excluded)
    cases=0
    for m,t in product(range(7),range(6)):
        labels = {(5+(j<<m))%(1<<(m+t+2)) for j in range(1<<(t+3))}
        require(len(labels)==1<<(t+2),'residues')
        for u,v,k in product(range(1,16,2),range(1,16,2),[1,2,3,8]):
            if (u-v)%4:
                continue
            dx=k<<(m+t+2)
            s=Q((u+v)<<m,dx)
            require(vp(s,2)<=-1-t and vp(s*s-3-10-dx,2)<=-2*(t+1),'pole')
            cases+=1
    # Real points on irreducible integral cubics with a prescribed pair.
    for a,c,e,d,y,w,p in [(1,-12,9,3,3,3,3),(0,-14,1,4,1,3,2)]:
        def f(x):
            return x**3+a*x**2+c*x+e
        require(all(f(j) for j in range(-e,e+1)), 'irreducible monic')
        require(f(0)==y*y and f(d)==w*w,'points')
        slope=Q(y+w,-d)
        xdiff=slope**2-a-d
        require(vp(slope,p)==0 and xdiff.denominator==1,'lost pole')
        if p==3:
            require(xdiff==0 and e%3==0 and c%3==0,'singular difference')
        else:
            require((y+w)%4==0 and d%4==0, 'lost mod-four control')
    print('dyadic cases',cases,'without mod-four control unit slope possible')

def determinant(rows):
    a = [list(map(Q,row)) for row in rows]
    d = Q(1)
    for i in range(len(a)):
        k = next(j for j in range(i,len(a)) if a[j][i])
        if k!=i:
            a[k],a[i]=a[i],a[k]
            d=-d
        d*=a[i][i]
        for j in range(i+1,len(a)):
            q=a[j][i]/a[i][i]
            a[j]=[x-q*y for x,y in zip(a[j],a[i])]
    return d

def heights():
    for a,c,e in [(0,0,-4),(1,2,3),(-7,5,-17)]:
        delta = a*a*c*c-4*c**3-4*a**3*e-27*e*e+18*a*c*e
        for B in [1,2,128]:
            A,C,E=Q(a,B),Q(c,B**2),Q(e,B**3)
            forms=[[1,0,-2*C,-8*E,C*C-4*A*E],[0,4,4*A,4*C,4*E]]
            rows=[[0]*i+f+[0]*(3-i) for f in forms for i in range(4)]
            require(determinant(rows)==Q(256*delta**2,B**12),'resultant')
    require(max(1+54+216+729+4*9*27,4*(1+9+27+27)) < 2**12,'upper')
    require(factorial(7)*2**84 < 2**97 and 8*2**97 < 2**101,'inverse')
    R=2**15
    require(54*R*R+216*R+729+972 < R**4//2 and 9*R*R+27*R+27 < R**3,'large ratio')
    require(2**127-9-3 >= 2**125 and 125-4*12 >= 15,'real slope')
    def distance(l):
        return Q(7*l,6)-1-Q(101+32*l,3*4**12)
    def margin(l):
        return distance(l)-2*(1-s0)*(l+5)
    n=2**28
    require(margin(n)>0 and margin(n+1)>margin(n),'angle')
    for l in range(n,n+12):
        require(2*(l//12+1)>=Q(l,6),'dyadic floor')
    print('resultants 9 PASS angle margin at cutoff',margin(n),'increment',margin(n+1)-margin(n))

def identities():
    # Exact polynomial identities using sparse monomials.
    class Poly(dict):
        def __add__(self,b):
            u=defaultdict(int,self)
            for k,v in poly(b).items():
                u[k]+=v
            return Poly({k:v for k,v in u.items() if v})
        __radd__=__add__
        def __neg__(self):
            return (-1)*self
        def __sub__(self,b):
            return self+(-b)
        def __rsub__(self,b):
            return b+(-self)
        def __mul__(self,b):
            u=defaultdict(int)
            for k,v in self.items():
                for j,w in poly(b).items():
                    u[''.join(sorted(k+j))]+=v*w
            return Poly({k:v for k,v in u.items() if v})
        __rmul__=__mul__
        def __pow__(self,k):
            r=poly(1)
            for _ in range(k):
                r=r*self
            return r
    def poly(x):
        if isinstance(x,Poly):
            return x
        return Poly({'':x}) if x else Poly()
    a,c,e,u,v,r1,r2,r3=map(lambda k:Poly({k:1}), 'aceuvijk')
    s=r1+r2+r3
    q=r1*r2+r2*r3+r3*r1
    z=r1*r2*r3
    require((u+r1**2)*(u+r2**2)*(u+r3**2)-(z-s*u)**2 == u*(u-q)**2,'halving')
    def f(x):
        return x**3+a*x**2+c*x+e
    require((3*u**2+2*a*u+c)**2-4*f(u)*(a+2*u)==u**4-2*c*u**2-8*e*u+c**2-4*a*e,'duplication')
    h=f(u)+f(v)-(a+u+v)*(u-v)**2
    require(h==(u+v)*(u*v+c)+2*a*u*v+2*e,'sum')
    require(h**2-4*f(u)*f(v)==(u-v)**2*((u*v-c)**2-4*e*(u+v+a)),'product')
    print('halving, duplication, sum and product identities PASS')

def main():
    if sys.argv[1:] not in ([],['double'],['shave']):
        sys.exit('usage: python3 -B check.py [double|shave]')
    if len(sys.argv)==1:
        identities()
        local()
        heights()
        sphere()
        literature()
    try:
        costs(sys.argv[1] if len(sys.argv)>1 else 'base')
    except ArithmeticError as err:
        sys.exit(str(err))

if __name__=='__main__':
    main()
