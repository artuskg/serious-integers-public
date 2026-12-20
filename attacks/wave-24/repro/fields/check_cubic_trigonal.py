"""Exact checks for the two finite examples and algebraic identities. No general local-field test."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def require(tag, predicate):
    if not predicate:
        raise ArithmeticError(tag)
    print("ok", tag)

def mul(a, b):
    c = [0] * 5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for i in [4, 3]:
        c[i-2] += 16*c[i]
        c[i-3] -= c[i]
    return tuple(c[:3])

def tr(a):
    return 3*a[0] + 32*a[2]

def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in m[1:]]) for j, x in enumerate(m[0]))

def mx(a):
    return [list(mul(a, b)) for b in [(1,0,0),(0,1,0),(0,0,1)]]

def norm(a):
    return det(mx(a))

def f(t):
    return t**3 - 16*t + 1

def lin(b):
    return (b,-1,0)

def point(b):
    col = mx((-16,0,3))
    target = lin(b)
    def ratio(j):
        rep = [list(r) for r in col]
        rep[j] = list(target)
        return Q(det(rep), det(col))
    p = tuple(ratio(j) for j in range(3))
    require("trace and exact coordinate inversion " + str(b), tr(p)==0 and mul(p,(-16,0,3))==target)
    return p

D = 4*16**3 - 27
require("irreducible cubic and squarefree discriminant", f(-1)*f(1)!=0 and D==16357==11*1487
        and all(D % (j*j) for j in range(2,129)))
roots = [(Q(i,100),Q(j,100)) for i,j in [(-404,-402),(6,7),(396,398)]]
for lo, hi in roots:
    bounds = [3*x*x-16 for x in (lo,hi)]
    require("bracket and strict box " + str(lo),
            f(lo)*f(hi)<0 and lo*hi>0 and prod(bounds)>0 and
            max(abs(b-lo) for b in (15,11,10)) < min(map(abs,bounds)))
require("three square norms", [norm(lin(b)) for b in [15,11,10]] == [56**2,34**2,29**2])
require("nontrivial unit class", mul(lin(15),lin(11)) == mul(lin(4),mul((6,7,1),(6,7,1)))
        and norm(lin(4))==1 and all(hi<4 for lo,hi in roots)
        and f(1)%7==0 and 3 not in {a*a % 7 for a in range(7)})
require("relative integral polynomial", mul((0,0,1),(0,0,1)) == (0,-1,16)
        and tuple(x-y for x,y in zip(lin(4),(0,-1,16)))==(4,0,-16))
require("same point class", mul(lin(15),lin(10)) == mul((12,3,-1),(12,3,-1)))
p,q,z = map(point,(15,11,10))
for b,x,n,k in [(15,p,56,4),(10,z,29,1)]:
    u = mul(x,q)
    constant = 2*tr(mul(u,u))-tr(u)**2
    require("minor and product norm " + str(b), D*constant == k*k and D**2*norm(u)==(n*34)**2)
    if b==15:
        coeff = (D,-2*D*tr(u),-8*n*34,D*constant)
        require("quartic trace and coefficients", coeff==(16357,-32236,-15232,16))
        scaled = tuple(Q(a*2**i,16) for a,i in zip(coeff,(4,2,1,0)))
        require("halved equation and residue tests", scaled==(16357,-8059,-1904,1)
                and all((16357*y**4-8059*y*y-1904*y+1)%2==1 for y in [0,1])
                and all((y*y+y+1)%2 for y in [0,1])
                and all((a-b)%2==0 for a,b in zip((1,0,-16,1),(1,2,2,1))))
# Gaussian integers are pairs of ordinary integers.
def plus(*terms):
    return tuple(map(sum,zip(*terms)))

def times(u,v):
    return (u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0])

def square(x):
    return times(x,x)

def scale(z,a):
    return tuple(a*x for x in z)

def dot(u,v):
    return plus(*(times(x,y) for x,y in zip(u,v)))

def verify_bilinear(s,t,u,v):
    def spin(x,y):
        return (plus(square(x),scale(square(y),-1)),times((0,1),plus(square(x),square(y))),scale(times(x,y),2))
    P,S=spin(s,t),spin(u,v)
    signed = [(u,v),(times((0,1),v),times((0,1),u)),(v,scale(u,-1)),(times((0,1),u),times((0,-1),v))]
    for (a,b),signs in zip(signed,[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]):
        if spin(a,b)!=tuple(scale(z,w) for z,w in zip(S,signs)):
            return False
        if dot(P,spin(a,b))!=scale(square(plus(times(s,b),scale(times(t,a),-1))),-2):
            return False
    return True

sample=[(0,0),(1,0),(-1,1),(0,-2)]
require("four spinor rows including zero coordinates on 256 inputs",
        all(verify_bilinear(*args) for args in product(sample,repeat=4)))
# Exact coefficient determination by a 3-point interpolation grid in four variables.
require("trace quadratic identity on all matrices by interpolation",
        all((b-c)**2-(a-d)**2+(a+d)**2-(b+c)**2==4*(a*d-b*c)
            for a,b,c,d in product(range(3),repeat=4)))
require("nonzero row determinant after extracting imaginary scalars",
        abs(det([[0,1,-1,0],[1,0,0,-1],[-1,0,0,-1],[0,-1,-1,0]]))==4)
print("Finite controls only. Inertness also needs the marked quartic action and unramifiedness.")
