"""Primitive Gaussian support, joint schedule, coefficient margins and inseparable kills."""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt, factorial
from sympy import Poly, symbols, factorint

def check(ok):
    if not ok:
        raise ArithmeticError("support or schedule regression")


def kill(ok):
    if ok:
        raise ArithmeticError("surviving mutation")


def mul(z,t):
    a,b=z
    c,d=t
    return a*c-b*d,a*d+b*c


def norm(z):
    return z[0]**2+z[1]**2


def factors(p):
    if p==2:
        return [(1,1)]
    if p%4==3:
        return [(p,0)]
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p:
            return [(a,b),(a,-b)]
    raise AssertionError(p)


def val(z,g):
    q=norm(g)
    e=0
    if z==(0,0) or q < 2:
        raise ValueError("val needs a nonzero Gaussian integer and a nonunit divisor")
    while True:
        x,y=mul(z,(g[0],-g[1]))
        if x%q or y%q:
            return e
        z=x//q,y//q
        e+=1


def support(A,B):
    Z=A[0]-B[0],A[1]-B[1]
    counts={}
    for p in factorint(norm(A)*norm(B)*norm(Z)):
        for g in factors(p):
            i,j,k=[val(z,g) for z in (A,B,Z)]
            h=min(i,j)
            primitive=max(i-h,j-h,k-h)
            r,t=i-j,k-j
            check((primitive>0)==(r!=0 or t!=0))
            if p>3:
                selected=r<0 or (r>0 and r%3!=0) or (t>0 and t%2!=0)
                check(6*int(primitive>0)<=6*int(selected)+2*max(r,0)+3*max(t,0))
            if primitive:
                counts[g]=primitive
    return counts


try:
    val((0,0),(2,1))
except ValueError:
    pass
else:
    raise ArithmeticError("zero Gaussian valuation argument accepted")

for a,b,c in product(range(-8,9),range(1,13),range(1,6)):
    A=(a,b)
    B=(c,0)
    s=support(A,B)
    check(s==support(mul(A,(2,3)),mul(B,(2,3))))
    check(s==support(B,A))
    check(s==support((c-a,-b),B))
for p in (5,13,17,29):
    g,h=factors(p)
    # Split conjugates must contribute independently even in a mixed product.
    z=mul(mul(g,g),h)
    check((val(z,g),val(z,h))==(2,1))
for r,N in product((3,4,10,15),(1,2,8,17)):
    E=128*r*N
    length=(2*r)**(4*E)
    argument=512*r*N*(2*r-1).bit_length()+3
    check(4*length<=2**argument)
check(set(factorint(comb(32,5)))=={2,7,29,31})
kill(set(factorint(comb(32,5)))==set(factorint(5*27*32)))
for s,u in product((64,77,129,257),(2,300,4107,10**5)):
    C=400*s*s
    y=(u+s+1)**(s-1)
    w=u+s+sum((s-i-j)*comb(u+i,i)*comb(s-1,j)
              for i in range(s) for j in range(s-i))
    B=C**16*y*y
    kb=32*C**6*B
    inva=4*10**4*C*4096*(C+4)
    kap=Q(10**4*inva,3)
    invlam=128*s*w
    invgamma=Q(2*inva*invlam,3)
    Cm=2*(kap+1)*invlam
    R=C**8*y*y
    check(B>=10**5*s*w*R.bit_length())
    check(B>=10**10*invgamma*Cm*(100*(C+1)+s*(3*inva).bit_length()))
    check(Q(2,3)*kb>=128*(kap+1)*B)
    check(kb>(10**6*C**2).bit_length())
    check(Q(7,10)*4*kb+B.bit_length()+14<=100*C**22*y**2)
    check(w*w*factorial(s-1)**2>=(u+1)**(2*s-2))
    rho=Q(1,10**4*C)
    for d0 in (2,C//2,C):
        check(d0-Q(24,100)-(1-4*rho)*(d0-Q(1,100))<=-Q(1,5))
        kill(d0-Q(24,100)-(1-4*rho)*(d0-Q(1,4))<0)
for d,k,B,C in product((1,2,15,128),(1,2,3,14),(0,1,600),(0,3,756)):
    if k>d:
        continue
    for O in (128,2**80):
        check(O*(B+7*k)+9+C<=16*O*(d+B+C))
        check(24*B+81+C<=16*O*(d+B+C))
        # Test the claimed sufficient integer using the independent V-bound
        # and an upper binary bound on log(2V), with Psi(k) sampled at k.
        V=64*d*O*k
        Lstar=7+O.bit_length()-1+2*(d-1).bit_length()
        Lupper=Q(7,10)*(2*V-1).bit_length()
        effective=2**205*O**6*d**7*k**6*Lstar**5
        check(effective>=2**71*V**2*Lupper**2)
        check(3*effective>=48*d*2**165*V**6*Lupper**5)
x=symbols("x")
for p,k in product((2,3,5,7),(1,2,3)):
    e=p**k
    check(Poly((x+1)**e-x**e-1,x,modulus=p).is_zero)
    kill(Poly((x**e).diff(x),x,modulus=p).degree()==e-1)
print("PASS: optimized Gaussian valuation guard, split support, schedules, coefficient bounds and Frobenius")
