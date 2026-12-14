"""Two-slot formal tests for intrinsic sections, corrected readout and reanchoring."""
from math import comb
from itertools import product
from sympy import Poly, expand, symbols

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


d,e,j,u,Y=symbols("d e j u Y")
D=(d,e,j,u)


def carr(a,b,p):
    return sum((comb(p,i)//p)*a**i*b**(p-i) for i in range(1,p))


def coordinates(a,b,l,k,t,h,P,p):
    # g has intercept (a,b), slope (l,k) and translation (t,h).
    d0,d1,s0,r=P
    v=t+r
    h1=h-carr(t,r,p)
    f=a+l*r+d0
    F=b+k*r**p-carr(a,l*r,p)+d1-carr(a+l*r,d0,p)
    return f,F-(l+s0)**p*h1,l+s0,v


def curve(x,h,P,p):
    # (x^2 + 2x X, x) has central right increment equal to the squared step.
    return coordinates(x*x,2*x**p*h,2*x,2*h-carr(x,x,p),x,h,P,p)


def iszero(z,vars,p):
    return Poly(z,*vars,modulus=p).is_zero


def degree(z,vars,weights,p):
    return [sum(i*w for i,w in zip(index,weights))
            for index,f in Poly(z,*vars,modulus=p).terms() if f]


def anchored(p):
    n=0
    for a,b,t,h in product(range(p),repeat=4):
        A,B,J,v=curve(a+Y,b-carr(a,Y,p),D,p)
        expected=(a+Y)**2+2*(a+Y)*u+d
        chk=2*(a+Y)**p*(b-carr(a,Y,p))
        chk+=(2*(b-carr(a,Y,p))-carr(a+Y,a+Y,p))*u**p+e
        chk-=carr((a+Y)**2,2*(a+Y)*u,p)+carr((a+Y)**2+2*(a+Y)*u,d,p)
        read=B+J**p*(b-carr(a,Y,p)-carr(a+Y,v-a-Y,p))
        check(iszero(read-chk,D+(Y,),p))
        check(iszero(A-expected,D+(Y,),p))
        # Translation between anchors, now Y means offset from t.
        lift=b-carr(a,t-a+Y,p)
        lam=lift-h+carr(t,Y,p)
        L=curve(t+Y,lift,D,p)
        A0=Y**2+2*Y*u+d
        A1=e+lam*(2*u**p-j**p)-carr(Y,Y,p)*u**p-carr(Y**2,2*Y*u,p)-carr(Y**2+2*Y*u,d,p)
        A1+=(2*Y+j)**p*carr(Y,u,p)
        Z=A0,A1,2*Y+j,Y+u
        R=curve(t,h,Z,p)
        for v,w,wt in zip(L,R,(1,p,1,1)):
            check(iszero(v-w,D+(Y,),p))
        for v,wt in zip(Z,(1,p,1,1)):
            check(min(degree(v,D+(Y,),(1,p,1,1,1),p))>=wt)
        n+=1
    return n


def triangular(p):
    count=0
    W=(2,2*p,1,1)
    for i in range(4):
        V=coordinates(i,2,2*i+1,1,i+2,i+3,D,p)
        for ex in product(range(3),range(2),range(3),range(3)):
            a=1
            b=1
            for v,z,k in zip(V,D,ex):
                a*=v**k
                b*=z**k
            weights=degree(a-b,D,W,p)
            check(not weights or max(weights)<sum(a*b for a,b in zip(ex,W)))
            count+=1
    return count


print("reanchored identities",sum(anchored(p) for p in (2,3)))
print("triangular tests",sum(triangular(p) for p in (2,3,5)))
for p in (2,3,5,7,11):
    wt=(1,p,1,1)
    x=(d,e,j,u)
    # Choosing a nonhorizontal pure central shift creates order-one
    # variation in a high slot at a change of anchor.
    err=-carr(1,u,p)
    kill(min(degree(err,x,wt,p))>=p)
    kill(iszero((1+j)**p*carr(1,u,p),D,p))
    if p==2:
        kill(iszero(carr(Y,Y,p)*u**p,D+(Y,),p))
    for a,b in product(range(p),repeat=2):
        V=coordinates(a,b,1,2,0,b,D,p)
        check(iszero(V[1]+V[2]**p*b-(b+2*u**p-carr(a,u,p)+e-carr(a+u,d,p)),D,p))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
