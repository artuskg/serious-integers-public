"""Witt grid jet unisolvence, degree accounting and uniform volume bounds."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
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


def rank(A,p):
    A=[list(row) for row in A]
    r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if k is None:
            continue
        A[k],A[r]=A[r],A[k]
        c=pow(int(A[r][j]),-1,p)
        for k in range(r+1,len(A)):
            if A[k][j]%p:
                v=A[k][j]*c
                A[k]=[(x-v*y)%p for x,y in zip(A[k],A[r])]
        r+=1
    return r


def add(X,Y,p,s):
    out=[]
    for j in range(s):
        g=sum(p**h*(X[h]**(p**(j-h))+Y[h]**(p**(j-h))) for h in range(j+1))
        g-=sum(p**h*out[h]**(p**(j-h)) for h in range(j))
        out.append(expand(g/(p**j) if j and hasattr(g,"expand") else g))
    return out


def mul(f,g,p,m):
    d={}
    for i,a in f.items():
        for j,b in g.items():
            k=tuple(x+y for x,y in zip(i,j))
            if all(x<y for x,y in zip(k,m)):
                d[k]=(d.get(k,0)+a*b)%p
    return {i:a for i,a in d.items() if a}


def matrix(p,N,m):
    s=len(m)
    x=symbols("x:"+str(s))
    order=list(product(*(range(t) for t in m)))
    z=(0,)*s
    deg=[t*N for t in m]
    cols=list(product(*(range(t) for t in deg)))
    A=[]
    for a in product(range(N),repeat=s):
        shifts=add(a,x,p,s)
        powers=[]
        for d,L in zip(shifts,deg):
            y={e:int(c)%p for e,c in Poly(d,*x,domain="ZZ").terms()}
            h=[{z:1}]
            for _ in range(L-1):
                h.append(mul(h[-1],y,p,m))
            powers.append(h)
        block=[]
        for mon in cols:
            h={z:1}
            for j,c in enumerate(mon):
                h=mul(h,powers[j][c],p,m)
            block.append([h.get(e,0) for e in order])
        A.extend(zip(*block))
    return A


sizes=[]
for p,N,m in [(2,2,(2,2)),(3,2,(4,2)),(5,3,(5,2)),(2,2,(3,2,1)),
              (3,2,(2,2,2)),(5,2,(3,2,1))]:
    A=matrix(p,N,m)
    check(len(A)==N**len(m)*prod(m))
    check(rank(A,p)==len(A))
    kill(rank(A[:-1]+[A[0]],p)==len(A))
    sizes.append(len(A))
# For Q(H)=A+[B]H+[C]H^2 the two-slot difference is
# [B]E + [C](2HE + E^2). Test parameter lower weights.
a,b,c,d,x,y=symbols("a b c d x y")
tested=0
for p in (2,3,5):
    def times(L,R):
        return L[0]*R[0],L[0]**p*R[1]+L[1]*R[0]**p
    def plus(L,R):
        return L[0]+R[0],L[1]+R[1]-sum((comb(p,i)//p)*L[0]**i*R[0]**(p-i)
                                           for i in range(1,p))
    H,E=(a,d),(x,y)
    HE=times(H,E)
    T=plus(plus(HE,HE),times(E,E))
    D=plus(times((b,0),E),times((c,0),T))
    for j,h in enumerate(D):
        for (i,k,l,t,g,r),z in Poly(h,a,b,c,d,x,y,modulus=p).terms():
            if z:
                check(k+l==p**j)
                check(g+p*r>=p**j)
                tested+=1
    # Teichmueller subtraction after an ordinary scalar shift is not small.
    wrong=plus((a+x,0),(-a,0))[1]
    if p>2:
        kill(Poly(wrong,a,x,modulus=p).coeff_monomial(a**(p-1)*x)==0)
for s,r,a0 in product((2,3,5,11,17),(1,2,8,30),(4,12,200)):
    W=r+sum((s-t)*comb(r+t-1,t) for t in range(s))
    eps=Q(1,4*W*a0)
    q=4*W*W*a0
    N=8*s*s*r*W*a0
    check(Q(W,q)<=eps)
    for p in (2,3,101):
        P=p**(s-1)
        m=[1+int(eps*q*P/(s*r*p**j)) for j in range(s)]
        check(sum((t-1)*p**j for j,t in enumerate(m))*r<=eps*q*P)
        check(all(N*m[j]*p**j>(s-1)*q*P for j in range(s)))
    check(W>=r+s)
    if W<=10**4:
        k=s+r
        check((1+Q(1,2*W))**(W-k)<=2)
        check(factorial(W)//factorial(W-k)<=W**k)
    kill(s*r*(eps*q//1+1)<=eps*q)
print("grid sizes",sizes,"weighted difference terms",tested)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
