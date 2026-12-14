"""Compressed threshold margins and a one-error decoder with mask-dependent recovery."""
from fractions import Fraction as F
from itertools import product
from math import comb, ceil, prod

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


tuples=floors=wide=0
for s,u,C,rho,zeta in product([2,3,5,10,60],[1,3,9,100],[1,31,2**10],
                              [F(1,9),F(1),F(2**31)],[F(1),F(1,2**50)]):
    v=u+1
    W=v+s-1+sum((s-i-j)*comb(v+i-1,i)*comb(s-1,j)
                for i in range(s) for j in range(s-i))
    U=4*s*(v+s)**(2*s-2)
    check(W>=u+1 and W<=2*s*(v+s)**(s-1))
    a=min(F(1),rho/(4096*C))/4
    beta=3*a
    lam=F(1,128*s*W)
    kappa=10000/beta
    Cm=2*(kappa+1)/lam
    logv=s*ceil(3/a).bit_length()
    R=ceil(max(10**6,24*s,U,2**(s+4)*W,1/lam,kappa,1/a,Cm,logv,4096*C,1/zeta))
    gamma=beta*lam/2
    B=ceil(max(10**10*Cm*(1/zeta+logv)/gamma,10**5*s*W*R.bit_length()))
    check(R>=Cm and R>=logv)
    check(beta*lam*B>=8)
    check(B>=2*W*4096*s*R.bit_length())
    e=gamma/6000000
    check(101*gamma/1000000<gamma/100)
    width=2*Cm+4
    lc=1+4*width*(20+zeta/2)/(zeta/2)
    check(lc+width+width*logv+3*width<85*e*B)
    check(width<=5*Cm)
    kill(lc+width+width*logv<85*e)
    check(F(3,4)*beta*lam*B>=gamma*B+2)
    check(F(1,4)*beta*kappa-1000>=gamma+F(2,B))
    check(logv<=U*ceil(3*s/a).bit_length())
    for n in (300,1024,10**5+3):
        for j in (0,1,n-1):
            T=n*(U+4*s)+j
            q=4096*C*T//n
            check(q>=max(4*s,U))
            check(q*n>=2048*C*T and q*n<=R*T)
            check((a+beta)*n*q<=rho*T)
            if rho<=1:
                kill((a+beta)*n*(q+1)<=rho*T)
            floors+=1
    tuples+=1
# dyadic upper bounds with X rescaled to check the large-T uniform algebra.
for X in (4,8,20,100):
    H=2**(200*X)
    for u in [1,2,5,30,100]:
        T=H**u
        h=T*H
        j=2**(100*X)
        # Allow log r up to T. Test log entry count and Euclidean correction.
        check(4*X*T+2*T+1000*X+3<=10*X*T)
        check((100*X+10*j*X*T)*8*2**X<=2*h)
        check(5*X*T<h)
        check(j*(2**50+1)*2**X*8<=2**(150*X))
        if u>1:
            kill(4*X*T<=4*X*H)
        wide+=1
for X in (10,20,60):
    g=2**(490*X-1)
    y=F(10,2**(490*X))
    check(F(5,1)/g==y)
    check(2**(101*X)*4*2**X*y*(1+490*X)<1)
print("profiles",tuples,"quotients",floors,"wide amplifications",wide)



# Robust decoder in three channels, allowing one free factor.
def lin(v, w):
    return v[0], v[1]-w*v[0]


def decode(U, masks):
    (a,x),(b,y),(c,z)=(lin(v,w) for v,w in zip(U,masks))
    return a*b*c-x*y*c-x*b*z-a*y*z+2*x*y*z


def section(x):
    return 1,x


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def rank(A,p):
    A=[list(row) for row in A]
    r=0
    for j in range(len(A[0])):
        i=next((t for t in range(r,len(A)) if A[t][j]%p),None)
        if i is None:
            continue
        A[i],A[r]=A[r],A[i]
        iv=pow(A[r][j],-1,p)
        for t in range(r+1,len(A)):
            z=A[t][j]*iv%p
            A[t]=[(x-z*y)%p for x,y in zip(A[t],A[r])]
        r+=1
    return r


def transports(p, targets):
    high=[]
    actual=[]
    for y in targets:
        for w in product((0,1),repeat=3):
            g=[section(a+y) for a in w]
            for j in range(3):
                h=g[:]
                h[j]=(3,7)
                check(decode(h,w)==3*(1-y))
            Erow=[]
            for a in product((0,1),repeat=3):
                h=[section(x) for x in a]
                delta=[sub(x,z) for x,z in zip(h,g)]
                err=decode(h,w)-(1-y)
                z=0
                for ix in product((0,1),repeat=3):
                    if sum(ix)>1:
                        f=[(delta[j] if ix[j] else g[j]) for j in range(3)]
                        z+=decode(f,w)
                check(err==z)
                Erow.append(err)
            actual.append(Erow)
            for ix in product((0,1),repeat=3):
                high.append([prod((x-z-y if t else 1)
                             for x,z,t in zip(a,w,ix)) if sum(ix)>1 else 0
                             for a in product((0,1),repeat=3)])
    check(rank(actual,p)<=rank(high,p))
    kill(rank(actual,p)==0)


for p in (3,5,7,17,127):
    transports(p,[0])
    transports(p,[1])
    transports(p,[1,1])
    kill(decode([section(1)]*3,[1]*3)==decode([section(1)]*3,[0]*3))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
