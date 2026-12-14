"""Common and individual prices with incomplete output labels and decoded stacks."""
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


tuples=0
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
    r=u+s
    Cplus=Cm*(r+s)/W
    N=ceil(8*s*s*r*W/a)
    logv=1+(s+r)*ceil(2*s*W/a).bit_length()+s*r*N.bit_length()
    check(Cplus<Cm and Cplus>=1)
    R=ceil(max(N,10**6,24*s,U,2**(s+4)*W,1/lam,kappa,1/a,Cm,logv,4096*C,1/zeta))
    gamma=beta*lam/2
    B=ceil(max(10**10*Cplus*(1/zeta+logv)/gamma,10**5*s*W*R.bit_length()))
    check(R>=Cm and R>=logv)
    check(beta*lam*B>=8)
    check(B>=2*W*4096*s*R.bit_length())
    e=gamma/6000000
    check(101*gamma/1000000<gamma/100)
    width=2*Cplus+4
    lc=1+4*width*(20+zeta/2)/(zeta/2)
    check(lc+width+width*logv+3*width<85*e*B)
    check(width<=5*Cplus)
    kill(lc+width+width*logv<85*e)
    check(F(3,4)*beta*lam*B>=gamma*B+2)
    check(F(1,4)*beta*kappa-1000>=gamma+F(2,B))
    check(logv<=U*ceil(3*s/a).bit_length())
    check(Cplus*W==Cm*(s+r))
    check(B*(r+s)<=B*W)
    kill(Cplus*W>=Cm*W)
    tuples+=1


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



# Four complete occurrences but only two revealed symbols.
def section(c,t,z,y):
    return 1,c+y+t*z,z


def drop(V,w):
    a,h,z=V
    c,t=w
    return a,h-c*a-t*z


def decode(V,w):
    (a,x),(b,y),(c,z)=[drop(g,u) for g,u in zip(V,w)]
    return a*b*c-x*y*c-y*z*a-z*x*b+2*x*y*z


def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))


def data(p):
    out=[(3,1),(3,1),(7,2),(7,2)]
    hidden=[0,1,0,2]
    inputs=[section(0,1,2,0),section(1,0,1,0),section(3,2,1,0),section(2,3,2,0)]
    low=0
    rows=[]
    full=[]
    for y in (0,1):
        for i in range(4):
            c,t=out[i]
            check(drop(section(c,t,hidden[i],y),out[i])==(1,y))
        kill(section(*out[0],hidden[0],y)==section(*out[1],hidden[1],y))
        kill(drop(section(*out[1],hidden[1],y),(3,0))==(1,y))
        for io in product(range(4),repeat=3):
            w=[out[i] for i in io]
            G=[section(*out[i],hidden[i],y) for i in io]
            res=[]
            high=[]
            for ii in product(range(4),repeat=3):
                V=[inputs[i] for i in ii]
                D=[diff(a,b) for a,b in zip(V,G)]
                for j in range(3):
                    one=G[:]
                    one[j]=D[j]
                    check(decode(one,w)==0)
                    low+=1
                e=decode(V,w)-(1-y)
                # Tensor product of 1+u_i on the three channels.
                R=prod((2 if i==j else 1) for i,j in zip(ii,io))
                high_value=decode(D,w)
                for j in range(3):
                    pair=D[:]
                    pair[j]=G[j]
                    high_value+=decode(pair,w)
                check(e==high_value)
                res.append(R*e%p)
                high.append(R*high_value%p)
            rows.append(res)
            full.append(high)
    check(rank(rows,p)==rank(full,p))
    kill(rank(rows,p)==0)
    return low


print("profiles and low terms",tuples,sum(data(p) for p in (7,11,17)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
