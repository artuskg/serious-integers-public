"""Common colour grid with a quadratic reciprocal, jets and paired Hermite shifts."""
from math import comb
from itertools import product
from random import Random
import numpy as np
from sympy import Poly, symbols, expand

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


X,Y=symbols("X Y")
rng=Random(176)


def poly(u,v,s):
    P=sum(2*comb(s,j)*X**(s-j)*2**(j//2) for j in range(0,s+1,2))
    Q=sum(2*comb(s,j)*X**(s-j)*2**((j+1)//2) for j in range(1,s+1,2))
    return Poly(expand((u*P+v*Q)*Y*sum((1-P*Y)**h for h in range(s))),X,Y).terms()


def jet(f,t,s,M):
    A,B=t
    return {(i,j):sum(int(c)*comb(u,i)*comb(v,j)*pow(A,u-i,M)*pow(B,v-j,M)
                      for (u,v),c in f if u>=i and v>=j)%M
            for i in range(s) for j in range(s-i)}


def move(row,z,s,M):
    return {(i,j):sum(c*comb(u,i)*comb(v,j)*pow(z[0],u-i,M)*pow(z[1],v-j,M)
                      for (u,v),c in row.items() if u>=i and v>=j)%M
            for i in range(s) for j in range(s-i)}


def root(p,s):
    a=next(i for i in range(p) if i*i%p==2)
    for k in range(1,s):
        a+=p**k*((2-a*a)//p**k*pow(2*a,-1,p)%p)
    return a


def offset(x,y):
    return (x[0]-y[0],x[1]-y[1])


def coloured(f,c,t,s,M):
    vals=[jet(f,offset(t,x),s,M) for x in grid]
    return {k:sum(w*z[k] for w,z in zip(c,vals))%M for k in vals[0]}


trials=0
grid=list(product(range(3),range(2)))
for s in [2,3,4]:
    f=poly(4,-3,s)
    for p in (7,17,23,31):
        a=root(p,s)
        M=p**s
        b=pow(2*a,-s,M)
        y=(4-3*a)%M
        check(a*a%M==2)
        check(jet(f,(a,b),s,M)=={ij:y if ij==(0,0) else 0 for ij in jet(f,(a,b),s,M)})
        g=poly(4+2*M,-3-M,s)
        for i,x in enumerate(grid):
            c=[rng.randint(1,5) for _ in grid]
            check(coloured(f,c,x,s,M)==coloured(g,c,x,s,M))
            u=(a+x[0],b+x[1])
            h=coloured(f,c,u,s,M)
            c[i]-=1
            z=coloured(f,c,u,s,M)
            z[0,0]=(z[0,0]+y)%M
            check(h==z)
            for m in range(1,s):
                shift=(p**m,-2*p**m)
                t=(x[0]+shift[0],x[1]+shift[1])
                lhs=jet(f,t,s,M)
                rhs=move(jet(f,x,s,M),shift,s,M)
                check(all((lhs[i,j]-rhs[i,j])%p**min(s,m*(s-i-j))==0 for i,j in lhs))
            if y:
                kill(jet(f,(a,0),s,M)[0,0]==y)
            trials+=1
print("grid transports",trials)
# Label-independent matrix sandwich modulo composite prime powers.
def inverse(a,p,M):
    n=len(a)
    z=np.hstack((a,np.eye(n,dtype=np.int64)))%M
    for j in range(n):
        i=next(i for i in range(j,n) if z[i,j]%p)
        z[[j,i]]=z[[i,j]]
        z[j]=z[j]*pow(int(z[j,j]),-1,M)%M
        c=z[:,j].copy()
        c[j]=0
        z=(z-c[:,None]*z[j])%M
    return z[:,n:]


def interp(m,v,t,p,M):
    def samples(x):
        return np.array([[comb(k,h)*pow(i+x,k-h,M)%M if k>=h else 0 for k in range(m*v)]
                        for i in range(m) for h in range(v)],dtype=np.int64)
    return samples(t).dot(inverse(samples(0),p,M))%M


for p in [7,17,23,31]:
    for s in [2,3]:
        M=p**s
        a=root(p,s)
        b=pow(2*a,-s,M)
        for v in [1,2]:
            def block(sign):
                return np.kron(interp(3,v,sign*a,p,M),interp(2,v,sign*b,p,M))%M
            U,V=block(1),block(-1)
            check(np.array_equal(U.dot(V)%M,np.eye(len(U))))
            C=2
            groups=list(product(range(C),repeat=len(grid)))
            perm=[]
            for c in groups:
                for i in range(len(U)):
                    digit=(i//(2*v*v))*2+(i//v)%2
                    z=list(c)
                    z[digit]=(z[digit]-1)%C
                    perm.append(groups.index(tuple(z))*len(U)+i)
            check(sorted(perm)==list(range(len(perm))))
            data=np.array([[rng.randrange(M) for j in range(len(U))] for i in groups],dtype=np.int64)
            def act(x):
                z=(x.dot(U.T)%M).reshape(-1)[perm].reshape(x.shape)
                return z.dot(V.T)%M
            check(np.array_equal(act(act(data)),data))
            kill(np.array_equal(act(data),data))
            kill(np.array_equal(U,np.kron(interp(3,v,a,p,M),np.eye(2*v))))
for r,s in product((1,2,3,8,20),(2,3,10)):
    for d in (1,2,17,2**60,2**123):
        # The exponent in the grid size is r rather than r+1.
        n=max(2,1<<((d-1).bit_length()+r-1)//r)
        x=2**16
        m=(n*x)**r*x
        H=n*x**10
        check(n**r>=d)
        check(m*x**2<=H**r)
        if r>1 and n>=x:
            kill(n**r<n)
        check(2*s*s*r>=s)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
