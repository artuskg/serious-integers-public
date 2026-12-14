"""Exact finite algebra at the single-height endpoint. No asymptotic estimate is tested."""
from functools import lru_cache
from math import gcd, prod

Q=1762
N=Q*Q


def check(ok,label):
    if not ok:
        raise AssertionError(label)


@lru_cache(None)
def divisors(n):
    return [j for j in range(1,n+1) if n%j==0]


def primes(n):
    return [p for p in divisors(n) if len(divisors(p))==2]


def units(m):
    return [r for r in range(m) if gcd(r,m)==1]


def mu(n):
    ps=primes(n)
    return (-1)**len(ps) if prod(ps)==n else 0


@lru_cache(None)
def cyclo(m):
    a=[-1]+[0]*(m-1)+[1]
    for d in divisors(m)[:-1]:
        f=cyclo(d)
        b=[0]*(len(a)-len(f)+1)
        for i in reversed(range(len(b))):
            z=b[i]=a[i+len(f)-1]
            for j,c in enumerate(f):
                a[i+j]-=z*c
        check(not any(a),'nonexact polynomial division')
        a=b
    return tuple(a)


def vanishes(m,a):
    f=cyclo(m)
    a=a[:]
    for i in reversed(range(m-len(f)+1)):
        z=a[i+len(f)-1]
        for j,c in enumerate(f):
            a[i+j]-=z*c
    return not any(a)


# Integer Hecke model. Bad multiples vanish. The good determinant is one.
@lru_cache(None)
def coeff(n):
    if gcd(n,Q)>1:
        return 0
    if n==1:
        return 1
    p=next(k for k in range(2,n+1) if n%k==0)
    return (p%5-2)*coeff(n//p)-(coeff(n//(p*p)) if n%(p*p)==0 else 0)


J=35
left=[coeff(i)*((3*i*i+2*i+7)%19-9) for i in range(J+1)]
right=[coeff(i)*((5*i*i+i+4)%23-11) for i in range(J+1)]


def wave(m,r,a,step=1):
    z=[0]*m
    for i in range(step,J+1,step):
        z[r*i%m]+=a[i]
        z[-r*i%m]+=a[i]
    return z


def add(z,x,c=1):
    for i,t in enumerate(x):
        z[i]+=c*t


def raw(m,fault):
    U=units(m)
    b={r:-pow(N*r,-1,m)%m for r in U}
    A={r:wave(m,r,left) for r in U}
    B={r:wave(m,b[r],right) for r in U}
    Y={r:[0]*m for r in U}
    for d in divisors(m):
        c=mu(m//d)*len(units(d))
        if fault=='induced' and d<m:
            continue
        for r in U:
            for s in U:
                if (r-s)%d==0:
                    add(Y[r],B[s],c)
    for p in primes(m):
        d=m//p
        for r in units(d):
            fiber=[s for s in U if s%d==r]
            keep=[0]*m
            for s in fiber:
                add(keep,Y[s])
            check(vanishes(m,keep),'primitive fiber')
            # Inversion maps a fiber onto the inverse fiber. Its omitted point
            # must be taken in the target coordinate, even at a composite m.
            for bank,t,coeffs in [(A,r,left),(B,b[fiber[0]]%d,right)]:
                diff=[0]*m
                for s in fiber:
                    add(diff,bank[s])
                add(diff,wave(m,t,coeffs,p),-p)
                if d%p and fault!='missing lift':
                    miss=next(i for i in range(t,m,d) if i%p==0)
                    add(diff,wave(m,miss,coeffs))
                check(vanishes(m,diff),'unit lift')
    z=[0]*m
    for r in U:
        for i,h in enumerate(A[r]):
            if h:
                for j,k in enumerate(Y[r]):
                    z[(i+j)%m]+=h*k
    return z


def modes(m,a,t,sig,fault):
    # Return the polynomial for m W_m, with its local corrections.
    z=[(0,1)]
    for p in primes(m):
        v=max(d for d in divisors(m) if all(q==p for q in primes(d)))
        M=m//v
        phase=sig*t*t*pow(a*N*(1 if fault=='CRT' else M),-1,v)*M
        nxt=[((k+phase)%m,h*(v-v//p)) for k,h in z]
        if v==p and fault!='center':
            nxt+=z
        z=nxt
    return z


def full(m,fault):
    U=units(m)
    z=[0]*m
    masked=False
    for t in range(1,J+1):
        if gcd(t,m*Q)>1 or (fault=='unshifted' and t!=1):
            continue
        C=[0]*m
        for u in range(1,J//t+1):
            h=(3*(t*u)**2+2*t*u+7)%19-9
            for v in range(1,J//t+1):
                if fault=='coprime' and gcd(u,v)!=1:
                    continue
                k=(5*(t*v)**2+t*v+4)%23-11
                C[u*v%m]+=coeff(u*v)*h*k
        for sig in (-1,1):
            if fault=='one sign' and sig<0:
                continue
            table=[modes(m,a,t,sig,fault) for a in U]
            for n,c in enumerate(C):
                if not c:
                    continue
                w=[0]*m
                for a,row in zip(U,table):
                    for b,h in row:
                        w[(b+a*n)%m]+=h
                if gcd(n,m)>1 and fault is None:
                    check(vanishes(m,w),'full numerator cancellation')
                    single=[0]*m
                    for b,h in table[0]:
                        single[(b+U[0]*n)%m]+=h
                    masked |= not vanishes(m,single)
                add(z,w,2*c)
    if m==15 and fault is None:
        check(masked,'masked nonunit witness')
    return z


def descent(fault):
    r=3*5*7
    for c in range(1,9):
        for d in range(1,39):
            if gcd(N*c,d)!=1:
                continue
            a=pow(d,-1,N*c)
            b=(a*d-1)//(N*c)
            j=next(j for j in range(r) if gcd(d+j*N*c,r)==1)
            if fault=='upper translation':
                j=0
            D=d+j*N*c
            check(gcd(D,r)==1,'translated unit')
            k=-c*pow(D,-1,r)%r
            if fault=='lower direction':
                k=-k
            C=N*(c+k*D)
            B=b+j*a
            check(C%(N*r)==0 and (a+N*k*B)*D-B*C==1,'level descent')


def run(fault=None):
    descent(fault)
    for m in (9,15,25,35,45):
        a=raw(m,fault)
        b=full(m,fault)
        check(not vanishes(m,a),'zero cross')
        add(a,b,-1)
        check(vanishes(m,a),'primitive dual')


if __name__=='__main__':
    run()
    for fault,reason in [('missing lift','unit lift'),('induced','primitive fiber'),
                         ('center','primitive dual'),('CRT','primitive dual'),
                         ('unshifted','primitive dual'),('coprime','primitive dual'),
                         ('one sign','primitive dual'),('upper translation','translated unit'),
                         ('lower direction','level descent')]:
        try:
            run(fault)
        except AssertionError as exc:
            if exc.args!=(reason,):
                raise
            print('Rejected',fault,'at',reason)
        else:
            raise RuntimeError(('undetected',fault))
    print('PASS CP-W2-182 primitive fiber and full-denominator comparison')
