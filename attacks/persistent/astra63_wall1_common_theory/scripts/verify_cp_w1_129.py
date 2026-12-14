"""Integer polynomial sections of flat jets in nonmaximal power orders."""

from math import comb
from fractions import Fraction as F
from sympy import Matrix, Poly, symbols
from random import Random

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


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        for j,z in enumerate(b):
            c[i+j] += t*z
    return c


def power(a,k):
    b = [1]
    for _ in range(k):
        b = mul(b,a)
    return b


def rem(a,m):
    c = list(a)
    d = len(m)-1
    for i in range(len(c)-1,d-1,-1):
        for j in range(d):
            c[i-d+j] -= c[i]*m[j]
    return (c+[0]*d)[:d]


def shifted(a,n,D):
    # D^n a(X-1/D), in increasing order.
    return [sum(a[j]*comb(j,i)*(-1)**(j-i)*D**(n-j+i)
                for j in range(i,len(a))) for i in range(len(a))]


def eval_jet(u,v,D,r,m):
    # D^(2r) (u(t+1/D)-v(t)/D), reduced modulo m^s.
    a = [D**(2*r-i)*b for i,b in enumerate(u)]
    out = [sum(a[j]*comb(j,i) for j in range(i,len(u)))*D**i
           for i in range(len(u))]
    for i,c in enumerate(v):
        out[i] -= c*D**(2*r-1)
    return rem(out,m)


X = symbols("X")
rng = Random(129)
trials = nonmax = full = 0
for m,eta in [([-5,0,1],[F(1,2),F(1,2)]),
              ([-16,0,0,1],[0,F(1,2),0]),
              ([-32,0,0,0,1],[0,F(1,2),0,0]),
              ([-2,0,0,0,0,1],[0,1,0,0,0]),
              ([1,-1,0,0,0,0,1],[0,1,0,0,0,0])]:
    d = len(m)-1
    pol = Poly(sum(v*X**j for j,v in enumerate(m)),X)
    check(pol.is_irreducible)
    for s in range(2,5):
        r = d*s
        mat = []
        for i in range(s):
            cols = []
            for j in range(r):
                cols.append(rem([0]*max(0,j-i)+[comb(j,i)],m))
            mat.extend(zip(*cols))
        A = Matrix(mat)
        D = abs(int(pol.discriminant()))**(s*s)
        check(abs(int(A.det()))**2*abs(int(pol.discriminant()))**s == D)
        dual = A.inv()
        G = power(m,s)
        g = shifted(G,r,D)
        mod = D**r
        inv = pow(g[0],-1,mod)
        I = [inv]
        for j in range(1,r):
            I.append(-inv*sum(g[h]*I[j-h] for h in range(1,j+1))%mod)
            check(I[-1]%D**j == 0)
        check(all((v-int(i==0))%mod == 0 for i,v in enumerate(mul(g,I))))
        def lift(y):
            a = list(D*dual*Matrix(y+[0]*(r-d)))
            check(all(t.is_Integer for t in a))
            a = list(map(int,a))
            Q = shifted(a,r-1,D)
            check(all(t%D**i == 0 for i,t in enumerate(Q)))
            B = mul(I,Q)[:r]
            J = mul(g,B)
            H = [t-u for t,u in zip(Q+[0]*r,J)]
            check(all(t%mod == 0 for t in H))
            H = [t//mod for t in H]
            check(not any(eval_jet(H,a,D,r,G)))
            return H
        E = lift(eta)
        for j in range(6):
            u = [rng.randrange(-100,101) for _ in range(d)]
            v = lift(u)
            if j%2:
                p = 2
                bad = D%p == 0
            else:
                p = 101
                bad = False
            w = lift([t+p**s*b for t,b in zip(u,eta)])
            check([z-t for z,t in zip(w,v)] == [p**s*b for b in E])
            check(all((z-t)%p**s == 0 for z,t in zip(w,v)))
            if bad:
                full += 1
            trials += 1
        # At the unshifted generator no integral polynomial can realize
        # a nonintegral coordinate vector in the power basis.
        if any(F(t).denominator != 1 for t in eta):
            kill(all(F(t).denominator == 1 for t in eta))
            nonmax += 1
        kill(all(v%mod == 0 for v in mul(g,[inv])[1:]))
        kill(g[0]%D == 0)
check(nonmax>0 and full>0)
print("sections",trials,"index obstructions",nonmax,"bad-denominator congruences",full)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
