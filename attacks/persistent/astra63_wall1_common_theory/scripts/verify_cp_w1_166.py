"""Exact low and high splitting in a two-slot model, with positive Witt slots."""
from math import comb
from random import Random
from sympy.polys.rings import ring
from sympy.polys.domains import GF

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


rng = Random(166)
models = labels = dropped = 0
for p in (3,5,7):
    R, th,e,a,b,c,h,j,z,Z,y,Y,v,w = ring('th,e,a,b,c,h,j,z,Z,y,Y,v,w', GF(p))
    A, u = ring('u', GF(p))

    def jet(f, n):
        return A.from_dict({m:t for m,t in f.items() if m[0] < n})

    def values(polys, point):
        images = []
        for i, x in enumerate(point):
            if i in (1,8,10):
                x0 = point[i-1]
                inc = images[-1]-x0
                images.append(x-sum((comb(p,k)//p)*x0**(p-k)*inc**k for k in range(1,p)))
            else:
                images.append(x+rng.randrange(1,p)*u)
        powers = [{} for _ in point]
        def ev(f):
            out = A.zero
            for m,t in f.items():
                term = A.one*t
                for i,n in enumerate(m):
                    if n:
                        if n not in powers[i]:
                            powers[i][n] = jet(images[i]**n,p+1)
                        term = jet(term*powers[i][n],p+1)
                out += term
            return out
        return [ev(f) for f in polys]

    x0 = th*z
    x1 = th**p*Z+e*z**p
    f2 = x1-Y
    r2 = x1+Y
    f1 = (x0-y)**p-r2*f2
    q = [(a+th)**(2*p),b**(2*p),c**(2*p)]
    d = q[0]*q[1]*q[2]
    for m in (2,3,4):
        t = th**(p*m)
        U = h**p*th**((m-2)*p)+t*j**p
        ts = [d*U,d*U*r2]
        short = [R.from_dict({l:x for l,x in g.items() if l[0] < p*m}) for g in ts]
        long = [(g-r).exquo(t) for g,r in zip(ts,short)]
        for g,r,l in zip(ts,short,long):
            check(g == r+t*l)
            check(all(mon[0] < m*p for mon in r))
            check(all(mon[0] >= m*p for mon in t*l))
            kill(g == r)
        kill(short[0].rem(q[0]) == 0)
        low0 = d*v**p-short[0]*f1-short[1]*f2
        low = [d*v**p-F*(short[0]*f1+short[1]*f2) for F in q]
        high = [t*(d*w**p+F*(long[0]*f1+long[1]*f2)) for F in q+[R.one]]
        for i in range(3):
            check(low[i].rem(q[i]) == 0)
            check(high[i].rem(t*q[i]) == 0)
        check(high[3].rem(t) == 0)
        kill(low0.rem(q[0]) == 0)
        models += 1
        for run in range(32):
            L = [rng.randrange(1,p) for _ in R.gens]
            L[2] = (rng.choice((-1,1))-L[0]) % p
            L[3] = rng.choice((-1,1)) % p
            L[4] = rng.choice((-1,1)) % p
            if run < 8:
                L[9] = L[0]*L[7] % p
                L[10] = (L[0]**p*L[8]+L[1]*L[7]**p) % p
            L[11] = ((L[5]*L[0]**(m-2)+L[0]**m*L[6])*(L[0]*L[7]-L[9])+L[0]**m*L[12]) % p
            out = values(low+high+[t*d*w**p],L)
            check(all(jet(g,p) == jet(out[0],p) for g in out[:7]))
            if run < 8:
                check(out[0].get((0,),0) != 0)
            if out[0] != out[3]:
                kill(out[0] == out[3])
            if jet(out[0],p) != jet(out[-1],p):
                kill(jet(out[0],p) == jet(out[-1],p))
                dropped += 1
            labels += 1
check(dropped > 100)
print("models, labels, dropped-term failures",models,labels,dropped)

for D in range(2,80):
    for s in (2,3,25,100):
        for B in (1,D,5*D**2):
            M = 100*(D+s+B+1)**2
            k = 1000*M
            check(k*M+M < k*(M+1)-k//3)
            check((s-1)*(2*D+s)+B+D+s+1 <= M)
            check(2*k*B+k*(M+1)+2+2*k*(D+s) < 2*k*M)
            check(2*k*B+k*(2*D+1)+2+k*M < 2*k*M)
            kill(k*(M+1) < k*(M+1)-k//3)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
