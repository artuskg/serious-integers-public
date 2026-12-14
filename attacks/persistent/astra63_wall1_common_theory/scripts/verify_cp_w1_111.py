"""Optimization of the abscissa count and actual diffuse rational invariants."""
from math import log, sqrt, ceil, comb
from random import Random
from sympy import primerange, symbols, cancel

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


def test(d, A, star, finite):
    B = sum(w for w,m in finite)
    H = A+B
    Y = max([0]+[w for w,m in finite])
    W = sum(w/(m*m) for w,m in finite)
    R = sum(w/m for w,m in finite)
    Z = star+W+Y
    L = H+max(0,-log(Z))
    U = L/Z
    n = 1+ceil(2**18*U)
    check(1/d*(1-1e-12) <= Z <= 2*H*(1+1e-12))
    check(n <= 2**19*U and n > 1)
    check(log(n)+14+H/6 < 30*L)
    check((log(n)+14+H/6)/(n-1) < Z/2048)
    check(R*R <= W*B*(1+1e-11))
    if B > 0:
        check(H/Z <= d+(B/R)**2+1e-10)
    sigma = H/sqrt(d)
    ell = log(2+sigma)
    if A >= H/2:
        check(Z**3 >= H**3/(8*d**3)*(1-1e-10))
    if B >= H/2:
        check(Z**3 >= H*ell**2/(256*d*d))
        check(W*Y**2 >= B*log(2)**2/(d*d)*(1-1e-10))
    check(Z**3/(L*L) >= min(H/(d**3),ell**2/(H*d*d))*(H/(H+log(d)))**2/256)
    check(U <= 8*(1+log(d)/H)*max(d,(d*H/ell)**(2/3)))
    return H,Z


rng = Random(111)
primes = list(primerange(2, 200000))
nprof = 0
for d in (1,2,3,5,8,101,1009,10007,1000003):
    for k in range(600):
        A = 1+10**rng.uniform(-10,22)
        star = rng.uniform(A/d,A) if k%5 else A/d
        vec = []
        for p in primes[:rng.randrange(35)]:
            f = rng.randrange(1,d+1)
            m = rng.choice((1,2,3,11,10**rng.randrange(1,24)))
            vec += [(m*f*log(p)/d,m)]*rng.randint(1,min(9,d//f))
        test(d,A,star,vec)
        nprof += 1
for d in (2,17,109,2593,13001):
    for m in (1,2,ceil(sqrt(d)),d,d**2):
        test(d,1,1/d,[(m*log(2)/d,m)]*d)
        nprof += 1
print("profiles",nprof)

# Ceil(sqrt(n)*log n/log p) by exact comparisons for square n.
for t in (4,5,8,12,20,32,61,100):
    n = t*t
    check(primes[n-1] <= n*n)
    check((2*n+3)*log(n) < n*n*log(2))
    if n <= 144:
        check(2**(n*n) <= (n*n+1)*comb(n*n,n*n//2) <= (n*n+1)*(n*n)**(len(list(primerange(n*n+1)))))
    vec = []
    for p in primes[:n]:
        m = max(1,ceil(t*log(n)/log(p)))
        target = n**t
        while p**m < target:
            m += 1
        while p**(m-1) >= target:
            m -= 1
        check(p**(m-1) < target <= p**m)
        vec.append((m*log(p),m))
    H,Z = test(1,1,1,vec)
    check(Z**3 <= 343*H*log(H)**2)
    check(Z/H <= 7/n)
    if n >= 100:
        kill(Z >= H/10)
    if n == 10000:
        kill(Z**3 >= H*log(H)**3*100)
print("diffuse rational examples",8)
x = symbols("x")
a,b = 3*x/(1728-x),2*x/(1728-x)
check(cancel(1728*4*a**3/(4*a**3+27*b**2)-x) == 0)
kill(cancel(1728*4*a**3/(4*a**3+27*(b/2)**2)-x) == 0)
kill(48*2**35*2**19 >= 2**60)
kill(30/2**15 < 1/2048)

print(f"PASS {checks} exact or numerical checks, {kills} adversarial mutations killed")
