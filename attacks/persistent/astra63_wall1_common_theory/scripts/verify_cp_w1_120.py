"""Weighted diagonal orders, Kronecker determinants and radial cost."""
from fractions import Fraction as Q
from math import comb, factorial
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


def mul(x, y, prime):
    z = [0]*(len(x)+len(y)-1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            z[i+j] += u*v
    return [n % prime for n in z]


def powers(x, n, prime):
    out = [[1]]
    for _ in range(n):
        out.append(mul(out[-1], x, prime))
    return out


def sub(f, A, B, p):
    return [sum(u*z for u, z in zip(f, t)) % p
            for t in zip(*(mul(A[i], B[len(f)-1-i], p)
                            for i in range(len(f))))]


def digitrows(f, g, k, p):
    d = len(f)-1
    rows = [[1]]
    a, b = [0, 1], [1, 0]
    for _ in range(k):
        A, B = powers(a, d, p), powers(b, d, p)
        block = [mul(A[i], B[d-1-i], p) for i in range(d)]
        rows = [mul(u, v, p) for v in block for u in rows]
        a, b = sub(f, A, B, p), sub(g, A, B, p)
    return rows


def det(rows, p):
    a = [row[:] for row in rows]
    n = len(a)
    ans = 1
    for j in range(n):
        k = next((l for l in range(j, n) if a[l][j] % p), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            ans = -ans
        ans = ans*a[j][j] % p
        inv = pow(a[j][j], -1, p)
        for i in range(j+1, n):
            c = a[i][j]*inv % p
            for l in range(j+1, n):
                a[i][l] = (a[i][l]-c*a[j][l]) % p
    return ans


def syl(f, g, p):
    n = len(f)-1
    return det([[0]*j+h+[0]*(n-1-j) for h in (f, g) for j in range(n)], p)



def diag(M):
    e = M-1
    for i in range(M):
        for j in range(M):
            h = min(i,e-j)
            row = [0]*(M*M)
            for a in range(h+1):
                row[(i-a)*M+j+a] = (-1)**a*comb(h,a)
            yield h,row


def bareiss(rows):
    z = [row[:] for row in rows]
    d = 1
    s = 1
    n = len(z)
    for j in range(n-1):
        i = next((i for i in range(j,n) if z[i][j]),None)
        if i is None:
            return 0
        if i != j:
            z[i],z[j] = z[j],z[i]
            s *= -1
        for i in range(j+1,n):
            for l in range(j+1,n):
                z[i][l] = (z[i][l]*z[j][j]-z[i][j]*z[j][l])//d
            z[i][j] = 0
        d = z[j][j]
    return s*z[-1][-1]


def vp(x,p):
    if not x:
        return 10**8
    i = 0
    while x%p == 0:
        x //= p
        i += 1
    return i


rng = Random(120)
sharp = total = partial = 0
for M in range(2,17):
    n = M*M
    a = list(diag(M))
    weights = [h for h,row in a]
    for i,(h,row) in enumerate(a):
        check(row[i] == 1 and sum(abs(z) for z in row[i+1:]) == 0)
        x,v,y,w = [rng.randrange(-9,10) for _ in range(4)]
        u,j = divmod(i,M)
        check(sum(c*x**b*v**(M-1-b)*y**s*w**(M-1-s)
                  for k,c in enumerate(row) if c for b,s in [divmod(k,M)])
              == (x*w-y*v)**h*x**(u-h)*v**(M-1-u)*y**j*w**(M-1-j-h))
    check(sum(weights)*6 == M*(M-1)*(2*M-1))
    check(sum(weights)*8 >= M*n)
    for k in range(1,M):
        check(weights.count(k) == 2*(M-k)-1)
        check(sum(h >= k for h in weights) == (M-k)**2)
    if M > 7:
        continue
    for p in (3,5,101,1009):
        for it in range(7):
            pairs = []
            for i in range(n):
                x = rng.randrange(1,10000)
                ell = 1 if it == 0 else rng.randrange(0,4)
                y = x+p**ell*rng.randrange(1,p)
                pairs.append((x,y,ell))
            rows = [[x**i*y**j for i in range(M) for j in range(M)]
                    for x,y,l in pairs]
            depths = sorted(l for x,y,l in pairs)
            h = sum(sum(depths[:(M-u)**2]) for u in range(1,M))
            check(h == sum(a*b for a,b in zip(depths,sorted(weights,reverse=True))))
            got = vp(bareiss(rows),p)
            check(got >= h)
            total += 1
            if got == h:
                sharp += 1
                kill(got >= h+1)
            if got < sum(weights) and any(depths):
                kill(got >= sum(weights))
                partial += 1
print("evaluations",total,"sharp",sharp,"incomplete support controls",partial)
check(sharp > 0 and partial > 0)
tensor = 0
for p in (1009,10007):
    for k in (1,2):
        M = 4**k
        e = M*((M-1)//3-k)//8
        check(24*e == M*(M-1-3*k))
        for _ in range(2):
            f,g,h,i = [[rng.randrange(p) for _ in range(5)] for j in range(4)]
            u,v = digitrows(f,g,k,p),digitrows(h,i,k,p)
            a = [[b*c%p for b in row for c in col] for row in u for col in v]
            value = det(a,p)
            check(value == pow(syl(f,g,p)*syl(h,i,p),M*e,p))
            if k == 2:
                kill(value == pow(syl(f,g,p)*syl(h,i,p),e,p))
            tensor += 1
print("tensor basis determinants",tensor)
check(sum(Q(7,10)**i/factorial(i) for i in range(6)) > 2)
check(4*Q(7,10)+2*(19*Q(7,10)+2) < 36)
check(3*Q(1,4)-Q(2,8) == Q(1,2))
kill(3*Q(1,4)+Q(2,8) <= Q(1,2))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
