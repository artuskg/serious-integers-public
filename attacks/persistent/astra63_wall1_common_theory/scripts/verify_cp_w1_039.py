"""Integral determinant subspaces, exact Hasse masks and price bounds."""
from itertools import combinations, product
from math import comb, factorial, isqrt
from fractions import Fraction as F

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


def add(dst,key,n):
    dst[key] = dst.get(key,0)+n
    if not dst[key]:
        del dst[key]


def marked(word):
    stack, pairs = [], []
    for i,b in enumerate(word):
        if b:
            stack.append(i)
        elif stack:
            pairs.append((stack.pop(),i))
    out = {frozenset(stack):1}
    for i,j in pairs:
        out = {s|{x}:v*c for s,v in out.items() for x,c in ((i,1),(j,-1))}
    return len(pairs),out


def hasse(tensor, r):
    out = {}
    for s,v in tensor.items():
        if r <= len(s):
            for u in combinations(s,len(s)-r):
                add(out,frozenset(u),v)
    return out


def moment(tensor, t):
    return sum(a for s,a in tensor.items() if set(t)<=s)


def norm(t):
    return sum(map(abs,t.values()))


for m in range(2,11):
    counts = {}
    for word in product((0,1),repeat=m):
        j = sum(word)
        k, h = marked(word)
        counts[k,j] = counts.get((k,j),0)+1
        check(max(tuple(int(i in s) for i in range(m)) for s in h)==word)
        check(norm(h)==2**k)
        for a in range(k):
            for t in combinations(range(m),a):
                check(moment(h,t)==0)
        layers = [hasse(h,r) for r in range(m+1)]
        check(all(not b for b in layers[m-2*k+1:]))
        check(sum(map(norm,layers)) <= norm(h)*sum(comb(m,l) for l in range(m-2*k+1)))
        if j == m-k:
            kill(not layers[m-2*k])
        for r,b in enumerate(layers):
            if b and k:
                for t in combinations(range(m),k-1):
                    check(moment(b,t)==0)
    for k in range(1+m//2):
        for j in range(m+1):
            value = sum(counts.get((w,j),0) for w in range(k,1+m//2))
            expected = (comb(m,j)-(comb(m,k-1) if k else 0)) if k<=j<=m-k else 0
            check(value==expected)


def coefficient(l,p):
    # Direct finite difference in powers, before division and reduction.
    d = sum((-1)**(p-i)*comb(p,i)*i**l for i in range(p+1))
    a = p**l-d
    check(a%p == 0)
    return a//p


for p in (2,3,5,7,11,13,17,19,23,29,31,43,59,97):
    for l in range(1,226):
        a = coefficient(l,p)
        check(a%p==int((l-1)%(p-1)==0))
        if l==p:
            kill(a%p==0)
        if l>p and (l-1)%(p-1)==0:
            kill(a%p==int(l==1))
    check(coefficient(1,p)==1)
    kill((p**p)%p==1)


def params(n):
    a = ((n+1)**2+7)//8
    m = 2*a
    b = m.bit_length()
    h = max(1,min(isqrt(a)//2,(4*n+28)//(6*b)))
    return a,m,b,h


for n in list(range(301))+[2**j for j in range(9,90)]:
    a,m,b,h = params(n)
    check(1<=h<=a and 6*h*b<=4*n+28)
    check(4*m >= (n+1)**2)
    check(F(h+1)**2 >= F(a,4*b*b))
    if n>300:
        continue
    c = sum(comb(m,l) for l in range(2*h+1))
    check(c**3 <= 2**(4*n+28))
    check(1+3*c**9 < 2**(12*n+90))
    mid = comb(m,a)
    check(4*a*mid**2>=2**(2*m))
    rank = num = 0
    base = mid
    for i in range(h+1):
        check(2*base>=mid)
        nxt = base*(a-i)//(a+i+1)
        rank += (2*i+1)*(base-nxt)
        num += (i*(i+1)*(2*i+1)//3)*(base-nxt)
        base = nxt
    check(rank*96*b**3>=2**m)
    check(num*4*m<=rank*m*m)
    check(num*(n+1)**2<=rank*m*m)
    if n==73:
        check((m,a-h,h,(c**3).bit_length(),rank*10**6//2**m)==(1370,681,4,205,5076))
    if a>h:
        kill(rank==2**m)
check(comb(32,5)==2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
