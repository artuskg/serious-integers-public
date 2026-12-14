"""One distinguished slot, cyclic contraction and elementary invariant-lift costs."""
from itertools import combinations, product
from math import comb, gcd, lcm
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


def put(v,s,c):
    v[s] = v.get(s,0)+c
    if not v[s]:
        del v[s]


def mix(*terms):
    out = {}
    for scale,v in terms:
        for s,c in v.items():
            put(out,s,c*scale)
    return out


def norm(v):
    return sum(abs(c) for c in v.values())


def pair(order,k):
    out = {}
    for bits in product((0,1),repeat=k):
        s = frozenset(order[2*i+b] for i,b in enumerate(bits))
        put(out,s,(-1)**sum(bits))
    return out


def up(v,m,i):
    out = {}
    for s,c in v.items():
        for w in combinations(set(range(m))-s,i):
            put(out,s|frozenset(w),c)
    return out


def low(v,i):
    out = {}
    for s,c in v.items():
        for w in combinations(s,i):
            put(out,frozenset(w),c)
    return out


def mark(v,i):
    return {s|{i}:c for s,c in v.items()}


def split(g,m):
    return ({s:c for s,c in g.items() if m-1 not in s},
            {s-{m-1}:c for s,c in g.items() if m-1 in s})


def contract(v,k):
    out = {}
    for s,c in v.items():
        t = set(s)
        for i in range(1,2*k-1,2):
            if (i in s)==(i+1 in s):
                break
            t.discard(i)
            if i+1 in t:
                c *= -1
                t.discard(i+1)
        else:
            put(out,frozenset(t),c)
    return out


def correct(g,m,k,u):
    length = m-2*k
    q,r = split(g,m)
    check(low(q,k-1)==mix((-1,r)))
    if k>1:
        check(not low(r,k-2))
    w = mix((length+1,q),(1,up(r,m-1,1)))
    check(not low(w,k-1))
    v = mix((u,up(w,m-1,u)),(u-length,mark(up(w,m-1,u-1),m-1)))
    check(not low(v,k))
    z = mix((1,v),(1,up(g,m,u)))
    check(all(x%2==0 for x in z.values()))
    return {s:c//2 for s,c in z.items()}


rng = Random(180)
for m in range(3,12):
    for k in range(1,(m-1)//2+1):
        length = m-2*k
        pure = pair(list(range(m)),k)
        q = contract(pure,k)
        check(norm(q)==2 and len(q)==2 and sum(q.values())==0)
        g = {}
        for trial in range(8):
            g = mix((1,g),(rng.randint(-4,4),pair(rng.sample(range(m),m),k)))
        for u in range(length+1):
            a = comb(length,u)
            v = up(pure,m,u)
            w = contract(v,k)
            check(low(w,1)==mix((a,q)))
            check(norm(w)==2*a)
            check(contract(low(v,k),k)==low(w,1))
            if length%2 or u%2==0:
                continue
            z = correct(g,m,k,u)
            check(low(z,k)==mix((a//2,g)))
            for t in range(k):
                check(not low(z,t))
            check(2*norm(z)<=comb(k+length,u)*(1+length*(k+2*length+2))*norm(g))
            y = correct(pure,m,k,u)
            check(low(contract(y,k),1)==mix((a//2,q)))
            kill(all(c%a==0 for c in up(pure,m,u).values()))
            pi = rng.sample(range(m-1),m-1)+[m-1]
            def perm(h):
                return {frozenset(pi[i] for i in s):c for s,c in h.items()}
            check(correct(perm(g),m,k,u)==perm(z))

for length in range(1,261):
    common = regular = 1
    for u in range(length+1):
        a = comb(length,u)
        b = comb(length,u-1) if u else 0
        c = comb(length,u+1) if u<length else 0
        h = gcd(a,lcm(b,c))
        # Invariant two-endpoint system requires a | 2M and h | M.
        need = lcm(a//gcd(a,2),h)
        expected = a//2 if length%2==0 and u%2 else a
        check(need==expected)
        common = lcm(common,need)
        regular = lcm(regular,a)
        for p in (2,3,5,7,11,13,17,19):
            if need%p==0:
                d = need//p
                kill((2*d)%a==0 and d%h==0)
        if length<=10 and 0<u<length:
            # Search the two-endpoint system, one free unknown taken modulo a.
            best = min(d for d in range(1,a+1) if 2*d%a==0 and
                       any((d-b*w)%a==0 and b*w%c==0 for w in range(a*c//gcd(b,c))))
            check(best==need)
    check(common*(1 if length%2 else 2)==regular)
    check((length+1)*regular==lcm(*range(1,length+2)))
    if length>=3 and regular%3==0:
        kill(common%3!=0)

length,k = 10,365
m = 2*k+length
price = 2**length*comb(k+length,length)*(1+length*(k+2*length+2))*1260
check(m==740 and (price**3).bit_length()==288 and price**3<2**320)
check(comb(32,5)==2**5*7*29*31)
kill(comb(32,5)%3==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
