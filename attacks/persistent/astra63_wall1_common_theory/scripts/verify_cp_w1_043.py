"""Recovering ordinary and divided marks on the same binary block code."""
from itertools import combinations, product
from math import comb, prod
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


def norm(v):
    return sum(abs(x) for x in v.values())


def scale(v,a):
    return {s:a*c for s,c in v.items() if a*c}


def add(terms):
    out = {}
    for v in terms:
        for s,c in v.items():
            put(out,s,c)
    return out


def down(v,k):
    out = {}
    for s,c in v.items():
        for r in combinations(s,k):
            put(out,frozenset(r),c)
    return out


def up(v,m,u):
    out = {}
    for s,c in v.items():
        for w in combinations(set(range(m))-s,u):
            put(out,s|frozenset(w),c)
    return out


def words(ks,ls):
    blocks = []
    start = 0
    for k,l in zip(ks,ls):
        blocks.append(frozenset(range(start,start+2*k+l)))
        start += 2*k+l
    return blocks


def sets(ks,ls,blocks):
    out = {}
    for bits in product((0,1),repeat=len(ks)):
        u = sum(b*l for b,l in zip(bits,ls))
        f = frozenset().union(*(s for b,s in zip(bits,blocks) if b))
        sign = (-1)**sum(k*b for b,k in zip(bits,ks))
        out[u] = (f,sign)
    return out


def encode(g,op):
    f,sign = op
    return {s^f:c*sign for s,c in g.items()}


def read(v,op,blocks,ks):
    return {s:c for s,c in encode(v,op).items()
            if all(len(s&b)==k for b,k in zip(blocks,ks))}


def paired(blocks,ks,rng):
    ps = []
    for b,k in zip(blocks,ks):
        w = rng.sample(sorted(b),len(b))
        ps += [(w[2*i],w[2*i+1]) for i in range(k)]
    return {frozenset(p[a] for p,a in zip(ps,bits)):(-1)**sum(bits)
            for bits in product((0,1),repeat=len(ps))}


rng = Random(123)
for ks,ls in [([0,0],[1,1]),([1,1],[1,1]),([1,0],[1,2]),([1,1,1],[1,2,1]),
              ([1,0,1],[1,2,3]),([2,1],[1,2]),([0,1,1],[1,2,4]),([0,0,0],[1,2,4])]:
    k,length = sum(ks),sum(ls)
    m = 2*k+length
    blocks = words(ks,ls)
    ops = sets(ks,ls,blocks)
    check(set(ops)==set(range(length+1)))
    t = length//2
    for trial in range(4):
        g = paired(blocks,ks,rng) if trial==0 else add(
            scale(paired(blocks,ks,rng),rng.randrange(-4,5)) for i in range(5))
        for u in range(length+1):
            e = encode(g,ops[u])
            s = up(g,m,u)
            check(read(e,ops[u],blocks,ks)==g)
            check(read(s,ops[u],blocks,ks)==g)
            check(down(e,k)==g)
            check(down(s,k)==scale(g,comb(length,u)))
            check(norm(e)==norm(g))
            check(norm(s)<=comb(k+length,t)*norm(g))
            for j in range(k):
                check(not down(e,j) and not down(s,j))
            for l in range(u+1):
                h = down(s,k+u-l)
                check(h==scale(up(g,m,u-l),comb(length-u+l,l)))
                check(down(down(e,k+u-l),k)==scale(g,comb(u,l)))
                check(norm(down(h,k))<=comb(k+t,t)*norm(h))
            if g and 0<u<length:
                kill(e==s)
                kill(down(s,k)==g)
                kill(down(encode(g,ops[length]),k+u)==scale(e,comb(length,u)))
        if g:
            for p in (2,3,5,7):
                v = up(g,m,length)
                witness = down(v,k+length-1)
                check(read(witness,ops[length-1],blocks,ks)==g)
                if length%p==0 and trial==0:
                    check(all(c%p==0 for c in down(witness,k).values()))
                    kill(all(c%p==0 for c in witness.values()))
            if k and trial==0:
                check(norm(g)==2**k)

check(1 not in sets([1,1],[2,2],words([1,1],[2,2])))
kill(len(sets([1,1],[2,2],words([1,1],[2,2])))==5)


def parameters(n,length):
    s = length.bit_length()
    ls = [2**i for i in range(s-1)]+[length+1-2**(s-1)]
    ks = [(n*l+1)//2 for l in ls]
    ms = [2*k+l for k,l in zip(ks,ls)]
    return ks,ls,ms


def price(n,length):
    k = sum(parameters(n,length)[0])
    return (2**length*comb(k+length,length//2))**3


for n in range(2001):
    b = (n+1).bit_length()
    length = 2*max(1,(2*(n+1))//(3*(b+1)))
    ks,ls,ms = parameters(n,length)
    m = sum(ms)
    check(sum(ls)==length and length<=max(2,n+1))
    check(all(x<=1+sum(ls[:i]) for i,x in enumerate(ls)))
    check((n+1)*length<=m<=(n+2)*length)
    check(length*(length+2)*(n+1)**2<=12*m*m)
    check(price(n,length)<=2**(4*n+28))
    check(price(n,2)<=2**(4*n+28))
    check(comb(sum(ks)+length//2,length//2)<=comb(sum(ks)+length,length//2))
    if n<=200:
        for h,l,r in zip(ks,ls,ms):
            rank = comb(r,h)-(comb(r,h-1) if h else 0)
            check(2*rank*(r+1)**2 >= 2**r)
for n in range(1,101):
    length = max(l for l in range(2,n+2,2) if price(n,l)<=2**(4*n+28))
    ks,ls,ms = parameters(n,length)
    rank = (length+1)*prod(comb(r,h)-comb(r,h-1) for r,h in zip(ms,ks))
    check(rank*prod(2*(r+1)**2 for r in ms)>2**sum(ms))
    check(1+3*price(n,length)**3 < 2**(12*n+90))
    if n==73:
        check((ks,ls)==([37,73,146,292,256],[1,2,4,8,7]))
        check((sum(ms),rank.bit_length(),price(n,length).bit_length())==(1630,1589,310))
        kill(price(n,24)<=2**320)
check(comb(32,5)==2**5*7*29*31)
kill(comb(32,5)%3==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
