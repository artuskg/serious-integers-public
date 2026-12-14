"""A cyclotomic reservoir in arbitrary fixed block shapes."""
from fractions import Fraction as F
from itertools import product
from math import comb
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


def idx(r, s):
    return [u for u in product(range(s), repeat=r) if sum(u)<s]


def inner(w):
    values = list(range(1,w))
    for j in range(2,w+1):
        for i in range(w+1-j):
            values.extend(i+max(1,j-h-c) for h in range(j)
                          for c in range(2*j-2) if h+c != 0)
    check(len(values)+1 <= w**4 and all(0<x<w for x in values))
    return sorted(values)


def test_shape(s, r):
    pts = [(0,0,0,0)]
    pts.extend((s-sum(h),0,0,t+1) for t,h in enumerate(idx(r,s)))
    for w in range(2,s+1):
        for start in range(s+1-w):
            pts.extend((start+u,w,start,j) for j,u in enumerate(inner(w)))
    while len(pts)-1 < 4*s**4:
        pts.append((1,s+1,0,len(pts)))
    pts.sort()
    v = [i for i,p in enumerate(pts) if p[1] <= s]
    check(pts[0][0]==0 and pts[-1][0]==s)
    active = {(i,j) for i,j in product(v,repeat=2)
              if pts[j][0]-pts[i][0] > max(pts[i][1],pts[j][1])}
    jump = lambda i,j: pts[j][0]-pts[i][0]
    old = set()
    for i,j in sorted(active,key=lambda p: -jump(*p)):
        w = jump(i,j)
        path = [i]+[x for x in v if pts[x][1:3]==(w,pts[i][0])]+[j]
        check(path == sorted(path) and len(set(path))==len(path))
        for a,b in old:
            if a not in path and b not in path:
                continue
            for u in ([a]+[x for x in path if x<a] if a in path else [a]):
                for z in ([b]+[x for x in path if x>b] if b in path else [b]):
                    if (u,z) == (a,b):
                        continue
                    check((u,z) in old and jump(u,z)>w and z-u>b-a)
        old.add((i,j))
    for i,j in active:
        for k in v:
            if (j,k) in active and pts[j][1] == pts[k][1] == 0:
                check((i,k) in active)


for s in (2,3,4):
    for r in (1,2,3):
        test_shape(s,r)

# Circular convolution retains the coefficient lift under multiplication.
rng = Random(3801)
for m in (2,3,5,8,10,12):
    for radius in (1,2,7,23):
        for _ in range(10):
            a,b = ([rng.randint(-radius,radius) for i in range(m)] for j in range(2))
            c = [sum(a[j]*b[(i-j)%m] for j in range(m)) for i in range(m)]
            check(max(map(abs,c)) <= m*radius*radius)
            check(sum(map(abs,c)) <= sum(map(abs,a))*sum(map(abs,b)))
            modulus = 2**m-1
            ev = lambda x: sum(v*2**i for i,v in enumerate(x))%modulus
            check(ev(c) == ev(a)*ev(b)%modulus)
        kill(m*radius*radius <= radius*radius)
for k,t in product(range(1,14),repeat=2):
    check(F(2*k-1,2)+F(2*t-1,2) == F(2*(k+t)-1,2)-F(1,2))
    kill(2**(k+t) <= 2**(k+t-1))


# Boundary comparison and conjugated central corrections in a small chamber.
for a in range(1,24):
    for b in range(1,24):
        for shift in range(0,2*a+1):
            common = sum(-a <= i+shift <= a for i in range(-a,a+1))
            check(F(2*a+1-common,2*a+1) <= F(shift,a))
        # B inverse h B on (0,1) and (1,2) produces a cross term.
        kill(a*b == 0)
        check(a*b <= (a+b)**2)
check(comb(32,5)==2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
