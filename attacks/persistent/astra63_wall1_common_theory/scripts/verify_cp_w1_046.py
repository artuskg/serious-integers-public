"""Split index cubic, orientation, converse, Hessian and projective separation."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, comb, prod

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


def rad(a):
    a = abs(a)
    assert a
    p,v = 2,1
    while p*p<=a:
        if a%p==0:
            v *= p
            while a%p==0:
                a //= p
        p += 1
    return a*v


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def cubic(lines):
    f = [1]
    for a,b in lines:
        f = [a*x+b*y for x,y in zip(f+[0],[0]+f)]
    return f


def hessian(f):
    a,b,c,d = f
    return [b*b-3*a*c,b*c-9*a*d,c*c-3*b*d]


def disc(f):
    a,b,c,d = f
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d


def inverse(lines):
    first,middle,last = sorted(lines,key=lambda t:F(t[1],t[0]))
    l = [first,last,middle]
    ds = [abs(det(l[i-2],l[i-1])) for i in range(3)]
    return l,ds,[x*d for (x,y),d in zip(l,ds)],[y*d for (x,y),d in zip(l,ds)]


def forward(a,b):
    c = a+b
    n = a*b*c
    d = n//rad(n)
    v = (-d*pow(b,-1,a))%a if a>1 else 0
    w = (d+b*v)//a
    return [(x//(x//rad(x)),y//(x//rad(x))) for x,y in [(a,v),(b,w),(c,v+w)]]


def inspect(lines):
    f = cubic(lines)
    l,ds,r,v = inverse(lines)
    a,b,c = r
    check(c==a+b and gcd(a,b)==1)
    check(v[2]==v[0]+v[1])
    check([rad(x) for x in r]==[x for x,y in l])
    d = prod(ds)
    check(d==a*v[1]-b*v[0])
    check(gcd(*f)==1 and disc(f)==d*d)
    check(f[0]==rad(a*b*c))
    h = hessian(f)
    check(h[0]==a*a+a*b+b*b)
    check(h[1]**2-4*h[0]*h[2]==-3*d*d)
    check(c==max(ds[i]*l[i][0] for i in range(3)))
    check(F(c,f[0])==F(l[1][1],l[1][0])-F(l[0][1],l[0][0]))
    standard = forward(a,b)
    diff = {F(y-bb,x) for (x,y),(aa,bb) in zip(l,standard)}
    check(len(diff)==1 and next(iter(diff)).denominator==1)
    for x,y in ((0,1),(1,0),(1,1),(4,-3),(-3,-2)):
        z = [x*i+y*j for i,j in zip(r,v)]
        form = sum(c0*x**(3-i)*y**i for i,c0 in enumerate(f))
        check(d*form==prod(z))
        check(2*(h[0]*x*x+h[1]*x*y+h[2]*y*y)==sum(t*t for t in z))
        if form and rad(form)==abs(form) and form%rad(d)==0:
            check(y%rad(d)==0)
        if d>1 and y%rad(d):
            kill(form and rad(form)==abs(form) and form%rad(d)==0)


for a,b in product(range(1,45),repeat=2):
    if gcd(a,b)>1:
        continue
    l = forward(a,b)
    inspect(l)
    check(inverse(l)[2]==[a,b,a+b])
    shifted = [(x,y-2*x) for x,y in l]
    check(cubic(l)[0]==cubic(shifted)[0])
    check(hessian(cubic(l))[0]==hessian(cubic(shifted))[0])
    if rad(a*b*(a+b))<a*b*(a+b):
        kill(disc(cubic(l))==1)

pool = [(x,y) for x in range(1,10) if rad(x)==x for y in range(-6,7) if gcd(x,y)==1]
counter = 0
for l in combinations(pool,3):
    a = prod(x for x,y in l)
    if rad(a)!=a:
        continue
    d = prod(abs(det(x,y)) for x,y in combinations(l,2))
    if not d:
        continue
    if a%rad(d)==0:
        counter += 1
        inspect(l)
    else:
        r = inverse(l)[2]
        kill(rad(prod(r))==a)
check(counter>40)
sample = [(5,-2),(3,2),(2,1)]
check(cubic(sample)==[30,23,-4,-4])
check(hessian(cubic(sample))==[889,988,292])
check(disc(cubic(sample))==144**2)
check(inverse(sample)[2]==[5,27,32])
kill(rad(2*3)==1)
check(comb(32,5)==2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
