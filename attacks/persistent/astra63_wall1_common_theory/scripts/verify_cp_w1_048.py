"""Signed inertia heights on exact rational elliptic multiples and split orders."""
from fractions import Fraction as F
from math import gcd, isqrt, comb, prod


def elliptic_add(P, Q):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    u, v = Q
    if u == x and v == -y-4*x-3:
        return None
    slope = ((3*x*x+6*x-4*y)/(2*y+4*x+3)
             if P == Q else (y-v)/(x-u))
    z = slope**2+4*slope-3-x-u
    return (z, slope*(x-z)-y-4*z-3)


def mult(m, P):
    acc = None
    while m:
        if m % 2:
            acc = elliptic_add(acc, P)
        m //= 2
        if m:
            P = elliptic_add(P, P)
    return acc


def residue(z, M):
    return z.numerator * pow(z.denominator, -1, M) % M


def log5(z, digits):
    M = 5**digits
    w = (pow(z, 4, M)-1) % M
    assert w % 5 == 0
    out = 0
    for k in range(1, 2*digits+1):
        out += residue(F((-1)**(k+1)*w**k, 4*k), M)
    return out % M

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


def rat(a):
    return F(a),F(0)


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def mul(x,y):
    a,b = x
    c,d = y
    return a*c+b*d,a*d+b*c+b*d


def bar(x):
    return x[0]+x[1],-x[1]


def norm(x):
    return mul(x,bar(x))[0]


def power(x,r):
    if r<0:
        return power(mul(bar(x),rat(1/norm(x))),-r)
    z = rat(1)
    for i in range(r):
        z = mul(z,x)
    return z


def poly(co,x):
    v = rat(0)
    for c in co[::-1]:
        v = add(mul(v,x),rat(c))
    return v


def positive(x):
    # Sign of twice x in the first embedding, a+b sqrt(5).
    a,b = 2*x[0]+x[1],x[1]
    if b==0:
        return a>0
    if b>0:
        return a>=0 or a*a<5*b*b
    return a>0 and a*a>5*b*b


def le(x,y):
    return not positive(add(x,mul(rat(-1),y)))


def cap(x):
    x = x if positive(x) else mul(rat(-1),x)
    return x if positive(add(x,rat(-1))) else rat(1)


def vq(a,p):
    if a==0:
        return 10**6
    n = 0
    while a%p==0:
        n += 1
        a //= p
    return n


def places(p):
    roots = [r for r in range(p) if (r*r-r-1)%p==0]
    return [(p,r,1) for r in roots] if roots else [(p,None,2)]


def val(x,v):
    p,r,f = v
    d = x[0].denominator*x[1].denominator
    a,b = int(x[0]*d),int(x[1]*d)
    if not (a or b):
        return 10**6
    if f==2:
        return min(vq(a,p),vq(b,p))-vq(d,p)
    k = vq(a*a+a*b-b*b,p)
    z = p
    for h in range(k):
        r += z*((-(r*r-r-1)//z)*pow(2*r-1,-1,p)%p)
        z *= p
    return vq(a+b*r,p)-vq(d,p)


def gen(v):
    p,r,f = v
    if f==2:
        return rat(p)
    for b in range(p+1):
        for a in range(-2*p,2*p+1):
            if (a+b*r)%p==0 and abs(a*a+a*b-b*b)==p:
                return F(a),F(b)
    raise AssertionError(v)


def chi(n):
    return (0,1,-1,-1,1)[n%5]


def curve(lam):
    num = add((F(3),F(5)),mul((F(-8),F(5)),lam))
    t = mul(num,power(add(rat(1),mul(rat(-1),lam)),-1))
    c = poly([1,12,14,-12,1],t)
    delta = mul(power(t,5),poly([-1,-11,1],t))
    return t,mul(power(c,3),power(delta,-1))



def factors(a):
    out = {}
    k = 2
    while k*k<=a:
        while a%k==0:
            out[k] = out.get(k,0)+1
            a //= k
        k += 1 if k==2 else 2
    if a>1:
        out[a] = 1
    return out


def inspect(u,v,d,full=False):
    w = u*v
    b = (w-d)*(w+d)
    f,g,h,i = map(factors,(u,v,w-d,w+d))
    support = list(f)+list(g)+list(h)+list(i)
    check(len(support)==len(set(support)))
    check(all(e==1 for fac in (f,g,h,i) for e in fac.values()))
    check(gcd(w,b)==gcd(w,d)==1)
    check(5 not in support)
    gain1 = prod(support)
    gain2 = prod(f)*prod(g)
    check(gain1==w*b and gain2==w)
    check(F(gain2**2,gain1)==F(w,b))
    check(w*w*b==gain1*gain2)
    a_num = u*(w-d)**2
    a_den = v*(w+d)**2
    check(gcd(a_num,a_den)==1)
    check(a_num*a_den==w*b*b)
    check(max(a_num,a_den)**2>=w*b*b)
    lam = F(a_num,a_den)
    t,j = curve(rat(lam))
    signed = F(1)
    for p in support:
        e = vq(a_num,p)-vq(a_den,p)
        sign = chi(e)
        check(sign==(1 if p in f or p in g else -1))
        signed *= F(p)**sign
        if full and p>200:
            # The rational cross-ratio has the same order at both conjugates.
            # Norm of j checks their summed valuation, without a root scan.
            nj = norm(j)
            check(vq(nj.denominator,p)-vq(nj.numerator,p)==2*abs(e))
        else:
            for place in places(p):
                check(chi(max(0,-val(j,place)))==sign)
        kill(chi(2*e)==sign)
    check(signed==F(w,b))
    if full:
        check(log5(w,3)-log5(b,3)==-50)
    kill(signed==gain1)
    for p in (2,3,7,11,13,17,19):
        if p not in support:
            for place in places(p):
                check(chi(max(0,-val(j,place)))==0)
    return w,b


def root(z,e):
    x = next(i for i in range(1,5) if (i*i-z)%5==0)
    m = 5
    for _ in range(1,e):
        x += ((z-x*x)//m*pow(2*x,-1,5)%5)*m
        m *= 5
    return x


P = mult(10,(F(-6),F(12)))
C = F(68,3)
for j in range(3):
    x,y = P
    A,a = x.numerator,x.denominator
    d = isqrt(a)
    check(d*d==a and gcd(A,d)==1 and d%5==0)
    n = 5**(j+1)
    digits = 3*j+3
    z = n**3
    u0 = 64+n+residue(2-C-64,n)
    check(residue(C+u0-2,n)==0)
    c0 = A+u0*a
    T = isqrt(isqrt(c0))
    H = isqrt(isqrt(T**3))
    m = 36*z
    w0 = root(c0,digits)
    if j==0:
        check((u0,T,w0)==(71,2627756255,32))
        u,v = 2627757001,2627860657
        check(T<u<=T+H and T<v<=T+H)
        check(u%36==1 and v%36==157%36)
        w,b = inspect(u,v,d,True)
    else:
        # Precision checks only. Squarefreeness is not asserted here.
        u = T+1+(1-T-1)%m
        v = T+1+(w0-T-1)%z
        w = u*v
        b = w*w-d*d
    check((w*w-c0)%z==0 and b>0)
    check((w*d)%5==0 and (w*b)%5!=0)
    check(w*w>=n*d*d)
    observed = (log5(w,digits)-log5(b,digits))%z
    check(observed%(5*25**j)==0)
    check(observed//(5*25**j)==(15,90,215)[j])
    kill((-observed)%z==observed)
    kill((log5(w,digits)+log5(b,digits))%z==observed)
    wrong = root(c0+a,digits)
    mutated = (log5(wrong,digits)-log5((wrong**2-a)%z,digits))%z
    if j==2:
        kill(mutated==observed)
    if j<2:
        P = mult(5,P)

count = 0
for d in (5,10,15,20,25,30):
    for u in range(1,41):
        for v in range(1,44):
            w = u*v
            if w<=d or gcd(w,d)>1:
                continue
            z = w*(w-d)*(w+d)
            if prod(factors(z))!=z:
                continue
            inspect(u,v,d)
            count += 1
check(count>100)
print('Small signed triples',count)
check(F(5,6)<1 and F(7,4)-F(1,3)<F(3,2))
check(comb(32,5)==2**5*7*29*31)
kill(comb(32,5)%3==0)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
