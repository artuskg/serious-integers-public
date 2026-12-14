"""CP-W2-106. Exact rational enclosures. No floating point or external packages."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path

CODES = (
    '90876735640087488044703567006480450050540403360485760063400744336308008357007605044658400063537345334074543074'
    '70604850004304073503666746440573043447044935347870038004607385005773084634015005388400504660041360083087470300'
    '83844730358604765707740343770047453308807303067436435876680338866036807303433364160358664808038083430440344634'
    '44403848085304808484383545608420840857483367043303858440444034005007330403574030830800708754844385880055300304'
    '57445087000454403878640540345333068366350703840454407840003044460045074400785100460340474080653665638600308363'
    '03575340045404504085083336388067073604577865306405576543308440308084707334837578745300760008545037366805063056'
    '33430004814303304044005073308543640074030508064548644751050784478445045457330444400060740676536460734088703107'
    '40063353743506507850346464330643344050306503550600466603088036480438404570670038008476350758354887466304135387'
    '36030460660700563706368700058340045436431754005743540408063867333584868350483307474587370704230344006504853438'
    '66804006648404405036508333070003063345508645504484004030446577450477044006070843434008005780677443800870037778'
    '77374746680571087531033843885773340587604044701040084404308577845383608400306536633033188565384487307537430344'
    '06034300038713403406074477045054354303374633038544633000050468866343333034775454864330333477066404046735604848'
    '07577608336407553845085474568004703675736000703466450008846086300686476736380886300600063077434843067605578606'
    '56808045006455753003406346033055037064430046463065860030630756000707470040443436544300063607040740337034400600'
    '56366884023677004370544084355834653333530354507430176636478087073030340007000055003078568078360300504643665473'
    '00')
DIGEST = '4334bffcf32c51d6693c11ad0b719cea4d2eec84d5015440314139705711fc45'
N, H, R, S = 14000, 16, 12, 2**160


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def coeff(codes):
    check(sha256(codes.encode()).hexdigest() == DIGEST, 'class digits CP-W2-105')
    least = [0]*(N+1)
    prime = []
    for p in range(2, N+1):
        if least[p]:
            continue
        prime.append(p)
        for j in range(p, N+1, p):
            if not least[j]:
                least[j] = p
    check(len(prime) == len(codes), 'coverage')
    table = [(0,0,0),(2,0,2),(-2,0,-2),(-1,0,-1),(1,0,1),
             (-1,1,2),(0,-1,2),(1,-1,-2),(0,1,-2),(0,0,0)]
    T = {p: table[int(d)] for p, d in zip(prime, codes)}
    check([p for p,d in zip(prime, codes) if d=='9'] == [2,881], 'ramification')
    a = [(0,0,0),(1,0,1)]
    for n in range(2,N+1):
        p = least[n]
        if p in (2,881):
            a.append((0,0,0))
            continue
        m = n//p
        b,c,v = T[p]
        x,y,z = a[m]
        j,k,l = a[m//p] if m % p == 0 else (0,0,0)
        a.append((b*x+c*y-j, c*x+(b+c)*y-k, v*z-l))
    check(a[5] == (0,1,-2) and a[7] == (1,-1,-2) and a[25] == (0,1,3), 'five-cycles')
    check(a[4] == a[881] == (0,0,0) and a[9] == (-1,0,-1), 'bad vs trace-zero')
    return [(list(reversed(col[1:])), sum(i*abs(z) for i,z in enumerate(col)))
            for col in zip(*a)]


def ceildiv(a,b):
    return -((-a)//b)


def floorq(a):
    return a.numerator//a.denominator


def ceilq(a):
    return -floorq(-a)


def atan(q):
    v = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(46))
    return v, v+F(1,93*q**93)


def pi():
    a,b = atan(5)
    c,d = atan(239)
    return 16*a-4*d, 16*b-4*c


def expminus(x):
    check(x >= 0, 'exponent domain')
    k = 0
    while x > F(1,8):
        x /= 2
        k += 1
    t = v = F(1)
    for j in range(1,30):
        t *= -x/j
        v += t
    a,b = floorq(S*v), ceilq(S*(v-t*x/30))
    for _ in range(k):
        a,b = (a*a)//S, ceildiv(b*b,S)
    check(0 <= a <= b <= S, 'exponential range')
    return a,b


def radical(x):
    r = isqrt(floorq(x*S*S))
    return F(r,S), F(r+1,S)


def product(x,y):
    a,b = x
    c,d = y
    v = (a*c,a*d,b*c,b*d)
    return min(v), max(v)


def combine(x,y,c=1):
    a,b = product(y,(c,c))
    return x[0]+a, x[1]+b


def horner(poly, lo, hi):
    co, lip = poly
    v = 0
    for a in co:
        v = ((v+a*S)*lo)//S
    e = lip*(hi-lo)
    return v-e,v+e+len(co)


def mesh(y, polys):
    a,b = pi()
    check(F(297,100000) <= 2*a*y <= 2*b*y < 1 and 0 < y < F(1,38**2), 'input range')
    v = [(0,0)]*3
    for j in range(R*H+1):
        t,u = expminus(F(j,H))
        check(t > 0, 'cosh reciprocal')
        c = (F(t,S)+F(S,u))/2
        d = (F(u,S)+F(S,t))/2
        lo = expminus(2*b*y*d)[0]
        hi = expminus(2*a*y*c)[1]
        check(0 <= lo <= hi <= S, 'grid range')
        v = [combine(w,horner(q,lo,hi),2 if j else 1) for w,q in zip(v,polys)]
    return [product(radical(y), (F(l,2*H*S), F(u,2*H*S))) for l,u in v]


def tail():
    x, e = F(297,100000), F(2718,1000)
    check(sum(F(1, f) for f in (1,1,2,6,24,120,720)) > e, 'e bound')
    check(1/x < 337 and F(22,7)/(2*x) < 24**2 and N*x > 41, 'frequency bounds')
    r = N*x-41
    dirichlet = F(48*337,38)/(e**41*(1+r+r*r/2))
    strip = (8/x**2)/(e**(6*H)-1)
    check(x*e**R/2 > 200, 'far hyperbolic range')
    lattice = 4/(200*e**200)
    err = 2*(dirichlet+strip+lattice)
    check(err < F(1,10**15), 'combined analytic allowance')
    return err


def decimal(t, k=21):
    return [floorq(t[0]*10**k), ceilq(t[1]*10**k)]


def verify():
    polys = coeff(CODES)
    err = tail()
    y = F(1,1762)
    p,q = mesh(y*F(5,6),polys), mesh(y*F(6,5),polys)
    u,v,w = [combine(a,b,-1) for a,b in zip(p,q)]
    a,b = radical(F(5))
    raw = [combine(u, product(v, ((1+a)/2,(1+b)/2))),
           combine(u, product(v, ((1-b)/2,(1-a)/2))), w]
    for name,t in zip('ABV',raw):
        check(t[1]-t[0] < F(1,10**28), 'finite interval width')
        value = combine(t,(-err,err))
        print(name, 'finite x 1e21', decimal(t), 'full x 1e21', decimal(value))
        if name == 'V':
            check(F(127,10000) < value[0] < value[1] < F(128,10000), 'V separated')
        else:
            check(-F(1,10**15) < value[0] < 0 < value[1] < F(1,10**15), 'genuine interval')
    print('total allowance x 1e21', ceilq(err*10**21))


# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == '__main__':
    verify()
    mutations('verify', [
        ('ramified determinant retained', 'if p in (2,881):', 'if p == 881:'),
        ('fifth power sign', '(0,1,-2),(0,0,0)', '(0,1,2),(0,0,0)'),
        ('inadequate strip mesh', '14000, 16, 12', '14000, 4, 12'),
        ('lost hyperbolic tail', '14000, 16, 12', '14000, 16, 8')])
    print('PASS CP-W2-106 rational intervals')
