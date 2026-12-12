"""Offline W20 spar 2. Exact 520-bit disks; no numerical black-box L-values.
Run with uv run --offline --with sympy python3 -B ... --selftest.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import factorial, isqrt, prod
from pathlib import Path
from types import ModuleType
import sympy as sp

if not __debug__:
    raise RuntimeError('assertions required')

# Private copy: the contour parameters below never mutate the earlier verifier.
engine = Path(__file__).with_name('astra63_w20_artin_joint_zeros_zeta_vs_l5_check.py')
src = engine.read_bytes()
assert sha256(src).hexdigest() == 'fdbba98361de696a225f646b801871cb7043b1ec0f27a5df3b38f685b82afe99'
x = ModuleType('joint')
x.__file__ = str(engine)
exec(compile(src, str(engine), 'exec'), vars(x))
C, U, I, ONE, HALF, PI = x.C, x.U, x.I, x.ONE, x.HALF, x.PI
lni, ball, ceildiv, rat = x.lni, x.ball, x.ceildiv, x.rat
O, W, F, R = x.O, x.W, x.F, x.P
p0 = 41959
H = x.H = 16
x.J = 60*H
LENGTH = 24
QRT = {O:136**2, W:536**2, F:5567**2, R:p0**2}
CUT = {O:1800000, W:7000000, F:16000000, R:90000000}
GOOD = {'1':x.poly(*([1]*6)), '2A':x.mult(x.poly(2,2),(1,2,1)),
        '3A':x.poly(3,3), '5':x.poly(1,5)}
BAD = {O:{2:(1,), 17:(1,2,1)}, W:{2:(1,),67:(1,2,1)},
       F:{19:(1,2,1),293:x.poly(1,1)}, R:{p0:x.poly(1,1)}}


def ledger(field, N):
    # Fuse the two 5-cycles. No orientation of the quintic is needed here.
    digest = sha256()
    counts = Counter()
    coeff = [1]*(N+1)
    # Absolute Dirichlet mass at 2. Denominators of the series of
    # |a_(p^k)| are products of (1-X^j): change X to -X when needed.
    S = 1 << 112
    mass = ceildiv(((PI**2/6)**6).hi()*S,U)
    powers = {(1,):(), (1,2,1):(1,1), x.poly(1,1):(1,1),
              GOOD['2A']:(1,1,2,2), GOOD['3A']:(3,3), GOOD['5']:(1,5)}
    for p in sp.sieve.primerange(2, N+1):
        if p in BAD[field]:
            k, D = 'bad', BAD[field][p]
        else:
            k = x.typ(p,field,x.POLY_DISC[field])
            if k in ('5A','5B','resolve2'):
                k = '5'
            D = GOOD[k]
        counts[k] += 1
        if D != GOOD['1']:
            ds = powers[D]
            u = S//(p*p)
            mass = ceildiv(mass*(S-u)**6, S**(6-sum(ds))*prod(S**j-u**j for j in ds))
        digest.update(f'{p}:{k}:{D}\n'.encode())
        v = x.reciprocal(D,p,N)
        step = 1
        for a in v[1:]:
            step *= p
            if a == 1:
                continue
            for n in range(step,N+1,step):
                if (n//step)%p:
                    coeff[n] *= a
    assert sum(counts.values()) == sp.primepi(N)
    if field == R:
        assert [coeff[p] for p in (2,3,17,101)] == [1,0,-2,6]
    print('P ledger', x.ROOT_DISC[field], N, sorted(counts.items()), digest.hexdigest(), flush=True)
    mass -= sum(abs(c)*(S//(m*m)) for m,c in enumerate(coeff) if m and c)
    assert mass>0
    B = ceildiv(mass*N*N,S)
    print('Rankin B',B,'B/N <=',ceildiv(10000*B,N),'/10000 (rounded up)',flush=True)
    return coeff,B


@lru_cache(None)
def nodes(d, odd):
    for_jet = []
    for j in range((100 if d == 1 else 60)*H + 1):
        w = 4+I*j/H
        a = x.gamma(w/2)**(d-odd)
        if odd:
            a *= x.gamma((w+1)/2)**odd / (PI**(odd//2))
        if d == 1:
            a *= w*(w-1)
        for_jet.append((w,a))
    return for_jet


def jet_center(field):
    if field is None:
        # s(s-1) Lambda_zeta. Polynomial is INSIDE the contour.
        d,odd,q,N = 1,0,1,16
        values = [sum(((-w*lni(n)).exp() for n in range(1,N+1)), C(0))
                  for w,_ in nodes(d,odd)]
    else:
        d,odd,q,N = 6,4 if field in (O,W) else 0,QRT[field],CUT[field]
        coeff,B = ledger(field,N)
        values = x.dirgrid(coeff)
    logA = lni(q)-x.LNPI*d/2
    assert len(values) == len(nodes(d,odd))
    a = [C(0)]*LENGTH
    for j,((w,h),L) in enumerate(zip(nodes(d,odd),values)):
        t = (w*logA).exp()*h*L
        left,right = (w-2).inv(),(w+1).inv()
        u,v = t*left,t*right
        for k in range(LENGTH):
            y = u+v
            a[k] += C(y.a,0,y.e)*(1 if j == 0 else 2)
            u,v = u*left,-v*right
    vals = [t/(PI*(2*H)) for t in a]
    alias,mesh = grid_bounds(d,odd,q)
    trunc = theta_tail(q,N,odd,B) if field is not None else [zeta_tail()]*LENGTH
    print('tail,alias,mesh upper (powers of ten)',*[upper_exp(v) for v in (max(trunc),alias,mesh)],flush=True)
    return [t.wide(e+alias+mesh) for t,e in zip(vals,trunc)]


def real(v):
    assert abs(v.b) <= v.e
    return C(v.a,0,v.e)


def sqrt_up(t):
    return isqrt(t*U)+1


def conv(a,b):
    return [sum((x*y for x,y in zip(a[:j+1],b[j::-1])),C(0)) for j in range(len(a))]


def inverse(a):
    t = [a[0].inv()]
    for i in range(1,len(a)):
        t.append(-sum((x*y for x,y in zip(a[1:i+1],reversed(t))),C(0))/a[0])
    return t


def center_kkt(K):
    # D=(I+K K^t)^(-1), E=D K, K lower triangular Toeplitz.
    n = len(K)
    A = [[C(0)]*(2*n) for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            A[i][j] = A[j][i] = K[i]*K[j]+(A[i-1][j-1] if j else int(i == 0))
        A[i][n+i] = ONE
    for k in reversed(range(n)):
        assert A[k][k].a > A[k][k].e
        A[k] = [v/A[k][k] for v in A[k]]
        for j in range(n):
            if j != k:
                A[j] = [v-A[j][k]*w for v,w in zip(A[j],A[k])]
    D = [a[n:] for a in A]
    E = [conv(a[::-1],K)[::-1] for a in D]
    return D,E


def mv(A,b):
    return [sum((x*y for x,y in zip(a,b)),C(0)) for a in A]


def scaled_setup(f,g,n):
    Rn = isqrt(n-1)+1
    t = inverse([C(v.a*Rn**k) for k,v in enumerate(f[:n])])
    K = conv(t,[C(v.a*Rn**k) for k,v in enumerate(g[:n])])
    D,E = center_kkt(K)
    a,b = mv(D,t),mv(list(zip(*E)),t)
    beta2 = sum((v*w for v,w in zip(a,t)),C(0))
    assert beta2.a>beta2.e and (beta2-sum(v*v for v in a+b)).lo()==0
    return Rn,t,D,E,a,b,beta2


@lru_cache(None)
def moment(r16,o):
    r = ONE*r16/16
    return real(x.gamma(r/2)**(6-o)*x.gamma((r+1)/2)**o / (PI**(o//2)))


def theta_tail(q,N,o,B):
    # B >= N^2 * sum_{m>N} |a_m|/m^2. Bound coefficient tails directly
    # on y>=1 by positive Mellin moments, without any 1/(r-2) pole for k=0.
    v = [None]*LENGTH
    for r16 in list(range(33,128))+list(range(128,577,16)):
        r = ONE*r16/16
        norm = ((lni(q)-3*x.LNPI-lni(N))*r).exp()*moment(r16,o)*B
        for k in range(LENGTH):
            a = ((-ball(k)).exp()/factorial(k))*((k/(r-2))**k+(k/(r+1))**k)
            u = (a*norm).hi()
            if v[k] is None or u < v[k]:
                v[k] = u
    return v


def upper_exp(v):
    assert v>0
    return len(str(v*10**160//U))-160


def grid_bounds(d,o,q):
    # Strip |Re(w)-4|<=3/2; both boundary distances from 2 >=1/2.
    # Gamma(a) <=2 by log convexity on [1,3]; for odd r=11/2,
    # (r+1)/2=13/4, so use 6 on the larger interval [1,4].
    # cos(1)>1/2; finite Dirichlet sum <=2^d; (5.5+|y|)^2
    # covers the zeta polynomial. All k<=23 kernels included.
    A = (lni(q)-x.LNPI*d/2).exp()
    alias = (4*(1+A**6)*6**d * 2**(4*d) * 2**d * 2**LENGTH *
             x.int_bound(ONE*d/2,6)/(PI*((3*H*PI).exp()-1)))
    # On the central line cos(1.54)>1/40. Kernels <=1, monotone majorant.
    th = rat('1.54')
    diff = 1-th**2/2+th**4/24-th**6/720+th**8/40320-th**10/3628800-ONE/40
    assert diff.a>diff.e
    Y = 100 if d==1 else 60
    v = th*d/2
    mesh = A**4 * 2**d * 2**d * 40**(2*d+o//2)*2*x.int_bound(v,Y+4)/(PI*(v*Y).exp())
    return alias.hi(),mesh.hi()


def zeta_tail():
    # r=64; polynomial <= (64+|y|)^2 and both kernels <=1.
    return (2*ball(factorial(31))*2**32*2*16**2*x.int_bound(HALF,64)/
            (PI**33*16**64)).hi()


def compare(f,g,n):
    # KKT after left preconditioning by T(f_center)^(-1).
    # Treat all g errors by a componentwise supersolution; compare f last.
    r,t,D,E,a,b,beta2 = scaled_setup(f,g,n)
    ft = ceildiv(sum(ti.hi() for ti in t)*sum(v.e*r**i for i,v in enumerate(f[:n])),U)
    assert ft*10**4 < U
    errs = [v.e*r**i for i,v in enumerate(g[:n])]
    # Fold T(t) into the inverse before taking absolute values. J is reversal.
    DC = [conv(row[::-1],t)[::-1] for row in D]
    EJC = [conv(row,t)[::-1] for row in E]
    L = [[v.hi()+w.hi() for v,w in zip(row,col)] for row,col in zip(DC,EJC)]
    base = [max(v.hi(),w.hi()) for v,w in zip(a,b[::-1])]
    def major(h):
        z = [ceildiv(sum(c*d for c,d in zip(errs[:i+1],h[n-i-1:])),U) for i in range(n)]
        return [ceildiv(sum(c*d for c,d in zip(z,row)),U) for row in L]
    d0 = major(base)
    h = d0
    for _ in range(300):
        h1 = [a+b for a,b in zip(d0,major(h))]
        if all((v-w)*200<=d for v,w,d in zip(h1,h,d0)):
            break
        h = h1
    e = [ceildiv(v*100,99)+2 for v in h]
    # Check this certificate directly (not just convergence of an iteration).
    check_super(e,d0,major(e))
    err = isqrt(2*sum(v*v for v in e))+1
    low = isqrt(beta2.lo()*U)-err
    high = sqrt_up(beta2.hi())+err
    assert low>0
    lb = C(low)/(ONE+C(ft))
    ub = C(high)/(ONE-C(ft))
    # An independent one-column upper bound and constant-row lower bound.
    upper = C(sqrt_up(sum(v.hi()**2 for v in t)//U+1))/(ONE-C(ft))
    lower = ONE/C(isqrt(f[0].hi()**2+g[0].hi()**2)+1)
    return max(lb.lo(),lower.lo()),min(ub.hi(),upper.hi())


def check_super(e,d0,T):
    assert all(v>=u+w and u>0 for v,u,w in zip(e,d0,T))


def interval(lo,hi,places):
    assert 0<lo<=hi
    a,b = C(lo).log(), C(hi).log()
    return (a.a-a.e)*10**places//U,ceildiv((b.a+b.e)*10**places,U)


def jets():
    f = jet_center(None)
    assert (f[0]-PI/3).lo()==0
    for field in (O,W,F,R):
        g = jet_center(field)
        print('g(2)',x.ROOT_DISC[field],g[0].text(),flush=True)
        last = 0
        for n in range(2,LENGTH+1,2):
            lo,hi = compare(f,g,n)
            aa,bb = interval(lo,hi,8)
            assert aa<=bb and hi>=last
            last = max(last,lo)
            print('logbeta*1e8',x.ROOT_DISC[field],n,aa,bb,flush=True)


# A virtual Brauer family, with an actual degree-two local determinant at
# every place, including the ramified ones. D denotes a fundamental discriminant.
DS = (1,-3,13,-39)


def progression(s,d,a,n=22,m=16):
    u = a+n*d
    v = sum(((-s*lni(a+d*j)).exp() for j in range(n)),C(0))
    b = u/(s-1)/d+HALF
    f = s*d/u
    for j in range(1,m+1):
        term = x.BER[j-1]*f/factorial(2*j-2)
        b += term
        if j<m:
            f = f*(s+2*j-1)*(s+2*j)*(d*d)/(u*u)
    assert s.a>s.e
    # EM tail in a fixed residue progression; u^(-sigma) <= 1.
    return (v+b*(-s*lni(u)).exp()).wide(ceildiv(term.hi()*(s+2*m-1).hi(),(2*m-1)*U))


def eta(a,j):
    if j==0:
        return ONE
    if a%5==0:
        return C(0)
    return I**((j*(1,2,4,3).index(a%5))%4)


def twist_L(s,D,j):
    d = abs(D)*(5 if j else 1)
    w = C(0)
    for a in range(1,d+1):
        if sp.igcd(a,d)==1:
            w += int(sp.kronecker_symbol(D,a))*eta(a,j)*progression(s,d,a)
    return w


def nonzero(v):
    assert v.lo()*1000>U and v.e*10**15<U


def twists(t):
    assert sp.kronecker_symbol(-3,13)==sp.kronecker_symbol(13,3)==1
    assert prod(abs(D) for D in DS)==39**2
    for a,b in product((-1,1),repeat=2):
        h = 1 if a==b==1 else -1
        assert a+b+a*b-1==2*h and a*b*(a*b)==1
    s = HALF+I*t
    for j in range(4):
        vals = [twist_L(s,D,j) for D in (DS if j else DS[1:])]
        for v in vals:
            nonzero(v)
        print('mod 5',j,'floor(1000|L|) lower',*[v.lo()*1000//U for v in vals],flush=True)
    # Complete additive twist coefficient includes multiples of 5.
    X = (-s*lni(5)).exp()
    c = ONE-5*(1+X)**2/4
    assert c.lo()*100>U
    print('constant polar channel',c.text(9))


def frontier(t):
    # Direct *untilted* contour, y>=1. Minimize the sufficient Rankin
    # cutoff over r=3..160, sigma=1+1/b, b=1..24. No asymptotics.
    s = HALF+I*t
    zs = [x.zeta(ONE+ONE/b).log() for b in range(1,25)]
    for d in (5,6):
        la = 2*lni(p0)-x.LNPI*d/2
        scale = (la*s).exp()*x.gamma(s/2)**d
        assert scale.lo()>0
        norm = C(scale.norm(),0,scale.e+1)
        # Independent mesh bound, Re w=4; boundary at 1,7.
        A = la.exp()
        alias = 8*A**7*6**d*2**(4*d)*33**d/(PI*d*(6*H*PI).exp()/2)
        # Gamma(7/2)<6; cos(1)>1/2, kernels <=2. Conservative extra factor.
        alias *= 4
        th = rat("1.4")
        co = 1-th**2/2+th**4/24-th**6/720-ONE/10
        assert co.a>co.e
        v = ONE*7*d/10
        mesh = 2*A**4*2**d*10**(2*d)/(PI*v*(v*60).exp())
        assert lni(10**13).hi()<32*U and ((alias+mesh)/norm).hi()*10**25<U
        gam = {r:real(x.gamma(ONE*r/2)).log() for r in range(3,161)}
        for digits in (0,2,12):
            base = x.LN2+digits*lni(10)-norm.log()
            candidates = []
            for r in gam:
                common = base+la*r+d*gam[r]
                for b,lz in enumerate(zs,1):
                    # Bound is <10^-digits iff log N is larger than v.
                    w = (common+d*lz)/(r-1-ONE/b)
                    candidates.append((w,r,b))
            w,r,b = min(candidates,key=lambda t:t[0].a)
            N = w.exp().a//U+1
            assert 1<N<10**13
            check_frontier(candidates,w,N)
            print('frontier',d,digits,'r,b,X',r,b,N,flush=True)


def check_frontier(candidates,w,N):
    bot,top = lni(N-1),lni(N)
    assert all(u.a-u.e>bot.a+bot.e for u,_,_ in candidates)
    assert w.a+w.e<top.a-top.e


DIRECTED = ((1,-1,0,0),(-1,1,0,0),(1,-1,-1,2),(-1,1,-1,2),(-1,-1,3,-1))
WIT = ((1,-1,1,0),(-1,1,1,0),(0,-1,0,1),(-1,0,0,1),(-1,0,1,0))


def directed_check(raw,rows,witnesses):
    assert len(rows)==len(witnesses)==5
    for k,t in enumerate(witnesses):
        assert min(t)<0 and all(sum(a*b for a,b in zip(t,v))>=0 for v in raw)
        assert [i for i,v in enumerate(rows) if sum(a*b for a,b in zip(t,v))>1]==[k]


def spin_and_conductors():
    lib = ModuleType('tensor')
    lib.__file__ = str(x.ROOT/x.ENGINE)
    code = x.blob(x.ENGINE)
    assert sha256(code).hexdigest()=='c1b322b0280a5171c142c41fe463367d0da407706479dce8036bfb2041a18980'
    exec(compile(code,x.ENGINE,'exec'),vars(lib))
    s = lib.Ring(lib.Group('2A5'))
    vec = lambda word:tuple(word.count(c) for c in 'mabxyzcwd')
    raw = s.columns(raw=True)
    assert len(raw)==32 and len(s.columns(raw=True,safe=True))==20
    assert s.fusion[1][1]==vec('my') and s.fusion[1][4]==vec('ac')
    assert vec('ac') not in raw
    cols = x.check_ring(lib,'2A5')
    assert [v for h,o,_,v in cols if (h,o)==(20,4)]==[vec('d')]*2
    proj = {tuple(v[i] for i in (1,2,6,8)) for v in raw}
    M = sp.Matrix([[1,0,1,1],[0,1,1,1],[0,0,1,1],[0,0,0,1]])
    gens = list(map(tuple,M.tolist()))+[(1,1,1,2)]
    assert set(gens)<=proj
    assert all(any(tuple(map(sum,zip(*ws)))==v for ws in product(gens+[(0,)*4],repeat=6)) for v in proj)
    rows = list(map(tuple,(sp.Matrix(DIRECTED)*M).tolist()))
    assert rows==[(1,-1,0,0),(-1,1,0,0),(1,-1,-1,1),(-1,1,-1,1),(-1,-1,1,0)]
    directed_check(proj,rows,WIT)
    def val(row,t):return sum(a*b for a,b in zip(row,t))
    def ok(tt,t):return min(val(row,t) for row in tt)>=0
    # Raw-cone cut omitted in the four-coordinate monomial presentation.
    assert ok(gens[:4],(-1,-1,1,0)) and not ok(proj,(-1,-1,1,0))
    assert ok(proj,(-1,0,0,1))
    count = Counter()
    for t in product(range(-6,8),repeat=4):
        if not ok(gens[:4],t):continue
        count['four']+=1
        if ok(proj,t):count['all']+=1
        if max(val(row,t) for row in rows)<=1:
            assert min(t)>=0
            count['pass']+=1
    assert count=={'four':13992,'all':13820,'pass':647} and len(proj)==10
    print('spin',dict(count),'projections',len(proj),flush=True)
    r = lib.Ring(lib.Group('A5'))
    el, = [i for i,z in enumerate(r.g.reps) if len(r.g.powers[z])==3]
    exp = [d-v[el][0] for d,v in zip(r.dims,r.spectra)]
    assert exp==[0,2,2,2,4]
    test = {s:sum(exp['mxyzw'.index(c)] for c in s) for s in ('xy','xyz','w','xzw','yzw','mz')}
    assert list(test.values())==[4,6,4,8,8,2]
    print('41959 conductors', {s:p0**e for s,e in test.items()})
    for typ,r0 in [('1',5),('2A',1),('3A',2),('5',0)]:
        assert -GOOD[typ][1]==(2-13*r0+8*r0*r0-r0**3)//2
    for D in list(GOOD.values())+[D for ds in BAD.values() for D in ds.values()]:
        absD = tuple(a*(-1)**j for j,a in enumerate(D)) if len(D)>1 and D[1]>0 else D
        assert absD in ((1,),x.poly(1,1),x.poly(1,1,2,2),x.poly(1,5),x.poly(3,3),x.poly(*([1]*6)))
    return proj,rows


def model_energy(f,g,n):
    def block(a):
        return sp.Matrix(n,n,lambda i,j:a[i-j] if 0<=i-j<len(a) else 0)
    A = block(f).row_join(block(g))
    G = A*A.T
    b = sp.eye(n)[:,0]
    z = G.inv()*b
    assert A*(A.T*z)==b and (A.T*z).dot(A.T*z)==z[0]
    return G,z[0]


def check_boundary(n,r):
    f = [1,-r]
    c = r-sp.Rational(1,r)
    X,u = model_energy(f,[1,c,-1],n)
    Y,v = model_energy(f,[1,-c,-1],n)
    assert X-Y == sp.Matrix(n,n,lambda i,j:2*c if {i,j}=={0,1} else 0)
    assert u<2 and 4*v>=sum(r**(2*i) for i in range(n))
    _,w = model_energy(f,[2,-2*r],n)
    assert 5*w==sum(r**(2*i) for i in range(n))
    f,g = ([ball(z) for z in ([1,-1]+[0]*(n-2))],
           [ball(z) for z in ([2,-2]+[0]*(n-2))])
    assert r==isqrt(n-1)+1 and (scaled_setup(f,g,n)[-1]-rat(w)).lo()==0


def mutations(proj,rows):
    bad = []
    def reject(label,fn,*args):
        try:
            fn(*args)
        except AssertionError:
            bad.append(label)
        else:
            raise AssertionError('mutation survived: '+label)
    for n in (4,8,16,24):
        check_boundary(n,isqrt(n-1)+1)
    reject('scale',check_boundary,8,4)
    reject('interval',interval,2,1,8)
    reject('zero',nonzero,C(0))
    reject('wide',nonzero,ONE.wide(U))
    reject('invalid supersolution',check_super,[9],[6],[4])
    reject('missing direction',directed_check,proj,rows[:-1],WIT)
    for j in range(5):
        witness = list(WIT);witness[j]=(0,0,0,0)
        reject('deletion '+str(j),directed_check,proj,rows,witness)
    w = lni(101)-ONE/1000
    check_frontier([(w,1,1)],w,101)
    for n in (100,102):
        reject('cut '+str(n),check_frontier,[(w,1,1)],w,n)
    reject('false optimum',check_frontier,[(w,1,1),(lni(97),1,2)],w,101)
    reject('displaced zero',x.bracket,rat(x.GAMMAS[0])+ONE/100)
    reject('wrong disc',x.fields,R,p0+1,5,{p0:[(1,1),(1,1),(1,3)]},(2,3))
    print('Rejected',len(bad),'mutations:',', '.join(bad),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest',action='store_true')
    args = parser.parse_args()
    x.custody((x.ROOT/x.TAR).read_bytes())
    x.check_fields()
    proj,rows = spin_and_conductors()
    if args.selftest:
        mutations(proj,rows)
    t = x.ordinates()[0]
    twists(t)
    frontier(t)
    jets()
    print('PASS: twist family, directed cone, direct cutoffs and 48 arithmetic jet intervals',flush=True)


if __name__ == '__main__':
    main()
