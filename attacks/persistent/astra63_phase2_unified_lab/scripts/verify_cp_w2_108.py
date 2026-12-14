"""CP-W2-108. Exact interval jets for V. Requires the pinned adjacent CP105
verifier and gp. No foreign class data. Optional digest-bound arithmetic cache.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
import json
import sys


def check(ok, why):
    if not ok:
        raise AssertionError(why)


base = Path(__file__).with_name('verify_cp_w2_105.py')
check(sha256(base.read_bytes()).hexdigest() ==
      'a813193288f4f48c4feaf3e0f449e9a4b691a20c106c4527a6885b1b8dc7e96e', '105 source')
import verify_cp_w2_105 as core

N, DEG, B, H, R = 180000, 157, 1100, 134, 15
S = 1 << B


def extend():
    primes = core.primes(N)
    K = {p: core.kind(p) for p in primes}
    need = [p for p in primes if K[p][0] in (1,3,5)]
    W = {}
    for j in range(0,len(need),1400):
        W.update(core.propose(need[j:j+1400]))
    T = {p:core.certify(p,*K[p],W.get(p),337) for p in primes}
    dig = ''.join(str(T[p]) for p in primes).encode()
    check(sha256(dig[:1652]).hexdigest()==core.DIGEST, 'CP105 overlap')
    check(sha256(dig).hexdigest() ==
          'cd9a1d8c9a326d89c9f8df700bd6d6d55386a430f72acfd354080aeede5b01ba','extended digest')
    print('extended class digits',len(dig),sha256(dig).hexdigest())
    least = [0]*(N+1)
    for p in primes:
        for q in range(p,N+1,p):
            least[q] = p
    table = [0,2,-2,-1,1,2,2,-2,-2,0]
    A = [0,1]
    for n in range(2,N+1):
        p = least[n]
        m = n//p
        v = table[T[p]]*A[m]-(A[m//p] if m%p==0 else 0)
        A.append(0 if p in core.BAD else v)
    check(A[5]==-2 and A[25]==3 and A[9]==-1 and not any(A[2::2]),'coefficients')
    return A


def atan(q):
    a = b = 0
    for j in range(250):
        v = S//((2*j+1)*q**(2*j+1))
        a += -v-1 if j&1 else v
        b += -v if j&1 else v+1
    check(501*q**501 > S, 'atan tail')
    return a,b+1


def frequency():
    a,b = atan(5)
    c,d = atan(239)
    l,h = (16*a-4*d)//881,-((4*c-16*b)//881)
    check(S*10 < 2805*l and 280*h < S and h-l < 2**20, 'frequency range')
    return l,h


def expminus(a,b):
    check(0 <= a <= b, 'argument order')
    k = max(0,b.bit_length()-B+3)
    l,h = a >> k,-(-b >> k)
    check(8*h <= S and 8**151*factorial(151) > S, 'Taylor majorant')
    m = n = S
    for j in range(150,0,-1):
        m,n = S+((-h*n >> B)//j), S-((l*m >> B)//j)
    m -= 1
    for _ in range(k):
        m,n = m*m >> B, -(-n*n >> B)
    check(0 <= m <= n <= S, 'exponential enclosure')
    return m,n


def validate_tail():
    e = F(2718,1000)
    check(e**(6*H)-1 > 2000*S, 'strip size')
    check(F(10,2805)*e**R/4 > 1400 and e**1400 > 2000*S, 'mesh radius')
    check(F(10,2805) > F(2719,1000)/765 and 42**2 > F(22,7)*765/2,'Cauchy constants')
    check(N//765 >= 235 and e**235 > 160000*2**316, 'Cauchy tail')


def bessel(A):
    x,y = frequency()
    z = [0]*(N+1)
    w = [0]*(N+1)
    l = h = S
    u,v = expminus(S//H,-(-S//H))
    for j in range(R*H+1):
        check(l>0, 'reciprocal')
        c = (l+S*S//h)//2
        d = -((-h-S*S//l-(S*S%l != 0))//2)
        a,b = expminus(x*c >> B, -(-y*d >> B))
        check(0 < c <= d < (S<<22) and d-c < 2**90 and b-a < 2**100, 'grid precision')
        weight = 1 if j==0 else 2
        power = a
        jump = a*a >> B
        for n in range(1,N+1,2):
            if not power:
                break
            if A[n]:
                z[n] += weight*power
                w[n] += weight*(power*c >> B)
            power = power*jump >> B
        l,h = l*u >> B,-(-h*v >> B)
    return z,w


def moments(A,Z,W):
    C = [0]*(DEG+1)
    for n in range(1,N+1,2):
        if A[n]:
            z = A[n]*(Z[n]//(2*H))
            w = n*A[n]*(W[n]//(2*H))
            n2 = n*n
            for j in range(0,DEG+1,2):
                C[j] += z
                C[j+1] += w
                z *= n2
                w *= n2
    return C


def step(P):
    return [-(4*(j//2)+1)*p + (2*P[j-1] if j else 0)
            for j,p in enumerate(P+[0])]


def jets():
    validate_tail()
    A = extend()
    Z,W = bessel(A)
    print('quadrature complete')
    C = moments(A,Z,W)
    P,x,out = [1],frequency()[0],[]
    for k in range(1,DEG+1):
        P = step(P)
        if k&1:
            y = bound = 0
            for j in range(k,-1,-1):
                y = (y*x >> B)+P[j]*C[j]
                bound = bound*650+abs(P[j])
            err = (bound<<190)+(factorial(k) << (B+k-316))
            out.append([y,err])
    check(len(out)==79 and out[0][0] > out[0][1], 'odd jets')
    return out


def encode(out):
    return (json.dumps(out,separators=(',',':'))+'\n').encode()


def controls():
    check(step([1])==[-1,2] and step([-1,2])==[1,-4,4], 'Bessel ODE')
    check(step([1,-4,4])==[-1,6,-28,8], 'Bessel odd order')
    check(expminus(0,0)[0] <= S <= expminus(0,0)[1], 'origin')
    for name,bad in [('H',55),('R',11),('N',14000)]:
        old = globals()[name]
        globals()[name] = bad
        try:
            validate_tail()
        except AssertionError as e:
            print('Detected',name,bad,'by',e.args[0])
        else:
            raise RuntimeError('missing error detection')
        finally:
            globals()[name] = old


if __name__ == '__main__':
    controls()
    data = encode(jets())
    digest = sha256(data).hexdigest()
    print('SHA-256 of jet pairs', digest)
    if '--emit' in sys.argv:
        dest = Path(sys.argv[sys.argv.index('--emit')+1])
        if dest.exists():
            check(dest.read_bytes() == data, 'preexisting output mismatch')
        else:
            with dest.open('xb') as f:
                f.write(data)
    print('PASS CP-W2-108 exact jet intervals')
