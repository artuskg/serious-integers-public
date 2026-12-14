"""Intrinsic recovery of a primitive sum from one Frey canonical height."""
from fractions import Fraction as Q
from math import comb, gcd
from sympy import factorint
from mpmath import mp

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


mp.dps = 220


def scale(a, b, law):
    m, i, j = law
    return m*(a*b*(a+b))**i*(a*a+a*b+b*b)**j


def real_packet(a, b, law):
    N = scale(a, b, law)
    X, V = N**4+1, N*N
    check(gcd(X, a*b) == gcd(X-a*V, a+b) == 1)
    x = mp.mpf(X)/V
    phi = mp.mpf(0)
    w = mp.mpf(1)/4
    # Direct duplication, independently of the mean-value formula.
    for k in range(N.bit_length()+70):
        phi += w*mp.log1p((a*b)/(x*x))
        w /= 4
        x = (x*x+a*b)**2/(4*x*(x-a)*(x+b))
    check(w*N**2 < mp.mpf(2)**(-130))
    K = a*(mp.ellipe(-mp.mpf(b)/a)/mp.ellipk(-mp.mpf(b)/a)-1)
    x0 = mp.mpf(X)/V
    check(abs(2*x0*phi-K) < a*b/(x0-a)+mp.mpf(2)**(-120))
    H = mp.log(X)/2+phi
    check(0 < mp.exp(H/2)-N < mp.mpf(1)/3)
    return N, H


def Kmid(a, b, K):
    t = Q(b)/(a+b)
    check(0 < t <= Q(1, 2))
    u = Q(1)
    top, bot = Q(0), Q(0)
    for j in range(K):
        top += u/(2*j+2)
        bot += u
        u *= Q((2*j+1)**2, (2*j+2)**2)*t
    return b*top/bot


def read(H, law):
    N = int(mp.nint(mp.exp(H/2)))
    if N < 20:
        return next((a, 1) for a in range(1, 4) if scale(a, 1, law) == N)
    x = mp.mpf(N**4+1)/(N*N)
    obs = 2*x*(H-mp.log(N**4+1)/2)
    target = Q(int(mp.nint(obs*1024)), 1024)
    lo, hi = 1, N
    while lo <= hi:
        b = (lo+hi)//2
        if scale(b, b, law) > N:
            hi = b-1
            continue
        low, high = Q(b), Q(N)
        for j in range(2*N.bit_length()+22):
            z = (low+high)/2
            if scale(z, b, law) <= N:
                low = z
            else:
                high = z
        check(high-low < Q(1, 10**5*N))
        val = Kmid(low, b, N.bit_length()+16)
        if abs(target-val) < Q(1, 28):
            a = (low+Q(1, 2)).numerator//(low+Q(1, 2)).denominator
            check(scale(a, b, law) == N)
            return a, b
        if target > val:
            lo = b+1
        else:
            hi = b-1
    raise AssertionError((N, target))


for N in range(2, 800):
    t = Q(1, 4*N**4)+Q(1, 8*N-4)
    check(t < Q(1, 4*N))
    r = t+Q(1, 1024*N*N)
    check(N*r/(1-r) < Q(1, 3))
    if N >= 20:
        eps = Q(1, 2*N-1)+Q(2*N**4+2, 512*N**4)+Q(2, 512)
        check(eps < Q(1, 28))
check(Q(2, 28)**2 < Q(1, 128))
for i in range(1, 9):
    for j in range(8):
        for k in range(1, 101):
            t = Q(k, 200)
            dlog = 1/t-(i*(1-2*t)/(t*(1-t))-j*(1-2*t)/(1-t+t*t))/(3*i+2*j)
            check(dlog >= 2/(3*t))
            check(1-1/(2*(1-t)*dlog) >= Q(1, 4))
            if k > 80:
                kill(1-Q(3, 4)*t/(1-t) >= Q(2, 3))
cases = [(1, 1), (2, 1), (3, 1), (4, 1), (3, 2), (5, 1), (27, 5),
         (29, 28), (18, 5), (61, 37), (128, 1), (199, 197)]
laws = [(1, 1, 0), (1, 1, 1), (972, 2, 2)]
for a, b in cases:
    for law in laws:
        N, H = real_packet(a, b, law)
        for sign in (-1, 1):
            check(read(H+mp.mpf(sign)/(512*N*N), law) == (a, b))
        kill(read(H, law) == (b, a) and a != b)
for law in [(1, 1, 1), (972, 2, 2)]:
    N, H = real_packet(582, 455, law)
    M, G = real_packet(1153, 105, law)
    check(M == N and H > G)
    check(read(H-mp.mpf(1)/(512*N*N), law) == (582, 455))
    check(read(G+mp.mpf(1)/(512*N*N), law) == (1153, 105))
    kill(2*(H-G)*N*N < mp.mpf(1)/28)
    print(f"scale {N}, first normalized gap {mp.nstr(2*(H-G)*N*N, 18)}")
check(scale(3, 2, laws[0]) == scale(5, 1, laws[0]) == 30)
for p in (2, 3, 5, 7, 11, 13):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
