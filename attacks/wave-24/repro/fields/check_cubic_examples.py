"""Exact cubic examples, using integer arithmetic and fractions only."""
from fractions import Fraction as F
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Verification requires assertions. Run python3 -IBS fields/check_cubic_examples.py from the reproduction directory.")


def lattice():
    n = 5003
    d = 3*n*n
    assert all(n % p for p in range(2, isqrt(n)+1))
    counts = [0, 0]
    keep = []
    for u in range(55):
        for v in range(-342 if u else 1, 343):
            a = u+3*v
            assert (a**3+n*u**3) % 9 == 0
            m = (a**3+n*u**3)//9
            t = -n*a*u
            h = d*d-m*m
            if abs(d*t) >= h or abs(m*t) >= h+d*t:
                continue
            counts[0] += 1
            if isqrt(abs(m))**2 != abs(m):
                continue
            counts[1] += 1
            s = gcd(u, v)
            if isqrt(s)**2 != s:
                # Exhibit one odd exponent at an unramified prime, or
                # a unit on the simple component at 3.
                assert s in (2, 3, 5, 8, 10, 12, 18, 27, 48, 75, 108, 147, 192, 243)
                if s == 5:
                    continue
                if s in (2, 8, 10, 18):
                    continue
                assert s % 3 == 0 and isqrt(s//3)**2 == s//3
                assert ((u+v)//s) % 3
                continue
            keep.append((u, v))
    assert counts == [16581, 21]
    assert keep == [(4,-9), (5,-33), (16,-36), (20,-132), (36,-81)]
    labels = sorted(abs(v-9*u) for u, v in keep)
    assert labels == [45, 78, 180, 312, 405] and (4*len(keep))**6 < d
    print("square ideals", -d, *counts, len(keep), *labels)


def mul(a, b):
    c = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for k in (4, 3):
        for i, v in enumerate((62, 10, 1)):
            c[k-3+i] += v*c[k]
    return c[:3]


def trace(a):
    return 3*a[0]+a[1]+21*a[2]


def arcs():
    d = 12344
    p = [F(x,9258) for x in (-1810,117,253)]
    q = [F(x,9258) for x in (902,801,-167)]
    assert mul(p,[F(x,81) for x in (-59,-8,4)]) == q
    assert (2**3-2**2-10*2-62) % 13 == 0 and pow(6,6,13) == 12
    w = [F(x,3) for x in (-7,-3,1)]
    for b, u, v, n, t, f, i in [(p,6,-2,36,-2492,705616,611),
                                (q,-2,6,12,2404,249968,58)]:
        assert trace(b) == 0 and trace(mul(b,[0,1,0])) == u
        assert trace(mul(b,w)) == v
        assert -d*trace(mul(b,b))/2 == t
        assert d*trace(mul(b,mul(b,b))) == 3*n*n
        assert f*f == 4*t**3+27*d*n**4
        def poly(x):
            return d*x**3+t*x-n*n
        lo, hi = F(i,1000), F(i+1,1000)
        assert poly(lo) < 0 < poly(hi)
        assert 4*n*n < (2-hi)**2*d*lo
    x, y = sorted((F(4*2492**3,27*d*36**4), F(27*d*12**4,249968**2)))
    k = x*(1-y)/(y-x)
    assert k == F(52491327478024967,13782282780961) and k**8 > d**7
    print("arcs", -d, x, y, k)


lattice()
arcs()
