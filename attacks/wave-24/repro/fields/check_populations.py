"""Exact controls for rational populations. Python 3.10+, standard library."""
from fractions import Fraction
from math import comb, gcd


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def form(j, n):
    return fib(j+1)*n+fib(j)


def gap(m):
    def hit(r):
        return 1-Fraction(comb(m-r, 15), comb(m, 15))
    return Fraction(599, 24)-2*hit(1)-2*hit(2)-(m-2)*hit(3)


if not __debug__:
    raise RuntimeError("enable assertions")
for n, j in enumerate((6, 4, 3, 1)):
    assert form(j, n) % 4 == 0
for n in (2, 3, 7, 101):
    for i in range(1, 26):
        a, b, h = [form(i+k, n) for k in range(3)]
        assert gcd(a, h) == 1 and a+b == h
        for j in range(i+1, 26):
            minor = a*form(j+2, n)-form(j, n)*h
            assert abs(minor) == fib(j-i)*(n*n-n-1)
            assert fib(j-i) % gcd(a, form(j, n)) == 0
print("modulo four and minor controls passed")
for m in range(15, 27):
    print(m, gap(m))
assert min(gap(m) for m in range(15, 26)) == Fraction(31, 120)
assert gap(26) == -Fraction(521, 1560)
