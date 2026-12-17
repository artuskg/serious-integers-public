"""Exact local controls for the two scale comparisons and relative bins."""
from fractions import Fraction as Q
from math import factorial, gcd

if not __debug__:
    raise SystemExit("Assertions are required")
j, ell, g = 3, 5, 2
kappa = Q(12*j + ell, 12*j*(j+1))
assert kappa == Q(41, 144) and Q(1, g+1) - kappa == Q(7, 144)
assert 196 + 14*(g+1)*4 == 364
# log 2 = 2 atanh(1/3). Bound the tail by a geometric series.
r = Q(1, 3)
log2_upper = 2*sum(r**(2*i+1)/(2*i+1) for i in range(10))
log2_upper += 2*r**21/(21*(1-r*r))
e_lower = sum(Q(1, factorial(i)) for i in range(11))
assert 239 < 4 + 12*(log2_upper + 360/(7*e_lower)) < 240
print("raw coefficient 364, refined upper bound < 240, exponent", kappa)
d = 27113
assert d**2 == 735114769 and 1 <= d**2 < 2**30
samples = [(31,-4927721074,29989160), (4,-65827,399),
           (49,-74934426898,454450896), (2,-1809,-11),
           (17,235230142,-1426808)]
values = []
for a, x, y in samples:
    X, Y = x*x, d*y*y
    assert abs(X-Y) == 4*a**11 and a*a <= d
    z = Q(min(X, Y), max(X, Y))
    assert 0 < z < 1 and gcd(z.numerator, z.denominator) == 1
    values.append(z)
assert values == sorted(set(values))
lo, hi = values[0], values[-1]
slack = lo*(1-hi) - (hi-lo)
assert slack == Q(32745067491696082240507829136553,42164032538777387247519027398830600)
assert slack > 0 and lo*(1-hi) < 2*(hi-lo)
print("K=1 admits five values, K=2 excludes this set, slack", slack)
