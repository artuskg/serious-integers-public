"""Exact rational checks for the twisted cubic window. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


GRID = 10**50


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def down(x):
    return F((x * GRID) // 1, GRID)


class Interval:
    def __init__(self, low, high=None):
        self.lo = down(F(low))
        self.hi = -down(-F(high if high is not None else low))
        require(self.lo <= self.hi, "reversed interval")

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, y):
        y = box(y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-box(y))

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = box(y)
        bounds = [u * v for u in (self.lo, self.hi) for v in (y.lo, y.hi)]
        return Interval(min(bounds), max(bounds))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        require(y.lo > 0, "division needs a positive interval")
        return self * Interval(1 / y.hi, 1 / y.lo)

    def __rtruediv__(self, y):
        return box(y) / self

    def sqrt(self):
        require(self.lo >= 0, "negative radicand")
        a = isqrt((self.lo * GRID**2) // 1)
        b = isqrt((self.hi * GRID**2) // 1)
        return Interval(F(a, GRID), F(b+1, GRID))


def box(x):
    return x if isinstance(x, Interval) else Interval(x)


@lru_cache(None)
def reduced_log(x):
    """Positive atanh series. After 60 terms, bound the tail by a geometric series."""
    require(1 <= x <= 2, "log reduction")
    z = (x-1) / (x+1)
    power = box(z)
    value = box(0)
    for j in range(60):
        value += 2 * power / (2*j+1)
        power *= z*z
    return value + Interval(0, 2 * power.hi * F(9, 8) / 121)


LOG2 = reduced_log(F(2))


def point_log(x):
    require(x > 0, "log domain")
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    return reduced_log(x) + k * LOG2


def log(x):
    x = box(x)
    return Interval(point_log(x.lo).lo, point_log(x.hi).hi)


def entropy(s):
    s = box(s)
    if s.lo == s.hi == 0:
        return box(0)
    require(0 < s.lo <= s.hi < 1, "positive entropy branch")
    v = (1-s*s).sqrt()
    b = (1-v)/(2*v)
    return ((1+b)*log(1+b) - b*log(b))/LOG2


def slope(s):
    v = (1-s*s).sqrt()
    return s * log((1+v)/(1-v)) / (2*v*LOG2)


def cosine(mu, x, t=0):
    y = 2*(mu-t)
    require((y-x).lo > 0, "unclipped comparison")
    return (y-x)/(y+x)


K = entropy(".5")
G = slope(box(".6"))


def critical(r):
    return box(".25") + r*(1-K)/2


def defect(mu, r):
    return r*(1-entropy(cosine(mu, critical(r)))) - (box(".5")-mu)


def inside(name, v, a, b):
    require(F(a) < v.lo <= v.hi < F(b), name)
    print(name, "in", a, "to", b, "(strict)")


def thresholds():
    inside("K", K, ".4014135460857287303399", ".4014135460857287303400")
    inside("G(.6)", G, "1.18872", "1.18873")
    inside("entropy(.6)", entropy(".6"), ".56616", ".56617")
    require((3*box(".278")*G).hi < 1, "before saturation")
    require((2*box(".278")*G).hi < F(".67"), "defect slope")
    a = box(".2601435333884653935851836")
    b = box(".2601435333884653935851837")
    require(a.hi < b.lo, "ordered bracket")
    for r, name, start, end in (
        (a, "left defect", "-2.065e-25", "-2.064e-25"),
        (b, "right defect", "1.773e-26", "1.774e-26"),
    ):
        inside(name, defect(2*r-box(".25"), r), start, end)
    root = Interval(a.lo, b.hi)
    mu = 2*root-box(".25")
    require(mu.lo == F(".2702870667769307871703672")
            and mu.hi == F(".2702870667769307871703674"), "mu bracket")
    inside("X*", critical(root), ".3278591975798651648121685", ".3278591975798651648121687")
    require(F(".5")-F(".18") < critical(root).lo < critical(root).hi < F(".5"), "fixed shape")
    r, mu = box(".260145"), box(".27029")
    require(F(1, 8) + mu.lo/2 == r.lo < F(".26015"), "full line")
    inside("fixed slack", defect(mu, r), ".00000328811391", ".00000328811393")
    require(defect(mu, box(".26015")).lo > 0, "rounded upper exponent")

    # Independent ranges enclose the entire rectangle, including the crossing.
    r = Interval(".2601435", ".260145")
    mu = Interval(".270287", ".27029")
    delta = r*(1-K)
    x = critical(r)
    c = box(".27")
    t = F(1, 6) + delta-c
    inside("t_c", t, ".05238504", ".05238595")
    require(mu.hi < x.lo and x.hi < F(".173")+delta.lo, "first region")
    require((r*G/(2*(mu-t))).hi < F(".70959"), "second region")
    inside("second cosine", cosine(mu, c, t), ".23491", ".23493")
    inside("third cosine", cosine(mu, c+F(1, 3)-box(".346"), box(".078")), ".19822", ".19824")
    inside("critical cosine", cosine(mu, x), ".24493", ".24495")


def packing():
    offset = log(17) + box(".829")
    require((offset+box("2.008")-log(80)).hi < F("1.29"), "numerator")
    require((offset+log(80)).lo > F("8.04"), "denominator")
    require(log(12).hi < 3*F(".829") and log("154.75").hi < 3*F("1.681"), "losses")
    require(F("2.002")**2*(1-F("1.325")/672) > 4, "distance")
    require(1/F("2.002")**2 - F(4, 672) > F(".2435"), "shell")
    print("Packing comparisons checked")


def chord(A, B, p, q, abscissae, product):
    (x, y), (u, v) = p, q
    for a, b in (p, q):
        require(b*b == a**3 + A*a + B, "curve")
    require(x != u and 4*A**3 + 27*B**2 != 0, "chord hypotheses")
    roots = sorted((F(y-sign*v)/F(x-u))**2-x-u for sign in (-1, 1))
    require(roots == list(abscissae), "sum and difference")
    require(roots[0].denominator*roots[1].denominator == product, "product")
    print("Chord", *roots, "denominator product", product)


if __name__ == "__main__":
    thresholds()
    packing()
    chord(-16, 1, (11, 34), (15, 56), (F(17, 4), F(1921, 4)), 16)
    chord(-7965, -108432, (-39, 378), (F(-1101, 25), F(49518, 125)), (96, 23676), 1)
    chord(0, -1712, (33, 185), (36, 212), (12, F(156988, 9)), 9)
