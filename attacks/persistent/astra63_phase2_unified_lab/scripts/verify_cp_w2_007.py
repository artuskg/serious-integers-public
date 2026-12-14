#!/usr/bin/env python3
"""CP-W2-007. Exact arithmetic, independent of other files. Python standard library."""
from pathlib import Path
from itertools import product, permutations
from math import comb, factorial, isqrt
import sys
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import gcd


def require(predicate, detail):
    if not predicate:
        raise ValueError(detail)


def normalize(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [normalize(a) for a in x]
    if isinstance(x, dict):
        require(all(type(k) is str for k in x), 'non-string key')
        return {k: normalize(v) for k, v in x.items()}
    require(type(x) in (str, int, bool), ('non-exact receipt entry', type(x)))
    return x


def encode(x):
    return (json.dumps(normalize(x), sort_keys=True, separators=(',', ':'), ensure_ascii=True)
            + '\n').encode('ascii')


def commitment(x):
    return sha256(encode(x)).hexdigest()


class Audit:
    def __init__(self):
        self.tests = Counter()
        self.excluded = Counter()

    def check(self, name, predicate):
        require(predicate, ('test', name, self.tests[name]))
        self.tests[name] += 1

    def reject(self, name, would_pass):
        require(not would_pass, ('missed negative control', name, self.excluded[name]))
        self.excluded[name] += 1

    def receipt(self, data):
        require(self.tests and self.excluded, 'no controls')
        return normalize(dict(results=data, checks=dict(self.tests),
                              negative_controls=dict(self.excluded)))


"""Adversarial prime selection and the transition in negative rank."""


def hinge(row, r, tau):
    return r*tau + sum(max(0, y-tau) for y in row)


def dual(row, r):
    return min(hinge(row, r, t) for t in {0, *row} if t >= 0)


def primal(row, r):
    return max(sum(c) for j in range(r+1) for c in combinations(row, j))


def log_bracket(x):
    t = (x-1)/(x+1)
    require(0 < t < 1, 'log domain')
    lo = 2*sum(t**j/j for j in range(1, 44, 2))
    return lo, lo+2*t**45/(45*(1-t*t))


def spin(a):
    # Enumerate lifts. On the order-five axis squaring exchanges
    # the two projective conjugacy classes.
    def multiply(x, y):
        i,j,k,h = x
        b,c,d,e = y
        return (i*b+j*d)%5, (i*c+j*e)%5, (k*b+h*d)%5, (k*c+h*e)%5

    identity = (1,0,0,1)
    g = [(i,j,k,h) for i,j,k,h in product(range(5), repeat=4)
         if (i*h-j*k)%5 == 1]
    root = (1,1,0,1)
    first = {multiply(multiply((h,-j,-k,i), root), (i,j,k,h))
             for i,j,k,h in g}
    first |= {tuple(-t%5 for t in x) for x in first}
    hist = Counter()
    for x in g:
        w, m = x, 1
        while w != identity:
            w = multiply(w, x)
            m += 1
            require(m <= 10, 'order')
        if m in (5, 10):
            a.check('square swaps', (x in first) != (multiply(x, x) in first))
            v = (1,1) if x in first else (2,-1)  # 1+phi and 2-phi
        else:
            v = (0 if m == 4 else 1 if m in (3,6) else 4, 0)
        hist[v] += 1
    a.check('squared trace law', hist == {(4,0):2, (1,0):40, (0,0):30, (1,1):24, (2,-1):24})
    a.check('mean', [sum(v[i]*h for v,h in hist.items()) for i in (0,1)] == [120,0])
    b = F(2236067977499, 10**12)
    c = b+F(1,10**12)
    a.check('radical', b*b < 5 < c*c)
    lo4,hi4 = log_bracket(F(4))
    lo = lo4/60 + b*log_bracket((1+b)/2)[0]/10
    hi = hi4/60 + c*log_bracket((1+c)/2)[1]/10
    a.check('entropy shift', F(130,1000) < lo < hi < F(131,1000))
    a.reject('equality harmless', hi <= 0)
    return [int(lo*10**9), int(hi*10**9)+1]


def moment(row, power, h, modulus):
    f = Counter()
    for term in product(row, repeat=power):
        key, amp = 1, 1
        for p,b in term:
            key *= pow(p,h,modulus)
            amp *= b
        if gcd(key, modulus) == 1:
            f[key%modulus] += amp
    return sum(v*v for v in f.values())


def angular(a):
    # Constant Fourier coefficient of cos^2 times a truncated log(4 cos^2).
    sq = {-2:F(1,4), 0:F(1,2), 2:F(1,4)}
    for m in range(1,51):
        weights = {2*h*s:F((-1)**(h-1),h)
                   for h in range(1,m+1) for s in (-1,1)}
        a.check('positive half', sq[0]/2 == F(1,4))
        z = sum(b*weights.get(-j,0) for j,b in sq.items())/2
        a.check('angular logarithm', z == F(1,4))
        a.reject('omit positive part', z*2 == F(1,4))
    for power in range(1,6):
        for h in range(1,6):
            m = 330*11**(power*h)+1
            for amps in [(1,2,-3,4), (2,0,3,1), (3,2,2,-2)]:
                row = list(zip([2,3,5,11],amps))
                bound = factorial(power)*sum(x*x for x in amps)**power
                exact = moment(row, power, h, m)
                a.check('ordinary moments', 0 < exact <= bound)
                a.check('no aliases', exact == moment(row,power,1,m+330))
    a.reject('short congruence assumption', moment([(2,1),(7,1)],1,1,5) <= 2)

def geometry(a):
    # Positive definiteness of the quadratic loss on a variable log interval.
    for j in range(-15,16):
        for k in range(-10,11):
            if j == k == 0:
                continue
            integral = j*j + j*k + F(k*k,3)
            a.check('quadratic form', integral == F((2*j+k)**2,4)+F(k*k,12))
            a.check('uniform coercivity', 20*integral > j*j+k*k)
    # Rational models of the phase strips, both wide and narrower than one period.
    ratios = []
    for s in [2, 3, 7, 12, 16, 47]:
        for t in [3, 4, 5, 10, 20, 64, 81, 125]:
            # |x| <= 1/t, dist(s*x,Z) <= 1/t. Integer translates of the central strip.
            width = F(1,t)
            pieces = []
            for j in range(-s-1, s+2):
                left = max(-width, (j-width)/s)
                right = min(width, (j+width)/s)
                if left < right:
                    pieces.append((left,right))
            actual = sum(y-x for x,y in pieces)
            model = width*width + width/s
            ratios.append(actual/model)
            a.check('seam measure', model <= actual <= 6*model)
            a.check('one central strip', actual >= 2*width/s)
            a.check('strip count', len(pieces) <= 3*(1+s*width))
            if t > 4*s:
                a.reject('continuum only', actual <= 4*width*width)
            if s > 4*t:
                a.reject('one peak only', actual <= 4*width/s)
    for m in range(1,61):
        # Centre log-frequency bound m, at least 6m derivatives.
        d = 6*m
        a.check('Taylor cut', 2**d*m**d <= factorial(d))
        a.reject('too few derivatives', 2**m*m**m <= factorial(m))
    return min(ratios),max(ratios)


def run_opt():
    a = Audit()
    hist = Counter()
    for row in product([-3,-1,0,2,5], repeat=4):
        for r in range(5):
            target = primal(row,r)
            hist[target] += 1
            a.check('hinge vs enumeration', dual(row, r) == target)
            a.check('fractional cube', sum(sorted([max(0,z) for z in row], reverse=True)[:r]) == target)
            if min(row) < 0 and r == 4:
                a.reject('force a negative prime', target == sum(row))
            # One common choice at two frequencies vs separately optimized choices.
            other = [row[1], -row[0], -row[3], row[2]]
            both = tuple(u+v for u,v in zip(row,other))
            a.check('common mask', dual(both,r) <= target + dual(other,r))
            a.check('paired primal', dual(both,r) == primal(both,r))
    a.reject('combine powers independently', dual((5,-5,3),1) == dual((5-5,3),1))
    for x in range(1,35):
        for u in range(1,11):
            for j in (0,1,3,5,7,10):
                z = F(j,10)
                loss = max(x-u,0)-max(x*z-u,0)
                a.check('paired loss', loss >= 0)
                if x >= 2*u:
                    a.check('interior hinge', loss >= F(x,2)*(1-z))
    for d in range(1,16):
        for norm in range(1,12):
            t0 = F(norm,d)
            c0 = F(d*d,8*norm)
            a.check('transition', 2*c0*t0 + norm/(4*t0) == F(d,2))
            a.check('stationarity', 2*c0 == norm/(4*t0*t0))
            for j in range(1,5):
                tau = F(j,3)
                a.check('unique well', 2*c0*tau + norm/(4*tau) - F(d,2) ==
                        2*c0*(tau-t0)**2/tau)
    angular(a)
    return a.receipt(dict(shift_billionths=spin(a), ratios=geometry(a), histogram=sorted(hist.items())))


EXPECTED = {'opt': '41af553afd23d233eefbd99a34c86dc688c61f77da13c6d4a444057fcea3e8fa'}
MUTATIONS = [('capacity', 'opt', 'r*tau + sum', '(r+1)*tau + sum'), ('threshold', 'opt', 'y-tau) for y', 'y+tau) for y'), ('positive part', 'opt', 'max(0, y-tau)', 'abs(y-tau)'), ('lower envelope', 'opt', 'return min(hinge', 'return max(hinge'), ('signed ranking', 'opt', 'return max(sum(c)', 'return max(sum(map(abs,c))'), ('phase average', 'opt', 'u+v for u,v', 'u-v+1 for u,v'), ('loss', 'opt', 'max(x*z-u,0)', 'max(x*z-2*u+3,0)'), ('threshold constant', 'opt', 'F(d*d,8*norm)', 'F(d*d,4*norm)'), ('dual point', 'opt', 't0 = F(norm,d)', 't0 = F(d,norm)'), ('angular sign', 'opt', '(-1)**(h-1)', '(-1)**h'), ('moment power', 'opt', 'key *= pow(p,h,modulus)', 'key *= pow(p,h-1,modulus)'), ('rotation swap', 'opt', 'else (2,-1)', 'else (2,1)'), ('log series', 'opt', 'range(1, 44, 2)', 'range(1, 44, 3)'), ('coercivity', 'opt', 'j*j + j*k + F', 'j*j - j*k + F'), ('periods', 'opt', '-s-1, s+2', '0,1'), ('Taylor degree', 'opt', 'd = 6*m', 'd = 2*m')]


def main():
    checks = excluded = killed = 0
    for name, expected in EXPECTED.items():
        result = globals()['run_'+name]()
        actual = commitment(result)
        if '--details' in sys.argv:
            print(encode(result).decode(), end='')
        require(actual == expected, (name, actual))
        nc = sum(result['checks'].values())
        nn = sum(result['negative_controls'].values())
        checks += nc
        excluded += nn
        print(name, actual, nc, nn)
    # Compile isolated single changes to the calculation. Each must be
    # detected by a mathematical assertion or change the exact result.
    kernel = Path(__file__).read_text().split('\nEXPECTED = ', 1)[0]
    for label, name, old, new in MUTATIONS:
        require(kernel.count(old) == 1 and old != new, ('mutation anchor', label))
        env = {'__name__': 'mutant'}
        exec(compile(kernel.replace(old, new), label, 'exec'), env)
        try:
            bad = env['run_'+name]()
        except ValueError:
            killed += 1
        else:
            require(commitment(bad) != EXPECTED[name], ('mutation survived', label))
            killed += 1
    print('PASS', checks, 'checks', excluded, 'negative controls', killed, 'mutations killed')


if __name__ == '__main__':
    main()
