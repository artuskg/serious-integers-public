#!/usr/bin/env python3
"""CP-W2-003. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact Fourier and contact tests for the exterior correction. No floating point."""


def conv(A, B):
    z = [0]*(len(A)+len(B)-1)
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            z[i+j] += x*y
    return z


def contact(a):
    # On the circle coordinate z, take the arc from -i to i through 1.
    # 1-Phi is ((1-B(z/i))(1-B(z/(-i))))^q with B(z)=z^K.
    tests = []
    for K, q in product((1, 3, 5, 7), range(2, 9)):
        u = [1]
        for _ in range(q):
            u = conv(u, [1]+[0]*(2*K-1)+[1])
        a.check('contact coefficients', len(u) == 2*q*K+1 and sum(u) == 2**q)
        for side in (-1, 1):
            g = [x*(-1)**(j//2)*side**j for j, x in enumerate(u)]
            for h in range(q):
                a.check('vanishing jet', sum(x*j**h for j, x in enumerate(g)) == 0)
            a.reject('extra jet', sum(x*j**q for j, x in enumerate(g)) == 0)
            # Tail integral times pi, up to a sign. Odd indices avoid the diagonal.
            support = [(j, x) for j, x in enumerate(g) if x]
            for d in range(1, 24, 2):
                for n in (4*q*K+d, -4*q*K-d):
                    tail = sum(F(x, n-j) for j, x in support)
                    rem = sum(F(x*j**q, (n-j)*n**q) for j, x in support)
                    a.check('exact tail cancellation', tail == rem)
                    a.check('decay power', abs(tail)*abs(n)**(q+1) <=
                            2*sum(abs(x)*j**q for j, x in support))
                    if d == 1:
                        a.reject('zero leakage', tail == 0)
                        tests.append([K, q, side, n, tail])
    return tests


def cycle(a, size, start):
    # The involution on the group ring is implemented by reversing exponents
    # before evaluation, not by complex conjugating an element of the prime field.
    P = 65537
    zeta = pow(3, (P-1)//size, P)
    a.check('root', pow(zeta, size, P) == 1 and pow(zeta, size//2, P) == P-1)
    roots = [pow(zeta, j, P) for j in range(size)]
    rec = pow(size, -1, P)
    def fourier(x, sign=-1):
        return [sum(b*roots[(sign*i*j) % size] for j, b in enumerate(x)) % P
                for i in range(size)]
    def prodv(x, y):
        return [i*j % P for i, j in zip(x, y)]
    def sub(x, y):
        return [(i-j) % P for i, j in zip(x, y)]
    def plus(x, y):
        return [(i+j) % P for i, j in zip(x, y)]
    def reverse(x):
        return [x[-j] for j in range(size)]
    def spectrum(K, points, q):
        out = []
        for i in range(size):
            u = 1
            for t in points:
                v = (roots[K*(i-t) % size]+2*roots[(K+1)*(i-t) % size]+
                     roots[(K+2)*(i-t) % size])*pow(4, -1, P)
                u = (u*pow(1-v, q, P)) % P
            out.append((1-u) % P)
        return out
    # Inputs include overlapping and repeated atoms.
    for points in ([5], [3, 4], [3, 3], [6, 9, 7], [5, 6, 7, 7]):
        mask = spectrum(4, points, 1)
        for j in points:
            a.check('no spacing needed', mask[j] == 1)
        for j, v in enumerate(fourier(mask)):
            if j < 4 or j > 6*len(points):
                a.check('one-sided frequencies', v == 0)
        if len(points) > 1:
            a.reject('linear holes', all(sum(spectrum(4, [h], 1)[j] for h in points) %
                                         P == 1 for j in points))
    K, q, end = 4, 2, size//9
    ones = [1]*size
    inside = [int(min(j, size-j) < end) for j in range(size)]
    phi = spectrum(K, [end, -end], q)
    barphi = reverse(phi)
    theta = prodv(inside, sub(ones, phi))
    b = prodv(sub(ones, inside), sub(phi, ones))
    barb = reverse(b)
    a.check('exterior identity', plus(ones, b) == plus(theta, phi))
    data = [(j**3 + 31*j + int(j == end)*77 + int(j == 2)*109) % P for j in range(size)]
    spec = fourier(data)
    a.check('DFT inverse', [v*rec % P for v in fourier(spec, 1)] == data)
    width = size//16
    filt = [int(abs(j-start) <= width) for j in range(size)]
    def synthesis(f):
        return [v*rec % P for v in fourier(prodv(spec, f), 1)]
    pos, neg = synthesis(filt), synthesis(reverse(filt))
    new = plus(data, plus(prodv(b, pos), prodv(barb, neg)))
    for j in range(size):
        if inside[j] or j in (end, size-end):
            a.check('fixed interior and endpoints', new[j] == data[j])
    a.reject('drop conjugate branch', new == plus(data, prodv(b, pos)))
    a.reject('swap exterior side', new == plus(data, plus(prodv(barb, pos), prodv(b, neg))))
    hat = fourier(new)
    base = fourier(prodv(plus(theta, phi), data))
    high, dual = fourier(b), fourier(barb)
    def correction(j, u, v):
        return sum(u[(j-k) % size]*v[k]*spec[k] for k in range(size))*rec % P
    for j in range(size):
        v = correction(j, high, sub(filt, ones))
        w = correction(j, dual, reverse(filt))
        a.check('signed transfer', (base[j]+v+w) % P == hat[j])
    for j in range(start-width//2, start+K//2+1):
        shifted = fourier(phi)
        for i, v in enumerate(shifted):
            if v:
                a.check('back inside', 0 <= j-i <= start)
        for k in range(size):
            dist = min(abs(k-j), size-abs(k-j))
            if not filt[k] or filt[-k]:
                a.check('edge error separation', dist >= width//2)
    for j in range(start-2*width+1):
        inds = [k for k in range(size) if filt[k] or filt[-k]]
        a.check('low leakage separation', min(min(abs(k-j), size-abs(k-j))
                                               for k in inds) >= width)
    a.reject('wrong shift', all(start+1-i <= start for i, x in
                                enumerate(fourier([1]*size)) if x))
    return [size, start, end, hat[start-2:start+3]]


def run_exterior():
    a = Audit()
    jets = contact(a)
    data = [cycle(a, n, n//3+j) for n in (128, 256) for j in (0, 1)]
    return a.receipt(dict(tails=jets, grids=data))


EXPECTED = {'exterior': '2123d57bc8d0e6ff1195add80070d29c68b6764a2b766255a7e253dc745a8418'}
MUTATIONS = [('contact sign', 'exterior', '[0]*(2*K-1)+[1]', '[0]*(2*K-1)+[-1]'), ('one fewer zero', 'exterior', 'range(q):\n            u = conv', 'range(q-1):\n            u = conv'), ('wrong residual', 'exterior', 'F(x*j**q, (n-j)*n**q)', 'F(x*j**q, (n+j)*n**q)'), ('shift wrong way', 'exterior', 'u*pow(1-v, q, P)', 'u*pow(1+v, q, P)'), ('drop mirror', 'exterior', 'prodv(barb, neg)))', 'prodv(barb, pos)))'), ('omit exterior mask', 'exterior', 'prodv(sub(ones, inside), sub(phi, ones))', 'prodv(inside, sub(phi, ones))'), ('one direction missing', 'exterior', 'w = correction(j, dual, reverse(filt))', 'w = 0'), ('wrong convolution', 'exterior', 'u[(j-k) % size]', 'u[(j+k) % size]'), ('too far past edge', 'exterior', 'start+K//2+1', 'start+K+2'), ('only first negative', 'exterior', 'for t in points:', 'for t in points[:1]:'), ('miss complementary frequency', 'exterior', 'reverse(filt))\n    new', 'filt)\n    new'), ('wrong tail origin', 'exterior', 'abs(j-start) <= width', 'abs(j-start) <= width-2')]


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
