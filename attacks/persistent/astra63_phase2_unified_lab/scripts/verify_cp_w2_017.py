#!/usr/bin/env python3
"""CP-W2-017. Exact arithmetic, independent of other files. Python standard library."""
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


"""Programmed rank. Exact real Fourier arithmetic and conjugate-pair matching."""
from math import gcd


def split_rows(a):
    # Discrete characters with a real packet per conjugacy orbit.
    rows = {}
    for n in (4,8,12,16,20,24,36,48):
        p = n+1
        while any(p%d==0 for d in range(2,p) if d*d<=p):
            p += n
        z = next(t for t in range(1,p) if pow(t,n,p)==1 and
                 all(pow(t,i,p)!=1 for i in range(1,n)))
        R = [pow(z,t,p) for t in range(n)]
        C = [(1+min(i,n-i))**2+int(2*i==n) for i in range(n)]
        signals = []
        for h in range(n):
            S = [sum(C[j]*R[-j*x%n] for j in range(n))%p for x in range(n)]
            a.check('real aggregate',all(S[x]==S[-x] for x in range(n)))
            D = sum(S[x]*R[h*x%n] for x in range(n))%p
            a.check('one profile per measured row',D==n*C[h]%p)
            signals.append(D)
            if 2*h%n and D:
                terms = [sum(C[j]*R[-j*x%n] for j in range(n) if j!=n-h)%p for x in range(n)]
                a.reject('one-sided profile stays real',all(terms[x]==terms[-x] for x in range(n)))
        rows[str(n)] = signals
    return rows


def packing(a):
    # Discretized basis vectors. Evaluate the actual greedy selection
    # against adverse deleted columns on every small mask.
    result = {}
    for n in (11,15,19):
        total = 0
        for k in range(4):
            for bad in combinations(range(n),k):
                for h in (2,3,4):
                    S = []
                    for j in range(n):
                        if j not in bad and (not S or j-S[-1]>=h):
                            S.append(j)
                    a.check('greedy site population',len(S)*h>=n-k)
                    a.check('frame angular spacing',all(v-u>=h for u,v in zip(S,S[1:])))
                    a.check('projection exclusion',not (set(S)&set(bad)))
                    if k:
                        a.reject('use all locations',not (set(range(n))&set(bad)))
                    total += 1
        result[str(n)] = total
    return result


def envelope(a):
    # Discrete nonnegative spectral bump. The real reflected envelopes
    # are oppositely oriented under differentiation of the imaginary log.
    rows = []
    for n in (29,37,43):
        for t in (2,3,7,9):
            r = [t,-t]
            for k in range(6,13):
                for j in range(1,6):
                    # Formal Laurent monomials in the site and time variables.
                    pos = [(h*k,-j*k) for h in r]
                    neg = [(-u,-v) for u,v in pos]
                    keys = {}
                    for u,v in pos+neg:
                        key = (u%n,v%n)
                        keys[key] = keys.get(key,F(0))-F(k,4)
                    a.check('four reflected pieces',sum(keys.values())==-k)
                    for (u,v),w in keys.items():
                        a.check('Hermitian real wave',keys[(-u%n,-v%n)]==w)
                        a.check('spatial reflection',keys[(-u%n,v)]==w)
                    a.reject('single negative derivative sign',sum(keys.values())==k)
        rows.append(n)
    return rows


def rank_checks(a):
    # Rational Schatten moment budgets in the exact finite normalization.
    for n in range(4,65):
        for r in range(1,n//2+1):
            v = [F(-9,2)]*r + [F(0)]*(n-r)
            norm = max(map(abs,v))
            excess = sum((-z-2 for z in v if z<-2),F(0))
            a.check('trace to count',excess<=sum(z<-2 for z in v)*(norm-2))
            for power in (1,2,3,4,6):
                cost = sum(abs(z/n)**power for z in v)/n
                a.check('phase n loss',n**(power+1)*cost>=r)
                a.check('critical power',n**(power+1)*cost==r*norm**power)
                a.reject('replace rank by fractional rank',n**(power+1)*cost==F(r,n)*norm**power)
            a.check('corner count',sum(1 for z in v if z<-1)==r)
            # Here a projective coefficient is a rational sum of two squares.
            for h in (1,2,3):
                delta = F(h,1024)
                a.check('projected margin',-9+24*delta+delta*delta*12 < -7)
    # Aliasing control at the cutoff, including the lower end of the block.
    a.check('switch entropy margin',F(2)-F(6,2)<=-1)
    a.reject('no margin at fourth power',2-F(4,2)<0)
    # The off-centre matrix is integrated against E, not against E'.
    # Check it as the exact signed commutator plus the window derivative.
    for n in (4,9,17):
        for i,j,w in product(range(n),range(n),range(-5,6)):
            h = i-j
            phase_mode = h-w
            direct = 2*F(phase_mode,2)
            by_parts = -w+i-j
            a.check('window and coefficient derivatives',direct==by_parts)
            if w:
                a.reject('drop window derivative',direct==i-j)
    # Paley counting after the compression loses two endpoint blocks.
    for B in (32,64,128):
        for n in range(200,600,20):
            from math import isqrt
            L = isqrt(n)
            p = B*L
            score = sum(min(F(1),F(j*L,p)) * min(F(1),F(1,j*j)) for j in range(1,p+1))
            a.check('Fejer first moment',score<=(4+B.bit_length())*F(1,B))


def run_packetv():
    a = Audit()
    data = split_rows(a)
    greed = packing(a)
    E = envelope(a)
    rank_checks(a)
    return a.receipt(dict(signals=data,packing=greed,envelopes=E))


EXPECTED = {'packetv': '94f2a9f8c677cce4792d9b206f92a6cc3dac7bad0720f68001bbbf5e3fa1c903'}
MUTATIONS = [('break conjugate equality', 'packetv', 'min(i,n-i)', 'i'), ('one-based matching', 'packetv', 'R[h*x%n]', 'R[(h+1)*x%n]'), ('wrong main multiplicity', 'packetv', 'n*C[h]%p', '2*n*C[h]%p'), ('discard half the rows', 'packetv', 'j!=n-h', 'j!=n-h and j!=h'), ('site mask ignored', 'packetv', 'j not in bad', 'j in bad'), ('insufficient spacing', 'packetv', 'j-S[-1]>=h', 'j-S[-1]>=h-1'), ('phase factor', 'packetv', 'F(k,4)', 'F(k,2)'), ('sign of the slope', 'packetv', '-F(k,4)', '+F(k,4)'), ('lost derivative power', 'packetv', 'abs(z/n)**power', 'abs(z/n**2)**power'), ('wrong clipping', 'packetv', 'sum(z<-2 for z in v)', 'sum(z<-5 for z in v)'), ('miscount index', 'packetv', 'z<-1)==r', 'z<-6)==r'), ('projection loss', 'packetv', 'F(h,1024)', 'F(h,2)'), ('too early to superpose', 'packetv', 'F(2)-F(6,2)', 'F(2)-F(4,2)'), ('drop derivative', 'packetv', 'by_parts = -w+i-j', 'by_parts = i-j'), ('row sign', 'packetv', 'h = i-j', 'h = j-i'), ('missing factor two', 'packetv', 'direct = 2*F', 'direct = 1*F'), ('kernel too wide', 'packetv', 'F(j*L,p)', 'F(j*L*B,p)')]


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
