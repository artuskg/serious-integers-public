#!/usr/bin/env python3
"""CP-W2-009. Exact arithmetic, independent of other files. Python standard library."""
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


"""Symmetric rational filters, generalized eigenvalues and two support inversions."""


ID = (1,0,0,1)
Z = (0,0,0,0)


def combine(*args):
    return tuple(sum(col) for col in zip(*args))


def scale(k,M):
    return tuple(k*x for x in M)


def multiply(X,Y):
    a,b,c,d = X
    e,f,g,h = Y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def det(M):
    return M[0]*M[3]-M[1]*M[2]


def adj(M):
    return M[3],-M[1],-M[2],M[0]


def prodmat(args):
    v = ID
    for A in args:
        v = multiply(v,A)
    return v


def filter_fraction(X,den,roots):
    def side(sign):
        terms = [combine(scale(sign*w,X),scale(n*den,ID)) for n,w in roots]
        v = prodmat(terms)
        return multiply(v,v)
    num, opp = side(1),side(-1)
    bottom = combine(num,opp)
    d = det(bottom)
    require(d > 0, 'denominator')
    return tuple(F(x,d) for x in multiply(num,adj(bottom)))


def scalar(v,roots):
    p = q = 1
    for a,b in roots:
        p *= (v.numerator*b+a*v.denominator)**2
        q *= (v.numerator*b-a*v.denominator)**2
    require(p+q > 0, 'positive scalar denominator')
    return F(p,p+q)


def rational_tests(a):
    roots = [(1,2**j) for j in range(1,5)]+[(2**j,1) for j in range(4)]+[(1,1)]*3
    a.check('half at zero', scalar(F(0),roots)==F(1,2))
    for t in range(4,513):
        x = F(t,64)
        u = scalar(x,roots)
        v = scalar(-x,roots)
        a.check('symmetric', u+v==1)
        a.check('paired dyadic factors', v <= F(1,82))
        a.check('bounds', 0 <= v < u <= 1)
        # Conjugate diag(x,-x) by a nonorthogonal triangular matrix.
        M = (t,-2*t,0,-t)
        a.check('nonorthogonal basis', filter_fraction(M,64,roots)==(u,v-u,0,v))
    for e in range(4,21):
        v = F(1,2**e)
        a.check('contact', scalar(-1+v,roots) <= v**8)
        a.reject('lost contact', scalar(-1+v,roots[:8]) <= v**8)
    # The odd reciprocal square sum times four encloses the required integral.
    def angles(q):
        y = sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(10))
        return y, y+F(1,21*q**21)
    s,t = angles(5)
    u,v = angles(239)
    lower,upper = 16*s-4*v,16*t-4*u
    a.check('Machin', 3 < lower < upper < F(22,7))
    z = F(0)
    for j in range(200):
        z += F(4,(2*j+1)**2)
        a.check('odd integral', z+F(2,2*j+3) < lower**2/2 < upper**2/2 < z+F(2,2*j+1))
    return roots


def subsets(x):
    return [y for y in range(x+1) if y&x == y]


def weight(k):
    return (-1)**k.bit_count()


def lattice(a, roots):
    bases = [(40,2,2,35),(1,1,1,0),(1,1,1,0),(-1,2,2,1)]
    # Central, two identical type-three axes, one type-five.
    tails = [(10,-2,-2,3),(17,2,2,1),(17,2,2,1),(15,-3,-3,2)]
    primes = (1,2,2,4)
    vals = {}
    for U,S in product(range(8),repeat=2):
        take = [0]+[i+1 for i in range(3) if U>>i&1]
        N = combine(*(bases[j] for j in take))
        P = combine(Z,*(tails[j] for j in take if S & primes[j]))
        a.check('metric', min(N[0],det(N)) > 0)
        T = combine(N,scale(-1,P))
        X = multiply(adj(N),scale(-1,T))
        D = det(N)
        R = filter_fraction(X,D,roots)
        a.check('metric symmetry', multiply(N,R)[1] == multiply(N,R)[2])
        a.check('projective scaling', filter_fraction(scale(3,X),3*D,roots)==R)
        vals[U,S] = R[0]+R[3]
        if not S:
            a.check('zero value at base', R==Z)
        if U.bit_count()<=1:
            a.check('comparison positive', min(T[0],det(T)) > 0)
        if U==S==7:
            a.check('full detection', det(T)<0 and F(81,82) <= vals[U,S] <= F(83,82))
            a.reject('commuting normalization', multiply(N,P)==multiply(P,N))
    delta = {(U,S):sum(weight(U^u)*weight(S^s)*vals[u,s]
                         for u in subsets(U) for s in subsets(S))
             for U,S in vals}
    for U,S in vals:
        a.check('two inversions', sum(delta[u,s] for u in subsets(U) for s in subsets(S)) == vals[U,S])
    whole = {}
    for S in range(8):
        full = vals[7,S]-sum(vals[1<<i,S] for i in range(3))+2*vals[0,S]
        whole[S] = full
        a.check('proper subtraction', full == sum(q for (u,s),q in delta.items()
                                                if u.bit_count()>1 and s&S==s))
    for r in range(4):
        surviving = sum(q for (u,s),q in delta.items() if u.bit_count()>1 and s.bit_count()>r)
        removed = sum(weight(U^u)*whole[u] for U in range(8) if U.bit_count()<=r for u in subsets(U))
        a.check('distinct prime support', surviving+removed == whole[7])
    a.reject('single axes suffice', whole[7] == 0)
    return [int(1000*vals[7,7]),int(1000*whole[7])]

def partitions(t):
    if t==0:
        yield ()
        return
    for blocks in partitions(t-1):
        yield blocks+((t-1,),)
        for j in range(len(blocks)):
            yield blocks[:j]+(blocks[j]+(t-1,),)+blocks[j+1:]


def block_weight(blocks):
    v = 1
    for B in blocks:
        v *= (-1)**(len(B)-1)*factorial(len(B)-1)
    return v


def contraction(a):
    X = [(1,2,2,0),(-2,-1,-1,1),(1,0,0,2),(-1,0,0,-2)]
    S = combine(*X)
    a.reject('all commute', multiply(X[0],X[1]) == multiply(X[1],X[0]))
    a.reject('absolute singleton', sum(abs(x[0]) for x in X)==abs(S[0]))
    values = []
    for width in range(1,5):
        parts = list(partitions(width))
        a.check('partition mass', sum(abs(block_weight(B)) for B in parts)==factorial(width))
        for positions in [tuple(range(width)),tuple(range(width))*2+(0,),tuple(range(width))+(0,1%width)]:
            want = combine(Z,*(prodmat([perm[j] for j in positions]) for perm in permutations(X,width)))
            got = Z
            for blocks in parts:
                groups = [[i for i,t in enumerate(positions) if t in C] for C in blocks]
                t = sum(len(g)>1 for g in groups)
                a.check('excess occurrences', sum(max(0,len(g)-2) for g in groups) >= len(positions)-2*width)
                v = Z
                for chosen in product(X, repeat=t):
                    word = [S]*len(positions)
                    index = 0
                    for group in groups:
                        if len(group)>1:
                            for i in group:
                                word[i]=chosen[index]
                            index += 1
                    v = combine(v,prodmat(word))
                got = combine(got,scale(block_weight(blocks),v))
            a.check('signed repeated contractions', got==want)
            values.append(got)
    return values


def run_ratio():
    a = Audit()
    roots = rational_tests(a)
    signal = lattice(a,roots)
    vals = contraction(a)
    return a.receipt(dict(signal=signal, contractions=vals))


EXPECTED = {'ratio': '5d347c175e7a6be38729d5ab00f541852476a8b8d8be7863ecce9b14d62c72d3'}
MUTATIONS = [('denominator sign', 'ratio', 'bottom = combine(num,opp)', 'bottom = combine(num,scale(-1,opp))'), ('drop square', 'ratio', 'return multiply(v,v)', 'return v'), ('numerator weight', 'ratio', 'scale(sign*w,X)', 'scale(sign,X)'), ('adjugate', 'ratio', 'M[3],-M[1],-M[2],M[0]', 'M[0],-M[1],-M[2],M[3]'), ('flat contact', 'ratio', '[(1,1)]*3', '[(1,1)]*2'), ('positive root reflected', 'ratio', 'p *= (v.numerator*b+a*v.denominator)**2', 'p *= (v.numerator*b-a*v.denominator)**2'), ('Machin scale', 'ratio', '16*s-4*v,16*t-4*u', '15*s-4*v,15*t-4*u'), ('both parity terms', 'ratio', 'z += F(4,(2*j+1)**2)', 'z += F(4,(j+1)**2)'), ('uncovered prime', 'ratio', 'if S & primes[j]', 'if S | primes[j]'), ('full sign', 'ratio', 'multiply(adj(N),scale(-1,T))', 'multiply(adj(N),T)'), ('no inclusion sign', 'ratio', 'return (-1)**k.bit_count()', 'return 1'), ('central multiplicity', 'ratio', '+2*vals[0,S]', '+vals[0,S]'), ('strict threshold', 'ratio', 's.bit_count()>r', 's.bit_count()>=r'), ('permutation sign', 'ratio', 'v *= (-1)**(len(B)-1)', 'v *= 1**(len(B)-1)'), ('singleton absolute', 'ratio', 'S = combine(*X)', 'S = combine(*(tuple(map(abs,v)) for v in X))'), ('sort a word', 'ratio', 'v = combine(v,prodmat(word))', 'v = combine(v,prodmat(sorted(word)))')]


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
