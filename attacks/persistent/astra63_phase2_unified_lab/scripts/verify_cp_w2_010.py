#!/usr/bin/env python3
"""CP-W2-010. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact finite grids for the killed energy and the semigroup identities."""


def configs(cap, lo):
    yield ()
    for x in range(lo,cap+1):
        for t in configs(cap-x,x):
            yield (x,)+t


def mass(A):
    m = 1
    for x in set(A):
        m *= x**A.count(x)*factorial(A.count(x))
    return F(1,m)


def solve(M):
    # Integer elimination with exact Bareiss division on the augmented column.
    M = [row[:] for row in M]
    n = len(M)
    den = 1
    for j in range(n-1):
        v = M[j][j]
        require(v>0,'positive pivot')
        for i in range(j+1,n):
            for k in range(j+1,n+1):
                x,r = divmod(M[i][k]*v-M[i][j]*M[j][k],den)
                require(not r,'division')
                M[i][k] = x
        den = v
    z = [F(0)]*n
    for i in reversed(range(n)):
        require(M[i][i]>0,'invertible')
        z[i] = (F(M[i][-1])-sum(M[i][j]*z[j] for j in range(i+1,n)))/M[i][i]
    return z


def killed_grid(a,n,b):
    # Coordinates are integers in units 1/n. Omit 1,...,b-1.
    C = list(configs(n,b))
    D = {s:i for i,s in enumerate(C)}
    size = len(C)
    weights = list(map(mass,C))
    A = [[0]*size for s in C]
    edges = []
    for j,s in enumerate(C):
        A[j][j] = n
        for x in range(1,n+1-sum(s)):
            t = tuple(sorted(s+(x,)))
            child = D.get(t)
            edges.append((j,child))
            if child is not None:
                A[j][child] -= 1
                A[child][j] -= x*t.count(x)
                a.check('reversible',weights[j]==weights[child]*x*t.count(x))
        a.check('down',sum(A[j][:j])+sum(A[j][j+1:])<=0)
    for i,s in enumerate(C):
        a.check('absorbing rate',sum(A[i])==min(b-1,n-sum(s)))
        a.check('weighted symmetry',all(weights[i]*A[i][j]==weights[j]*A[j][i] for j in range(size)))
    sols = {}
    for shift in (-1,0,1,5):
        M = [[10*A[i][j]+shift*(b-1)*int(i==j) for j in range(size)]+[10*int(i==0)]
             for i in range(size)]
        z = solve(M)
        sols[shift] = z
        a.check('positive resolvent entries',min(z)>0)
        for i in range(size):
            a.check('source',sum(q*x for q,x in zip(M[i],z))==M[i][-1])
        norm = sum(w*x*x for w,x in zip(weights,z))
        energy = sum(weights[i]*(z[i]-(z[j] if j is not None else 0))**2 for i,j in edges)
        a.check('Green identity',energy+F(shift*(b-1),10)*norm==z[0])
        a.check('coercivity',energy>=F(b-1,3)*norm)
        a.reject('boundary removed',sum(weights[i]*(z[i]-z[j])**2 for i,j in edges if j is not None)==energy)
    for k,v in sols.items():
        for j,w in sols.items():
            if j>k:
                a.check('secant',(v[0]-w[0])*10 ==
                        (b-1)*(j-k)*sum(c*x*y for c,x,y in zip(weights,v,w)))
    return (n,b,len(C),sols[0][0])


def chain(a):
    # Work with total length 2. The step of the mesh is 2/n and z is
    # the formal value exp(-2t/n). No logarithms enter the computation.
    count = 0
    for n in range(3,10):
        for V in configs(n,1):
            w = n-sum(V)
            for T,z in [(F(1),F(3,4)), (F(2),F(4,5)), (F(7),F(1,2))]:
                r = z**n
                A = 1/T-(1-r)/T**2
                B = (1-r)/T**2-r/T
                Ap = -1/T**2-r/T**2+2*(1-r)/T**3
                Bp = 2*r/T**2-2*(1-r)/T**3+r/T
                a.check('constant ODE', Ap==(B-A)/T)
                a.check('endpoint ODE', Bp==(A-B)/T-B)
                # d/dT with length normalized to one.
                s = F(w,n)
                g = A+B*z**w
                birth = A*(s-(1-z**w)/T)+B*((1-z**w)/T-s*z**w)
                death = sum(F(j,n)*(A+B*z**(w+j))/(1-z**j) for j in V)
                derivative = Ap+(Bp-s*B)*z**w+g*sum(F(j,n)*z**j/(1-z**j) for j in V)
                a.check('full generator',derivative==birth+death-g)
                if V:
                    a.reject('omit death',derivative==birth-g)
                if not V:
                    a.check('vacuum',g==(1-r*r)/T-(1-r)**2/T**2)
                count += 1
    return count


def run_green():
    a = Audit()
    data = [killed_grid(a,n,b) for n in (6,8,10,12) for b in (2,3,4)]
    return a.receipt(dict(grids=data, formal_states=chain(a)))


"""Rational enclosures of the two constants by certified Simpson sums."""


def samples(q,m,T,N):
    for j in range(m*T+1):
        x = j*q//m
        p = q
        decay, ein = q,0
        for i in range(1,N+1):
            p = (-x*p)//(q*i)
            decay += p
            ein -= p//i
        y = ein-x
        require(-T*q <= y <= 0, 'negative exponential')
        h,p = q,q
        for i in range(1,N+1):
            p = (y*p)//(q*i)
            h += p
        diff = q if not j else (h-decay)*m//j
        yield j,diff,h


def run_enclose():
    a = Audit()
    q,m,T,N = 10**42,256,26,192
    a.check('mesh',q%m==0 and m*T%2==0)
    a.check('tail', F(T**(N+1),factorial(N+1)) < F(1,10**70))
    a.check('rounding', F(20*m*N*3**T,q) < F(1,10**22))
    u,v = 0,0
    prev = q+1
    for j,d,h in samples(q,m,T,N):
        a.check('positive integrands', d>0 and 0<h<=q)
        a.check('decreasing cutoff', prev>h)
        prev = h
        k = 1 if j in (0,m*T) else 2 if j%2==0 else 4
        u += k*d
        v += k*h
    vals = [F(x,3*m*q) for x in (u,v)]
    tail = 3*(T+1)*F(10,27)**T
    error = F(8*6*T,15*m**4)+tail+F(T,10**22)
    a.check('integral error',error<F(3,10**8))
    out = []
    for x in vals:
        lo,hi = (x-error)*10**8,(x+error)*10**8
        box = [lo.numerator//lo.denominator, -((-hi.numerator)//hi.denominator)]
        a.check('rational box',0<box[1]-box[0]<=8 and box[0]>10**7)
        a.reject('reversed endpoints',hi<=lo)
        out.append(box)
    return a.receipt(dict(scale=10**8, intervals=out, simpson=vals))


EXPECTED = {'green': 'bb06edb5f4eb77c525382561f9793f8740223f66806720b1ac94eb90a957eabe', 'enclose': '1a297270f636db3f1663fdeaf7c93ec92a42ed2ec0786d586bbb14a7ebdca473'}
MUTATIONS = [('repeat factorial', 'green', 'm *= x**A.count(x)*factorial(A.count(x))', 'm *= x**A.count(x)'), ('birth weight', 'green', 'A[j][child] -= 1', 'A[j][child] -= 2'), ('death weight', 'green', 'A[child][j] -= x*t.count(x)', 'A[child][j] -= x'), ('drop killing', 'green', 'A[j][j] = n', 'A[j][j] = n-min(b-1,n-sum(s))'), ('wrong arch', 'green', 'A[j][j] = n', 'A[j][j] = n+1'), ('penalty scaling', 'green', '10*A[i][j]+shift*(b-1)', '10*A[i][j]+shift*b'), ('wrong source', 'green', '+[10*int(i==0)]', '+[11*int(i==0)]'), ('first term', 'green', 'A = 1/T-(1-r)/T**2', 'A = 1/T+(1-r)/T**2'), ('second term', 'green', 'B = (1-r)/T**2-r/T', 'B = (1-r)/T**2+r/T'), ('slack shift', 'green', 'A+B*z**(w+j)', 'A+B*z**(w+2*j)'), ('birth transform', 'green', 'B*((1-z**w)/T-s*z**w)', 'B*((1-z**w)/T+s*z**w)'), ('log derivative', 'green', 'g*sum(F(j,n)*z**j', 'g*sum(F(j,n)*z**(j+1)'), ('Ein weights', 'enclose', 'ein -= p//i', 'ein -= p//(i+1)'), ('vacuum subtraction', 'enclose', '(h-decay)*m//j', '(h+decay)*m//j'), ('quadrature', 'enclose', '2 if j%2==0 else 4', '4 if j%2==0 else 2'), ('Jacobian', 'enclose', 'F(x,3*m*q)', 'F(x,2*m*q)'), ('constant norm', 'enclose', 'v += k*h', 'v += k*d')]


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
