#!/usr/bin/env python3
"""CP-W2-014. Exact arithmetic, independent of other files. Python standard library."""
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


from itertools import combinations_with_replacement

"""Local multiband tests. Exact discrete Fourier coefficients and entropy budgets."""
from math import comb


def dirichlet(v,r):
    w = Counter()
    for i,n in v.items():
        for j in range(-r,r+1):
            w[i+j] += n
    return w


def frame(a,q,P,s):
    N = q*P
    m = P+P//5
    m += 1-m%2
    J = range(-(q//2),q//2+1)
    co = dirichlet({0:1},m//2)
    for step in range(4+2*s):
        co = dirichlet(co,1)
    B = max(co)
    W = sum(co.values())
    a.check('total Fourier mass',W==m*3**(4+2*s))
    a.check('odd box and symmetry',min(co)==-B and m%2==1)
    a.check('strict excess',m*q>N)
    a.check('separate bands or single carrier',q==1 or 2*(B+2)<N)
    if q==1:
        a.check('all terminal h shifts disjoint',4*(B+2)<3*N)
    for d in range(-B,B+1):
        a.check('coefficient contraction',0<co[d]*m<=W)
        a.check('conjugate reflection',co[d]==co[-d])
    for k in J:
        for t in J:
            rows = [0]*m
            for d,w in co.items():
                z = d+(k-t)*N
                if abs(z)<=B:
                    rows[z%m] += w
            # A constant residue vector is exactly the cardinal response.
            for r,score in enumerate(rows):
                a.check('dual carrier and residue',score*m==int(k==t)*W)
            if t!=k:
                a.reject('wrong carrier reproduces a spike',sum(rows)==W)
    # A low notch removes only the affected DFT bins. Test full carrier response.
    ell = 3
    cut = [d for d in co if abs(d)<=ell]
    omitted = Counter()
    for d in cut:
        omitted[d%m] += co[d]
    a.check('rank of removed part',len(omitted)==2*ell+1)
    for r in range(m):
        keep = sum(j for i,j in co.items() if i%m==r and abs(i)>ell)
        a.check('rank perturbation restores cardinality',(keep+omitted[r])*m==W)
        if omitted[r]:
            a.reject('mask is invisible without correction',keep*m==W)
    # Mean square sampling inequality checked using deterministic integer vectors.
    for z in range(21):
        v = Counter()
        cost = 0
        for d,w in co.items():
            f = ((z+1)*(d+1)**2+d)%47-23
            v[d%m] += w*f
            cost += f*f
        a.check('Parseval upper',m*m*sum(t*t for t in v.values())<=cost*W**2)
    return dict(q=q,N=N,m=m,band=B,mass=W,largest=max(co.values()))


def run_entropy():
    a = Audit()
    frames = [frame(a,q,p,s) for q in (1,3,5) for p in (128,137,150,161) for s in (1,3,5)]
    for M in range(1,8):
        for n in range(7):
            count = sum(1 for _ in combinations_with_replacement(range(M),n))
            a.check('ordered multiset count',count == comb(M+n-1,n))
            if n>=2 and M>=2:
                a.reject('charge ordered locations',count == M**n)
    for P in (1,3,7,19):
        for j in range(7,37):
            # Conservative estimates: N=2^j and log-order-power exponent.
            N = 2**j
            s = (P+8)*j
            a.check('far negative leakage',N**P * N**3 < 4**(2*s))
            a.reject('fixed power sufficient for every degree',N**P < 2**5)
    passed = []
    for q in (1,3,5,7):
        for v in range(101,150):
            alpha = F(v,100)
            b = alpha/(2*q)
            a.check('band threshold',2*q*b>1)
            best = (alpha-1)/(2*alpha)
            a.check('limiting exponent',(F(1,2)-best)*alpha==F(1,2))
            for d in range(1,100,2):
                k = best*F(d,100)
                gamma = F(1,4)+k*alpha/(2*(alpha-1))
                slack = ((gamma-k)*alpha-gamma)/8
                gain = (gamma-k)*(alpha-slack)-gamma*(1+slack)-gamma*slack
                a.check('lost slots and two rank budgets',gain>0)
                a.check('RMS gap',0 < k < gamma < F(1,2))
                a.reject('more than price permits',(F(1,2)-best-F(1,10000))*alpha>F(1,2))
            if v in (101,121,149):
                passed.append([q,b,best,slack,gain])
    # The terminal index envelope is asymmetric in j before reflection.
    for h in range(-100,101):
        for j in range(390,405):
            a.check('strict terminal separation',abs(j-h)>F(7,10)*400)
            if h>=96 and j<395:
                a.reject('three quarters including the endpoint',abs(j-h)>300)
    return a.receipt(dict(frames=frames,limits=passed))


EXPECTED = {'entropy': '024a947d216ebcf41923c2e55b3c77f38787fb20386160ee2d338ad831e55e8b'}
MUTATIONS = [('off-centre', 'entropy', 'range(-r,r+1)', 'range(-r,r)'), ('missing cell', 'entropy', 'm += 1-m%2', 'm += 0'), ('one extra power', 'entropy', 'range(4+2*s)', 'range(5+2*s)'), ('reflected pairing', 'entropy', 'd+(k-t)*N', 'd+(k+t)*N'), ('carrier not demodulated', 'entropy', 'd+(k-t)*N', 'd'), ('top frequency absent', 'entropy', 'if abs(z)<=B:', 'if abs(z)<B:'), ('wrong lower index', 'entropy', 'rows[z%m]', 'rows[z%(m-1)]'), ('wrong rank', 'entropy', 'len(omitted)==2*ell+1', 'len(omitted)==2*ell'), ('double count notch', 'entropy', 'abs(i)>ell', 'abs(i)>=ell'), ('false Parseval gain', 'entropy', 'cost*W**2', 'cost*W'), ('label atoms', 'entropy', 'comb(M+n-1,n)', 'M**n'), ('insufficient decay', 'entropy', 's = (P+8)*j', 's = 1'), ('too many frequencies', 'entropy', '2*q*b>1', '2*q*b>2'), ('lost factor two', 'entropy', '(alpha-1)/(2*alpha)', '(alpha-1)/alpha'), ('outside RMS regime', 'entropy', 'gamma = F(1,4)', 'gamma = F(1,2)'), ('lose a whole band', 'entropy', '(alpha-slack)', '(alpha-1)'), ('wrong terminal margin', 'entropy', 'F(7,10)*400', 'F(3,4)*400')]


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
