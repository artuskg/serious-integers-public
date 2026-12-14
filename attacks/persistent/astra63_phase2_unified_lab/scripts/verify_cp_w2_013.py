#!/usr/bin/env python3
"""CP-W2-013. Exact arithmetic, independent of other files. Python standard library."""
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


"""Exact band sampling, cell motion, winding, local linearization and tail indices."""


def field(order):
    # Primality by trial division. Test exact order even across composite q.
    p = order + 1
    while any(p % i == 0 for i in range(2,isqrt(p)+1)):
        p += order
    for x in range(2,p):
        z = pow(x,(p-1)//order,p)
        if all(pow(z,order//i,p) != 1 for i in range(2,order+1) if order%i == 0):
            require(pow(z,order,p) == 1,'unity')
            return p,z
    raise ValueError('missing root')


def sample(a,q,m,r):
    N,depth = q*m,(q-1)//2
    O = 2*q*N
    p,z = field(O)
    v = [pow(z,j,p) for j in range(O)]
    b = (m-1)//2
    strips = list(range(-depth,depth+1))
    f = [(k*N+d,k,d) for k in strips for d in range(-b,b+1)]
    grid = [[(r + 2*(q+1)*j + 2*q*q*i)%O for i in range(m)] for j in range(q)]
    points = sorted(sum(grid,[]))
    steps = [y-x for x,y in zip(points,points[1:]+[points[0]+O])]
    a.check('unit mass and least spacing',len(set(points))==N and min(steps)==2)
    a.check('cyclic mesh',sum(steps)==O and all(t in (2,2*q+2) for t in steps))
    a.check('square or oversampled',len(f)==q*(2*b+1)<=N)
    for s,k,d in f:
        total = sum(v[s*x%O] for x in points)%p
        a.check('grid kills all nonzero readings',total == N*int(s==0))
        if k != 0 and d == 0:
            plain = sum(v[s*2*q*x%O] for x in range(N))%p
            a.reject('plain grid at an exact carrier',plain==0)
        for e in range(-b,b+1):
            vals = [sum(v[(s-e)*x%O] for x in G)%p for G in grid]
            for h in strips:
                test = sum(c*v[(-h*N*(r+2*j))%O] for j,c in enumerate(vals))%p
                a.check('carrier recovery at every lower slot', test == N*int(k==h and d==e))
        if s:
            # A tangent vector prescribed in sample space lifts this moment only.
            trial = (pow(s*N,-1,p)*sum((s*v[(-s)*x%O])*v[s*x%O] for x in points))%p
            a.check('linear response',trial==1)
    if m%2==0:
        bad = [h*N+d for h in strips for d in range(-m//2,m//2+1)]
        a.reject('closed Nyquist interval fits in N samples',len(set(bad))<=N)
        for j,G in enumerate(grid):
            common = v[m*G[0]%O]
            a.check('collision on each progression',all(v[m*x%O]==common for x in G))
    return [q,m,r,p,z,len(f)]


def motion(a,q,m):
    # Lifted coordinates y=Nx. Cyclic piecewise constant densities of mean one.
    N = q*m
    shift = F(2,99*q)
    density = [1+shift*((i%3)-1) for i in range(N)]
    require(sum(density)==N,'total charge')
    edges = [F(0)]
    for w in density:
        edges.append(edges[-1]+w)
    def lift(y):
        k,u = divmod(y,N)
        h,v = divmod(u,1)
        return k*N+edges[h]+v*density[h]
    def inv(v):
        k,u = divmod(v,N)
        h = sum(e<=u for e in edges)-1
        return k*N+h+(u-edges[h])/density[h]
    def positions(t):
        return [inv(q*i+t+F(j*(q+1),q)) for i in range(m) for j in range(q)]
    first = positions(0)
    last = positions(q)
    a.check('one period per orbit',last==first[q:]+[y+N for y in first[:q]])
    a.check('winding number',sum(last)-sum(first)==q*N)
    for cut in [0,F(2,3),N-1]:
        a.check('jump index',sum((e-cut)//N-(s-cut)//N for s,e in zip(first,last))==q)
    for t in [F(0),F(q,7),F(q,2),F(7*q,8)]:
        pts = positions(t)
        for s,e in zip(pts,pts[1:]+[pts[0]+N]):
            a.check('ordered through seam',(e-s)*(1+shift)>=F(1,q))
        for x in (F(-1,5),F(3,5),F(N+3,7),N-1):
            for idx,y in enumerate(pts):
                i,j = divmod(idx,q)
                v = q*i+t+F(j*(q+1),q)
                frozen = x+v-lift(x)
                a.check('cumulative inverse',lift(y)==v)
                a.check('frozen displacement',abs(y-frozen)<=shift*abs(y-x))
                a.check('slot distortion',abs(y-frozen)*(1-shift)<=shift*abs(v-lift(x)))
                if y!=frozen:
                    a.reject('ignore local drift',y==frozen)
    return sum(last)-sum(first)


def run_orbit():
    a = Audit()
    frames,windings = [],[]
    for q in (1,3,5,7):
        for m in (7,8,11,12):
            for r in (0,1,q+1):
                frames.append(sample(a,q,m,r))
        windings.append(motion(a,q,9))
    for e in range(12,36):
        L = 4**e
        D = 2**e//(2*e)
        N = 3*((4*L+1)//3)
        J0,J1 = (8*L-3*D)//2+1,4*L+2*e//20
        a.check('terminal sign convention',N%3==0 and abs(N-4*L)<=1)
        for h in (-D,-D//2,0,D//2,D):
            for j in (J0,J1):
                a.check('all central shifts covered',abs(j-h-N)<=3*D)
                a.reject('wrong positive carrier on reflected index',abs(h-j-N)<=3*D)
        a.check('integrable terminal tail',L**2 < D**11)
        a.reject('unit-width displaced h tail',L**2 < 1)
        d = F(2**e,2*e)
        a.check('endpoint insertion at true order',d**2/L==F(1,4*e*e))
        a.reject('linear width preserves the second moment saving',F(L,100)**2 < L)
    return a.receipt(dict(frames=frames,windings=windings))


EXPECTED = {'orbit': 'fe3be4f948f8f047262cbffd1f25e037b88f1028608afb08304487dfea74fcbd'}
MUTATIONS = [('even alias', 'orbit', 'b = (m-1)//2', 'b = m//2'), ('flat pattern', 'orbit', '2*(q+1)*j', '2*q*j'), ('one step early', 'orbit', '2*q*q*i', '2*q*(q+1)*i'), ('mirror shift', 'orbit', 's-e', 's+e'), ('wrong inverse', 'orbit', '-h*N*(r+2*j)', 'h*N*(r+2*j)'), ('origin frozen', 'orbit', 'r+2*j', '2*j'), ('differential sign', 'orbit', 's*v[(-s)', '-s*v[(-s)'), ('monodromy step', 'orbit', 'last = positions(q)', 'last = positions(q-1)'), ('drop wrap', 'orbit', '[y+N for y in first[:q]]', '[y for y in first[:q]]'), ('zero phase', 'orbit', 'sum(first)==q*N', 'sum(first)==0'), ('winding sign', 'orbit', '(e-cut)//N-(s-cut)//N', '(s-cut)//N-(e-cut)//N'), ('cumulative slot', 'orbit', '(u-edges[h])/density[h]', '(u-edges[h])*density[h]'), ('silent deformation', 'orbit', 'x+v-lift(x)', 'x+v+x'), ('insufficient exterior window', 'orbit', 'abs(j-h-N)<=3*D', 'abs(j-h-N)<=2*D'), ('carrier miscentred', 'orbit', '3*((4*L+1)//3)', '3*((4*L+1)//3)+3'), ('insufficient tail', 'orbit', 'L**2 < D**11', 'L**2 < D**4'), ('remove width saving', 'orbit', 'F(2**e,2*e)', 'F(2**e,1)')]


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
