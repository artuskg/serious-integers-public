#!/usr/bin/env python3
"""CP-W2-052. Exact arithmetic, independent of other files. Python standard library."""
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


from math import comb


def walks(a):
    def strict(n):
        return comb(n-1,(n-1)//2) if n else 1
    def weak(n):
        return comb(n,n//2)
    for n in range(1,13):
        law=Counter()
        for w in product((-1,1),repeat=n):
            x=[0]
            for dx in w:
                x.append(x[-1]+dx)
            q=x.index(max(x))
            law[q]+=1
            a.check('strict_past',all(x[i]<x[q] for i in range(q)))
            a.check('weak_future',all(x[q]>=x[i] for i in range(q+1,n+1)))
            last=n-x[::-1].index(x[q])
            if q<last:
                a.reject('last_hit',x.index(max(x))==last)
        for k in range(n+1):
            a.check('attainment',law[k]==strict(k)*weak(n-k))
            if k>0 and k%2==0:
                a.reject('weak_both',law[k]==weak(k)*weak(n-k))
        a.check('normalized',sum(law.values())==2**n)


def records(a):
    # X_j(w)<=X_i(t)+u-loss, with i<=j, includes the on-axis score.
    for n in range(6,21):
        for peak in range(2,n):
            x=[12*(peak-abs(peak-i))+(i%3) for i in range(n+1)]
            for u in (1,2,3,4):
                slack=u+1
                table=[]
                for j in range(n+1):
                    table.append((x[j],j,j,0))
                    for i in range(j+1):
                        loss=(j-i)%5
                        table.append((x[i]+u-loss,j,i,loss))
                top=max(t[0] for t in table)
                early=min(t[1] for t in table if t[0]>=top-slack)
                late=max(t[1] for t in table if t[0]>=top-slack)
                a.check('ceiling',top<=max(x)+u)
                a.check('earliest',early<=x.index(max(x)))
                if late>peak:
                    a.reject('arbitrary_max',late==peak)
                for val,j,i,loss in table:
                    if val>=top-slack:
                        a.check('prefix_time',x[i]>=max(x)-slack-u and i<=j)
                        a.check('angular_loss',loss<=u+slack)
    # Number of last-mark grid points times the tilted tail for one point.
    for i in range(13):
        for j in range(i,17):
            cells=F(2)**(j-i)
            mean=F(2)**(j-i)
            bound=F(2)**(2*(j-i))
            a.check('mesh_payment',cells*mean==bound)
            if i<j:
                a.reject('omit_cells',mean==bound)


def angular(a):
    def unit(n):
        return ((1,0),(0,1),(-1,0),(0,-1))[n%4]
    def mul(x,y):
        return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def norm(z):
        return z[0]*z[0]+z[1]*z[1]
    for n in range(1,14):
        for center in range(4):
            budget=[F((j+2)%4+1,n+3) for j in range(1,n+1)]
            x=y=paid=F(0)
            for j,d in enumerate(budget,1):
                h,k=unit(center*j+1)
                u,v=mul((d*h,d*k),unit(-center*j))
                x+=u/j
                y+=v/j
                paid+=d/j
                a.check('aligned',x==0 and y==paid)
                a.check('triangle',x*x+y*y<=paid*paid)
                if center%2 and j%2:
                    a.reject('wrong_center',mul((d*h,d*k),unit(center*j))[1]==d)
        for index in range(4):
            z=[unit(j*index) for j in range(n)]
            left=norm((sum(x for x,_ in z),sum(y for _,y in z)))
            right=n+2*sum((n-j)*unit(j*index)[0] for j in range(1,n))
            a.check('fejer',left==right)
            a.check('positive',right>=0)
    for h in (F(1,100),F(1,3),F(1),F(7),F(31,3),F(60)):
        n=int(100*(1+h))
        a.check('order',n*n>4*10*max(F(1),2*n*h))
        a.check('margin',F(n+1,2)>=F(n,2))
    # Complete isometric character blocks at all four grid points.
    for q in range(1,14):
        z=[(k*q%11,q-2*k) for k in range(4)]
        energy=sum(norm(v) for v in z)
        samples=[]
        for t in range(4):
            wave=[mul(c,unit(-t*j)) for j,c in enumerate(z)]
            samples.append(norm((sum(x for x,_ in wave),sum(y for _,y in wave))))
        a.check('grid_energy',sum(samples)==4*energy)
        for level in (1,7,80,130,360):
            count=sum(x>=level for x in samples)
            a.check('grid_count',level*count<=4*energy)
            if level*count>energy:
                a.reject('drop_period',level*count<=energy)


def run_earlyphase():
    a=Audit()
    walks(a)
    records(a)
    angular(a)
    return a.receipt(dict(max_walk=12,max_tree=20,max_grid=13))


EXPECTED = {'earlyphase': 'd9c4790e53c097cf35062f94467a665abe93371e70b8281fc14154f061aaf99a'}
MUTATIONS = [('walk indexing', 'earlyphase', 'q=x.index(max(x))', 'q=n-x[::-1].index(max(x))'), ('strict past', 'earlyphase', 'strict(k)*weak(n-k)', 'weak(k)*weak(n-k)'), ('future ties', 'earlyphase', 'strict(k)*weak(n-k)', 'strict(k)*strict(n-k)'), ('support symmetry', 'earlyphase', 'comb(n,n//2)', 'comb(n,max(0,n//2-1))'), ('earliest rule', 'earlyphase', 'early=min(', 'early=max('), ('omit loss', 'earlyphase', 'x[i]+u-loss', 'x[i]+u+loss'), ('wrong ascent', 'earlyphase', 'loss=(j-i)%5', 'loss=(i-j)%5-5'), ('prefix prefix', 'earlyphase', 'x[i]>=max(x)-slack-u', 'x[i]>=max(x)+slack-u'), ('last marked slot', 'earlyphase', '(x[i]+u-loss,j,i,loss)', '(x[i]+u-loss,i,j,loss)'), ('mesh width', 'earlyphase', 'cells=F(2)**(j-i)', 'cells=F(2)**j'), ('suffix second', 'earlyphase', 'mean=F(2)**(j-i)', 'mean=F(2)**(i-j)'), ('prefix square', 'earlyphase', '2*(j-i)', '(j-i)'), ('phase direction', 'earlyphase', 'unit(center*j+1)', 'unit(1-center*j)'), ('imaginary', 'earlyphase', 'unit(center*j+1)', 'unit(center*j)'), ('harmonic payment', 'earlyphase', 'y+=v/j', 'y+=v'), ('phase budget', 'earlyphase', 'paid+=d/j', 'paid+=d'), ('Fejer lag', 'earlyphase', '(n-j)*unit(j*index)', '(n+j)*unit(j*index)'), ('Fejer symmetry', 'earlyphase', 'right=n+2*sum', 'right=n+sum'), ('order price', 'earlyphase', '100*(1+h)', '2*(1+h)'), ('half width', 'earlyphase', 'F(n+1,2)>=F(n,2)', 'F(n+1,2)>=F(n,1)'), ('grid frequencies', 'earlyphase', 'unit(-t*j)', 'unit(-t)'), ('count threshold', 'earlyphase', 'level*count<=4*energy', 'level*count<=energy')]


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
