#!/usr/bin/env python3
"""CP-W2-047. Exact arithmetic, independent of other files. Python standard library."""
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


from math import comb,factorial


def walks(n):
    out=Counter()
    for path in product((-1,1),repeat=n):
        pos=[0]
        for d in path:
            pos.append(pos[-1]+d)
        out[max(pos)]+=1
    return out


def series(a,b,k,h):
    # Exponentiate h times a two-root formal log through total order k.
    L=[F(0)]+[h*F(a**j+b**j,j) for j in range(1,k+1)]
    V=[F(1)]+[F(0)]*k
    B=V[:]
    for r in range(1,k+1):
        B=[sum(B[i]*L[j-i] for i in range(j+1)) for j in range(k+1)]
        V=[x+y/factorial(r) for x,y in zip(V,B)]
    return V


def run_angulardraw2():
    a=Audit()
    W=[walks(j) for j in range(13)]
    for n in range(1,len(W)):
        for k in range(1,n+1):
            tail=sum(w for x,w in W[n].items() if x>=k)
            hi=sum(comb(n,i) for i in range(n+1) if 2*i-n>=k)
            at=sum(comb(n,i) for i in range(n+1) if 2*i-n==k)
            a.check('endpoint_reflection',tail==2*hi-at)
        paths=[]
        for path in product((-1,1),repeat=n):
            pos=[0]
            for d in path:
                pos.append(pos[-1]+d)
            paths.append(pos)
        for q in range(n+1):
            observed=Counter()
            joint=Counter()
            model=Counter()
            gap=Counter()
            for pos in paths:
                past=max(pos[:q+1])-pos[q]
                future=max(pos[q:])-pos[q]
                steps=[y-x for x,y in zip(pos,pos[1:])]
                rd=0
                acc=0
                for i in steps[:q][::-1]:
                    acc-=i
                    rd=max(rd,acc)
                fd=0
                acc=0
                for i in steps[q:]:
                    acc+=i
                    fd=max(fd,acc)
                a.check('path_reversal',past==rd and future==fd)
                if rd!=max(pos[:q+1]):
                    a.reject('same_law_wrong_path',past==max(pos[:q+1]))
                joint[past,future]+=1
                observed[max(pos)-max(pos[q:])]+=1
            for x,c in W[q].items():
                for y,d in W[n-q].items():
                    model[x,y]+=c*d
                    gap[max(0,x-y)]+=c*d
            a.check('reversal',joint==model)
            a.check('drawdown',gap==observed)
            for k in range(n+1):
                rhs=sum(v for (x,y),v in joint.items() if x<=y+k)
                a.check('price_cdf',sum(v for i,v in observed.items() if i<=k)==rhs)
            if 0<q<n:
                a.reject('omit_ties',observed[0]==sum(v for (x,y),v in joint.items() if x<y))
                a.reject('forget_future',observed==Counter({x:c*2**(n-q) for x,c in W[q].items()}))
    for x,y in product((-1,0,1),repeat=2):
        for k in (2,3,5,8,11):
            full=series(x,y,k,F(1))
            half=series(x,y,k,F(1,2))
            for j in range(k+1):
                a.check('local_exponential',full[j]==sum(x**t*y**(j-t) for t in range(j+1)))
                a.check('half_product',sum(half[i]*half[j-i] for i in range(j+1))==full[j])
    # Four angles integrate all modes of order at most two exactly.
    for b in (-2,-1,1,2):
        v=(b,0,-b,0)
        for d in range(4):
            w=v[d:]+v[:d]
            c=(1,0,-1,0)[d]
            loss=sum((s-t)**2 for s,t in zip(v,w))
            hell=sum(F((s+t)**2,2)-2*s*s for s,t in zip(v,w))
            cross=sum(2*(s+t)**2-2*s*s for s,t in zip(v,w))
            a.check('local_loss',loss==4*b*b*(1-c))
            a.check('hellinger_sign',hell==-F(loss,2))
            a.check('suffix_bias',cross==4*b*b*(1+2*c))
            if loss:
                a.reject('no_affinity_loss',hell==0)

    # Mass at a sampled point, with the optimal cells selected after the row.
    for width in (8,12,17,31,37):
        for slope in (2,3,5,11,17):
            cells=[(slope*i*i+2*i+3)%31 for i in range(width)]
            total=sum(cells)
            require(total>0,'empty')
            for count in range(1,width+1):
                best=sum(sorted(cells,reverse=True)[:count])
                for b in (1,2,3,7):
                    upper=sum(w for w in cells if w*count*b>=total)
                    lower=sum(w for w in cells if w*count>=b*total)
                    a.check('upper',b*(best-upper)<=total)
                    a.check('lower',best>=lower)
                    if best>upper:
                        a.reject('upper_without_slack',best<=upper)
            for q in (2,5,11):
                envelopes=[w+(i%q) for i,w in enumerate(cells)]
                bad=sum(w for w,t in zip(cells,envelopes) if w*q<t)
                a.check('small_cell',q*bad<=sum(envelopes))
    # A last marked mesh interval is charged at its own length.
    for q in range(1,12):
        for j in range(q+1):
            for d in range(-5,9):
                cap=F(2)**(j+d)
                volume=F(2)**(-j)
                suffix=F(2)**(q-j)
                a.check('scale_identity',volume*cap*cap*suffix==F(2)**(q+2*d))
                if j:
                    a.reject('missing_volume',cap*cap*suffix==F(2)**(q+2*d))
    # Mixed-size support. Second moments keep parity, fourth moments fit all rows.
    for t in (11,17,31,61):
        R=t**3
        A=R*t**60
        L=2*A+A//t
        degree=t**4
        early=R*degree**2
        a.check('early_width',early==R*t**8 and t**6*early<A)
        a.check('character_room',2*A+4*early<L)
        a.reject('half_boundary',2*A+4*early<=2*A)
    return a.receipt(dict(max_walk=12,coeff_order=11,max_cells=37))


EXPECTED = {'angulardraw2': '5cb6a8497eacc114c28fccf2f5987a0eeeb53105d663e1d1d6cf4a3f407a0e3e'}
MUTATIONS = [('omit equality', 'angulardraw2', 'tail==2*hi-at', 'tail==2*hi'), ('reflection direction', 'angulardraw2', 'if 2*i-n>=k', 'if 2*i-n<=k'), ('past origin', 'angulardraw2', 'max(pos[:q+1])-pos[q]', 'max(pos[:q+1])-pos[0]'), ('future end', 'angulardraw2', 'future=max(pos[q:])-pos[q]', 'future=max(pos[q:])-pos[-1]'), ('missing positive part', 'angulardraw2', 'gap[max(0,x-y)]', 'gap[x-y]'), ('future sign', 'angulardraw2', 'if x<=y+k', 'if x<=k-y'), ('log divisor', 'angulardraw2', 'a**j+b**j,j)', 'a**j+b**j,1)'), ('half exponent', 'angulardraw2', 'series(x,y,k,F(1,2))', 'series(x,y,k,F(1,3))'), ('outer factorial', 'angulardraw2', 'y/factorial(r)', 'y/r'), ('wrong lag', 'angulardraw2', 'half[j-i]', 'half[j]'), ('missing root', 'angulardraw2', 'x**t*y**(j-t)', 'x**t*y**j'), ('affinity factor', 'angulardraw2', '(s+t)**2,2', '(s+t)**2,3'), ('suffix sign', 'angulardraw2', 'cross=sum(2*(s+t)', 'cross=sum(2*(s-t)'), ('angular lag', 'angulardraw2', 'w=v[d:]+v[:d]', 'w=v'), ('upper tail', 'angulardraw2', 'if w*count*b>=total', 'if w*count>=b*total'), ('lower tail', 'angulardraw2', 'if w*count>=b*total', 'if w*count*b>=total'), ('wrong sorting', 'angulardraw2', 'sorted(cells,reverse=True)', 'sorted(cells,reverse=False)'), ('small cells', 'angulardraw2', 'if w*q<t', 'if w*q>t'), ('volume', 'angulardraw2', 'volume=F(2)**(-j)', 'volume=F(2)**j'), ('suffix exponent', 'angulardraw2', 'suffix=F(2)**(q-j)', 'suffix=F(2)**q'), ('polynomial width', 'angulardraw2', 'early=R*degree**2', 'early=R*degree'), ('transfer cost', 'angulardraw2', '2*A+4*early<L', '3*A+4*early<L')]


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
