#!/usr/bin/env python3
"""CP-W2-049. Exact arithmetic, independent of other files. Python standard library."""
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


from math import comb,gcd


def reflection(a):
    for n in range(1,14):
        joint=Counter()
        M=Counter()
        for path in product((-1,1),repeat=n):
            pos=top=0
            for step in path:
                pos+=step
                top=max(top,pos)
            joint[top,top-pos]+=1
            M[top]+=1
        for i in range(n+1):
            for j in range(n+1):
                h=n+i+j
                k=h//2
                val=0 if h%2 else comb(n,k)-comb(n,k+1)
                a.check('joint_count',joint[i,j]==val)
                a.check('swap',joint[i,j]==joint[j,i])
        for z in range(n+2):
            for s in range(-1,n+1):
                hidden=sum(c for (u,v),c in joint.items() if u<z and v>s)
                interval=sum(c for x,c in M.items() if s<x<=s+z)
                a.check('survival',hidden==interval)
                lost=2**n-hidden
                high=sum(c for x,c in M.items() if x>=z)
                low=sum(c for x,c in M.items() if x<=s)
                both=sum(c for (u,v),c in joint.items() if u>=z and v<=s)
                a.check('both',lost==high+low-both)
                if both:
                    a.reject('double_charge',lost==high+low)
                if z>0 and M[s+z]:
                    a.reject('drop_end',hidden==sum(c for x,c in M.items() if s<x<s+z))


def selectors(a):
    # All row costs are positive integers, and energy includes a second weight.
    for n in (4,5,7):
        for width in (4,8,11):
            raw=[[(5*j*j+17*r+2*j*r)%29 for j in range(width)] for r in range(n)]
            cost=[1+(r*r+2)%5 for r in range(n)]
            w=[1+r%3 for r in range(n)]
            v=[[w[r]*x for x in raw[r]] for r in range(n)]
            tot=list(map(sum,v))
            mean=F(sum(tot),sum(cost))
            for k in (1,2,4):
                best=[sum(sorted(row,reverse=True)[:k]) for row in v]
                for budget in range(1,sum(cost)+1,3):
                    choices=[]
                    for mask in product((0,1),repeat=n):
                        if sum(i*j for i,j in zip(mask,cost))<=budget:
                            choices.append(sum(x if m else y for m,x,y in zip(mask,tot,best)))
                    opt=max(choices)
                    for b in (2,3,7,19):
                        lower=upper=paid=0
                        for r in range(n):
                            if tot[r]*budget>=b*sum(tot)*cost[r]:
                                lower+=tot[r]
                                paid+=cost[r]
                            else:
                                lower+=sum(x for x in v[r] if k*x>=b*tot[r])
                            if tot[r]*budget*b>=sum(tot)*cost[r]:
                                upper+=tot[r]
                            else:
                                upper+=sum(x for x in v[r] if b*k*x>=tot[r])
                        a.check('row_budget',paid<=budget)
                        a.check('lower',lower<=opt)
                        a.check('upper',b*(opt-upper)<=2*sum(tot))
                        if opt>upper:
                            a.reject('no_slack',opt<=upper)
            a.check('row_scaling',mean*sum(cost)==sum(tot))


def mobius(n):
    s=1
    for p in range(2,n+1):
        if n%p==0:
            if n%(p*p)==0:
                return 0
            n//=p
            s=-s
    return s


def transfers(a):
    for m in range(9,70):
        if m%4==2:
            continue
        dlist=[i for i in range(1,m+1) if m%i==0]
        def phi(d):
            return sum(gcd(i,d)==1 for i in range(1,d+1))
        pcount=sum(phi(d)*mobius(m//d) for d in dlist)
        local=m
        for p in dlist[1:]:
            if phi(p)==p-1:
                local*=F((p-1)**2,p*p) if m%(p*p)==0 else F(p-2,p)
        a.check('primitive_count',pcount==local)
        for Y in (2,m//3,m-2):
            for d in dlist:
                for i in range(1,Y+1):
                    for sign in (-1,1):
                        count=sum((i-sign*j)%d==0 for j in range(1,Y+1) if j!=i)
                        a.check('residue_bound',d*count<=2*Y)
                        if count:
                            a.reject('all_primitive_diagonal',count==0)
                    if d>2*Y:
                        a.check('large_divisor',all((i+j)%d for j in range(1,Y+1)))
    for X in (9,13,17,21):
        pts=sorted(F(h,m) for m in range(X,2*X) for h in range(1,m) if gcd(h,m)==1)
        for x,y in zip(pts,pts[1:]+[1+pts[0]]):
            a.check('spacing',4*X*X*(y-x)>=1)
            if X*X*(y-x)<1:
                a.reject('spacing_constant',X*X*(y-x)>=1)


def zoom(a):
    for Q in range(2,11):
        for q in range(0,2*Q+2):
            delta=max(0,q-Q)
            count=F(2)**q
            for j in range(min(q,Q),Q+1):
                for d in (-2,0,1,4):
                    prefix=F(2)**(2*j+2*d)
                    upper=prefix*F(2)**(Q-j-max(j,q))
                    lower=F(2)**(Q-delta-2*j)*prefix
                    a.check('scale_match',upper==lower)
                    a.check('prefix_price',upper==F(2)**(Q+2*d-delta))
                    pieces=max(count,F(2)**j)
                    a.check('box_count',pieces*F(2)**(-j)<=F(2)**delta)
                    if q>Q:
                        a.reject('drop_zoom',upper==F(2)**(Q+2*d))


def run_jointloss2():
    a=Audit()
    reflection(a)
    selectors(a)
    transfers(a)
    zoom(a)
    return a.receipt(dict(max_walk=13,max_m=69,max_detector=7,max_width=11))


EXPECTED = {'jointloss2': '1a1c240bb6390ea7459032d1d901d506f8fe3b2a1f53ed91e29ee4995de1233b'}
MUTATIONS = [('reversed drop', 'jointloss2', 'joint[top,top-pos]', 'joint[top,pos]'), ('forget barrier', 'jointloss2', 'top=max(top,pos)', 'top=max(0,pos)'), ('reflected bridge', 'jointloss2', 'comb(n,k)-comb(n,k+1)', 'comb(n,k)+comb(n,k+1)'), ('walk parity', 'jointloss2', 'if h%2 else', 'if h%2==0 else'), ('rows at equality', 'jointloss2', 'if u<z and v>s', 'if u<=z and v>s'), ('cell ties', 'jointloss2', 'if u<z and v>s', 'if u<z and v>=s'), ('telescoping range', 'jointloss2', 's<x<=s+z', 's<=x<=s+z'), ('joint overlap', 'jointloss2', 'high+low-both', 'high+low'), ('unauthorized rows', 'jointloss2', 'zip(mask,cost))<=budget', 'zip(mask,cost))<=100*budget'), ('reverse cells', 'jointloss2', 'sorted(row,reverse=True)', 'sorted(row,reverse=False)'), ('omit upper slack', 'jointloss2', '<=2*sum(tot)', '<=0*sum(tot)'), ('row price', 'jointloss2', 'tot[r]*budget>=b*sum(tot)*cost[r]', 'tot[r]*budget*b>=sum(tot)*cost[r]'), ('reverse threshold', 'jointloss2', 'if k*x>=b*tot[r]', 'if k*x*b>=tot[r]'), ('mobius', 'jointloss2', 'phi(d)*mobius(m//d)', 'phi(d)*mobius(d)'), ('local exponent', 'jointloss2', 'F((p-1)**2,p*p)', 'F(p-1,p)'), ('prime deleted', 'jointloss2', 'F(p-2,p)', 'F(p-1,p)'), ('small modulus surcharge', 'jointloss2', 'd*count<=2*Y', 'd*count<=Y'), ('crossed spacing', 'jointloss2', '4*X*X*(y-x)', 'X*X*(y-x)'), ('skip reduction', 'jointloss2', 'if gcd(h,m)==1', 'if h<m'), ('zoom width', 'jointloss2', 'delta=max(0,q-Q)', 'delta=max(0,Q-q)'), ('last scale', 'jointloss2', 'Q-j-max(j,q)', 'Q-j-min(j,q)'), ('prefix squared', 'jointloss2', 'prefix=F(2)**(2*j+2*d)', 'prefix=F(2)**(j+2*d)'), ('missing box normalization', 'jointloss2', '<=F(2)**delta', '<=F(2)**0')]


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
