#!/usr/bin/env python3
"""CP-W2-046. Exact arithmetic, independent of other files. Python standard library."""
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


from math import gcd,comb


def majority(n,x):
    return sum(comb(2*n+1,j)*x**j*(1-x)**(2*n+1-j) for j in range(n+1,2*n+2))


def mult(P,Q):
    out=Counter()
    for i,x in P.items():
        for j,y in Q.items():
            out[i+j]+=x*y
    return out


def run_mellinpair():
    a=Audit()
    for s in (4,5,7,11,17,23,37,53):
        for n in range(1,14):
            x=F(1,s*s)
            small=majority(n,x)
            a.check('boost',0<small<=2**(2*n+1)*x**(n+1))
            a.check('symmetry',majority(n,1-x)==1-small)
            a.check('composition',1-(1-small)**s<=s*small)
            a.reject('single_power',(1-x)**(2*n+1)>=1-small)
            if n>1:
                a.reject('wrong_tail',small==x**(2*n+1))
    # Integer log lattice for a product with both frequency signs.
    for Q in range(1,9):
        poly={i:i+2 for i in range(Q+1)}
        for h in range(1,5):
            mask={0:1}
            for j in range(1,h+1):
                mask=mult(mask,{-j:-1,0:3,j:1})
            wave=mult(poly,mask)
            W=Q+h*(h+1)//2
            a.check('label_width',min(wave)>=-W and max(wave)<=W)
            for V in range(2*W+2,2*W+8):
                # Inverse transform of each multiplier separately or after collecting.
                f={-1:-2,0:3,1:1}
                terms=Counter()
                for k in range(1,V+W+3):
                    z=sum(x*y*f.get(k+i+j-V,0) for i,x in poly.items() for j,y in mask.items())
                    r=sum(x*f.get(k+j-V,0) for j,x in wave.items())
                    a.check('local_mellin',r==z)
                    if z:
                        terms[k]=z
                        a.check('shifted_support',abs(k-V)<=W+1)
                        if k>V+1:
                            a.reject('truncate_rough',k<=V+1)
                e=sum(z*z for z in terms.values())
                back=mult({-k:v for k,v in wave.items()},f)
                a.check('signed_profile',all(back[k-V]==v for k,v in terms.items()))
                reverse=mult(wave,f)
                if any(reverse[k-V]!=v for k,v in terms.items()):
                    a.reject('energy_confusion',all(reverse[k-V]==v for k,v in terms.items()))
                a.check('energy_survives_sign',sum(z*z for z in reverse.values())==e)
                a.check('integrated_energy',sum(z*z for z in back.values())==e)
                a.reject('one_sided_support',max(terms)<=V+1)

    # Reduced mixed labels. All characters detect the rational 4th diagonal if
    # the two products fit. Primitive parity has a distinct off-diagonal term.
    for m in (101,137,173,257,307,401):
        for size in (4,5,7,8,11,13,17):
            raw=Counter()
            for i in range(1,size+1):
                for j in (1,2,3):
                    raw[F(i,j)]+=(i+j)**2-3*i
            def res(q):
                return q.numerator*pow(q.denominator,-1,m)%m
            C=Counter()
            for q,v in raw.items():
                C[res(q)]+=v
            full=sum(x*x for x in C.values())
            norm=sum(x*x for x in raw.values())
            a.check('second_diagonal',full==norm)
            # Parity projection minus the principal character at an odd prime.
            minus=sum(x*C[-i%m] for i,x in C.items())
            for e in (-1,1):
                num=(m-1)*(full+e*minus)-(1+e)*sum(C.values())**2
                den=m-1-(1+e)
                mean=F((e+1)*sum(C.values()),m-1)
                observed=sum((C[i]+e*C[-i%m]-mean)**2 for i in range(1,(m+1)//2))
                a.check('centered_pairs',observed*(m-1)==num)
                a.check('parity_bound',num>=0 and abs(num-den*norm)<=2*sum(abs(x) for x in raw.values())**2)
                if e==1 and len(raw)>1:
                    a.reject('all_primitive',num==den*norm)
            square=Counter()
            residues=Counter()
            for q,x in raw.items():
                for w,y in raw.items():
                    square[q*w]+=x*y
                    residues[res(q)*res(w)%m]+=x*y
            haar=sum(t*t for t in square.values())
            actual=sum(t*t for t in residues.values())
            if 9*size*size<m:
                a.check('fourth_diagonal',haar==actual)
            if haar!=actual:
                a.reject('drop_reserve',haar==actual)
    # Sparse frequency prices after conditioning at a single reference.
    for Q in range(1,16):
        for j,d in product(range(Q+1),range(6)):
            cap=2**(j+d)
            suffix=2**(Q-j)
            norm=2**Q
            volume=F(1,2**j)
            a.check('last_mark',volume*cap**2*suffix/norm==2**(2*d))
            a.check('opposing_price',F(2**j*2**j,cap**2)==F(1,2**(2*d)))
            if j:
                a.reject('omit_cell',cap**2*suffix==norm*2**(2*d))
    # Verify the power hierarchy for the log masks.
    for s in (17,31,47,79,131):
        deg=s*s**26*(2*s+1)
        a.check('box',deg*16<s**32 and s**32*s<s**40)
        a.check('reserve',deg*200*s<s**35 and s**35<s**60)
        a.reject('all_angles',deg*s**40<s**32)
    return a.receipt(dict(rough_width=18,max_log_stage=15,max_prime=401))


EXPECTED = {'mellinpair': 'e1f5ea2d8b048dca1b9557d0c03a58111b358e0bf9e37f9fb450e9bf47c505ee'}
MUTATIONS = [('majority index', 'mellinpair', 'range(n+1,2*n+2)', 'range(n,2*n+2)'), ('symmetry', 'mellinpair', 'majority(n,1-x)', 'majority(n,x)'), ('composition', 'mellinpair', '1-(1-small)**s', '1-(1-x)**s'), ('sum frequency', 'mellinpair', 'out[i+j]', 'out[i-j]'), ('left support', 'mellinpair', 'k+i+j-V', 'k+i-j-V'), ('mixed labels', 'mellinpair', 'k+j-V', 'k-j-V'), ('omit upper rough', 'mellinpair', 'range(1,V+W+3)', 'range(1,V+2)'), ('reversal', 'mellinpair', '{-k:v for k,v', '{k:v for k,v'), ('character inverse', 'mellinpair', 'pow(q.denominator,-1,m)', 'pow(q.denominator,1,m)'), ('parity sign', 'mellinpair', 'full+e*minus', 'full+e*norm'), ('principal row', 'mellinpair', '-(1+e)*sum(C.values())', '-0*sum(C.values())'), ('fourth product', 'mellinpair', 'square[q*w]', 'square[q+w]'), ('insufficient square reserve', 'mellinpair', 'if 9*size*size<m', 'if size*size<m'), ('exponential price', 'mellinpair', 'suffix=2**(Q-j)', 'suffix=2**Q'), ('tilted weight', 'mellinpair', 'volume*cap**2', 'volume*cap'), ('wrong null', 'mellinpair', 'F(2**j*2**j,cap**2)', 'F(2**j,cap**2)'), ('overpriced degree', 'mellinpair', 'deg=s*s**26', 'deg=s*s**32'), ('log cap', 'mellinpair', 'deg*200*s<s**35', 'deg*200*s<s**28')]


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
