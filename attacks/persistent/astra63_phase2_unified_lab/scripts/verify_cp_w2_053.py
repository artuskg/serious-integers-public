#!/usr/bin/env python3
"""CP-W2-053. Exact arithmetic, independent of other files. Python standard library."""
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


def anchor(a):
    # Coordinates u=x/(2 pi), h/pi=u-sign(u), phi/pi=l*u+c on [-1,1].
    # theta_0/pi=phi/pi-tau(u) with integral d. The boundary h vanishes.
    def primitive(t):
        y=t%1
        return y*(1-y)/2
    def equal(x,y):
        return (x-y)%2==0
    for l in (F(3,2),F(2),F(11,4),F(14,3),F(19,5)):
        for c,gamma in product((F(i,12) for i in range(12)),repeat=2):
            points=[(k+gamma-c)/l for k in range(-8,9) if abs(k+gamma-c)<l]
            h=sum((x-1 if x>0 else x+1) for x in points)
            h_right=sum((x-1 if x>=0 else x+1) for x in points)
            cost=(primitive(l+c-gamma)-primitive(-l+c-gamma))/l
            a.check('one_sided',equal(h,h_right))
            a.check('unwrapped',h==1-2*((c-gamma)%1)-cost)
            for shift in (1,2,3):
                a.check('modular_ambiguity',equal(h-2*shift,h))
                a.reject('unwrapped_shift',h-2*shift==1-2*((c-gamma)%1)-cost)
            if 0 in points:
                a.reject('midpoint',equal(h,h_right+1))
            for d in (F(0),F(1,7),-F(4,5)):
                lhs=h+2*c-d
                main=2*gamma+1-d
                a.check('jump',equal(lhs,main-cost))
                a.reject('root_sign',equal(lhs,main-1-cost))
                if cost:
                    a.reject('saw_omission',equal(lhs,main))
                if d:
                    a.reject('anchor_correction',equal(lhs,main+2*d-cost))
            # The offset can prescribe any main phase.
            for omega in (F(1,2),F(5,3)):
                phase=((omega-1+c)/2)%1
                a.check('offset',equal(2*phase+1-c,omega))


def alias(a):
    for l in range(2,28):
        for gap in range(1,l+1):
            jmax=4*l-gap
            for r in (-7,-2,-1,1,2,7):
                height=l-F(gap,16)
                least=min((j*F(1,2)+2*r*height)*(1 if r>0 else -1)
                          for j in (-jmax,0,jmax))
                a.check('slope',least>=F(3,8)*abs(r)*gap)
                a.check('minimum',least==2*abs(r)*height-F(jmax,2))
                if abs(r)==1:
                    a.reject('endpoint',4*l<=jmax)
                    a.reject('no_gap',2*height-2*l>0)
                    a.check('resonance',2*l*r+F(-4*l*r,2)==0)
    for k in range(2,16):
        # k!/(a r)^(k+1) by integration of y^k exp(-a r y).
        for scale in (1,3,7):
            v=F(1,scale)
            for r in range(1,k+1):
                v*=F(r,scale)
            a.check('shift_integral',v*scale**(k+1)==factor(k))
            if scale>1:
                a.reject('drop_normal',v*scale**k==factor(k))


def factor(k):
    v=1
    for i in range(1,k+1):
        v*=i
    return v



def taper(a):
    # Convolution for a band ending at T, with r steps of fair smoothing.
    for r in range(1,12):
        for T in range(2*r+2,2*r+15):
            v=[F(int(1<=n<=T-r)) for n in range(T+2)]
            for j in range(r):
                v=[(v[n]+v[n-1])/2 for n in range(T+2)]
            a.check('support',v[0]==v[-1]==0 and v[T]>0)
            a.check('mass',sum(v)==T-r)
            a.check('plateau',all(w==1 for w in v[r+1:T-r+1]))
            a.reject('no_taper',sum(v)==T)
            full=pay=cap=F(0)
            for n in range(1,T+1):
                a.check('binomial',v[n]*2**r==sum(comb(r,k) for k in range(r+1)
                                                  if 1<=n-k<=T-r))
                a.check('reflection',v[n]==v[T+1-n])
                a.check('budget',0<=v[n]<=1)
                full+=F(1,n)
                pay+=v[n]/n
                if n<=r or n>T-r:
                    cap+=F(1,n)
                a.check('partial_loss',0<=full-pay<=cap)
                if n<=r:
                    a.reject('missing_end',full-pay==0)
            # Check exact attenuation at z=i and z=-1, including the full phase.
            x,y=quadrant(v)
            u,w=quadrant([0]+[1]*(T-r))
            a.check('suppression',2**r*(x*x+y*y)==u*u+w*w)
            a.check('antipode',sum((-1)**n*z for n,z in enumerate(v))==0)
            for k in range(r):
                u,w=F(u-w,2),F(u+w,2)
            a.check('orientation',(x,y)==(u,w))
            if y:
                a.reject('reverse',(x,y)==(u,-w))


def quadrant(v):
    return sum(v[0::4])-sum(v[2::4]),sum(v[1::4])-sum(v[3::4])


def prefix(a):
    for h in range(1,9):
        top=2**h
        vec=[(17*i+5)%13-6 for i in range(top)]
        for end in range(top+1):
            k=end
            parts=[]
            while k>0:
                width=k&-k
                parts.append((k-width,k))
                k-=width
            a.check('binary_count',len(parts)<=h+1)
            a.check('binary_grid',all(i%(j-i)==0 for i,j in parts))
            sums=[sum(vec[i:j]) for i,j in parts]
            a.check('recovery',sum(sums)==sum(vec[:end]))
            a.check('prefix_square',sum(sums)**2<=(h+1)*sum(x*x for x in sums))
            if sum(sums)**2>sum(x*x for x in sums):
                a.reject('forget_blocks',sum(vec[:end])**2<=sum(x*x for x in sums))
    # Antipodal roots in the fourth roots of unity.
    for root in range(4):
        second=(root+2)%4
        determinant=(root+second)%4
        a.check('fix_det',(determinant-2*root)%4==2)
        z=(1,0,-1,0)
        for h in range(1,17):
            k=[F(0)]*4
            k[root*h%4]+=1
            k[second*h%4]+=1
            x,y=quadrant(k)
            sign=(determinant+2)*(h//2)%4
            a.check('trace_power',(x,y)==((0,0) if h%2 else
                     (2*z[sign],2*z[(sign-1)%4])))
            if h%2==0:
                a.reject('erase_squares',x==y==0)


def run_quantized2():
    a=Audit()
    anchor(a)
    alias(a)
    taper(a)
    prefix(a)
    return a.receipt(dict(taper=11,max_slope=27,denominator=12))


EXPECTED = {'quantized2': 'b927a1315f58625091931d366c5b11f4eb3096e7fef034f9d726a727e03ab029'}
MUTATIONS = [('saw value', 'quantized2', 'h==1-2*((c-gamma)%1)-cost', 'h==1-2*((c+gamma)%1)-cost'), ('root sign', 'quantized2', '2*gamma+1-d', '2*gamma-d'), ('jump sign', 'quantized2', 'x>0 else x+1', 'x>0 else x-1'), ('saw integral', 'quantized2', 'y*(1-y)/2', 'y*(1+y)/2'), ('offset phase', 'quantized2', '(omega-1+c)', '(omega+1-c)'), ('prescribed slope', 'quantized2', '(k+gamma-c)/l', '(k-gamma-c)/l'), ('saw sign', 'quantized2', 'equal(lhs,main-cost)', 'equal(lhs,main+cost)'), ('drop anchor', 'quantized2', 'lhs=h+2*c-d', 'lhs=h+2*c'), ('gap loss', 'quantized2', 'jmax=4*l-gap', 'jmax=4*l'), ('wrong frequency', 'quantized2', 'j*F(1,2)', 'j*F(1,1)'), ('Poisson order', 'quantized2', '2*r*height', 'r*height'), ('shift side', 'quantized2', '1 if r>0 else -1', '1 if r<0 else -1'), ('derivative size', 'quantized2', 'F(gap,16)', 'F(gap,4)'), ('vertical integral', 'quantized2', 'v=F(1,scale)', 'v=F(1)'), ('binomial endpoint', 'quantized2', '1<=n<=T-r', '1<=n<=T-r+1'), ('smoothing', 'quantized2', 'v[n]+v[n-1]', 'v[n]-v[n-1]'), ('plateau width', 'quantized2', 'v[r+1:T-r+1]', 'v[r:T-r+1]'), ('binomial lag', 'quantized2', '1<=n-k<=T-r', '1<=n+k<=T-r'), ('harmonic payment', 'quantized2', 'pay+=v[n]/n', 'pay+=v[n]'), ('harmonic edge', 'quantized2', 'n<=r or n>T-r', 'n<r and n>T-r'), ('phase orientation', 'quantized2', 'F(u+w,2)', 'F(u-w,2)'), ('attenuation', 'quantized2', '2**r*(x*x+y*y)', '2**(r+1)*(x*x+y*y)'), ('dyadic blocks', 'quantized2', 'parts.append((k-width,k))', 'parts.append((0,k))'), ('dyadic price', 'quantized2', '(h+1)*sum(x*x', '1*sum(x*x'), ('root pairing', 'quantized2', '(root+2)%4', '(root+1)%4'), ('prime squares', 'quantized2', '(determinant+2)*(h//2)', 'determinant*(h//2)')]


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
