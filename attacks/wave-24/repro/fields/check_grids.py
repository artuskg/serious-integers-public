"""Check exact arithmetic and signed moment counts for cubic grids."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt, prod


def lower_grid():
    ps=[p for p in range(2,234) if all(p%d for d in range(2,isqrt(p)+1))]
    assert len(ps)==51 and prod(ps)<F(1957,720)**216 and ps[-1]<F(1957,720)**6
    assert 216+F(15*2496,360)==320
    volume=comb(51,25)*F(2340*51,216)**51/(factorial(25)*factorial(26))
    assert volume>28*10**101
    print("abstract volume floor",int(volume))


def parity_part(js,r):
    # A signed sum over one parity must cancel a sum over the other.
    # For opposite lattice p+2Z, product_{i<h}(x-p-2i) is always
    # divisible by 2^h h!. Bucket by these congruences before joining.
    # Store raw centered powers in an exact mixed radix with no carries.
    p=1-js[0]%2
    radix=2*sum(abs(x)**(r-1) for x in range(1,4*r))+2
    mods=[2**h*factorial(h) for h in range(1,r)]
    def blocks(group):
        data=[(0,tuple(0 for _ in mods))]
        for j in group:
            z=sum(j**h*radix**h for h in range(r))
            tests=[prod(j-p-2*i for i in range(h)) for h in range(1,r)]
            data=[(k+sg*z,tuple((b+sg*t)%m for b,t,m in zip(a,tests,mods)))
                  for k,a in data for sg in (-1,0,1)]
        return data
    d=defaultdict(list)
    cut=len(js)//2
    for k,res in blocks(js[:cut]):
        d[tuple(-t%m for t,m in zip(res,mods))].append(k)
    for k,res in blocks(js[cut:]):
        for z in d.get(res,()):
            yield k+z


def moment_count(r):
    # For r=1 the coordinate sum can exceed radix/2. There is no higher digit.
    # For r>=2 all signed moment sums are strictly smaller than radix in
    # absolute value, so reducing successively mod radix detects joint zero.
    indices=range(1-4*r,4*r)
    counts=Counter(parity_part(list(indices[1::2]),r))
    signed=sum(counts[-x] for x in parity_part(list(indices[::2]),r))
    assert signed%2
    return (signed-1)//2


def small_control():
    # Same finite scale as the failed extrapolation. Enumerate actual ratios.
    from itertools import product
    a=[100001+210*i for i in range(7)]
    assert all(all(x%(d*d) for d in range(2,isqrt(x)+1)) for x in a)
    assert all(gcd(x,y)==1 for x in a for y in a if x!=y)
    K=isqrt(isqrt(3*prod(a)))
    hits=Counter()
    for word in product((-1,0,1),repeat=7):
        if sum(word):continue
        u=prod(x for x,e in zip(a,word) if e==1)
        w=prod(x for x,e in zip(a,word) if e==-1)
        if u<w:hits[K*(w-u)**2<=(w+u)**2]+=1
    assert hits=={True:16,False:180}
    print("finite control",K,"last-bin hits",hits[True],"misses",hits[False])


if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable assertions")
    lower_grid()
    observed=[moment_count(r) for r in range(1,5)]
    assert observed==[196,24817,347667,788290]
    print("paired parity counts up to sign",*observed)
    small_control()
