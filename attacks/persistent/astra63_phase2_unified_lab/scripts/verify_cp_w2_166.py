"""Exact cancellation of gcd profiles in consecutive square-divisor ranges."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt,gcd
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def prime(n):
    return n>1 and all(n%j for j in range(2,isqrt(n)+1))


def transfer(profile,R,H):
    mass=Counter()
    out=Counter()
    for d in range(H,0,-1):
        mass[d]=profile[d]-sum(mass[j] for j in range(2*d,H+1,d))
        ps=[p for p in range((R+d-1)//d,(2*R+d-1)//d) if p>H and prime(p)]
        check(ps,'transfer support')
        for p in ps:
            out[d*p]+=F(mass[d],len(ps))
    return out


def verify():
    H=12
    start=512
    original=Counter()
    transported=Counter()
    boundary=Counter()
    profile=Counter()
    for i in range(3):
        R=start*2**i
        current=Counter({r:(r*r+7*r+3)%11-6 for r in range(R,2*R)})
        original.update(current)
        for d in range(1,H+1):
            profile[d]+=sum(w for r,w in current.items() if not r%d)
        new=transfer(profile,2*R,H)
        block=Counter(current)
        block.update(boundary)
        block.subtract(new)
        check(all(R<=r<4*R for r in block),'local support')
        for q in range(1,H+1):
            counts=Counter()
            for r,w in block.items():
                counts[gcd(q,r*r)]+=w
            check(not any(counts.values()),'origin cancellation at every gcd')
        transported.update(block)
        boundary=new
    transported.update(boundary)
    check(all(original[r]==transported[r] for r in set(original)|set(transported)),
          'exact transport sum')
    # Invert arbitrary weights on the maximal square divisor.
    g=[0]+[int(z>=23)*((z*z+2*z)%7-3) for z in range(1,140)]
    lam=[0]*len(g)
    for z in range(1,len(g)):
        lam[z]=g[z]-sum(lam[d] for d in range(1,z) if not z%d)
        check(sum(lam[d] for d in range(1,z+1) if not (z*z)%(d*d))==g[z],
              'square part inversion')

# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("forget all previous ranges", "profile[d]+=sum", "profile[d]=sum"),
        ("wrong transfer sign", "block.subtract(new)", "block.update(new)"),
        ("no multiple inversion", "mass[d]=profile[d]-sum", "mass[d]=profile[d]+sum"),
        ("use wrong divisor in carrier", "out[d*p]", "out[p]"),
        ("miss final correction", "transported.update(boundary)", "transported.update({})"),
    ])
    print("PASS CP-W2-166 finite controls")
