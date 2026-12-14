"""Primitive two-sided Gram and real/complex synthesis tests."""
from cmath import exp
from math import pi, gcd
from itertools import product
from pathlib import Path


def check(v, msg):
    if not v:
        raise AssertionError(msg)


def inverse_gram(m, u, v, parity):
    if gcd(u*v, m)>1:
        return 0
    total = 0
    for d, mu, phi in [(1,1,1), (5,-1,4), (7,-1,6), (35,1,24)]:
        total += mu*phi*((u-v)%d == 0)
        total += mu*phi*parity*((u+v)%d == 0)
    return total/2


def verify():
    # CRT at m=35. Primitive on each factor means nonzero dual frequency.
    m=35
    indices=[(1,1),(2,1),(1,2),(3,2),(2,3),(5,1),(7,3),(1,17),(17,1)]
    for parity in (-1,1):
        rows=[]
        for i,j in product(range(1,4),range(1,6)):
            if (-1)**(i+j)!=parity:
                continue
            def value(n):
                if gcd(n,m)>1:
                    return 0j
                def log(p,g):
                    return next(k for k in range(p-1) if pow(g,k,p)==n%p)
                return exp(2j*pi*(i*log(5,2)/4+j*log(7,3)/6))
            rows.append([value(p)*value(q).conjugate() for p,q in indices])
        G=[[inverse_gram(m,p*s,r*q,parity) for r,s in indices] for p,q in indices]
        for i,j in product(range(len(indices)),repeat=2):
            direct=sum(row[i]*row[j].conjugate() for row in rows)
            check(abs(direct-G[i][j])<1e-10, "all conductor divisors and both signs")
        b=[(-1)**i/(i+1) for i in range(len(indices))]
        V=[sum(row[i]*sum(x.conjugate()*c for x,c in zip(row,b)) for row in rows)
           for i in range(len(indices))]
        check(max(abs(v-sum(x*c for x,c in zip(g,b))) for v,g in zip(V,G))<1e-10,
              "dual vector recovers Gram action")
        check(G[5][5]==0 and G[6][6]==0, "deleted diagonal")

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
        ("omit opposite parity branch", "mu*phi*parity", "0*mu*phi*parity"),
        ("ignore proper conductors", "total/2", "total/2 if total>10 else 0"),
        ("drop denominator swap", "p*s,r*q", "p*r,s*q"),
        ("omit dual conjugation", "x.conjugate()*c", "x*c"),
    ])
    print("PASS CP-W2-136 finite controls")
