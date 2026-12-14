"""Signed Laurent expansion and degree clipping, with deleted primes."""
from cmath import exp
from itertools import product
from math import prod, sqrt, factorial
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def coefficients(a, K):
    norm = sqrt(prod(1+2*x*x for x in a))
    return {v: prod(-e*x for e, x in zip(v, a) if e)/norm
            for v in product((-1, 0, 1), repeat=len(a)) if sum(map(abs, v)) <= K}


def mon(v, z):
    return prod((w if e == 1 else w.conjugate()) for e, w in zip(v, z) if e)


def verify():
    a = [0.18, -0.12, 0.07]
    B = coefficients(a, 2)
    full = coefficients(a, 3)
    H = prod(1+2*x*x for x in a)
    check(abs(sum(c*c for c in B.values()) - (1-prod(2*x*x for x in a)/H)) < 1e-12,
          "exact two-leg clipping mass")
    z0 = exp(2j*3.141592653589793/11)
    check(mon((0, -1, 1), (z0, 0j, z0**3))==0j, "absent prime kills individual mode")
    for w in ((z0, z0**2, z0**3), (z0**5, 0j, z0**6)):
        value = sum(c*mon(v, w) for v, c in full.items())
        exact = prod(1+x*(z.conjugate()-z) for z, x in zip(w, a))/sqrt(H)
        check(abs(value-exact)<1e-12, "oriented product, deleted variable")
        clipped = sum(c*mon(v, w) for v, c in B.items())
        cubic = prod(x*(z.conjugate()-z) for z, x in zip(w, a))/sqrt(H)
        check(abs(clipped-exact+cubic)<1e-12, "total degree")
    # Discrete torus, with no wrap at degree four.  Also check a cyclic
    # multiplicative character model by discrete log in F_1009.
    q = 1009
    powers = {pow(11, k, q): k for k in range(q-1)}
    check(len(powers)==q-1, "primitive root")
    angles = [exp(2j*3.141592653589793*powers[p]/(q-1)) for p in (2, 3, 5)]
    def forms(w):
        u = sum(x*(z.conjugate()-z) for z, x in zip(w, a))
        poly = sum(u**j/factorial(j) for j in range(3))
        clip = sum(c*mon(v, w) for v, c in B.items())
        check(abs(exp(u)-poly)<=abs(u)**3/6+1e-13, "real Taylor remainder")
        return abs(poly-clip)**2, abs(u)**6
    # Products through degree 4 are <1009, degree 6 can alias.
    t = [forms([z0**j for j in r]) for r in product(range(11), repeat=3)]
    c = [forms([z**j for z in angles]) for j in range(q-1)]
    check(abs(sum(x[0] for x in t)/len(t)-sum(x[0] for x in c)/len(c))<1e-11,
          "short character Gram equals torus Gram")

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
        ("numerator sign", "prod(-e*x", "prod(e*x"),
        ("wrong normalization", "1+2*x*x for x in a))", "1+x*x for x in a))"),
        ("each leg separately", "sum(map(abs, v)) <= K", "max(v.count(1), v.count(-1)) <= K"),
        ("resurrect absent prime", "if e)\n\n\ndef verify", "if e and w)\n\n\ndef verify"),
    ])
    print("PASS CP-W2-135 finite controls")
