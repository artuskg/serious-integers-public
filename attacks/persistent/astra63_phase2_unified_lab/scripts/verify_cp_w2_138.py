"""Finite Fourier model of synchronized all-character extension at 3^6."""
from cmath import exp
from math import pi,gcd
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def verify():
    R=27
    m=R*R
    f={4:1.2,5:-0.7,6:0.8}
    J=7
    roots=[exp(2j*pi*j/m) for j in range(m)]
    def e(u):
        return roots[u%m]
    unit=[n for n in f if gcd(n,m)==1]
    d=sum(f[n]**2 for n in unit)/R
    c=[0j]*m
    for n in unit:
        for j in range(1,J+1):
            for k in range(m):
                dual=sum(f[u]*e(u*(k-j*R)) for u in f)/R
                c[n*k%m]+=f[n]*e(j*n*R)*dual/(J*d)
    h=[0j]*m
    for n in unit:
        for u in f:
            a=u*pow(n,-1,m)%m
            h[a]+=f[n]*f[u]*sum(e((n-u)*j*R) for j in range(1,J+1))/(R*d*J)
    check(abs(h[1]-1)<1e-12,"constant normalization")
    check(any(abs(z)>1e-5 and gcd(a,m)>1 for a,z in enumerate(h)),
          "nonunit frequencies actually present")
    supp=[(a,z) for a,z in enumerate(h) if abs(z)>1e-14]
    check(max(abs(x-sum(z*e(a*y) for a,z in supp)) for y,x in enumerate(c))<1e-11,
          "additive synthesis from all frequency ratios")
    log={pow(2,k,m):k for k in range(486)}
    check(len(log)==486,"unit generator")
    diffs=[]
    for l in range(486):
        def psi(x):
            return exp(2j*pi*((l*log[x])%486)/486)
        S=sum(c[x]*psi(x) for x in log)/R
        g=sum(e(x)*psi(x) for x in log)/R
        diffs.append(abs(S-g)**2)
        if l==3:
            check(abs(g)<1e-12 and abs(S)>1e-5, "imprimitive Gauss at nonunit frequencies")
    exact=sum(abs(c[x]-e(x))**2 for x in log)/m
    check(abs(sum(diffs)/486-exact)<1e-11,"all-character Parseval")
    check(exact<=sum(abs(z)**2 for a,z in supp if a!=1)+1e-12,
          "positive restriction to units")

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
        ("omit nonunit dual frequencies", "for u in f:\n            a=", "for u in unit:\n            a="),
        ("desynchronize modulation", "u*(k-j*R)", "u*(k-(j+1)*R)"),
        ("reverse ratio sign", "(n-u)*j*R", "(u-n)*j*R"),
        ("discard imprimitive errors", "diffs.append(abs(S-g)**2)", "diffs.append(abs(S-g)**2 if l%3 else 0)"),
    ])
    print("PASS CP-W2-138 finite controls")
