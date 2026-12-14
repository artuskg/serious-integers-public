#!/usr/bin/env python3
"""CP-W2-093. Common Fourier filter for the direct and reflected waves."""
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def verify():
    # Frequencies in Z/4, exact Gaussian integers for all coefficients.
    coeff=[2+1j,3-1j,1-2j,-1+2j]
    f=[1,-1,0,2]
    def K(v):
        return sum(x*1j**(k*v) for k,x in enumerate(f))/4
    def G(v):
        return sum(x*1j**(-k*v) for k,x in enumerate(coeff))
    for j in (-1,0,1,2):
        for lam in range(4):
            for phase in (1,1j,-1,-1j):
                E=lambda v:G(v)/phase
                first=sum(K(v)*E(j+v) for v in range(4))
                second=sum(K(v)*1j**(-(j+v)*lam)*E(j+v).conjugate()
                           for v in range(4))
                a=sum(x*f[k]*1j**(-k*j) for k,x in enumerate(coeff))
                b=sum(x*f[(lam-k)%4]*1j**(-k*j) for k,x in enumerate(coeff))
                check(first==a/phase,'direct product orientation')
                check(second==1j**(-j*lam)*(b/phase).conjugate(),'dual length and drift')
                for W in (1,1j,-1):
                    gamma=2+1j
                    t=1
                    z=1j**(lam*t)*gamma*phase/(W*(gamma*phase).conjugate())
                    left=gamma*a
                    right=W*1j**(-(t+j)*lam)*gamma.conjugate()*b.conjugate()
                    diff=(left-right)/(gamma*phase)
                    check(abs(diff-(first-z.conjugate()*second))<1e-12,
                          'normalized wave orientation')
    return 'same kernel, dual reflection, shifted conductor and center'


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

if __name__ == '__main__':
    print('Verified',verify())
    mutations('verify',[
        ('flip kernel','x*1j**(k*v)','x*1j**(-k*v)'),
        ('omit shifted conductor','(-(j+v)*lam)','(-v*lam)'),
        ('reverse dual drift','(-(j+v)*lam)','((j+v)*lam)'),
        ('lose dual conjugation','*E(j+v).conjugate()','*E(j+v)'),
        ('reverse center','first-z.conjugate()*second','first-z*second'),
    ])
    print('PASS CP-W2-093 finite controls')
