"""CP-W2-132. Exact local cofactor involution and axis normalization."""
from fractions import Fraction as Q
from collections import defaultdict
from math import log
from cmath import exp
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def local(power,x,trace):
    # s is the formal square root of p. Keep exponents symbolic.
    a=[1,trace]
    while len(a)<=power:
        a.append(trace*a[-1]-a[-2])
    out=defaultdict(complex)
    for i in [power-1,power]:
        for h in range(min(i,1)+1):
            w=(-1)**(power-i+h)*(x.conjugate()**(power-i))*x**h
            out[i+h,i-h]+=w*a[i-h]
    return {k:v for k,v in out.items() if v}


def verify():
    # Values represented as Gaussian integers, including missing local roots.
    for u in [0,1,-1,1j,-1j]:
        for k in range(1,7):
            for a in [-2,-1,0,1,2]:
                val=local(k,u,a)
                mirror={(2*k-i,l):z.conjugate() for (i,l),z in val.items()}
                check(val==mirror,'reflected cofactor shifts')
                check(all(abs(i-k)<=1 for i,l in val),'three local positions')
    p=5
    t=.37
    G=.34-.52j
    V=.8+.43j
    k=-.41+.38j
    gamma=.7-.2j
    root=.6+.8j
    C=37*19**2
    w=root*C**(-1j*t)*gamma.conjugate()/gamma
    T=sum(z*p**(l/2)*exp(-1j*i*t*log(p)) for (i,l),z in local(3,1j,-2).items())
    V0=root*C**(-1j*t)*gamma.conjugate()*k*V.conjugate()
    left=(T*gamma*k*G).conjugate()*(T*V0)
    right=abs(T)**2*abs(k*gamma)**2*w*(G*V).conjugate()
    check(abs(T)>1e-5 and abs(left-right)<1e-11,'common axis multiplier')
    B=Q(13,5)
    L=Q(173)
    # Normalize a finite weighted cofactor block in both conventions.
    terms=[(j,Q(1,j*j)) for j in range(1,17)]
    full=sum(v for j,v in terms)
    C0=full/(B*B)
    E=full/B
    check(B*C0/(L*L)==E/(L*L),'block scaling')
    print('formal cofactor and axis identity residual',abs(left-right))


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

if __name__=='__main__':
    verify()
    mutations('verify',[
        ('wrong local complex sign','x.conjugate()**','x**'),
        ('wrong displacement','out[i+h,i-h]','out[i-h,i-h]'),
        ('opposite filter','gamma.conjugate()*k*V.conjugate()',
                           'gamma.conjugate()*k.conjugate()*V.conjugate()'),
        ('missing window','B*C0/(L*L)','C0/(L*L)')])
    print('PASS CP-W2-132 finite controls')
