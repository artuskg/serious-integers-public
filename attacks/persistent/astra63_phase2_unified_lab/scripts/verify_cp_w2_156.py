"""Exact finite models for the signed split and the weighted dyadic implication."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def classify(D,cut):
    if D>=0 and isqrt(D)**2==D:
        return 'split'
    z=max(i for i in range(1,isqrt(abs(D))+1) if D%(i*i)==0)
    t=D//(z*z)
    return 'high' if abs(t)>cut else 'low'


def verify():
    # Independent parametrization by signed squarefree kernels.
    for t in (-29,-21,-13,-11,-1,0,1,2,7,13,14,19,21):
        target='split' if t in (0,1) else ('low' if -13<=t<=13 else 'high')
        for z in (1,2,3,4,6,10,15):
            check(classify(t*z*z,13)==target,'signed squarefree threshold')
    for X in (17,31,48,81,128):
        rows=[]
        for m in range(1,X+1):
            for h in (-2,1,5):
                a=complex((3*m+2*h)%11,h)
                b=complex(h-2,(h*m)%7)
                w=(1,1j,-1,-1j)[(h+m)%4]
                d=a-w*b.conjugate()
                cross=(w*(a*b).conjugate()).real
                delta=(a*a.conjugate()+b*b.conjugate()).real-2*cross
                check(delta==(d*d.conjugate()).real,'signed energy')
                rows.append((m,int(delta)))
        J=X.bit_length()
        left=sum(F(d,16*X*X) for m,d in rows)
        def mass(m):
            return sum(F(1,4**j)*F(1,m*m) for j in range(J)
                        if X<2**(j+1)*m and 2**j*m<=X)
        for m in range(1,X+1):
            check(1<=mass(m)*X*X<=4,'point mass dyadic coverage')
        accum=sum(mass(m)*d for m,d in rows)
        check(left<=accum/16<=4*left,'dyadic coverage and Bessel scaling')
        check(sum(F(1,4**j) for j in range(J))==
              F(4,3)*(1-F(1,4**J)),'dyadic benchmark')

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
        ("signed negative kernel", "abs(t)>cut", "t>cut"),
        ("forget square factors", "D//(z*z)", "D"),
        ("lose reciprocal phase", "(w*(a*b).conjugate()).real", "(w*a*b).real"),
        ("underscale later dyads", "F(1,4**j)*F(1,m*m)", "F(1,16**j)*F(1,m*m)"),
        ("shift benchmark", "F(4,3)", "F(3,2)"),
    ])
    print("PASS CP-W2-156 finite controls")
