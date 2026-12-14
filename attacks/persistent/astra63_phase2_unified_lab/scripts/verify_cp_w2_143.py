"""Log-grid aliases and normalization of the reflected quotient."""
from pathlib import Path
from cmath import exp
from math import pi, sqrt


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def verify():
    h=0.4
    y0=0.213
    t=2.7
    a=9.7
    direct=h*sum(exp(-a*(y0+j*h)**2-1j*t*(y0+j*h)) for j in range(-24,25))
    poisson=sqrt(pi/a)*sum(exp(2j*pi*k*y0/h-(t+2*pi*k/h)**2/(4*a))
                           for k in range(-12,13))
    check(abs(direct-poisson)<1e-12,"shifted Poisson aliases")
    W=exp(0.63j)
    gamma=1.4-0.7j
    phase=-0.4+0.87j
    logC=17.2
    L=13.0
    U=[1+0.2j,0.1-2j,0.6+0.6j]
    V=[-0.7+0.4j,1.2-0.3j,0.3-1.1j]
    def quotient(W,A,B):
        return 2*W*sum(2**(-j-1)*z.conjugate()*w for j,(z,w) in enumerate(zip(A,B)))/sum(
            2**(-j-1)*(abs(z)**2+abs(w)**2) for j,(z,w) in enumerate(zip(A,B)))
    A=[gamma*exp(phase)*z for z in U]
    B=[(gamma*exp(phase)*z).conjugate()*exp(-1j*(t+j/L)*logC)
       for j,z in enumerate(V)]
    w=W*exp(-1j*t*logC)*gamma.conjugate()/gamma*exp(phase.conjugate()-phase)
    expect=quotient(w,U,[z.conjugate()*exp(-1j*j*logC/L) for j,z in enumerate(V)])
    check(abs(quotient(W,A,B)-expect)<1e-12,"gamma orientation")
    check(abs(quotient(W,[W*z for z in B],B)-1)<1e-12,"positive reflection")
    x=1.2
    u,v=0.2-0.5j, 0.8+0.6j
    out=quotient(W,[sqrt(x)*u],[v.conjugate()/sqrt(x)])
    check(abs(1-out.real-abs(x*u-W*v.conjugate())**2/(x*x*abs(u)**2+abs(v)**2))<1e-12,
          "one-grid defect")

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
        ("drop grid translation", "2j*pi*k*y0/h", "0j"),
        ("drift opposite", "t+j/L", "t-j/L"),
        ("wrong gamma", "gamma.conjugate()/gamma", "gamma/gamma.conjugate()"),
        ("wrong conjugate", "x*u-W*v.conjugate()", "x*u-W*v"),
    ])
    print("PASS CP-W2-143 finite controls")
