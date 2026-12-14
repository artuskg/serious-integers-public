"""Check conductor-scaled duals with every lifting divisor, including d=1."""
from cmath import exp
from math import gcd, pi, sqrt
from pathlib import Path


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def mu(n):
    ret=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            ret=-ret
            if n%p==0:
                return 0
    return ret


def verify():
    for d,r in [(7,30),(7,49),(7,55),(7,16),(1,385)]:
        m=d*r
        R=sqrt(m)
        powers={pow(3,k,7):k for k in range(6)}
        def theta(n):
            if d==1:
                return 1
            return exp(2j*pi*powers[n%7]/6) if n%7 else 0j
        tau=sum(theta(z)*exp(2j*pi*z/d) for z in range(d))
        for j in (1,3):
            # Sampled dual f(n/R)exp(-2 pi i j n/R) with strict positive support.
            F={n:(1+(n%3)/10)*exp(-2j*pi*j*n/R)
               for n in range(1,m) if R/8<n<R/4}
            left=sum(theta(k)*sum(w*exp(2j*pi*k*n/m) for n,w in F.items())
                     for k in range(m) if gcd(k,r)==1)/R**1.5
            right=0j
            for v in range(1,r+1):
                if r%v:
                    continue
                h=r//v
                inner=sum(w*theta(n//h).conjugate() for n,w in F.items() if n%h==0)
                right+=mu(v)*theta(v)/sqrt(v)*sqrt(h/R)*inner
            check(abs(left-tau/sqrt(d)*right)<1e-10,"conductor rescaling")
    # Sixth norm for the one-variable multiplier by the binomial expansion.
    for b,c in [(2+1j,-0.7), (0.8j,0.8j), (-1,0)]:
        u=0.4+0.8j
        r=1/sqrt(5)
        norm=sum(abs(u+r*(b*exp(2j*pi*k/17)+c*exp(-2j*pi*k/17)))**6
                 for k in range(17))/17
        check(norm<=(abs(u)**2+abs(b)**2+abs(c)**2)**3+1e-11, "one-coordinate sixth norm")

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
        ("reverse character", "theta(n//h).conjugate()", "theta(n//h)"),
        ("swap divisor and cofactor", "h=r//v", "h=v"),
        ("forget lifting square root", "theta(v)/sqrt(v)", "theta(v)"),
        ("omit principal conductor", "if d==1:\n                return 1", "if d==1:\n                return 2"),
        ("remove sixth contraction", "r=1/sqrt(5)", "r=1"),
    ])
    print("PASS CP-W2-141 finite controls")
