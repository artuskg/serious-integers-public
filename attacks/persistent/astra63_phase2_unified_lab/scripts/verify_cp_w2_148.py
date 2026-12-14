"""Local Euler cancellation and squarefree kernel tests, with exact rationals."""
from pathlib import Path
from fractions import Fraction as F


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def roots(D,p,j):
    q=p**j
    return sum((z*z-D)%q==0 for z in range(q))


def leg(D,p):
    a=pow(D%p,(p-1)//2,p)
    return a if a<2 else -1


def polynomial(p,t,e,k):
    x=F(1,p)
    y=int(k%p!=0)
    coeff=[F(1),F(y,p)]+[F(0)]*(2*e)
    for j in range(1,e+1):
        coeff[2*j]+=(1-x)*(p-1)*p**(j-1)
    coeff[2*e+1]+=(1-x)*leg(t,p)*p**e
    return coeff


def verify():
    for p in (3,5,7):
        x=F(1,p)
        for t in (1,-1,p,-p,2):
            for e in range(3):
                for k in (0,1,p,2*p):
                    g=polynomial(p,t,e,k)
                    D=t*p**(2*e)
                    prev=1
                    for j,b in enumerate(g[1:],1):
                        r=roots(D,p,j)
                        check(b==(1-x)*(r-prev)+x*int(j==1 and k%p!=0),
                              "all local root increments")
                        prev=r
                    if t==1:
                        z=(1-x)*sum(b*x**j for j,b in enumerate(g))
                        expected=(1-x*x)*(1-F(int(k%p==0),p*(p+1)))
                        check(z==expected,"square part independent density")
        for k in (0,1):
            d=int(k%p!=0)
            target=[F(1),x*d,-2+x,F(-d)]
            g=[F(1)]
            for j in range(1,6):
                g.append((1-x)*(roots(0,p,j)-roots(0,p,j-1))+x*int(j==1)*d)
                h=g[j]-(p*g[j-2] if j>=2 else 0)
                check(h==(target[j] if j<4 else 0),"zero square Euler factor")
            check(sum(b*x**j for j,b in enumerate(target))==
                  (1-x*x)*(1-F(1-d,p*(p+1))),"zero square density")
    # Weighted square base sequence sums to the triangular number.
    for X in (9,17,128,1003):
        mass=sum(n for n in range(1,X+1) if n*n<=X)
        check(abs(2*mass-X)<=2*X**0.5,"half-density")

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
        ("omit singular even powers", "(p-1)*p**(j-1)", "p**j"),
        ("forget ramified character", "leg(t,p)*p**e", "leg(t,p)*p**e if t%p else 1"),
        ("wrong local deletion", "y=int(k%p!=0)", "y=int(k%p==0)"),
        ("wrong zero-square factor", "-2+x", "-1+x"),
    ])
    print("PASS CP-W2-148 finite controls")
