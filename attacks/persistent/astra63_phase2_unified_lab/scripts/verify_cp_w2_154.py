"""Balanced direct cross. Conductor inversion versus one free periodic variable."""
from math import gcd,lcm
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def divs(n):
    return [j for j in range(1,n+1) if n%j==0]


def mu(n):
    t=1
    for p in range(2,n+1):
        if n%p==0:
            n//=p
            if n%p==0:
                return 0
            t=-t
    return t


def phi(n):
    return sum(gcd(n,j)==1 for j in range(1,n+1))


def verify():
    data={i:(i*i+3*i)%11-5 for i in range(1,42)}
    target={i:(2*i*i+1)%7-2 for i in range(1,52)}
    for m in (5,9,15,21,25,35):
        for r in divs(m):
            d=m//r
            if not mu(r):
                continue
            for s in (-1,1):
                expected=phi(d)*sum(x*y for i,x in data.items() for j,y in target.items()
                          if i!=j and gcd(i*j,m)==1 and (j-s*i)%d==0)
                score=0
                for k in range(-100,101):
                    if not k:
                        continue
                    for i,x in data.items():
                        if gcd(i,r)!=1:
                            continue
                        j=s*i+k*d
                        if j not in target or j==i or gcd(j,r)>1:
                            continue
                        for l in divs(i):
                            for h in divs(d):
                                if (j-s*i)%(abs(k)*lcm(h,l))==0:
                                    score+=mu(l)*mu(h)*(d//h)*x*target[j]
                check(expected==score,"offdiagonal with gcd and totient")
            for i in data:
                if gcd(i,m)>1:
                    continue
                # All nonprimitive terms classified by conductor and both exclusions.
                count=sum(sum(mu(j)*phi(e//j) for j in divs(e)) for e in divs(d))
                check(count==phi(d),"primitive cofactor regrouping")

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
        ("put plus diagonal back", "or j==i or", "or False or"),
        ("forget gcd sieve", "mu(l)*mu(h)", "int(l==1)*mu(h)"),
        ("missing shift dilation", "abs(k)*lcm(h,l)", "lcm(h,l)"),
        ("forget totient", "mu(h)*(d//h)", "int(h==1)*d"),
        ("omit odd branch", "j=s*i+k*d", "j=i+k*d"),
    ])
    print("PASS CP-W2-154 finite controls")
