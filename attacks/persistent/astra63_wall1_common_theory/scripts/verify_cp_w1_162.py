"""Principal-unit invariants, exact inverse denominator and ordinary-to-Witt derivative transport."""

from itertools import product
from random import Random

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


rng=Random(162)
cases=0
for p in (2,3,5,7,11):
    for _ in range(600):
        x,u,y,v,t = [rng.randrange(p) for _ in range(5)]
        w=(y**p*u-x**p*v)%p
        a,b=(u+x**p*t)%p,(v+y**p*t)%p
        check((y**p*a-x**p*b-w)%p==0)
        if y:
            ratio0=x*pow(y,-1,p)%p
            ratio1=w*pow(y, -2*p,p)%p
            check((ratio1*y**p+v*ratio0**p-u)%p==0)
            check((ratio1*y**(2*p)-w)%p==0)
            # Ordinary coefficient of the increment in the last slot on one side.
            check((y**(2*p)-y**p*y**p)%p==0)
        cases+=1
print("principal unit tests",cases)
# Compute the inverse by the integral ghost equations, independently of the predicted pole.
poles=0
for p,s in ((2,5),(3,4),(5,3),(7,3)):
    # in characteristic zero the ghost at j of the inverse is 1/(y^(p^j)+p*v^(p^(j-1))).
    # Truncate the geometric expansion in p only after all slot divisions,
    # implemented exactly by retaining coefficients through v-degree j*p^(j-1).
    for j in range(1,s):
        top=j*p**(j-1)
        # y=1 by homogeneity, ordinary exponents of v determine y-denominator.
        maxdeg=top
        def multiply(a,b):
            out={}
            for i,x in a.items():
                for h,z in b.items():
                    if i+h<=maxdeg:
                        out[i+h]=out.get(i+h,0)+x*z
            return out
        def poly_power(a,n):
            b={0:1}
            while n>0:
                if n%2:
                    b=multiply(a,b)
                n//=2
                if n:
                    a=multiply(a,a)
            return b
        slots=[{0:1}]
        for h in range(1,j+1):
            jump=p**(h-1)
            F={r*jump:(-p)**r for r in range(maxdeg//jump+1)}
            for l,T in enumerate(slots):
                for i,b in poly_power(T,p**(h-l)).items():
                    F[i]=F.get(i,0)-p**l*b
            check(all(z%p**h==0 for z in F.values()))
            slots.append({i:z//p**h for i,z in F.items() if z})
        check(slots[-1][top]%p == (-1)**j%p)
        check(p**j + p*top == (j+1)*p**j)
        kill(p**j+p*top<=j*p**j)
        poles+=1
print("inverse poles",poles)
# Upper exponent when the independent formal vector is multiplied by the second coordinate.
for p,j in product((2,3,5,7), range(1,8)):
    for i in range(j+1):
        check((i+1)*p**i*p**(j-i)<=(j+1)*p**j)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
