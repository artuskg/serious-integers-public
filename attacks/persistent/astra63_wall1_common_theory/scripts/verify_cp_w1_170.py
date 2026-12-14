"""Split-prime construction, heights, Witt degrees and explicit tower comparisons."""
from math import ceil, comb, prod
from fractions import Fraction as Fr
from sympy import Poly, symbols, factorint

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


x = symbols('x')
counts = []
kill(Poly(x**4+2*x*x+9,x).is_irreducible)
for f in (x*x+1, x**4+1, x**4-2*x*x+9, x**3-2, x**4-2):
    pol = Poly(f,x)
    check(pol.is_irreducible)
    a = 1
    c = int(pol.eval(a))
    F = 30*abs(c*int(pol.discriminant()))
    g = Poly(f.subs(x,a+F*c*x).expand()/c,x,domain='ZZ')
    check(g.eval(0)==1 and all(int(t)%F == 0 for t in g.all_coeffs()[:-1]))
    seen = {}
    pos = {}
    for i in range(1,51):
        y = abs(int(g.eval(i)))
        fac = factorint(y)
        check(prod(q**b for q,b in fac.items()) == y)
        for q,b in fac.items():
            p = int(q)
            check(F%p != 0)
            check(g.diff().eval(i) % p != 0)
            check(pol.eval(a+F*c*i)%p == 0)
            if f == x*x+1:
                kill(p%4 != 1)
            if f == x**4+1:
                kill(p%8 != 1)
            t = (a+F*c*i)%p
            for h in range(1,4):
                v = int(pol.eval(t))
                t -= (v//p**h*pow(int(pol.diff().eval(t)),-1,p)%p)*p**h
                check(pol.eval(t)%p**(h+1)==0)
                kill(pol.eval(t+p**h)%p**(h+1)==0)
            for h in range(1,b+1):
                seen.setdefault((p,h), set()).add(i%p**h)
                pos[(p,h)] = pos.get((p,h),0)+1
    for (p,h),roots in seen.items():
        check(len(roots)<=pol.degree())
        check(pos[p,h] <= pol.degree()*(Fr(50,p**h)+1))
    counts.append(len({p for p,h in seen}))
print("distinct liftable primes on five progressions",counts)
# Polynomial margins independent of impractically large s.
for s in list(range(64,201))+[384,1000]:
    check(30*s+9*(2**s)*s <= 2**(2*s))
    check(100*s**3 <= 2**s)
    check(1001 <= 2**s)
    check(1+4*2**(4*s) <= 2**(5*s))
    check(3+2**(5*s) <= 2**(6*s))
    check(comb(s+2,3) <= s**3)
    C = 400*s*s
    a_inv = 4*10**4*C*4096*(C+4)
    kap = Fr(10**4*a_inv,3)
    check(8*s*s*a_inv <= C**7)
    check(2*(kap+1)*128*s*comb(s+2,3) <= C**10)
    check(2*s*(4*s*s+3*s+2)//3 <= C**3)
for r in range(3,40):
    for N in (1,2,8,32,1000):
        E = 128*r*N
        l = (2*r-1).bit_length()
        check(2**(l-1)<2*r<=2**l)
        check(4*E*l+3 == 512*r*N*l+3)
        kill(2**(l-1) >= 2*r)
        check(4*E >= 64)
        check(Fr(1,N) == Fr(128*r,E))
check(512*3*8*3+3 == 36867)
# Exact homogeneous elimination costs for small lengths and stabilized base degrees.
for s in range(2,11):
    a = 16*s**6
    b = a
    for j in range(s-1):
        b = b*(b+1)//2
    D = a+s*(b-a+s-1)
    check(D >= b and D >= a)
    check(D <= 3*s*b)
    check(b <= a**(2**(s-1)))
    kill(D-1 >= a+s*(b-a+s-1))

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
