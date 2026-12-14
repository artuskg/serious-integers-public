"""Prime-to-residue torsion, primary units, Miller functions and twists."""
from math import gcd
from subprocess import run
from sympy import symbols, expand, primerange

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


b, u, q = symbols("b u q")
check(expand((u*u-b)**2+4*b*u*u-(u*u+b)**2) == 0)
kill(expand((u*u-b)**2-4*b*u*u-(u*u+b)**2) == 0)
check(expand(-b*(1+432*b)+b+432*b*b) == 0)
for n in range(2, 42):
    for x in range(n):
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            # A scalar on all three abscissae T, P, T+P has common sign.
            for e in (1, -1):
                def fixed(i, j):
                    A, B = e*(a*i+x*j) % n, e*j % n
                    return any((A-s*i) % n == 0 and (B-s*j) % n == 0
                               for s in [1, -1])
                f = all(fixed(i, j) for i, j in [(1, 0), (0, 1), (1, 1)])
                check(f == (x == 0 and a == 1))
                g = e*a % n == 1 and (e-1) % n == 0 and e*x % n == 0
                check(g == (f and (e == 1 or n == 2)))
                if a == 1 and e == -1 and n > 2 and not x:
                    kill(g)
            # Semilinear matrix multiplication is the Kummer cocycle law.
            for y in [0, 1, n-1]:
                for j in [1, 2, 3]:
                    check((a*(j+y)+x) % n == (a*j+x+a*y) % n)
                    if a != 1 and y == 1:
                        kill((a*(j+y)+x) % n == (a*j+x+y) % n)
    for s in range(1, 81):
        got = {s*x % n for x in range(n)}
        check(len(got)*gcd(n, s) == n)
        if s % n == 0:
            kill(len(got) > 1)
        if n == 5:
            for m in range(1, 5):
                check(pow(s*m*m, 2, 5) == pow(s, 2, 5))
                if s % 5:
                    kill(pow(2*s*m*m, 2, 5) == pow(s, 2, 5))
for p in [2, 3, 5, 7, 11, 17]:
    for n in range(2, 20):
        if n % p == 0:
            continue
        for s in range(1, 5):
            # Hensel solve w^n=1+432*b with prescribed residue one.
            b = -(1+2*p)*p**s
            z = 1
            for k in range(1, 9):
                mod = p**(k+1)
                z = (z-(z**n-1-432*b)*pow(n*z**(n-1), -1, mod)) % mod
                check((z**n-1-432*b) % mod == 0 and z % p == 1)
            if p not in (2, 3):
                kill((z**n-1+432*b) % (p**9) == 0)

gp = r"""mf(E,P,S,n)={my(x=P[1],y=P[2],v=S[1]-x,a=v,Q,M,U);
for(j=1,n-2,Q=ellmul(E,P,j);M=if(j==1,(3*x^2-y)/(2*y+x),(Q[2]-y)/(Q[1]-x));U=ellmul(E,P,j+1);a=a*(S[2]-y-M*v)/(S[1]-U[1]));a};
wtest(p,n,m)={my(z=teichmuller(lift(znprimroot(p))^((p-1)/n)+O(p^110)),a=p*m,b=-a^n,E=ellinit([1,0,0,0,b]),F=elldivpol(E,n),D=polrootspadic(F,p,110),A,B,T,P,h,V,r,u);
A=select(x->valuation(x-z/(1-z)^2,p)>0,D)[1];
B=select(x->valuation(x/if(n==2,2*a,a)-1,p)>0,D)[1];
if(n==2,T=[A,-A/2];P=[B,-B/2],T=[A,select(y->valuation(y/(y+A)-z,p)>0,ellordinate(E,A))[1]];P=[B,select(y->valuation(y/B,p)>0,ellordinate(E,B))[1]]);
h=(-1)^n*mf(E,T,P,n)/mf(E,P,T,n);
V=elladd(E,T,P);
r=valuation(h-z,p);
u=valuation(V[1]/B-z,p);
print([p,n,m,r,u,padicprec(h,p),valuation(subst(F,'x,B),p)])};
"""
jobs = [(p, n, m) for p in primerange(3, 63) for n in range(2, 13)
        if (p-1) % n == 0 for m in [1, 2]]
gp += "".join(f"wtest({p},{n},{m})\n" for p, n, m in jobs)
out = run(["gp", "-q", "-f", "-s", "96000000"], input=gp, text=True,
          capture_output=True, check=True)
if out.stderr:
    raise AssertionError(out.stderr)
for job, line in zip(jobs, out.stdout.splitlines(), strict=True):
    p, n, m, r, h, prec, fval = map(int, line.strip()[1:-1].split(","))
    if job != (p, n, m) or r < 80 or h < 1 or prec < 80 or fval < 80:
        raise AssertionError((job, line))
print(f"PASS {len(jobs)} PARI p-adic Miller comparisons through 80 digits")

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
