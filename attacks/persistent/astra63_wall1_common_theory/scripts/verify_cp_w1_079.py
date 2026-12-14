"""Formal and nodal multiplication tests for finite sets of component valuations."""
from itertools import product
from sympy import expand, symbols, diff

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


x, y, z, w, a, b, c, d, h, s = symbols("x y z w a b c d h s")


def F(x, y):
    return y*y+d*x*y+c*y-x**3-a*x*x-h*x-b


D = y+w+d*z+c
E = d*y-x*x-x*z-z*z-a*(x+z)-h
check(expand(F(x, y)-F(z, w)-(y-w)*D-(x-z)*E) == 0)
kill(expand(F(x, y)-F(z, w)-(y-w)*(D+d*(x-z))-(x-z)*E) == 0)
f = F(x, y).subs({h: 0, c: 0})
den = 4*x**3+(d*d+4*a)*x*x+4*b
num = x**4-8*b*x-(d*d+4*a)*b
t = 3*x*x+2*a*x-d*y
u = 2*y+d*x
check(expand(u*u-den-4*f) == 0)
check(expand(t*t+d*t*u-(a+2*x)*u*u-num).subs(y**2, x**3+a*x*x+b-d*x*y).expand() == 0)
kill(expand(t*t+d*t*u-(a+2*x)*u*u-num-8*b*x).subs(y**2, x**3+a*x*x+b-d*x*y).expand() == 0)
check(expand((diff(f, x, 2)*diff(f, y, 2)-diff(f, x, y)**2).subs(x, 0)
             +4*a+d*d) == 0)
for p in [2, 3, 5, 7, 11, 13]:
    for r, D in product(range(p), repeat=2):
        a = (r*r+D*r) % p
        if (2*r+D) % p == 0:
            continue
        check((D*D+4*a) % p != 0)
        for i, j in product(range(1, p), repeat=2):
            m = r*i+(r+D)*j
            if i == j:
                check(m % p != 0)
                if p == 2:
                    kill((m-D*j) % p != 0)
                continue
            v = m*pow(i-j, -1, p) % p
            check(((v-r)*(i-j)-(2*r+D)*j) % p == 0)
            check(((v+r+D)*(i-j)-(2*r+D)*i) % p == 0)
            check((v*v+D*v-a) % p != 0)
            # Mutant slope through P and Q omits negation of Q.
            wrong = r*(i-j)*pow(i-j, -1, p) % p
            kill((wrong*wrong+D*wrong-a) % p != 0)
# Actual witness that a double point without distinct slopes breaks the argument.
for p in [2, 3, 5, 7, 11]:
    for r in range(p):
        D = -2*r
        a = r*r+D*r
        kill((D*D+4*a) % p != 0)
        kill((2*r+D) % p != 0)
for s in range(1, 110):
    for t in range(1, 2*s+1):
        if 2*t >= s:
            check(min(4*t, s+t) > s)
            check(min(3*t, 2*t, s) >= s)
        else:
            check(t <= (s-1)//2)
            check(s-2*t > 0)
    for r in range(1, 25):
        m = 2*((s-1)//2)
        L = 2*r+m*(r+1)+1
        check(L-r-r > m*(r+1))
        kill(L-1-r-r > m*(r+1))
# Coefficients in the integral formal secant. Substitute B of order 3 and M of
# order 2. No division by a residue prime is needed.
X, M, B, A1, A2, A3, A4, A6 = symbols("X M B A1 A2 A3 A4 A6")
W = M*X+B
g = expand(X**3+A1*X*W+A2*X*X*W+A3*W*W+A4*X*W*W+A6*W**3-W)
check(expand(g.coeff(X, 3)-1-A2*M-A4*M*M-A6*M**3) == 0)
check(expand(g.coeff(X, 2)-A1*M-A2*B-A3*M*M-2*A4*M*B-3*A6*M*M*B) == 0)
for p in (2, 3, 5, 7, 11, 13):
    for k in range(2, 10):
        check(2*k > k+1)
        for m in range(1, 60):
            if m % p:
                check((m*p**k) % (p**(k+1)) != 0)
            else:
                kill((m*p**k) % (p**(k+1)) != 0)
# Verify formal multiplication on y^2=x^3+x+1 independently via truncated series.
from subprocess import run
gp = """E=ellinit([1,1]);
F=ellformalexp(E,15,'t);G=ellformallog(E,15,'t);
for(n=1,48,T=subst(F,t,n*G);print((polcoef(T,1)==n)&&(denominator(truncate(T))==1)&&(polcoef(T,0)==0)))
"""
o = run(["gp", "-q", "-f"], input=gp, text=True, capture_output=True, check=True)
check(o.stderr == "" and o.stdout.splitlines() == ["1"]*48)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
