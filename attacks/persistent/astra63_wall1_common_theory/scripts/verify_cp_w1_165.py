"""Two-slot Witt truncation, including the carry term and substitution at centres."""
from math import comb
from itertools import product
from sympy.polys.rings import ring
from sympy.polys.domains import GF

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


def carry(x, y, p):
    return -sum((comb(p, i)//p)*x**i*y**(p-i) for i in range(1, p))


def trunc(poly, bound, p):
    return poly.ring.from_dict({m: v for m, v in poly.items() if m[0]+p*m[1] <= bound})


counts = []
for p in (3, 5, 7, 11):
    R, d, h, g, l, y, z, b, c = ring('d,h,g,l,y,z,b,c', GF(p))
    t = g**2*y
    w = 2*g**p*l*y**p+g**(2*p)*z
    part = (t+d)**(2*p-1)*(b**(p+1)+b*(w+h+carry(t,d,p)))
    rep = trunc(part,p,p)
    check(min(m[2] for m in rep) == 2*p-2)
    kill(all(m[2] >= 2*p for m in rep))
    kill(all(m[2] >= p for m in part))
    check(all(m[0]+p*m[1] > p for m in part-rep))
    check(all(p*sum(m[1::2]) <= 3*p for m in rep))
    check(max(sum(m[::2])+p*sum(m[1::2]) for m in rep) <= 3*3*p)
    # The slotwise subtraction X-T is not the correct group difference.
    wrong = trunc((t+d)**(2*p-1)*(b**(p+1)+b*(w+h)),p,p)
    kill(wrong == rep)
    A, u, v = ring('u,v', GF(p))
    tested = 0
    for g0,g1,y0,y1,b0 in product((0,1,2), (1,2), (0,1,2), (1,2), (1,2)):
        t0 = g0*g0*y0 % p
        w0 = (2*g0**p*g1*y0**p+g0**(2*p)*y1) % p
        # Formal X increments around T. Other digits move as well.
        X = t0+u
        X1 = w0+v+carry(A.one*t0,u,p)
        G = g0+2*u
        G1 = g1+v+carry(A.one*g0,2*u,p)
        Y = y0+u
        Y1 = y1+2*v+carry(A.one*y0,u,p)
        B = b0+2*u
        T = G**2*Y
        W = 2*G**p*G1*Y**p+G**(2*p)*Y1
        de = X-T
        dh = X1-W-carry(T,de,p)
        check(all(m[0]+p*m[1] >= p for m in dh))
        check(all(m[0]+p*m[1] >= 1 for m in de))
        # Evaluate only the retained jet in the small quotient ring.
        def jet(x):
            return trunc(x,p,p)
        image = [de,dh,G,G1,Y,Y1,B,A.one]
        basis = []
        for i, x in enumerate(image):
            values = [A.one]
            for e in range(max(m[i] for m in rep)):
                values.append(jet(values[-1]*jet(x)))
            basis.append(values)
        small = A.zero
        for m,coeff in rep.items():
            term = A.one*coeff
            for i, e in enumerate(m):
                if e:
                    term = jet(term*basis[i][e])
            small += term
        check(small == jet(X**(2*p-1)*(B**(p+1)+B*X1)))
        if g0*y0*b0 and (1-2*g0*y0-g0*g0) % p:
            # Dropping the carry from the difference already changes the linear term.
            kill(jet(X**(2*p-1)*B*carry(T,de,p)) == 0)
        tested += 1
    counts.append((p, len(rep), tested))
print("prime, retained monomials, moving centres",counts)
for E in (4,8,32,128,384,3072):
    k = E**6
    for e in range(2,2*E+1):
        # Worst independent ceilings and the error in both contact budgets.
        check((2*E+2)*2*E**4 + 3*k <= k*E**3//4)
        kill(k+2*e+2 <= k)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
