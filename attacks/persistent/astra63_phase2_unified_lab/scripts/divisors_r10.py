"""Exact polynomial-range checks.  All arithmetic lives in Q, Z or prime fields."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd, prod, isqrt
from pathlib import Path
from random import Random
import json

import sympy as sy
from flint import nmod_mat
from pencils_r5 import inputs

ROOT = Path(__file__).resolve().parents[1]
LOSS = F(1, 2000)
Z = F(31, 32)


def ck(flag, reason):
    if not flag:
        raise ValueError(reason)


# The integers after k are 10000 a_* and 100 K. Include higher joint extractions.
HIGH = {
    (2, 2): [(2, 13020, 157), (3, 12500, 113)],
    (2, 4): [(2, 13000, 465), (4, 17130, 158), (5, 14250, 164),
             (6, 16880, 108), (7, 15540, 104)],
    (4, 2): [(3, 12990, 233)],
    (2, 8): [(2, 12912, 1090), (4, 17330, 387), (5, 14010, 397),
             (6, 16850, 266), (7, 15330, 255), (8, 19100, 172),
             (9, 16170, 187), (10, 17980, 148), (11, 16750, 146),
             (12, 19000, 115), (13, 17180, 120), (14, 18510, 102)],
    (4, 4): [(2, 12700, 974), (3, 12970, 631), (4, 13270, 460), (5, 13240, 369)]
            + [(k, 13290, (3680+k)//(2*k)) for k in range(6, 16)]
}
# d, k, K, 10000 kappa, left, right, sigma
LOW = [(4, 2, 0, 1150, Z, F('1.05'), F(1, 3)),
       (4, 2, 0, 1050, F('1.05'), F('1.08'), F(1, 3)),
       (8, 2, 2, 830, Z, F('1.021'), F(1, 3)),
       (16, 2, 8, 475, Z, F('1.007'), F(1, 3)),
       (8, 6, 0, 70, Z, F('1.053'), F('.42')),
       (16, 14, 0, 12, Z, F('1.02'), F('.42'))]


def upper(f, m, k, num, degree):
    a, K = F(num, 10000), F(degree, 100)
    E, C = m*k**(f-1), k**(f-2)*gcd(m, k)
    A = K+F(f, 2*k)
    costs = []
    for b in (F('.99'), a):
        M = F(m, k) + b*(K*K/2-F(f, 4*k*k))/(f*A)
        costs.append(F(9, 8*m)*M*M/(C*A))
    kap = F(int(max(costs)*10**6)+1, 10**6)
    count = a-(1-F(1, E))*(a/f-kap)
    bad = count-a/(2*f)+(F(1, m)-F(1, E))*(a/f-kap)
    ck(F('.99') <= a < f*m and max(costs) < kap < F(99, 100*f), 'upper triangle')
    ck(bad <= count <= 1-LOSS, 'upper count')
    return [f, m, k, num, degree, E, C, *map(str, [A, *costs, kap, count, bad, (f*m-a)/k])]


def lower(d, k, K, nu, left, right, sig):
    M = d*(d-1)//2
    H = K+F(d*k, 2)
    kap = F(nu, 10000)
    row = [d, k, K, nu, *map(str, (left, right, sig))]
    ck(0 < sig < F(1, 2) and Z <= left < right and k*right < d, 'lower domain')
    for t in [left, right]:
        mean = 1+t*(K*K-(d-1)*k*k)/(2*d*H)
        price = 9*mean*mean/(8*H)
        count = max(t*(1-sig/d), t-(t/d-kap)/2)
        den = 3*(M-(2*M-1)*sig)*t/d
        ck(0 < price < kap < t/d, 'lower triangle')
        ck(count <= 1-LOSS and den > 1, 'lower count')
        row.append(list(map(str, (mean, price, count, den))))
    return row


def fields():
    x, t, h = sy.symbols('x t h')
    labels = []
    for j in (0, 1):
        _, f, _, d, _, a, b, *_ = inputs(x, j)
        terms = [f, (-1)**(j+1)*d, -a-8*b, -a-2*b, -a+4*b]
        labels.extend((n+'+-'[j], z) for n, z in zip(('F','D','G','T2','Tm4'), terms))
    labels += [('c', x**16+16), ('N1', x**4-2), ('N2', x**4+2),
               ('N3', x**4-2*x**2+2), ('N4', x**4+2*x**2+2)]
    ck(all(sy.expand(a*b-c)==0 for a,b,c in
           [(*[v for _,v in labels[-4:-2]], x**8-4),
            (*[v for _,v in labels[-2:]], x**8+4)]), 'branches')
    out = []
    for name, value in labels:
        P = sy.Poly(value, x)
        d = P.degree()
        ck(P.is_irreducible and P.is_sqf and P.LC() > 0, 'irreducible')
        options = [1, 2] if d == 4 else ([1, 2, 4] if d == 8 else [1, 4])
        if name == 'c':
            options += [8]
        sub = []
        for m in options:
            p = sy.Poly(sum(a*t**(i//m) for (i,),a in P.terms()), t)
            f, L = p.degree(), int(p.LC())
            minimal = sy.Poly(sum(a*h**i*L**(f-1-i) if i < f else h**f
                                  for (i,),a in p.terms()), h)
            ck(sy.expand(p.as_expr().subs(t,x**m)-value)==0, 'subfield')
            ck(sy.expand(minimal.as_expr().subs(h,L*x**m)-L**(f-1)*value)==0, 'norm')
            ck(minimal.is_irreducible and minimal.TC() and f*m==d, 'minimal')
            sub.append([f, m, list(map(int,minimal.all_coeffs()))])
        out.append([name,list(map(int,P.all_coeffs())),sub])
    return out


def columns(f, k, m, J, K, side):
    # Entries: exponent tuple on w, v-degree, z-degree.
    if side == 'high':
        for e in product(range(k), repeat=f):
            if sum(e)*m % k:
                continue
            n = (J-sum(e))//k
            for i in range(int(K*J)+1):
                for j in range(n+1):
                    yield e, i, j
            for a in range(0, f, 2):
                for r in range(1,n+1):
                    for h,j in [(h,0) for h in range(r+1)]+[(r,j) for j in range(1,n-r+1)]:
                        u = list(e)
                        u[a] += k*h
                        u[a+1] += k*(r-h)
                        yield tuple(u),0,j
    else:
        for i in range(int(K*J)+1):
            for j in range(J+1):
                yield (0,)*f,i,j
        for r in range(1,J+1):
            for b in range(k):
                for h,j in [(h,0) for h in range(r+1)]+[(r,j) for j in range(1,J-r+1)]:
                    yield (h,r-h)+(0,)*(f-2),b,j
                for a in range(2,f):
                    for h in range(J-r+1):
                        u = [h,J-r-h]+[0]*(f-2)
                        u[a] = r
                        yield tuple(u),b,0


def ranktest(side,f,k,m,J,K):
    p = 1009
    cols = list(columns(f,k,m,J,K,side))
    H = len(cols)
    ck(len(set(cols))==H and H>0 and (p-1)%k==0, 'distinct columns')
    theta = [i+1 for i in range(f)]
    shift = [i*i+2*i+1 for i in range(f)]
    roots = {}
    for u in range(1,p):
        roots.setdefault(pow(u,k,p),[]).append(u)
    rng = Random(7713+H)
    rows = []
    # A full orbit gives at most one base evaluation per exponent residue.
    block = sum(all(h%k==0 for h in e) for e,i,j in cols)
    minrows = 2*max(H, k**f*block if side=='high' else H)+20
    for _ in range(200000):
        x,v = rng.randrange(1,p),rng.randrange(1,p)
        z = pow(x,-m,p)
        if any((v+c)%p==0 for c in shift):
            continue
        t = [(1-a*z)*pow(v+c,-1 if side=='high' else -k,p)%p
             for a,c in zip(theta,shift)]
        if 0 in t or (side=='high' and any(s not in roots for s in t)):
            continue
        for w in (product(*(roots[s] for s in t)) if side=='high' else [t]):
            rr = []
            for e,i,j in cols:
                if side=='high':
                    ck((J-sum(e))*m%k==0 and (J-sum(e))>=k*j, 'integrality')
                else:
                    ck(sum(e)+j<=J, 'integrality')
                # Factoring out the same nonzero row power preserves rank.
                rr.append(pow(v,i,p)*pow(z,j,p)*prod(pow(a,h,p) for a,h in zip(w,e) if h)%p)
            rows.append(rr)
        if len(rows) >= minrows:
            break
    rank = nmod_mat(rows,p).rank()
    ck(rank==H, 'finite field independence')
    return [side,f,k,m,J,str(K),p,len(rows),H,rank,sha256(str(rows).encode()).hexdigest()]


def lifts():
    ans = []
    for y,x in [(17,14),(1873,1770),(463297,67121)]:
        ck(sy.isprime(y) and (x**16+16)%y**2==0 and (x**16+16)%y**3, 'true short lift')
        for a in range(1,isqrt(y)+1):
            b = isqrt(y-a*a)
            if b*b+a*a != y:
                continue
            if (4*(a*a-b*b)-2*a*b*x**8)%y**2:
                b = -b
            h = (x**8*(a*a-b*b)+8*a*b)//y**2
            t = (4*(a*a-b*b)-2*a*b*x**8)//y**2
            ck(h*(a*a-b*b)-2*t*a*b==x**8 and t*(a*a-b*b)+2*h*a*b==4, 'Gaussian divisor')
            ans.append([y,x,a,b,h,t,h*h+t*t])
            break
    ck(len(ans)==3,'Gaussian reps')
    return ans


def run():
    return dict(
        fields=fields(), lifts=lifts(),
        high=[upper(f,m,*r) for (f,m),rs in HIGH.items() for r in rs],
        low=[lower(*r) for r in LOW],
        ranks=[ranktest(*a) for a in [
            ('high',2,2,8,6,1), ('high',2,3,2,6,1), ('high',4,2,4,4,F(1,2)),
            ('low',4,2,1,5,0), ('low',8,2,1,3,2), ('low',16,2,1,3,2),
            ('low',8,6,1,2,0), ('low',16,14,1,1,0)]])


if __name__=='__main__':
    data = run()
    for j in ('low','ranks','lifts'):
        print(j,data[j],flush=True)
    (ROOT/'divisors_r10.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
