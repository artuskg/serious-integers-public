"""Constant jets with unequal side degrees and nonintegral generators."""
from itertools import product
from math import comb, prod
from sympy import Poly, Rational, Symbol, expand, sqrt, symbols, binomial, factorial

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


def rank(rows, p):
    basis = {}
    for row in rows:
        v = [x%p for x in row]
        for j in sorted(basis):
            if v[j]:
                v = [(x-v[j]*a)%p for x,a in zip(v,basis[j])]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            z = pow(v[j],-1,p)
            basis[j] = [(z*x)%p for x in v]
    return len(basis)


def jets(nodes, lengths, order, p):
    columns = list(product(*(range(m*order) for m in lengths)))
    offsets = [v for v in product(range(order),repeat=len(lengths)) if sum(v)<order]
    def value(a, b, n):
        return (comb(n,b)*a**(n-b))%p if n>=b else 0
    rows = [[prod(value(a,b,c) for a,b,c in zip(base,exp,mon))%p
             for mon in columns] for base in nodes for exp in offsets]
    return rank(rows,p),len(rows)


for length in ((2,), (3,), (2,2), (2,3), (2,2,2)):
    nodes = list(product(*(range(c) for c in length)))
    for l in range(1,4):
        a,b = jets(nodes,length,l,101)
        check(a == b)
        a,b = jets(nodes[:-1],length,l,101)
        check(a == b)
        a,b = jets(nodes[:-1]+[nodes[0]],length,l,101)
        kill(a == b)

# Full critical products for a nonintegral generator with a zero denominator.
x = Symbol("x")
a = sqrt(2)
for s in range(2,7):
    for g in (1,3,5,7,11):
        z = a/g
        p = 8**(s-1)*(g*g*x*x-2)**(s-1)
        q = p*g*x*sum(binomial(Rational(-1,2),i)*(g*g*x*x/2-1)**i
                      for i in range(s))
        pp = Poly(p,x,domain="ZZ")
        qq = Poly(q,x,domain="ZZ")
        check(pp.degree() < 2*s and qq.degree() < 2*(2*s-1))
        def jet(f,k):
            return expand(f.diff((x,k)).as_expr().subs(x,z)/factorial(k))
        for i in range(2*s-1):
            check(expand(jet(qq,i)-a*jet(pp,i)) == 0)
        kill(expand(jet(qq,2*s-1)-a*jet(pp,2*s-1)) == 0)
        kill(jet(pp,0) != 0)
        ps = Poly(pp.diff((x,s-1)).as_expr()/factorial(s-1),x,domain="ZZ")
        qs = Poly(qq.diff((x,s-1)).as_expr()/factorial(s-1),x,domain="ZZ")
        w = expand(1/jet(ps,0))
        check(expand(w*jet(ps,0)) == 1)
        for i in range(s):
            check(expand(jet(qs,i)-a*jet(ps,i)) == 0)
        # The following computes all coefficients in the truncated bivariate ring.
        def mul(left,right):
            out = {}
            for (i,j),b in left.items():
                for (k,l),c in right.items():
                    if i+j+k+l < s:
                        ik = (i+k,j+l)
                        out[ik] = expand(out.get(ik,0)+b*c)
            return {v:c for v,c in out.items() if c != 0}
        zvar = {(0,0):w,(0,1):1}
        neg = mul({(i,0):-jet(ps,i) for i in range(s)},zvar)
        check(neg.pop((0,0)) == -1)
        term = mul({(i,0):jet(qs,i) for i in range(s)},zvar)
        total = {}
        for i in range(s):
            for k,c in term.items():
                total[k] = expand(total.get(k,0)+c)
            if i == s-2:
                kill({k:c for k,c in total.items() if c} == {(0,0):a})
            term = mul(term,neg)
        check({k:c for k,c in total.items() if c} == {(0,0):a})

for r in list(range(1,19))+[128,1024]:
    for s in (2,3,5,8,27):
        t,l = r*s, r*s+s-1
        j = comb(t+r-1,r)
        k = comb(l+r-1,r)
        check(j <= k < 3*j)
        check(4*j > k)
        check((s+1)**(s-1)<3*s**(s-1))

for p in (5,7,11,13,17,19,23,29,31):
    f = Poly(x**p-4*x-2,x,domain="ZZ")
    check(f.is_irreducible)
    check(f.count_roots(-10,10) == 3)
    check(f.eval(-1)>0 and f.eval(0)<0 and f.eval(2)>0)
    for u in range(1,p):
        for v in range(p):
            if (u,v) != (1,0):
                kill(sum((u*i+v-i)%p == 0 for i in range(p)) >= 2)
check(comb(32,5) == 2**5*7*29*31)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
