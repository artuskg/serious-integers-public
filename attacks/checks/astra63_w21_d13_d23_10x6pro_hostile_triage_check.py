#!/usr/bin/env python3
"""Wave 21 D13–D23. Run with Python 3.10+ and PARI/GP 2.15+.

Source comparison unavailable in this export. It requires private inputs.
Use --checkpoint LOG on the math worker. Repeating that command resumes the
same trusted run, binding stages to the script bytes, Python and GP versions.
Without LOG every stage runs in memory. No source material is needed remotely.
Counts are predicate evaluations. A mutation counts once when a false variant
is contradicted by exact data. No analytic limit or general theorem is tested.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod
import json
import os
from pathlib import Path
import platform
import subprocess
import tarfile

PIN = "6e71b677292bc53b9cc8136f1c8ca4f9ddb215b3"
ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
RUNS = (13, 14, 15, 16, 17, 19, 20, 21, 22, 23)
REFERENCES = {
    "ffbff6606b4816af68d8f712ef5d5f848f18db1f": "astra63_w20_cycle3_and_brox_sweep_pilot",
    "f58f23a3aa24a0d8af4d2d7c52759ec4d786d44b": "carbon_w20_atg_core_dissection_and_common_theory",
    "dba291aacc00309959772b71d2f495744de39548": "astra63_w20_track1_atg_core_dissection_and_3wall_engine",
    PIN: "fable52_w20_referee3_row05_bmy_q3_and_closer2r3",
}
INPUTS = {  # byte count, response digest, prompt digest
    13: (26522, "340965e8a86df8e654cb2ad8db87be7b854b2271a476875d7d35eef4ae40f4e3",
         "9e69a8b808dbf5a614841053a879218a8f04a79682cac67f53ad39908962a9fb"),
    14: (29259, "71c42e77e68a7678f789da1bd0caa8dab1d4a1eb78e02d9ede9e484a7a41d3cc",
         "dbe7fcc35b79a0298211e490c2d40172276e2bd59d8e280a2ab7e289106544bd"),
    15: (30929, "71c83d8830d1bd7d2ced20929b31e0dd27422605d6214cd8f9cd234bfda65fd4",
         "61a9b888c410762cbdf31d3c8683547b4b810d504bb1307c9699ef8e13d416c8"),
    16: (34186, "fada78e9a4b6fcc75304d3a8ca479f776caf90c1addb97a7b86352d1e400abbf",
         "9403bd388b1f1bf32e67967e63843c8a0aaee30fbe6266f4aa844b12d4faf275"),
    17: (35326, "0adad6c389ef931cbb09858fe2afdbeae2a2c32cbd37cd0b642c69e0ff9863c2",
         "3edb6e14265b544de01c159528379341e8112c92fca0acf9eca57680dcbc1662"),
    19: (33045, "9a9b2527bcdb576bf30a393772e5c7e6990d6b4e19ebd7850498390317826ff0",
         "8982cd8f7a52740c36def13e7afcbbd18bc15a610c3d805f3855b2fe90890249"),
    20: (27710, "24a7bace295df776283bb3377f948dba4870e12fa94eec9b442d20e48a6a8420",
         "e931f43557bceb26d4c799d1b7095e847cf271f658cd3631e9a5489d21ff6133"),
    21: (28949, "8bd5b8ce99bba61aec4386cdfec028bc84393b0cce2c587d1dbda1590f37a4e3",
         "85b253d58c1e47091ebe0f640bf5aa9d60452c78f038ca5b1ef45ce8f118bec0"),
    22: (31797, "44115f8cc86644f08326508aff4653ea02f97bfaa4a85df8c9cca9b21406ce30",
         "defdad9d98ea7a8c7f4cd67ee09f85d6fe58c40408ce67e77826c236bde56d24"),
    23: (39538, "10f7ba294ad6ec48c5e36a9c32743e2f60f0d8076629aae6e25eb99b1d0a769d",
         "c0cc638ab7db6745791d754996768cf6b4efbadf2cd5793f8890cff41328d716"),
}


def require(test, label):
    if not test:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def source_check(root):
    raise SystemExit("Source comparison unavailable in this export. It requires private inputs.")









































class Cases:
    def __init__(self):
        self.checks = 0
        self.killed = []
        self.results = {}

    def check(self, test, label):
        require(test, label)
        self.checks += 1

    def mutant(self, name, claim):
        require(name not in self.killed, "duplicate mutation " + name)
        require(not claim, "mutation survived " + name)
        self.killed.append(name)


def gp(code):
    p = subprocess.run(["gp", "-fq", "-s", "64000000"], input=code + "\n",
                       capture_output=True, text=True, check=True, timeout=45)
    require(not p.stderr, p.stderr)
    return p.stdout.strip().splitlines()


def symbolic(c, prelude, truths, falsities):
    # Keep the false claims syntactically evaluable. An interpreter error is fatal.
    exprs = list(truths.items()) + list(falsities.items())
    prelude = "\n".join(line+";" for line in prelude.splitlines() if line.strip())
    out = gp(prelude + "\n" + "\n".join("print(" + e + ")" for _, e in exprs))
    require(len(out) == len(exprs) and set(out) <= {"0", "1"}, out)
    for (name, _), value in zip(exprs, out):
        if name in truths:
            c.check(value == "1", name)
        else:
            c.mutant(name, value == "1")


def valuation(x, p):
    require(x != 0, "valuation of zero")
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j


def primes_of(x):
    ans = set()
    p = 2
    while p*p <= x:
        if x % p == 0:
            ans.add(p)
            while x % p == 0:
                x //= p
        p += 1
    return ans | ({x} if x > 1 else set())


def log2_bound(r, rows, d, t):
    # t is the positive denominator, not the zero-based archive parameter.
    return (16*(r+rows+1))**(3*r+70) * (d+1)**7 * t**6 * ((d+1)*t).bit_length()**7


def d13(c):
    for r in range(3, 16):
        for rows, d, t, b in product((r, r+1, 4*r), (1, 2, 7), (1, 2, 7, 8, 9), range(1, r//2+1)):
            delta = log2_bound(r, rows, d, t) - log2_bound(2, rows, d, 2*b*t)
            c.check(delta >= (64*r*rows*t).bit_length(), "block threshold")
    c.check(log2_bound(3, 4, 1, 2) == 3**7 * 2**566, "dyadic exponent")
    c.mutant("erase floor plus one", log2_bound(2, 3, 1, 2) == 96**76*2**13*2**7)
    pairs = 0
    for a, b in combinations(range(1, 81), 2):
        if gcd(a, b) != 1:
            continue
        pairs += 1
        M, cp = b*(a+1), a+b+a*b
        S = primes_of(a*b*cp)
        D = prod(p**valuation(a+1, p) for p in primes_of(b))
        # Infinity and then the two smallest of three normalized evaluations at p.
        local = Q(a, M) / prod(p**sum(sorted((valuation(x, p) for x in (a, M, cp)),
                                             reverse=True)[:2]) for p in S)
        c.check(local == Q(a+1, D*M**2*cp), "merged prime set")
        c.check(local**2*M**5 <= 1 and gcd(a, M) == 1, "connected gain")
        px = Q(1, a*b) / prod(p**sum(valuation(x, p) for x in
                                     ((cp, b, a*b) if cp % p == 0 else (a, b, a*b))) for p in S)
        c.check(px == Q(1, (a*b)**3*cp), "three rows")
        if (a, b) == (2, 3):
            c.mutant("omit shared part D", local == Q(a+1, M**2*cp))
            c.mutant("use split radical", S == primes_of(a*b*(a+b)))
        if (a, b) == (2, 5):
            c.mutant("add all new primes", local == Q(1, M**2*cp))
        # S-unit frame for a/b with S containing all support of a,b,a-b.
        vals = (a, b, b-a)
        lhs = Q(prod(sorted(vals)[:2]), b*b) / prod(vals)
        c.check(lhs == Q(1, b**3), "S-unit three-row frame")
    c.results["coprime_pairs"] = pairs
    symbolic(c, "mo(p,x,y,z)=matdet([x,y,z;x^p,y^p,z^p;x^(p^2),y^(p^2),z^(p^2)])",
             {"Moore family": "mo(2,1,-1,t)==2*t^2*(t^2-1)",
              "ternary failure": "mo(3,1,2,-3)==-105840",
              "sharp valuation": "valuation(mo(2,1,2,3),2)==3"},
             {"forced vanishing": "mo(2,1,-1,2^20)==0",
              "energy equals valuation": "valuation(mo(3,1,2,-3),3)>=21"})


def d14(c):
    for x, y, r, s in product(range(8), repeat=4):
        c.check(min(x+r, y+s) <= min(x, y)+r+s, "gcd")
    for v in product(range(5), repeat=3):
        for n in range(1, 11):
            a = min(i*v[0]+j*v[1]+(n-i-j)*v[2] for i in range(n+1) for j in range(n+1-i))
            c.check(a == n*min(v), "monomial content")
    for i in (3, 8, 64, 65, 96, 128):
        u = 2**i
        e = Q(1, u**8)
        k = (1-e)/(4*u)-3*e-(5-3*e)/u**6-Q(1, u**50)
        c.check(k >= Q(3, 16*u) and Q(1, 4*u)-k <= Q(7, u**6), "radical budget")
        c.check(k-(1-e)/(4*u) < 0, "star term essential to this budget")
    c.mutant("same deficit without star", k-(1-e)/(4*u) >= Q(1, 8*u))
    c.mutant("star divides monomial content", gcd(1, 2, 5) % (1+2+5) == 0)
    # (a,b) encodes a + b sqrt(2).
    a, b = 2, 0
    for n in range(1, 101):
        a, b = a+2*b, a+b
        x, y = -a-3, -b
        c.check((x+a+3, y+b) == (0, 0) and x*x-2*y*y == 9+6*a+4*(-1)**n, "Pell")
        if n == 1:
            c.check(x*x-2*y*y == 17, "third ideal")
            c.mutant("zero sum is admissible", (x+a+3, y+b) != (0, 0))
            c.mutant("third entry has square content", any((x*x-2*y*y) % (p*p) == 0
                                                             for p in primes_of(17)))
    for L in range(1, 65):
        c.check(Q(L, comb(L+2, 2)-1) == Q(2, L+3), "Siegel scale")
    relation = (1, 1, 1)
    c.check((2+3-5, 2-2) == (0, 0) and max(map(abs, relation)) == 1, "linear relation")
    c.mutant("positive lower bound on its log house", max(map(abs, relation)) > 1)
    symbolic(c, """
f=x^2-x+6
b=bnfinit(f)
j=idealadd(b,2,x)
""", {"class three": "b.cyc==[3]&&bnfcertify(b)==1",
      "prime cube": "idealpow(b,j,3)==idealhnf(b,2-x)",
      "class retained": "bnfisprincipal(b,j,0)!=[0]~&&2^(8*64)%3==1"},
             {"square power principalizes": "bnfisprincipal(b,idealpow(b,j,16),0)==[0]~"})


def d15(c):
    symbolic(c, """
wr(f,g,h)=matdet([f,g,h;deriv(f,x),deriv(g,x),deriv(h,x);deriv(deriv(f,x),x),deriv(deriv(g,x),x),deriv(deriv(h,x),x)])
s=[1,x^9,x^18,-1-x^9-x^18]
""", {"same Wronskian divisor": "vecprod(vector(4,j,wr(s[j],s[j%4+1],s[(j+1)%4+1])^2==(2*9^3*x^24)^2))==1",
      "two vanishing columns": "wr(1,x^7,x^14)==686*x^18"},
             {"forget canonical cube": "poldegree(wr(1,x^9,x^18))==27",
              "count crossing twice": "lcm(7,7)==7*7"})
    for N, a, b in product(range(7, 23), range(1, 11), range(1, 11)):
        t = lcm2(N//gcd(N, a), N//gcd(N, b))
        c.check(t == N//gcd(N, a, b), "one inertia subgroup")
    for N in range(9, 100):
        c.check(Q(N-8, 3*N) >= Q(1, 27), "Wronskian tail")
    c.mutant("tail reaches seven", Q(7-8, 21) >= Q(1, 27))
    for L in range(1, 49):
        def exp_count(base):
            return len({i+base*j for j in range(L+1) for i in range(L+1-j)})
        c.check(exp_count(L+1) == comb(L+2, 2), "Kronecker substitution")
        if L == 6:
            c.mutant("replace L plus one by L", exp_count(L) == comb(L+2, 2))
        for N in (9, 11):
            C = 3**L * comb(L+3, 3)
            D = N*L
            t = C**D+2
            B = t**N
            # Sparse vectors in 1,B,B^(L+1). All nonzero pair sums
            # have one sign, avoiding expansion of huge cancelling powers.
            vals = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)]
            sums = [tuple(map(sum, zip(u, v))) for u, v in combinations(vals, 2)]
            c.check(not any(map(sum, zip(*vals))) and B-1 > C**D and
                    all(any(v) and min(v)*max(v) >= 0 for v in sums), "ungated obstruction")
    R = 48
    c.mutant("one fixed R absorbs every degree", all(Q(4*e, R**10) < Q(1, 2)
                                                       for e in (R+1, R**10)))


def lcm2(a, b):
    return a*b//gcd(a, b)


def d16(c):
    for g in range(2, 51):
        for m in range(1, 7):
            extra = max(0, m*(g-1)-g)
            c.check(m*(g-1)+1+extra == (g if m == 1 else (2*m-1)*(g-1)), "Riemann-Roch")
            c.check(bool(extra) == (m >= 3 or (m == 2 and g >= 3)), "pluricanonical")
        D, N = 2*g+2, g+3
        c.check(D+1-g == N and D <= 8*g-8 and 2*g+1-2*(g+1) == -1, "ramification system")
        for d in (1, 2, 13, 101):
            u = 2**(10*(g+d+5)**2)
            c.check(log2_bound(2, 3, d*factorial(D), 1) < u**15, "oracle exponent")
    c.mutant("complete genus two 4K has no y", max(0, 4*(2-1)-2) == 0)
    c.mutant("genus two 2K separates", max(0, 2*(2-1)-2) >= 1)
    c.check((comb(4+6, 6), 6*comb(6, 2), comb(8, 2)-1) == (210, 90, 27), "Chow grid")

    # Exact Q(i) descent on y^2=x^5-x. Rows before reduction are y, 1-i*x^3, x-i*x^2.
    # Expand all monomials in those rows mod y^2-f. Even and odd y powers are separate.
    symbolic(c, """
f=x^5-x
a=1-I*x^3
b=x-I*x^2
v=concat(vector(7,i,vector(8-i,j,[i-1,j-1,8-i-j])))
cc(k,j)=if((v[j][1]%2)!=(k>19),0,polcoef(f^(v[j][1]\\2)*a^v[j][2]*b^v[j][3],(k-1)%19,x))
ma=matrix(38,28,k,j,cc(k,j))
ker=matker(ma)
pt=-x^2-1
aa=2*(x^4+x^2+1)
""", {
        "branch polynomial simple": "poldisc(f)!=0",
        "twisted inverse": "simplify(subst(f,x,1/x)*x^6)==-f",
        "semilinear numerator 1": "simplify((1+I/x^3)*x^3)==I*a",
        "semilinear numerator 2": "simplify((1/x+I/x^2)*x^3)==I*b",
        "no base point": "gcd(gcd(a,b),f)==1",
        "degree six kernel": "matrank(ma)==27&&matsize(ker)==[28,1]",
        "rational ratios": "imag(ker/ker[vecmin(vector(28,i,if(ker[i,1]!=0,i,29))),1])==0*ker",
        "nonsplit branch": "poldisc(aa)!=0&&poldegree(gcd(aa,pt))==0",
        "nonsplit elimination": "(u^2+pt-aa)^2-4*pt*u^2==(u^2-2*x^4-3*x^2-3)^2+4*(x^2+1)*u^2",
        "simple conic branch divisor": "polresultant(aa,pt,x)!=0&&poldisc(pt)!=0",
    }, {
        "ignore scalar twist": "simplify((1+I/x^3)*x^3)==a",
        "wrong sextic degree": "matrank(ma)==28",
        "reverse elimination sign": "(u^2+pt-aa)^2+4*pt*u^2==(u^2-2*x^4-3*x^2-3)^2+4*(x^2+1)*u^2",
    })


def d17(c):
    for m, n in product(range(1, 65), range(65)):
        j = m*(n+2)-2
        beta = 1+Q(1, j+1)
        den = m-(m-1)*beta
        c.check(den > 0 and beta/den == 1+Q(1, n+1), "price")
        c.check(12*j+90 == 12*m*(n+2)+66, "tower reindex")
        c.check(24*m**3*(n+2)+67 <= factorial(m+3)**160*(n+2)**2, "compressed degree")
        if j > 0:
            b = 1+Q(1, j)
            c.check(b > (m-b*(m-1))*(1+Q(1, n+1)), "previous index fails")
        if (m, n) == (3, 4):
            c.mutant("one step early", b <= (m-b*(m-1))*(1+Q(1, n+1)))
            c.mutant("degree multiplies discriminant", beta/den == m*beta)
            c.mutant("reduced inverse boundary is free", beta/den == beta/m)
    for m in range(101):
        e = Q(1, 36*m+41)
        c.check(6*(1+e)/(1-5*e) == 6+Q(1, m+1), "elliptic slope")
    for r in range(1, 501):
        phi = sum(gcd(j, r) == 1 for j in range(1, r+1))
        c.check(r <= 2*phi**2, "torsion price")
    symbolic(c, "f=x^5-16*x+18",
             {"unramified excess": "poldisc(f)==59614544&&subst(f,x,0)%9==0&&subst(deriv(f,x),x,0)%3!=0",
              "scaled polynomial": "poldisc(x^6+2*t^5*x+2*t^6)==-1292992*t^30",
              "sharp boundary": "polresultant(x^5+10,1-x,x)==11&&poldisc(x^5+10)%11!=0"},
             {"all excess is ramification": "poldisc(f)%3==0",
              "scaling keeps polynomial discriminant": "poldisc(x^6+2*t^5*x+2*t^6)==-1292992"})


# (a,b) represents a+b*alpha, alpha=(1-sqrt(5))/2, alpha^2=alpha+1.
def plus(*xs):
    return tuple(map(sum, zip(*xs)))


def scale(k, x):
    return (k*x[0], k*x[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c+b*d, a*d+b*c+b*d)


def conj(x):
    a, b = x
    return a+b, -b


def nonneg(x):
    a, b = x
    h = 2*a+b
    if b >= 0:
        return h >= 0 and h*h >= 5*b*b
    return h >= 0 or h*h <= 5*b*b


def gmul(g, h):
    a, b, c, d = g
    e, f, u, v = h
    return ((a*e+b*u) % 5, (a*f+b*v) % 5, (c*e+d*u) % 5, (c*f+d*v) % 5)


def inv(g):
    a, b, c, d = g
    return d, -b % 5, -c % 5, a


def negate(g):
    return tuple(-v % 5 for v in g)


def signed_binom(n, k):
    return prod(n-i for i in range(k)) // factorial(k)


def d19(c):
    for z in range(-36, 37):
        fourth, fifth = signed_binom(z, 4), signed_binom(z, 5)
        c.check(10*fifth+5*fourth == (2*z-3)*fourth, "Laurent response")
        c.check((2*fifth+fourth >= 0) == (z >= 0), "mixed sign")
        c.check((9025*fifth > -Q(9, 10)*9216) == (z >= 0), "nearest threshold")
    c.mutant("fourth separates", signed_binom(-1, 4) != signed_binom(4, 4))
    c.mutant("fifth insensitive to orientation", signed_binom(-1, 5) == signed_binom(1, 5))
    c.mutant("opposite square correction cancels", Q(-1, 2)-Q(1, 2) == 0)
    G = [g for g in product(range(5), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % 5 == 1]
    one = (1, 0)
    eye = (1, 0, 0, 1)
    g1, g2 = (4, 4, 0, 4), (4, 0, 1, 4)
    first = {gmul(gmul(g, g1), inv(g)) for g in G}
    c.check(len(G) == 120 and len(first) == 12 and g2 in first, "SL2 classes")

    def tr(g):
        if g in (eye, negate(eye)):
            return (2 if g == eye else -2, 0)
        t = (g[0]+g[3]) % 5
        if t == 2:
            return scale(-1, tr(negate(g)))
        if t == 3:
            return (0, 1) if g in first else (1, -1)
        return (t if t < 2 else -1, 0)

    def syms(t, n):
        v = [one, t]
        while len(v) <= n:
            v.append(plus(mul(t, v[-1]), scale(-1, v[-2])))
        return v

    chi = {}
    for g in G:
        t = tr(g)
        s = syms(t, 5)
        # Ordinary 4 is the product of the two spin doublets.
        chi[g] = (one, s[2], conj(s[2]), mul(t, conj(t)), s[4], t, conj(t), s[3], s[5])
    for i, j in product(range(9), repeat=2):
        dot = plus(*(mul(v[i], v[j]) for v in chi.values()))
        c.check(dot == (120*int(i == j), 0), "character orthogonality")

    def values(weights):
        return {g: plus(*(scale(w, z) for w, z in zip(weights, chi[g]))) for g in G}

    def kernel(vals, sites):
        return plus(*(scale(s*t, vals[gmul(inv(g), h)]) for g, s in sites for h, t in sites))

    sites = [(g, 1) for g in (eye, g1, g2)] + [(negate(g), -1) for g in (eye, g1, g2)]
    neg = (1, -1, 0, 1)
    old = (6, 0, 0, 0, 0) + neg
    best = (2, 0, 1, -1, 1) + neg
    lifted = values(best)
    spin = values((0,)*5+neg)
    ordinary = values(best[:5]+(0,)*4)
    for weights in (old, best):
        vals = values(weights)
        c.check(all(map(nonneg, vals.values())), "pointwise positivity")
        c.check(kernel(vals, sites) == (24, 48) and not nonneg(kernel(vals, sites)), "negative Q6")
        m, x, y, z, w, a, b, u, d = weights
        R = x+y+4*z+3*w
        c.check(R == 0 and R+2*a+2*b+4*u+2*d == 2, "both aggregate orders")
    c.check(kernel(values(best[:6]+(1, 0, 1)), sites) == (120, 0), "positive Q6")
    c.mutant("drop central negatives without loss", kernel(lifted, sites[:3]) == (24, 48))
    c.mutant("negative doublet means negative 73", 2*neg[0]+2*neg[1]+4*neg[2]+2*neg[3] < 0)
    c.mutant("swap ordinary triplets", all(map(nonneg, values((2, 1, 0, -1, 1)+neg).values())))
    c.mutant("m=1 works by subtracting trivial", all(nonneg(plus(x, (-1, 0))) for x in lifted.values()))
    c.check(53**2 < 24**2*5 < 54**2, "integral m=1 slack")
    c.check(all(12*w != 6 for w in (0, 1)), "adjacent possible degrees")

    # Enumerate subgroups, then test the explicit summands on each maximal subgroup.
    idx = {g: i for i, g in enumerate(G)}
    tab = [[idx[gmul(g, h)] for h in G] for g in G]
    start = frozenset([idx[eye]])
    groups = {start: ()}
    queue = [start]
    for H in queue:
        if len(H) == 120:
            continue
        done = set(H)
        for i in range(len(G)):
            if i in done:
                continue
            done.update(tab[h][i] for h in H)
            gens = groups[H]+(i,)
            K = set(H)
            pending = list(H)
            while pending:
                a = pending.pop()
                for b in gens:
                    j = tab[a][b]
                    if j not in K:
                        K.add(j)
                        pending.append(j)
            key = frozenset(K)
            if key not in groups:
                groups[key] = gens
                queue.append(key)
    maximal = [H for H in groups if len(H) < 120 and not any(
        H < K and len(K) < 120 for K in groups)]
    c.check(len(groups) == 76 and Counter(map(len, maximal)) == {12: 10, 20: 6, 24: 5}, "subgroups")
    for H in groups:
        if len(H) < 120:
            c.check(any(H <= K for K in maximal), "proper containment")
    for H in maximal:
        for i in H:
            g = G[i]
            t = tr(g)
            if len(H) in (12, 24):
                c.check(spin[g] == chi[g][8], "spin on binary S3/A4")
                want = 6 if abs(t[0]) == 2 else 2 if t == (0, 0) else 0
                c.check(ordinary[g] == (want, 0), "ordinary on S3/A4")
            else:
                # Dic5. On rotations lambda_++lambda_- is twice the sign of r^j.
                sign = 0 if t == (0, 0) else -1 if gmul(gmul(gmul(gmul(g, g), g), g), g) == negate(eye) else 1
                c.check(spin[g] == plus(scale(2, t), (2*sign, 0)), "Dic5 spin")
                want = (2, 0) if not sign else plus((4, 0), scale(sign, t))
                # On an odd power of r the D10 plane trace is minus the doublet trace.
                c.check(ordinary[g] == want, "D10 ordinary")
    for t in set(map(tr, G)):
        coeff = [mul(a, a) for a in syms(t, 16)]
        s = mul(t, t)
        den = [one, scale(-1, s), plus(scale(2, s), (-2, 0)), scale(-1, s), one]
        for k in range(17):
            u = plus(*(mul(den[i], coeff[k-i]) for i in range(min(4, k)+1)))
            c.check(u == (int(k == 0)-int(k == 2), 0), "Euler square identity")
    root5 = (1, -2)
    a2 = plus((5, 0), scale(-1, root5))
    c.check(mul(a2, a2) == plus((30, 0), scale(-10, root5)), "four times theta coefficient")
    c.mutant("extend doublet identity to theta", mul(a2, a2) == (4*14, 0))
    h = syms(tr(eye), 2)
    c.mutant("plus Euler numerator at identity", mul(h[2], h[2]) == (comb(5, 3)+1, 0))
    c.results.update(subgroups=len(groups), maximal=len(maximal), negative_Q6="48-24sqrt(5)")


def d20(c):
    symbolic(c, """
f=x^3-4*x^2-4*x-9
b=bnfinit(f)
g=3*x^2-3*x+1
w=x^2+x+1
ts=[-3,0,36]
fs=vector(3,i,idealfactor(b,w+ts[i]))
rt(m)=idealfactorback(b,m[,1],m[,2]/2)
js=vector(3,i,rt(fs[i]))
tv=vector(3,i,bnfisprincipal(b,js[i],0))
""", {
        "cubic discriminant": "poldisc(f)==-6571&&isprime(6571)",
        "cubic class group": "b.cyc==[2,2]&&bnfcertify(b)==1",
        "shift polynomial": "minpoly(Mod(w,f))==x^3-31*x^2-44*x-16",
        "three bounded shifts": "31+44/33+16/33^2<33&&(33+36)^3<4^3*6571",
        "square ideals": "vecprod(vector(3,i,idealpow(b,js[i],2)==idealhnf(b,w+ts[i])))==1",
        "positive norms": "vector(3,i,nfeltnorm(b,w+ts[i]))==[400,16,85264]",
        "three nontrivial classes": "#Set(concat(tv,[[0,0]~]))==4",
        "primitive roots": "vecprod(vector(3,i,vecmax(factor(idealnorm(b,js[i]))[,2])<3))==1",
        "norm equation": "x*(x-c)*(x-d)==c^3*(x/c)*(x/c-1)*(x/c-d/c)",
        "principal exception": "subst(g,x,1/(1-z))*(1-z)^2==1+z+z^2",
        "index square": "poldisc(subst(f,x,x/3)*27)==3^6*poldisc(f)",
    }, {
        "linear index": "poldisc(subst(f,x,x/3)*27)==3^3*poldisc(f)",
        "replace a shift by a principal square": "bnfisprincipal(b,rt(idealfactor(b,w+4)),0)!=[0,0]~",
        "missing Legendre denominator": "x*(x-c)*(x-d)==c^2*(x/c)*(x/c-1)*(x/c-d/c)",
    })
    q = 2*101*103*107
    c.check(q == 2226242 and q*q > 6**6*3**15, "principal norm")
    c.mutant("no class or trace guard", q*q <= 6**6*3**15)
    c.check(512*Q(3, 8)/30 == Q(32, 5) and 128*Q(3, 8)/8 == 6, "PAIR slopes")
    c.check(3*Q(1, 6)+Q(1, 2) == 1 and Q(1, 6)+Q(1, 3) == Q(1, 2), "interpolation")
    c.mutant("diagonal tests the grid", all(x-y == 0 for x, y in product((1, 2), repeat=2)))
    c.mutant("cut degree bounded by fixed sample cap", all(2*n <= 128 for n in (1, 64, 65)))
    for p in (2, 3, 5, 7, 11, 17, 23, 29):
        for e in range(1, 25):
            dmax = e-1+e*valuation(e, p)
            c.check(dmax+1 <= e*(1+valuation(factorial(24), p)), "joint charge")
    c.mutant("twice truncated still costs one", all(e-1+2 <= e for e in (1, 2, 3)))
    # Over-approximate possible local tuples, using only the necessary hypotheses.
    cases = 0
    for a, j, e, h in product(range(9), range(15), range(1, 4), range(7)):
        ell = a+2*j
        m = Q(2*h, e)
        if not ell or 6*m > ell or (a == 0 and m):
            continue
        v = ell-6*m+a
        c.check(v.denominator == 1 and v % 2 == 0 and v >= 2, "primitive support")
        cases += 1
    def charge(a, ell, m):
        return ell-6*m+a
    c.mutant("no primitivity", charge(0, 12, 2) >= 2)
    c.mutant("no square parity", charge(1, 3, Q(1, 2)) >= 2)
    c.mutant("omit field discriminant", charge(2, 4, Q(2, 3))-2 >= 2)
    c.check(3*Q(1, 12)+Q(1, 2) == Q(3, 4), "joint support coefficient at height floor")
    slope = Q(127, 256)
    c.check(19*slope-9 == Q(109, 256), "joint excess")
    c.mutant("18 suffice at these constants", 18*slope > 9)
    c.check((71+19*Q(11, 10))*256*12/109+24 < 2700, "log D threshold")
    c.check(Q(2700, 3)+9 < 1000 and 3600 < 2**12 < (Q(8, 3))**9, "small D")
    c.results.update(local_tuples=cases, grid=19)


def rank(mat):
    rows = [list(map(Q, row)) for row in mat]
    j = 0
    for i in range(len(rows[0])):
        pivot = next((u for u in range(j, len(rows)) if rows[u][i]), None)
        if pivot is None:
            continue
        rows[j], rows[pivot] = rows[pivot], rows[j]
        for k in range(j+1, len(rows)):
            if rows[k][i]:
                t = rows[k][i]/rows[j][i]
                rows[k] = [a-t*b for a, b in zip(rows[k], rows[j])]
        j += 1
    return j


def d21(c):
    c.check((Q(19, 10)+Q(465, 1000))/2 == Q(473, 400), "strict pinch")
    c.check(2*Q(6, 5)-Q(19, 10)-Q(465, 1000) == Q(7, 200), "exponent gap")
    c.mutant("endpoint has a prime band", Q(473, 400)-Q(465, 1000) < Q(19, 10)-Q(473, 400))
    P, step = 2236133941, 223092870
    pp = [P+i*step for i in range(16)]
    for p in pp:
        c.check(all(p % j for j in range(2, isqrt(p)+1)), "prime progression")
    c.check(step % prod((2, 3, 5, 7, 11, 13)) == 0 and gcd(P, step) == 1, "denominator support")
    sides = (((0, 5), (4, 11)), ((1, 2), (3, 14)))
    def poly(pairs):
        return (len(pairs), sum(i+j for i, j in pairs), sum(i*j for i, j in pairs))
    def profile(pairs):
        return Counter(i % 5 for pr in pairs for i in pr)
    a, b = sides
    c.check(poly(a) == poly(b) == (2, 20, 44), "additive kernel")
    c.check(sum(pp[i]*pp[j] for i, j in a) == sum(pp[i]*pp[j] for i, j in b), "integer lift")
    c.check([profile(a)[j]-profile(b)[j] for j in range(5)] == [2, 0, -1, -1, 0], "signed profile")
    c.mutant("additive implies incidence", profile(a) == profile(b))
    c.mutant("reduce P/step mod 5", gcd(5, step) == 1)
    c.mutant("perturb offset 14", poly(a) == poly(((1, 2), (3, 15))))
    for r in range(8, 21):
        lifts = sum(comb(r-8, w-2) for w in range(2, r-5))
        c.check(8*lifts*32 == 2**r, "common lifts")
    for r, mods in product(range(1, 30), ((5,), (5, 7), (2, 3, 5, 7), (3, 11, 13))):
        rows = [[int(i % p == a) for i in range(r)] for p in mods for a in range(p)]
        got = rank(rows)
        c.check(got == min(r, 1+sum(p-1 for p in mods)), "stacked rational rank")
        if r == 12 and mods == (5, 7):
            c.mutant("product threshold gives full rank", got == r)
    mixed = [(1, 0), (0, 1), (1, 1)]
    c.mutant("mixed-weight (30)", 2**(rank(mixed)-1) >= len(mixed))
    for mask in range(1, 256):
        B = [j for j in range(8) if mask >> j & 1]
        b = len(B)
        e2 = sum(k*k for k in Counter(x-y for x, y in product(B, repeat=2)).values())
        c.check(3*e2 <= 2*b**3+b, "torsion-free energy")
        if B == list(range(b)):
            c.check(3*e2 == 2*b**3+b, "progression equality")
            if b == 5:
                c.mutant("discard finite correction", 3*e2 <= 2*b**3)
    q, r = 1009, 6
    c.check(all(q % i for i in range(2, isqrt(q)+1)), "constant field prime")
    # Constants inside F_q[t]. Use a progression cube, not just the full group.
    def cube(x):
        A = {1}
        for j in range(r):
            A |= {a*(x+j) % q for a in A}
        return A
    sizes = [len(cube(x)) for x in range(1, q-r+1)]
    A = cube(1+sizes.index(max(sizes)))
    c.check(len(A) == 2**r and 0 not in A and len(A)**2 > q, "progression rank test")
    c.check(len({(a+b) % q for a in A for b in range(q)}) == q and
            len({a*b % q for a in A for b in range(1, q)}) == q-1, "constant fields")
    c.mutant("torsion-free energy in F5", 3*sum(v*v for v in Counter(
        (x-y) % 5 for x, y in product(range(5), repeat=2)).values()) <= 2*5**3+5)
    c.results.update(F1009_start=1+sizes.index(max(sizes)), size=len(A))


def gaussian(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def power(x, n):
    v = (1, 0)
    while n:
        if n % 2:
            v = gaussian(v, x)
        x = gaussian(x, x)
        n //= 2
    return v


def gv(x, p):
    # Gaussian division, tracking both coordinates.
    a, b = p
    n = a*a+b*b
    j = 0
    while x != (0, 0):
        u, v = gaussian(x, (a, -b))
        if u % n or v % n:
            return j
        x = (u//n, v//n)
        j += 1
    raise ValueError("zero")


def d22(c):
    a, b = (39, 52), (25, 60)
    roots = (a, (39, -52), b, (25, -60))
    primes = ((2, 1), (2, -1), (3, -2), (3, 2))
    val = [[gv(x, p) for x in roots] for p in primes]
    c.check(val == [[2, 0, 1, 1], [0, 2, 1, 1], [1, 1, 0, 2], [1, 1, 2, 0]], "valuations")
    for size in (2, 3, 4):
        for supp in combinations(range(4), size):
            def gap(i):
                u = sorted(val[i][j] for j in supp)
                return u[1]-u[0]
            c.check(max(p**gap(i) for i, p in enumerate((5, 5, 13, 13))) >= 13,
                    "arbitrary support normal")
    mult = Counter()
    for i, j in product(range(4), repeat=2):
        mult[gaussian(roots[i], roots[j])] += (1+(i >= 2))*(1+(j >= 2))
    c.check(len(mult) == 9 and mult[4225, 0] == 10 and sum(mult.values()) == 36, "square roots")
    c.check(sorted(-2*x for x, y in mult if y > 0) == [-8190, 2366, 4290, 5950], "quartic pairs")
    c.check(all(x*x+y*y == 4225**2 for x, y in mult), "equal moduli")
    c.mutant("phase rank is recurrence order", len(mult)+1 == 2)
    c.mutant("coalescence at 4224", (4224, 0) in mult)
    for n in list(range(1, 81))+[66600]:
        s = 2*power(a, n)[0]+4*power(b, n)[0]
        c.check(s % 2 == 0 and s % 5 == pow(3, n, 5), "nonzero mod 5")
        c.check(gv((s, 0), primes[0]) == gv(roots[1], primes[0])*n, "unit face")
        if n <= 20:
            c.check(s*s == sum(w*power(z, n)[0] for z, w in mult.items()), "expansion")
            num = s*s*65**(6*n)
            finite = prod(p**(sum(row)*n) for row, p in zip(val, (5, 5, 13, 13)))
            lhs = Q(num, finite * 65**(8*n))
            c.check(lhs == Q(s*s, 4225**(5*n)), "archive normalization")
        if n == 7:
            c.check(s == 2355458832562 and 2*abs(s) < 65**7 and s*s < 4096**7, "early failure")
            c.mutant("automatic divisibility", gv((s, 0), primes[0]) >= n)
            c.mutant("raw product is normalized", lhs == Q(s*s, 4225**n))
        if n == 66600:
            c.check(s*s < 4224**n, "late witness")
            c.mutant("early witness is last for all q", s*s >= 4224**n)
    # e > 8/3 and e < 3 prove the required log and hlt comparisons.
    c.check(Q(8, 3)**9 > 4225 and 3*8*65**2 < 65**3, "log comparisons")
    c.check(9*4225 == 38025 and log2_bound(4, 5, 2, 38025) > 16, "threshold")
    c.check(3*2**16 > 6400*2 and 13 > 3**2, "normal budget")
    c.results.update(order=len(mult)+1, bad_at_4224=66600)


def d23(c):
    for r, m, v, k in product(range(1, 6), range(1, 10), range(1, 10), range(1, 10)):
        if k > v:
            continue
        a, e, M = Q(k, v), r*v, v*m
        length = sum(1 for i, j in product(range(k+1), repeat=2) if i < k and j < k)
        c.check(Q(length, e*M) == a*a/(r*m), "chart charge")
        c.check(k <= e//r <= M, "gluing")
        if (r, m, v, k) == (2, 3, 5, 2):
            c.mutant("erase inertia", Q(length, e*M) == a*a/m)
            c.mutant("linear node length", Q(k, e*M) == a*a/(r*m))
    c.mutant("q<=M suffices for gluing", all(q <= 2 for q in range(1, 7) if q <= 2*3))
    # R_1=2. Minimal residual square suffices. Test F on each side of its kink.
    for i in range(1, 31):
        t = Q(i, 60)
        for j in range(min(i, 60-2*i)+1):
            s = Q(j, 60)
            A = 1-2*s+2*s*t+s*s
            c.check(A >= max(Q(2, 3), 2*s), "rank two elimination")
            for k, B in product((0, 1, 7), (0, 3)):
                def fun(u):
                    return min(0, 4*t*u-4*t*t*k)+2*s*(k+B-u)-k*s*s
                c.check(max(fun(t*k+h) for h in (-3, 0, 5)) == fun(t*k), "rank two maximum")
    c.mutant("Abel alone at t=1/2", 1-2*Q(1, 2)+2*Q(1, 2)**2 >= Q(2, 3))
    eq = []
    for N in range(3, 65):
        for d in range(2, N+1):
            if N % d:
                continue
            L, s = N*N*(d-1), N*d
            star = Q(N*(d-1), 6*d)
            if star == 1:
                eq.append((N, d))
            for a in (0, Q(1, 18), Q(1, 3), Q(1, 2), 1, star):
                # Raw (untruncated) b and k per cusp.
                b = Q(N-6, 6)+1-a
                k = Q(L*N*(d+1), 12*d)
                c.check(L*b+3*s*a*a-k == 3*s*(a-star)**2, "Livne slack")
                if star == 1:
                    c.check(6*s == L and Q(L*N, 6) > k,
                            "unit vs logarithmic end")
    c.check(eq == [(7, 7), (8, 4), (9, 3), (12, 2)], "four equalities")
    c.mutant("log equality at Livne (7,7)", Q(7, 6) == Q(7, 12)*(1+Q(1, 7)))
    def cost(x, y, m):
        return 2*(1-min(x, m*y))+3*(x*x+m*y*y)
    grid = [Q(j, 18) for j in range(19)]
    best = min(cost(x, y, 5) for x, y in product(grid, repeat=2))
    joint = min(max(cost(x, y, 5), cost(y, x, 5)) for x, y in product(grid, repeat=2))
    c.check((best, joint, joint-best) == (Q(31, 18), Q(35, 18), Q(2, 9)), "crossing")
    c.mutant("one weight is optimal", joint == best)
    c.check(2*Q(2, 3)-3*Q(1, 5) == Q(11, 15), "forced level")
    c.mutant("forced lift fits", 2*Q(2, 3) <= 3*Q(1, 5))
    symbolic(c, "ch(n)=r*n^2*E-2*n*C",
             {"point blowup": "subst(subst(ch(n),C,0),E,-1)==-r*n^2",
              "perturbation": "L*x+3*s*((1-x)^2-1)==x*(L-6*s)+3*s*x^2",
              "ball quotient gap": "k+2*h-3*(h+p)==k-h-3*p"},
             {"pole-clearing invariance": "subst(subst(subst(ch(1),C,0),E,-1),r,2)==0"})
    c.results.update(Livne=eq, crossing_gap=str(joint-best))


def packed(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def replay(path):
    version = gp("print(version())")[0]
    run = {"sha256": digest(Path(__file__).read_bytes()), "python": platform.python_version(),
           "gp": version}
    print(json.dumps(run), flush=True)
    past = {}
    if path and path.exists():
        for line in path.read_bytes().splitlines():
            if not line:
                continue
            try:
                row = json.loads(line)
            except (ValueError, UnicodeError):
                continue  # A trailing partial write has no valid receipt.
            if not isinstance(row, dict) or row.get("run") != run:
                continue
            sig = row.pop("checksum", None)
            require(digest(packed(row)) == sig, "damaged checkpoint")
            past[row["stage"]] = row
    count = killed = reused = 0
    for n in RUNS:
        name = f"D{n}"
        row = past.get(name)
        if row:
            reused += 1
        else:
            c = Cases()
            globals()[name.lower()](c)
            require(c.checks and c.killed, name)
            row = {"run": run, "stage": name, **vars(c)}
            if path:
                record = dict(row, checksum=digest(packed(row)))
                with path.open("ab") as stream:
                    stream.write(b"\n"+packed(record)+b"\n")
                    stream.flush()
                    os.fsync(stream.fileno())
        print(name, "resumed" if name in past else "passed",
              row["checks"], len(row["killed"]), json.dumps(row["results"]), flush=True)
        count += row["checks"]
        killed += len(row["killed"])
    print(json.dumps(dict(stages=len(RUNS), reused=reused, checks=count, rejected=killed, surviving=0)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--sources", type=Path, metavar="ROOT")
    group.add_argument("--checkpoint", type=Path, metavar="LOG")
    args = parser.parse_args()
    if args.sources:
        source_check(args.sources.resolve())
    else:
        replay(args.checkpoint)
