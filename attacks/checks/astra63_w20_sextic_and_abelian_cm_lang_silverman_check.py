#!/usr/bin/env python3
"""Exact sextic CM examples and universal budget controls, Wave 20 Round 3.

Python 3.10+, SymPy, PARI/GP 2.15.4. Run --selftest --checkpoint DIR.
Per-field GP scripts and JSON receipts are resumable. --archive PATH is
optional and read-only. No Lean build. Based on the Round 2 verifier.
"""
import argparse
import copy
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, permutations
import json
from math import comb, isqrt, prod
from pathlib import Path
import subprocess
import tarfile

from sympy import Matrix, eye, factorint, isprime
from sympy.matrices.normalforms import smith_normal_form

ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MEMBER = "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"
CUBICS = ((7, 7), (3, 1), (13, 13), (19, 19), (21, 28),
          (4, 2), (4, 1), (5, 3), (35, 14), (17, 25))
FIELDS = [(a, b, d) for i, (a, b) in enumerate(CUBICS)
          for d in ((1, 2, 3, 5, 7, 11, 15, 23) if i < 5 else (1, 3, 5, 7))]
FIELDS.append((7, 7, 43))  # 4-torsion away from the quadratic subfield
GP = r"""
default(realprecision,60);
need(ok,s)=if(!ok,error(s));
rows(M)=vector(matsize(M)[1],i,Vec(M[i,]));
rep(B,V,k,{m=1})={
  my(a=matid(6));
  if(V.no==B.no,
    for(i=1,#B.cyc,
      my(t=k%B.cyc[i]);k=k\B.cyc[i];
      if(t,a=idealred(B,idealmul(B,a,idealpow(B,B.gen[i],t,1)))));
    if(gcd(idealnorm(B,a),m)!=1,a=idealmul(B,a,idealcoprime(B,a,m)));
    return(a));
  for(i=1,#V.cyc,
    my(t=k%V.cyc[i]);k=k\V.cyc[i];
    if(t,a=idealmul(B,a,idealpow(B,V.gen[i],t))));
  a
};
quad(B,T,J)=rnfidealup(T,rnfidealnormrel(T,rnfidealabstorel(T,J)),1);
act(B,T,j,J)=idealdiv(B,idealmul(B,quad(B,T,J),nfgaloisapply(B,j,J)),J);
cn(B,J)=Vec(bnfisprincipal(B,J,0));
basis(B,F,t)=matrix(6,3,i,k,nfalgtobasis(B,subst(F.zk[k],y,t))[i]);
down(B,F,U,J)={
  my(W=matkerint(concat(J,-U)),D=mathnf(W[7..9,]),b=U*D,H=idealhnf(B,b[,1]));
  for(i=2,3,H=idealadd(B,H,b[,i]));
  need(H==J,"real ideal descent");
  D
};
classdata(B,F,T,j,U)={
  my(D=List());
  for(k=0,B.no-1,
    my(J=rep(B,B,k),bar=nfgaloisapply(B,j,J),v=idealnorm(B,J),A=idealdiv(B,J,bar),C=quad(B,T,J),R=act(B,T,j,J),S=act(B,T,j,R),H=down(B,F,U,idealmul(B,J,bar)));
    need(idealnorm(B,R)==v^3 && idealnorm(B,S)==v^9,"type degrees");
    need(idealmul(B,R,nfgaloisapply(B,j,R))==v*matid(6),"type similitude");
    need(idealmul(B,S,C)==idealmul(B,v^2,idealpow(B,A,2)),"double reflex");
    need(idealnorm(F,H)==v,"real norm");
    listput(D,[cn(B,J),cn(B,bar),cn(B,A),cn(B,C),cn(B,R),cn(B,S),cn(F,H)]));
  Vec(D)
};
scalar(B,x,m)={
  my(v=Vec(nfalgtobasis(B,x)));
  gcd(v[1],m)==1 && vector(5,i,v[i+1]%m)==vector(5)
};
polker(B,j,J,v,m)={
  my(u=bnfisprincipal(B,J,3),z,h);
  if(u[1]!=0,return(0));
  z=u[2];need(idealhnf(B,z)==J,"generator");
  h=bnfisunit(B,nfeltdiv(B,v,nfeltmul(B,z,nfgaloisapply(B,j,z))));
  need(#h==3,"unit rank");
  for(i=1,2,if(h[i]%2,return(0));z=nfeltmul(B,z,nfeltpow(B,B.fu[i],h[i]/2)));
  if(nfalgtobasis(B,nfeltmul(B,z,nfgaloisapply(B,j,z)))!=nfalgtobasis(B,v),return(0));
  for(i=0,B.tu[1]-1,if(scalar(B,nfeltmul(B,z,nfeltpow(B,B.tu[2],i)),m),return(1)));
  0
};
orbit(B,T,j,m)={
  my(V=bnrinit(B,m,1),seen=List(),im=List(),plain=0,pol=0,ker=0);
  for(k=0,V.no-1,
    my(J=rep(B,V,k,m),v=idealnorm(B,J),R=act(B,T,j,J),e=cn(B,R));
    need(gcd(v,m)==1 && idealnorm(B,R)==v^3,"ray ideal");
    listput(seen,Vec(bnrisprincipal(V,J,0)));listput(im,e);
    if(e==vector(#e),plain++;pol+=polker(B,j,R,v,1);ker+=polker(B,j,R,v,m)));
  need(#Set(Vec(seen))==V.no && ker && V.no%ker==0,"ray classes");
  [m,V.no,plain,pol,ker,V.no/ker,#Set(Vec(im))]
};
localdata(B,T,j,m)={
  my(good=0,ok=0,total=0,roots=vector(B.tu[1],i,nfeltpow(B,B.tu[2],i)),vals=List());
  for(k=0,m^6-1,
    my(z=Col(vector(6,i,(k\m^(i-1))%m)),v=nfeltnorm(B,z),u,h);
    if(v%m==0,next);total++;
    h=rnfeltup(T,rnfeltnorm(T,rnfeltabstorel(T,nfbasistoalg(B,z))),1);
    u=nfeltmul(B,h,nfeltdiv(B,nfgaloisapply(B,j,z),z));
    need(denominator(u)==1 && nfalgtobasis(B,nfeltmul(B,u,nfgaloisapply(B,j,u)))==nfalgtobasis(B,v),"element norm");
    listput(vals,Vec(nfalgtobasis(B,u)%m));
    if(scalar(B,u,m),good++);
    for(i=1,#roots,if(scalar(B,nfeltmul(B,u,roots[i]),m),ok++;break)));
  [m,total,good,ok,#Set(Vec(vals))]
};
run(a,b,d,ms)={
  my(P=y^3-a*y-b,F=bnfinit(P,1),M=bnfinit(y^2+d,1),T=rnfinit(M,subst(P,y,x),1),A0=nfinit(T),B=bnfinit(A0,1),r=T[11][3],z=Mod(T[11][2],B.pol),t=Mod(x,B.pol)-r*z,j=lift(t-r*z),U=basis(B,F,t),k=issquare(F.disc),w=B.tu[1],e=0,cl,ray,loc,p0=0,h=0,rel,Q=1);
  need(A0.zk==B.zk,"integral basis");
  need(issquarefree(d) && d>0 && F.sign==[3,0] && B.sign==[0,3],"CM");
  need(t^3-a*t-b==0 && z^2==-d && nfgaloisapply(B,j,z)==-z && nfgaloisapply(B,j,t)==t,"root labels");
  need(#nfgaloisconj(B)==if(k,6,2),"group");
  for(i=1,3,need(bnfcertify([F,M,B][i])==1,"certified class data"));
  for(i=1,2,my(u=bnfisunit(B,nfeltdiv(B,B.fu[i],nfgaloisapply(B,j,B.fu[i]))));need(u[1]==0 && u[2]==0,"Hasse quotient");if(u[3]%2,Q=2));
  rel=rnfdisc(F,x^2+d)[1];
  need(abs(B.disc)==F.disc^2*idealnorm(F,rel),"relative discriminant");
  for(mask=0,7,e+=(nfhilbert(F,(-1)^(mask%2)*F.fu[1]^bittest(mask,1)*F.fu[2]^bittest(mask,2),-d)==1));
  forprime(p=5,10000,if(B.disc*b%p && poldegree(gcd(Mod(1,p)*P,Mod(1,p)*deriv(P)))==0 && #polrootsmod(P,p)==3,
    p0=p;h=lift(-polrootsmod(P,p)[1]);while(h<=a+2,h+=p);break));
  need(p0 && (h^3-a*h+b)%p0==0,"support prime");
  cl=classdata(B,F,T,j,U);
  ray=vector(#ms,i,orbit(B,T,j,ms[i]));
  loc=vector(#ms-1,i,localdata(B,T,j,ms[i+1]));
  print([[a,b,d],k,[F.disc,abs(M.disc),abs(B.disc)],[F.no,M.no,B.no],B.cyc,F.cyc,[w,Q,3+matsize(idealfactor(F,rel))[1],8/e],[p0,h],cl,ray,loc,Str(lfun(lfundiv(B.nf,F.nf),1))]);
  print(["DONE",a,b,d])
};
"""


class Rejected(ValueError):
    pass


def check(ok, name):
    if not ok:
        raise Rejected(name)


def digest(data):
    return sha256(data).hexdigest()


def pack(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def atomic(path, data):
    tmp = path.with_suffix(path.suffix + ".part")
    tmp.write_bytes(data)
    tmp.replace(path)


def levels(a, b, d):
    return [1, 2, 3] if (a, b) in CUBICS[:2] + CUBICS[5:6] else [1, 2]


def gp_rows(folder, jobs):
    ver = subprocess.run(["gp", "--version"], capture_output=True, check=True)
    version = (ver.stdout + ver.stderr).decode().splitlines()[0].strip()

    def certify(abc):
        a, b, d = abc
        source = (GP + f"run({a},{b},{d},{levels(a, b, d)});\n").encode()
        key = digest(version.encode() + source)
        row = None
        if folder:
            base = folder / f"f{a}_{b}_{d}-{key[:16]}"
            gp, rec = base.with_suffix(".gp"), base.with_suffix(".json")
            if rec.exists():
                data = json.loads(rec.read_bytes())
                check(gp.read_bytes() == source and data["key"] == key and
                      data["digest"] == digest(pack(data["row"])), "receipt")
                row = data["row"]
            else:
                atomic(gp, source)
        if row is None:
            run = subprocess.run(["gp", "-fq", "-s", "192M"], input=source,
                                 capture_output=True, check=True)
            if run.stderr:
                if folder:
                    atomic(base.with_suffix(".err"), run.stderr)
                raise RuntimeError(f"GP {abc}: {run.stderr.decode()}")
            rows = [json.loads(line) for line in run.stdout.splitlines()]
            check(len(rows) == 2 and rows[1] == ["DONE", a, b, d], "GP sentinel")
            row = rows[0]
            if folder:
                atomic(rec, pack(dict(row=row, digest=digest(pack(row)), key=key,
                                      version=version, source=digest(source))) + b"\n")
        check(row[0] == [a, b, d], "input identity")
        return row

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(certify, FIELDS))


def log_interval(f):
    # log(2) and log(f / 2^k) from the atanh series, positive tail.
    def part(x):
        t = (x - 1) / (x + 1)
        s = sum(2*t**j/j for j in range(1, 63, 2))
        return s, s + 2*t**63/(63*(1-t*t))
    k = f.bit_length() - 1
    return tuple(k*a+b for a, b in zip(part(Q(2)), part(Q(f, 2**k))))


def pi_interval():
    def arctan(v):
        a = sum(Q((-1)**i, (2*i+1)*v**(2*i+1)) for i in range(26))
        return a, a + Q(1, 53*v**53)
    a, b = arctan(5)
    c, d = arctan(239)
    return 16*a-4*d, 16*b-4*c



def finite_groups(row):
    _, _, _, (hp, hm, h), inv, rv, (_, _, places, eu), _, triples, rays, _, _ = row
    check(prod(inv) == h and prod(rv) == hp and len(triples) == h, "class orders")
    C = set(product(*(range(m) for m in inv)))
    zero = (0,)*len(inv)
    T = {tuple(x[0]): tuple(map(tuple, x[1:])) for x in triples}
    check(set(T) == C, "class enumeration")

    def add(x, y):
        return tuple((a+b) % m for a, b, m in zip(x, y, inv))

    def scale(k, x):
        return tuple((k*a) % m for a, m in zip(x, inv))

    def mul(k, X):
        return {scale(k, x) for x in X}

    def join(X, Y):
        return {add(x, y) for x in X for y in Y}

    def image(X, k):
        return {T[x][k] for x in X}

    def coker(X, Y):
        # Invariant multiplicities [number of 2s, number of 4s] in X/Y.
        check(Y <= X and mul(4, X) <= Y, "cokernel exponent")
        n = len(X)//len(Y)
        t = len(join(mul(2, X), Y))//len(Y)
        check(n*len(Y) == len(X) and n & (n-1) == t & (t-1) == 0 and t*t <= n,
              "cokernel invariants")
        return [n.bit_length()+1-2*t.bit_length(), t.bit_length()-1]

    for x, (j, a, b, r, s, norm) in T.items():
        check(j in C and T[j][0] == x and a == add(x, scale(-1, j)), "minus action")
        check(b in C and T[b][2] == scale(3, b) and T[b][0] == scale(-1, b),
              "quadratic norm")
        check(r == add(b, scale(-1, a)), "reflex")
        check(s == add(scale(2, a), scale(-1, b)) and T[r][3] == s, "double reflex")
        check(T[b][3] == b and T[b][4] == b, "quadratic component")
    for i in range(len(inv)):
        e = tuple(int(i == k) for k in range(len(inv)))
        for x in C:
            u = add(e, x)
            check(all(T[u][k] == add(T[e][k], T[x][k]) for k in range(5)) and
                  T[u][5] == tuple((v+w) % m for v, w, m in zip(T[e][5], T[x][5], rv)),
                  "class homomorphism")
    A, B, R, S = (image(C, k) for k in range(1, 5))
    minus = {x for x in C if T[x][0] == scale(-1, x)}
    rel = {x for x in C if not any(T[x][5])}
    check(len(rel)*hp == h and hm % len(B) == 0 and R <= rel <= minus, "relative subgroup")
    check(len(A)*hp*2**(places-1) == h*eu, "ambiguous classes")
    check(R == join(B, A) and S == join(B, mul(2, A)) and len(R) == rays[0][-1],
          "image decomposition")
    desc = {}
    for label, X in (("minus", minus), ("relative", rel), ("one_minus_j", A)):
        BX = image(X, 2)
        check(image(X, 3) == join(BX, mul(2, X)) and
              image(X, 4) == join(BX, mul(4, X)), "minus restriction")
        desc[label] = [len(X), coker(X, image(X, 3)), coker(X, image(X, 4))]
    return dict(A=len(A), B=len(B), R=len(R), RR=len(S), relative=len(rel),
                minus=len(minus), cok_R=coker(rel, R), cok_RR=coker(rel, S),
                cok_image=coker(R, S), restricted=desc)


def analytic(row):
    _, _, (df, dm, dk), (hp, _, h), _, _, (w, unit, t, _), _, _, _, _, z = row
    q, rem = divmod(dk, df)
    check(rem == 0 and q % df == 0 and q % dm == 0 and q**2 >= dk, "conductor")
    check(3 <= t <= 3+3*len(factorint(q)), "ramification")
    # Rational interval from the certified relative class number, independent of lfun.
    lo, hi = pi_interval()
    k = 10**34
    a = isqrt(q*k*k)
    c = Q(8*h*k, hp*w*unit)
    lower, upper = c*lo**3/(a+1), c*hi**3/a
    check(lower <= Q(z) <= upper and upper-lower < Q(1, 10**27), "Z interval")
    W = 2*12**2*(1+log_interval(dk)[0])
    check(lower >= 1/(2**132 * W**9), "relative bound")
    check((2**524*row[9][0][-1])**8 >= q, "sextic discriminant")
    return q, [int(lower*10**12), 1+int(upper*10**12)]


def verify(row):
    (a, b, d), cyc, (df, dm, dk), (hp, hm, h), inv, rv, vals, (p, s), data, ray, loc, z = row
    w, unit, t, eu = vals
    check(d >= 1 and all(e == 1 for e in factorint(d).values()) and
          dm == (d if d % 4 == 3 else 4*d), "quadratic discriminant")
    disc = 4*a**3-27*b*b
    check(disc > 0 and df > 0 and disc == df*isqrt(disc//df)**2 and
          cyc == int(isqrt(df)**2 == df) and (a, b) in CUBICS[0:5 if cyc else 10] and
          bool(cyc) == ((a, b) in CUBICS[:5]), "normal closure")
    check(unit == 1, "Hasse index")
    check(w in (2, 4, 6, 14, 18) and (w % 4 == 0) == (d == 1) and
          (w % 3 == 0) == (d == 3) and (w <= 6 or cyc), "roots of unity")
    check(isprime(p) and p >= 5 and dk*b % p != 0 and s > a+2 and
          (s**3-a*s+b) % p == 0 and
          sum((i**3-a*i-b) % p == 0 for i in range(p)) == 3, "asymmetric prime")
    q, z12 = analytic(row)
    G = finite_groups(row)
    check([r[0] for r in ray] == levels(a, b, d) and
          [r[0] for r in loc] == levels(a, b, d)[1:], "order coverage")
    local = {m: (v, r, y, n) for m, v, r, y, n in loc}
    out = []
    for m, total, plain, pol, ker, size, im in ray:
        check(total == plain*im == pol*ray[0][5] == ker*size and
              im == G["R"] and plain % pol == 0 and pol % ker == 0, "ray kernel")
        v, r, y, n = local.get(m, (1, 1, 1, 1))
        check(0 < r <= y <= v <= m**6 and y % r == v % y == 0 and
              (w//2) % (y//r) == 0 and 0 < n <= v and v % n == 0, "unit quotient")
        H, h0 = v//r, v//y
        check(size % (im*h0) == 0 and (w//2)*size % (im*H) == 0 and
              size % ray[0][5] == 0, "polarized index")
        deg = 64*d**3*(b*(s**3-a*s+b))**2 * dk*m**10
        check(deg > 1 and isqrt(deg)**2 == deg, "polarization")
        out.append(dict(m=m, ray=total, principal=plain, pol=pol, kernel=ker, dE=size,
                        dQ=3*size, H=H, unit_index=h0, order=m**5, degree=deg))
    return dict(field=[a, b, d], cyclic=cyc, disc=[df, dm, dk], h=[hp, hm, h], q=q,
                w=w, Q=unit, t=t, eu=eu, Z12=z12, groups=G, orbits=out)

def types(force_full=False):
    # All abelian groups of even order through 12 and all candidate conjugations.
    groups = ((2,), (4,), (2, 2), (6,), (8,), (2, 4), (2, 2, 2), (10,), (12,), (2, 6))
    stats = []
    for inv in groups:
        el = list(product(*(range(i) for i in inv)))
        plus = [[el.index(tuple((u+v) % n for u, v, n in zip(x, y, inv)))
                 for x in el] for y in el]
        for j in range(1, len(el)):
            if plus[j][j] != 0:
                continue
            pairs = [(x, y) for x, y in enumerate(plus[j]) if x < y]
            ranks = {}
            primitive = set()
            for v in product(*pairs):
                ss = frozenset(v)
                shifts = [frozenset(plus[t][x] for x in ss) for t in range(len(el))]
                if len(set(shifts)) != len(el):
                    continue
                primitive.add(tuple(sorted(ss)))
                # Restrict convolution to e_x - e_{jx}, i.e. the integral minus lattice.
                mat = Matrix([[int(u in shifts[x])-int(u in shifts[y])
                               for x, y in pairs] for u, _ in pairs])
                rank = mat.rank()
                ranks[rank] = ranks.get(rank, 0)+1
                if len(el) < 12 or force_full:
                    check(rank == len(pairs), "primitive rank")
                if inv == (6,):
                    sn = smith_normal_form(mat)
                    sn2 = smith_normal_form(mat*mat.T)
                    check([abs(int(sn[i, i])) for i in range(3)] == [1, 2, 2] and
                          [abs(int(sn2[i, i])) for i in range(3)] == [1, 4, 4],
                          "sextic Smith")
            if inv == (6,):
                check(len(primitive) == 6 and ranks == {3: 6}, "cyclic types")
            stats.append([list(inv), list(el[j]), ranks])
    check(any(r.get(5) for inv, j, r in stats if inv == [2, 6] and j == [1, 0]),
          "degree twelve defect")
    sign = [1 if k in (0, 1, 3) else -1 for k in range(6)]
    w = Matrix([[sign[(i-k) % 6] for i in range(6)] for k in range(6)])
    check(w.rank() == 5 and len({tuple(c*t for t in row) for row in w.tolist()
                                 for c in (-1, 1)}) == 12, "primitive witness")
    return stats


def simultaneous(duplicate=False):
    # S3 x C2. A primitive type has one minus sign at t up to global conjugation.
    group = list(product(permutations(range(3)), (0, 1)))
    def transform(g, v):
        p, e = g
        out = [0]*3
        for i, k in enumerate(p):
            out[k] = v[i] ^ e
        return tuple(out)
    cls = set()
    supports = []
    for t in range(3):
        v = tuple(int(t == i) for i in range(3))
        check(sum(transform(g, v) == v for g in group) == 2, "reflex field")
        cls.add(min(v, tuple(1-u for u in v)))
        if duplicate:
            v = (1, 0, 0)
        for i in range(3):
            for bit in range(2):
                supports.append(frozenset(j for j, g in enumerate(group)
                                          if transform(g, v)[i] == bit))
    check(len(cls) == 3 and len(set(supports)) == 18 and all(len(s) == 6 for s in supports),
          "dihedral supports")
    # Mixed sixth differences of the eighteen split norm monomials at 1.
    def delta(I, J):
        return sum((-1)**sum(z)*2**sum(bit for k, bit in zip(sorted(I), z) if k in J)
                   for z in product((0, 1), repeat=6))
    check(Matrix([[delta(i, j) for j in supports] for i in supports]) == eye(18),
          "sixth differences")
    return len(supports)


def budgets(omega=240, shift=18, discriminant=24, pack=36, final=160):
    # Small-prime loss, character separation and absorption of log Delta.
    primes = [n for n in range(2, 4096) if isprime(n)]
    check(len(primes) == 564 and 8**(4*len(primes)) <= 2**(4*omega)*prod(primes),
          "prime loss")
    check(3*48+90+2+omega+48 == 524 and 8*524 == 4192 and
          2*4192 == 8384 and 2*8384+27+48 == 16843, "sextic constant")
    check(2*16*Q(8, 9)**2 > 18 and 6*1000 < 2**shift and shift <= 18,
          "exceptional zero")
    check(16*Q(3, 2)+shift+1 <= 44 and Q(2**19, 1024) >= 256+12+2*(48+1),
          "log constants")
    check(2**23*2 <= 2**discriminant and 2**17*(discriminant+7+1)*2 < 2**discriminant,
          "log absorption")
    check(256+32+2*(152+3) < 1024 and 20 < discriminant, "isogeny exponent")
    check(3+1+2*(6+10) <= pack and pack+10 <= 46 and 2*46+2 <= 95, "packing")
    check(95+13 <= 110 and 20+13+2+1 <= 40 and 46+110+1 <= 157,
          "bad sum")
    check(92+2 <= final and max(110, 157) <= final and final*2**discriminant == 2684354560,
          "common B")
def local_lengths(shift=0):
    # Translated cyclic rows on Ga x Gm. Check the integral Newton
    # factorization, not just the valuation of the final determinant.
    count = 0
    for p, e, r in product((2, 3, 5, 7), (1, 2, 4), range(2, 7)):
        h = p**e
        for step in (1, 2, 3):
            k = [step*i+1 for i in range(r)]
            values = []
            for j in range(max(k)+1):
                x, y = 2+h*j, (1+h)**j
                values.append([x**i*y for i in range(r)])
            diffs = []
            rows = values
            while rows:
                check(all(z % h**len(diffs) == 0 for z in rows[0]), "difference depth")
                diffs.append(rows[0])
                rows = [[a-b for a, b in zip(u, v)] for u, v in zip(rows[1:], rows)]
            a = Matrix([values[i] for i in k])
            check(Matrix([[comb(i, j) for j in range(len(diffs))] for i in k]) *
                  Matrix(diffs) == a, "Newton evaluation")
            det = int(a.det())
            check(det and det % p**(e*comb(r, 2)+shift) == 0, "cyclic length")
            if p >= r and step == 1:
                check(det % p**(1+e*comb(r, 2)), "sharp valuation")
            count += 1
    # Nearby independent directions in Ga^2 have only the linear gain.
    check(Matrix([[1, 0, 0], [1, 3, 0], [1, 0, 3]]).det() == 9, "noncyclic rows")
    return count


def controls(rows):
    results = {}

    def reject(label, reason, test):
        try:
            test()
        except Rejected as err:
            if str(err) != reason:
                raise
            results[label] = reason
        else:
            raise RuntimeError("accepted mutation "+label)

    def change(abc, path, value, label, reason):
        r = copy.deepcopy(rows[abc])
        dst = r
        for i in path[:-1]:
            dst = dst[i]
        dst[path[-1]] = value
        reject(label, reason, lambda: verify(r))

    z, w, v, u = (7, 7, 7), (3, 1, 3), (17, 25, 1), (21, 28, 5)
    change(z, [2, 1], 28, "omit fundamental discriminant", "quadratic discriminant")
    change(z, [1], 0, "cyclic as dihedral", "normal closure")
    change(v, [1], 1, "dihedral as cyclic", "normal closure")
    change(z, [6, 1], 2, "invent nontrivial Hasse index", "Hasse index")
    change(w, [6, 0], 2, "remove cubic roots", "roots of unity")
    change(z, [7, 1], 0, "remove asymmetric prime", "asymmetric prime")
    change(z, [2, 2], rows[z][2][2]+1, "drop relative tower", "conductor")
    change(u, [3, 0], 1, "use absolute class number", "Z interval")
    change(z, [11], "1", "replace odd quotient", "Z interval")
    change(z, [6, 2], 1, "omit three infinite places", "ramification")
    change(z, [6, 3], 1, "omit unit norms", "ambiguous classes")
    change(v, [3, 2], 8, "halve absolute order", "Z interval")
    change(v, [4], [4], "change class invariants", "class orders")
    change(v, [8, 1, 0], rows[v][8][0][0], "repeat a class", "class enumeration")
    for k, label, reason in ((1, "change conjugation", "minus action"),
                             (2, "change minus action", "minus action"),
                             (3, "change quadratic projection", "quadratic norm"),
                             (4, "change type norm", "reflex"),
                             (5, "change double norm", "double reflex")):
        change(v, [8, 0, k], [199], label, reason)
    t = (7, 7, 43)
    i = next(i for i, a in enumerate(rows[t][8]) if a[4] != a[5])
    change(t, [8, i, 5], rows[t][8][i][4], "identify single and double", "double reflex")
    change(z, [9, 0, 6], 2, "inflate image", "image decomposition")
    change(z, [9, 1, 0], 3, "skip order two", "order coverage")
    change(v, [9, 0, 5], 4, "ordinary for polarized", "ray kernel")
    change(v, [9, 1, 4], 1, "drop kernel classes", "ray kernel")
    change(w, [10, 0, 3], 7, "omit root quotient", "polarized index")
    change(w, [10, 0, 4], 10, "noncanonical residue", "unit quotient")
    change(w, [10, 0, 2], 5, "wrong lattice stabilizer", "unit quotient")
    reject("primitive means full rank", "primitive rank", lambda: types(True))
    reject("merge inequivalent types", "dihedral supports", lambda: simultaneous(True))
    reject("one extra local digit", "cyclic length", lambda: local_lengths(1))
    reject("shrink prime loss", "prime loss", lambda: budgets(omega=239))
    reject("widen exceptional disk", "exceptional zero", lambda: budgets(shift=12))
    reject("underpay logarithm", "log absorption", lambda: budgets(discriminant=23))
    reject("underpay packing", "packing", lambda: budgets(pack=35))
    reject("lose last minimum", "common B", lambda: budgets(final=110))
    return results


def custody(path):
    check(digest(path.read_bytes()) == ARCHIVE, "TAR")
    with tarfile.open(path, "r:") as t:
        files = [x for x in t if x.isfile()]
        check(len(files) == 41 and sum(x.size for x in files) == 314896, "members")
        raw = t.extractfile("statements_only/LangSilvermanConjecture.lean").read()
        check(digest(raw) == MEMBER and b"((B * r) ^ r * c.reg P)" in raw and
              b".OverGround " in raw and b".HeightGap" in raw, "target")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selftest", action="store_true", help="full suite (also default)")
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--archive", type=Path)
    p.add_argument("--jobs", type=int, choices=range(1, 9), default=1)
    args = p.parse_args()
    if args.archive:
        custody(args.archive)
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    budgets()
    stats, supports, lengths = types(), simultaneous(), local_lengths()
    original = gp_rows(args.checkpoint, args.jobs)
    rows = {tuple(row[0]): row for row in original}
    check(len(rows) == len(FIELDS) == 61, "field count")
    cases = [verify(rows[abc]) for abc in FIELDS]
    check(len({tuple(x["disc"][:2]) for x in cases}) == 61, "distinct fields")
    check({x["w"] for x in cases} == {2, 4, 6, 14, 18} and
          all(any(x["cyclic"] == b and x["h"][0] > 1 for x in cases) for b in (0, 1)) and
          any(x["groups"]["R"] != x["groups"]["RR"] for x in cases) and
          any(x["groups"]["R"] != x["groups"]["A"] for x in cases), "sample coverage")
    check(cases[-1]["groups"]["cok_RR"] == [0, 2] and
          cases[-1]["groups"]["cok_R"] == [2, 0], "cyclic cokernel witness")
    orbits = [o for x in cases for o in x["orbits"]]
    results = dict(cases=cases, controls=controls(rows), inputs=digest(pack(original)),
                   ranks=stats, archive=ARCHIVE if args.archive else None)
    summary = dict(fields=len(cases), cyclic=sum(x["cyclic"] for x in cases),
                   dihedral=sum(1-x["cyclic"] for x in cases), bnfcertify=3*len(cases),
                   classes=sum(x["h"][2] for x in cases), lengths=lengths, supports=supports,
                   nonmaximal=sum(o["m"] > 1 for o in orbits), orbits=len(orbits),
                   ray_ideals=sum(o["ray"] for o in orbits),
                   real_nontrivial=sum(x["h"][0] > 1 for x in cases),
                   minus_nontrivial=sum(x["h"][2] > x["h"][0] for x in cases),
                   root_savings=sum(o["H"] != o["unit_index"] for o in orbits),
                   max_dQ=max(o["dQ"] for o in orbits),
                   rejected=len(results["controls"]), digest=digest(pack(results)))
    if args.checkpoint:
        name = "checked-"+digest(Path(__file__).read_bytes())[:16]+".json"
        atomic(args.checkpoint / name, pack(dict(summary=summary, results=results)) + b"\n")
    print(json.dumps(summary, sort_keys=True))
    print(json.dumps(results["controls"], sort_keys=True))


if __name__ == "__main__":
    main()
