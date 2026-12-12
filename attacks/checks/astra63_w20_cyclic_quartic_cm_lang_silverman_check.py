#!/usr/bin/env python3
"""Cyclic quartic CM, Wave 20. GP >= 2.15 and SymPy. No network or Lean.

Use --selftest for the full suite. --checkpoint DIR keeps restartable,
content-bound GP inputs and receipts on a worker. Without it no files are
written. --archive PATH additionally checks the read-only statement.
"""
import argparse
import copy
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import tarfile

from sympy import Matrix, eye, factorint, primerange
from sympy.matrices.normalforms import hermite_normal_form

ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MEMBER = "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"
FIELDS = (5, 13, 16, 17, 29, 37, 40, 41, 53, 61, 65, 73, 80, 85, 89,
          97, 101, 109, 145, 149, 157, 173, 181, 185, 197, 221, 229, 269, 293)
GP = r"""
default(realprecision,90);
need(z,s)=if(!z,error(s));
vec4(B,z)=Vec(nfalgtobasis(B,z));
flat(M)=vector(matsize(M)[1],i,Vec(M[i,]));
ord4(B)={
  for(i=1,4,
    my(s=nfgaloisconj(B)[i],j=lift(nfgaloisapply(B,s,Mod(s,B.pol))));
    if(j!=x && lift(nfgaloisapply(B,j,Mod(j,B.pol)))==x,return([s,j])));
  error("no order four")
};
repideal(B,R,k)={
  my(a=matid(4));
  for(i=1,#R.cyc,
    my(t=k%R.cyc[i]); k=k\R.cyc[i];
    if(t,a=idealmul(B,a,idealpow(B,R.gen[i],t))));
  a
};
polker(B,J,j,v,m)={
  my(d=bnfisprincipal(B,J,3),a,u,b);
  if(d[1]!=0,return(0));
  a=d[2]; need(idealhnf(B,a)==J,"principal generator");
  u=bnfisunit(B,nfeltdiv(B,v,nfeltmul(B,a,nfgaloisapply(B,j,a))));
  need(#u==2,"norm is a unit");
  if(u[1]%2,return(0));
  a=nfeltmul(B,a,nfeltpow(B,B.fu[1],u[1]/2));
  if(nfalgtobasis(B,nfeltmul(B,a,nfgaloisapply(B,j,a)))!=nfalgtobasis(B,v),return(0));
  for(i=0,B.tu[1]-1,
    b=vec4(B,nfeltmul(B,a,nfeltpow(B,B.tu[2],i)));
    if(gcd(b[1],m)==1 && b[2]%m==0 && b[3]%m==0 && b[4]%m==0,return(1)));
  0
};
orbits(B,s,j,m)={
  my(R=bnrinit(B,m,1),ker=0,seen=List(),im=List(),mj=List(),bad=0);
  for(k=0,R.no-1,
    my(a=repideal(B,R,k),v=idealnorm(B,a),u=nfgaloisapply(B,j,a),r=idealmul(B,a,nfgaloisapply(B,s,a)));
    need(gcd(v,m)==1,"ray representative");
    listput(seen,Vec(bnrisprincipal(R,a,0)));
    need(idealmul(B,r,nfgaloisapply(B,j,r))==v*matid(4),"type norm polarization");
    ker+=polker(B,r,j,v,m);
    if(m==1,
      listput(im,Vec(bnfisprincipal(B,r,0)));
      listput(mj,Vec(bnfisprincipal(B,idealdiv(B,a,u),0)));
      bad+=(bnfisprincipal(B,idealmul(B,a,u),0)!=0)));
  need(#Set(Vec(seen))==R.no && ker>0 && R.no%ker==0,"ray count");
  [m,R.no,ker,R.no/ker,#Set(Vec(im)),#Set(Vec(mj)),bad]
};
fieldrow(f,G,c,a,P,ms)={
  my(B=bnfinit(P,1),L=nfsubfields(P,2)[1],F=bnfinit(L[1],1),s,j,eps,w,nu,q,sq,mat,t=2,hp,iu=0,
     sa=0,sb=0,et=[1,0,-1,0],S,T,X,v,pp=0,marker=0);
  need(B.sign==[0,2] && F.sign==[2,0] && bnfcertify(B)==1 && bnfcertify(F)==1,"bnfcertify/signature");
  [s,j]=ord4(B);
  eps=B.fu[1]; w=B.tu[1]; nu=bnfisunit(B,nfeltdiv(B,eps,nfgaloisapply(B,j,eps)));
  need(nu[1]==0,"relative unit");
  q=if(nu[2]%2,2,1);
  sq=nfalgtobasis(B,(Mod(x-j,P))^2);
  mat=matconcat([nfalgtobasis(B,1),nfalgtobasis(B,L[2])]);
  hp=matsolve(mat,sq);
  need(mat*hp==sq,"quadratic radicand");
  hp=Mod(hp[1]+hp[2]*x,F.pol);
  for(r=0,1,for(k=0,1,iu+=(nfhilbert(F,(-1)^k*F.fu[1]^r,hp)==1)));
  forprime(p=2,f,if(f%p==0,
    my(lp=idealprimedec(F,p),bp=idealprimedec(B,p));
    if(bp[1].e==2*lp[1].e,t+=#lp)));
  for(k=1,f,if(gcd(k,f)==1,
    my(z=4*chareval(G,c,k)); sa+=k*et[z+1]; sb+=k*et[1+(z+3)%4]));
  S=matrix(4,4,i,k,nfalgtobasis(B,nfgaloisapply(B,s,Mod(B.zk[k],P)))[i]);
  T=vector(4,i,vector(4,k,vec4(B,B.zk[i]*B.zk[k])));
  X=Mod(x-j,P);
  forprime(p=7,10000,if(B.disc*nfeltnorm(B,X)*F.disc%p,
    my(lp=idealprimedec(F,p));
    if(#lp==2,
      my(b=select(vv->subst(F.pol,x,vv)%p==0,[0..p-1])[1],z=Mod(L[2]-b,P));
      for(k=1,1000,
        my(y=z+k*p);
        if(trace(y)>0 && trace(y)^2>2*trace(y^2) && valuation(nfeltnorm(B,y),p)==2,
          pp=p;marker=k*p-b;break(2))))));
  need(pp>0,"marker");
  v=vector(#ms,k,orbits(B,s,j,ms[k]));
  print(["CM",f,a,Vec(P),B.disc,F.disc,zncharconductor(G,2*c),B.no,F.no,w,q,t,4/iu,sa,sb,Str(abs(lfun([G,c],1))),flat(S),T,v,pp,marker,Str(L[2]),nfeltnorm(B,X),vec4(B,X),vec4(B,L[2]+marker)])
};
run(f,ms)={
  my(G=znstar(f,1),r=0);
  for(a=1,f-1,if(gcd(a,f)==1 && a<lift(1/Mod(a,f)),
    my(c=znconreychar(G,a));
    if(charorder(G,c)==4 && zncharconductor(G,c)==f,
      my(H=select(i->gcd(i,f)==1 && chareval(G,c,i)==0,[1..f]),P=galoissubcyclo(f,H));
      r++;
      need(poldegree(P)==4 && galoissubcyclo(f,H,1)==f,"primitive field");
      if(chareval(G,c,-1)==1/2, fieldrow(f,G,c,a,P,ms),
        need(polsturm(P)==4,"real control");
        print(["REAL",f,a,Vec(P),nfdisc(P),zncharconductor(G,2*c)])))));
  need(r,"empty conductor");
  print(["DONE",f,r])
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


def orders(f):
    return [1, 2, 3, 4, 5] if f in (5, 13, 16, 65, 85) else [1, 2, 3]


def gp_rows(folder):
    ver = subprocess.run(["gp", "--version"], capture_output=True, check=True)
    version = (ver.stdout + ver.stderr).decode().splitlines()[0].strip()
    allrows = []
    for f in FIELDS:
        source = (GP + f"run({f},{orders(f)});\n").encode()
        key = digest(version.encode() + source)
        rows = None
        if folder:
            base = folder / f"f{f}-{key[:16]}"
            gp, rec = base.with_suffix(".gp"), base.with_suffix(".json")
            if rec.exists():
                data = json.loads(rec.read_bytes())
                check(gp.read_bytes() == source and data["key"] == key and
                      data["digest"] == digest(pack(data["rows"])), "receipt")
                rows = data["rows"]
            else:
                atomic(gp, source)
        if rows is None:
            run = subprocess.run(["gp", "-fq", "-s", "128M"], input=source,
                                 capture_output=True, check=True)
            if run.stderr:
                if folder:
                    atomic(base.with_suffix(".err"), run.stderr)
                raise RuntimeError(f"GP f={f}: {run.stderr.decode()}")
            rows = [json.loads(line) for line in run.stdout.splitlines()]
            check(rows and rows[-1] == ["DONE", f, len(rows) - 1], "GP sentinel")
            if folder:
                atomic(rec, pack(dict(rows=rows, digest=digest(pack(rows)), key=key,
                                      version=version, source=digest(source))) + b"\n")
        check(rows[-1] == ["DONE", f, len(rows) - 1] and len(rows) > 1 and
              all(t[1] == f for t in rows), "field coverage")
        allrows.extend(rows[:-1])
    return allrows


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


def ltest(f, s2, decimal):
    p, q = pi_interval()
    t = 10**32
    a = isqrt(s2*t*t//(f**3))
    lo, hi = p*a/t, q*(a+1)/t
    u, v = log_interval(f)
    bound = 1/(10*(u+Q(3, 2))*(u*(u+Q(1, 2)))**3)
    check(lo > bound and hi-lo < Q(1, 10**30) and u <= v, "L bound")
    check(lo < Q(decimal) < hi, "lfun cross-check")
    return [int(lo*10**12), int(hi*10**12)+1, int(bound*10**12)+1]


def algebra(table):
    def mul(x, y):
        return [sum(x[i]*y[j]*table[i][j][k] for i in range(4) for j in range(4))
                for k in range(4)]
    return mul


def apply(mat, x):
    return [sum(a*b for a, b in zip(y, x)) for y in mat]


def local_index(table, s, m):
    # T_m = preimage of scalar units under the reflex norm modulo m.
    mul = algebra(table)
    units = count = 0
    for x in product(range(m), repeat=4):
        y = mul(x, apply(s, x))
        z = mul(y, apply(s, apply(s, y)))
        check(z[1:] == [0]*3, "norm scalar")
        if gcd(z[0], m) == 1:
            units += 1
            count += int(all(a % m == 0 for a in y[1:]))
    check(count and units % count == 0, "unit index")
    return units // count


def edge_lattice(s, table):
    mul = algebra(table)
    edges = (eye(4)+Matrix(s)).T.tolist()
    return hermite_normal_form(Matrix([mul(x, y) for x in edges for y in edges]).T)


def span(s, table, det, m, h, edges, proposed=None):
    check(edges.shape == (4, 4) and all(x.is_Integer for x in det*edges.inv()),
          "edge containment")
    # All primes outside this set have full unit projection and good reduction.
    ps = sorted(int(p) for p in factorint(30*det*m))
    c = 16*det*h*h*prod(ps)**2 if proposed is None else proposed
    check(0 < c <= 14400*det**3*h**8, "global span size")
    mul = algebra(table)
    for p in ps:
        hl = h if m % p == 0 else 1  # all moduli here are prime powers or 1
        t = 2*p
        while hl % p == 0:
            t *= p
            hl //= p
        one = [1, 0, 0, 0]
        diffs = []
        for i in range(4):
            ys = []
            for sign in [1, -1]:
                x = one.copy()
                x[i] += sign*t
                y = mul(x, apply(s, x))
                if m % p == 0:
                    check(gcd(y[0], p) == 1 and all(b % m == 0 for b in y[1:]),
                          "projected unit")
                ys.append(y)
            diffs.append([int(a-b) for a, b in zip(*ys)])
        check(Matrix(diffs).T == 2*t*(eye(4)+Matrix(s)), "linearized reflex")
        check(Q(c, 4*t*t*det).denominator % p != 0, "local span multiplier")
    return c, len(ps)


def marked(s, table, delta, p, u, v):
    # u imaginary and p-unit, v real, supported at just one split prime of K+.
    mul = algebra(table)
    j = (Matrix(s)**2).tolist()
    check(apply(j, u) == [-i for i in u] and apply(j, v) == v, "CM marker signs")
    a = mul(u, v)
    b = apply(s, a)

    def mm(z):
        return Matrix([mul(z, e) for e in eye(4).tolist()]).T

    M, N = mm(a), mm(b)
    check(p > 5 and delta % p and M.det() % (p**3) != 0 and
          M.det() % (p*p) == 0 and mm(u).det() % p and
          any(int(x.as_numer_denom()[1]) % p == 0 for x in M.inv()*N),
          "Q orbit marker")
    return int(delta*M.det())


def field(r, multiplier=None):
    (_, f, a, pol, delta, dp, fp, h, hp, w, q, t, ei, sa, sb, lf, s, tab,
     rows, p, _, _, _, u, v) = r
    check(delta == f*f*dp and dp == fp and f % fp == 0, "discriminant")
    s2 = sa*sa + sb*sb
    hm = Q(h, hp)
    check(hm == Q(q*w*s2, 4*f*f), "relative h")
    cert = ltest(f, s2, lf)
    check([z[0] for z in rows] == orders(f), "order coverage")
    _, ray, _, pk, im, minus, bad = rows[0]
    check(ray == h and h % im == 0 and im % minus == 0 and pk % im == 0,
          "class images")
    check(minus == hm*ei/2**(t-1) and ei in [1, 2, 4] and
          t <= 2+2*len(factorint(f)), "ambiguous classes")
    check(minus**2*2**212 >= f, "degree budget")
    check(Matrix(s)**4 == eye(4) and Matrix(s)**2 != eye(4), "cyclic type")
    deg = marked(s, tab, delta, p, u, v)
    lat = edge_lattice(s, tab)
    out = []
    for m, nr, ker, orbit, *_ in rows:
        check(nr == ker*orbit and orbit % pk == 0, "ray orbit")
        H = local_index(tab, s, m)
        check(orbit*w >= im*H and (orbit*w) % (im*H) == 0 and
              (w != 2 or orbit % (im*H) == 0), "polarized index")
        c, places = span(s, tab, delta, m, H, lat, multiplier)
        check(c % m == 0, "order containment")
        out.append(dict(m=m, ray=nr, kernel=ker, K=orbit, Q=2*orbit,
                        degree=deg*m**6, index=m**3, H=H, C=c, places=places))
    return dict(f=f, a=a, delta=delta, plus=dp, h=h, hp=hp, hm=str(hm),
                w=w, Qunit=q, t=t, units=ei, im=im, minus=minus, bad=bad,
                L12=cert, edge_index=int(abs(lat.det())), orbits=out)


def parity_counts(f):
    # Independent count by conductor inversion. For characters killed by k,
    # odd ones exist exactly when -1 is not a kth power in the unit group.
    counts = {}
    for d in range(1, f+1):
        if f % d:
            continue
        units = [b for b in range(d) if gcd(b, d) == 1]
        odd = total = 0
        for k, sign in ((4, 1), (2, -1)):
            powers = {pow(b, k, d) for b in units}
            n = len(units)//len(powers)
            total += sign*n
            if (-1) % d not in powers:
                odd += sign*(n//2)
        for e, (o, r) in counts.items():
            if d % e == 0:
                odd -= o
                total -= o+r
        counts[d] = (odd, total-odd)
    return [x//2 for x in counts[f]]


def coverage(rows):
    for f in FIELDS:
        rr = [x for x in rows if x[1] == f]
        check([sum(x[0] == typ for x in rr) for typ in ("CM", "REAL")] ==
              parity_counts(f), "primitive parity")
        check(len({x[2] for x in rr}) == len(rr), "duplicate character")
        for x in rr:
            if x[0] == "REAL":
                check(x[4] == f*f*x[5], "real discriminant")


def budgets(loss=25, analytic=80, gap=4900, power=10000):
    primes = list(primerange(2, 256))
    check(4**(4*len(primes)) <= 2**(4*loss)*prod(primes), "omega constant")
    check(2000*4*Q(4, 3)**6*21**14 < 2**analytic, "analytic constant")
    check(analytic+loss+1 <= 106 and 14+3*636+29 <= 1952, "discriminant budget")
    check(6+2*40 <= 86 and 4*87+2 < 450 and 6+4*(1+6+450) < 1850,
          "multiples budget")
    check(1+9+8*13 <= 114 and 114+7+2 <= 124, "glue budget")
    check(2*(1850+450)+10+2*124+21 <= gap, "point transfer")
    check(max(9200+2*124, gap+1401) <= power, "common coefficient")


def biquad():
    # Q(i,sqrt(2)) with sigma fixing sqrt(2) and negating i.
    tab = [[[0]*4 for _ in range(4)] for _ in range(4)]
    for i, j in product(range(4), repeat=2):
        tab[i][j][i ^ j] = (-1 if i & j & 1 else 1)*(2 if i & j & 2 else 1)
    return edge_lattice(Matrix.diag(1, -1, 1, -1), tab)


def mutations(rows):
    table = {(x[1], x[2]): x for x in rows}
    outcomes = {}

    def reject(label, error, fn):
        try:
            fn()
        except Rejected as exc:
            if str(exc) != error:
                raise
            outcomes[label] = error
        else:
            raise RuntimeError("accepted mutation: "+label)

    def change(key, i, value, label, error):
        row = copy.deepcopy(table[key])
        row[i] = value
        reject(label, error, lambda: field(row))

    a, b, c = (5, 2), (16, 3), (221, 21)
    change(b, 4, 16**3, "replace f+ by f", "discriminant")
    change(b, 6, 16, "imprimitive square", "discriminant")
    change(a, 9, 2, "drop fifth roots", "relative h")
    change(a, 10, 2, "double unit index", "relative h")
    change(c, 8, 1, "use absolute h", "relative h")
    change(a, 13, -2, "corrupt Bernoulli sum", "relative h")
    change(c, 11, 2, "omit infinite places", "ambiguous classes")
    change(c, 12, 1, "omit unit norms", "ambiguous classes")
    change(c, 15, "1", "falsify lfun", "lfun cross-check")
    change(b, 16, eye(4).tolist(), "identity type", "cyclic type")
    change(a, 24, [1, 0, 0, 0], "erase asymmetric prime", "Q orbit marker")
    o = copy.deepcopy(table[c][18])
    o[0][4] = 3
    change(c, 18, o, "wrong im R", "class images")
    o = copy.deepcopy(table[c][18])
    o[0][5] = 10
    change(c, 18, o, "equate minus and reflex", "ambiguous classes")
    o = copy.deepcopy(table[c][18])
    o[0][3] = 10
    change(c, 18, o, "substitute ordinary orbit", "ray orbit")
    o = copy.deepcopy(table[c][18])
    o[2][2:4] = [40, 20]
    change(c, 18, o, "ignore nonmaximal order", "polarized index")
    o = copy.deepcopy(table[c][18])
    o[1][2] += 1
    change(c, 18, o, "alter ray kernel", "ray orbit")
    altered = copy.deepcopy(rows)
    next(x for x in altered if x[1] == 17)[0] = "CM"
    reject("real conductor 17", "primitive parity", lambda: coverage(altered))
    reject("unit span without losses", "local span multiplier", lambda: field(table[b], 1))
    reject("excess span", "global span size", lambda: field(table[b], 10**70))
    reject("biquadratic type", "edge containment",
           lambda: span(None, None, 256, 1, 1, biquad()))
    reject("omega rounded down", "omega constant", lambda: budgets(loss=24))
    reject("analytic loss cut", "analytic constant", lambda: budgets(analytic=75))
    reject("gap without rows", "point transfer", lambda: budgets(gap=4610))
    reject("coefficient under torsion", "common coefficient", lambda: budgets(power=9200))
    return outcomes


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
    p.add_argument("--selftest", action="store_true", help="explicit full run (also the default)")
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--archive", type=Path)
    args = p.parse_args()
    if args.archive:
        custody(args.archive)
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    budgets()
    rows = gp_rows(args.checkpoint)
    coverage(rows)
    cases = [field(x) for x in rows if x[0] == "CM"]
    real = [x for x in rows if x[0] == "REAL"]
    os = [o for x in cases for o in x["orbits"]]
    check(any(y["bad"] for y in cases) and any(y["im"] < y["orbits"][0]["K"]
          for y in cases) and any(y["minus"] < y["im"] for y in cases) and
          any(y["hp"] > 1 for y in cases) and any(y["h"] > y["minus"] > 1
          for y in cases), "witnesses")
    results = dict(CM=cases, real=real, controls=mutations(rows),
                   input_digest=digest(pack(rows)), archive=ARCHIVE if args.archive else None)
    summary = dict(conductors=len(FIELDS), CM=len(cases), real=len(real),
                   nonmaximal=sum(o["m"] > 1 for o in os), orbits=len(os),
                   local_tests=sum(o["places"] for o in os), rays=sum(o["ray"] for o in os),
                   max_Q=max(o["Q"] for o in os), rejected=len(results["controls"]),
                   digest=digest(pack(results)))
    if args.checkpoint:
        name = "checked-"+digest(Path(__file__).read_bytes())[:16]+".json"
        atomic(args.checkpoint / name, pack(dict(summary=summary, results=results)) + b"\n")
    print(json.dumps(summary, sort_keys=True))
    print(json.dumps(results["controls"], sort_keys=True))


if __name__ == "__main__":
    main()
