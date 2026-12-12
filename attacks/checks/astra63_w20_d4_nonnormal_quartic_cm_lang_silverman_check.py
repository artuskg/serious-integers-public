#!/usr/bin/env python3
"""Primitive D4 quartic CM: exact finite witnesses for Wave 20, Round 2.

Run with Python >= 3.10, PARI/GP 2.15.4 and SymPy. --checkpoint DIR keeps
GP scripts, certified data and checked JSON on the worker. --archive PATH
adds byte custody checks. No network calls or Lean build. The ray kernel
and simple arithmetic utilities follow the companion C4 verifier.
"""
import argparse
import copy
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import comb, gcd, isqrt, prod
from pathlib import Path
import subprocess
import tarfile

from sympy import Matrix, eye, factorint, primerange
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

ARCHIVE = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MEMBER = "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"
# (a,d), with b=a*a-d in the report.
FIELDS = ((3, 2), (3, 3), (4, 5), (4, 6), (6, 7), (5, 10), (5, 11),
          (4, 13), (4, 14), (6, 15), (6, 17), (5, 19), (8, 21), (5, 22),
          (5, 23), (6, 26), (8, 29), (6, 30), (6, 31), (6, 33), (6, 34),
          (7, 35), (12, 37), (7, 38), (7, 39), (8, 41), (7, 42), (7, 43),
          (7, 46), (7, 47), (8, 51), (8, 53), (9, 55), (8, 57), (8, 58),
          (8, 59))
GP = r"""
default(realprecision,60);
need(z,s)=if(!z,error(s));
vec4(B,z)=Vec(nfalgtobasis(B,z));
flat(M)=vector(matsize(M)[1],i,Vec(M[i,]));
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
bindmat(N,F,A)=matrix(8,4,i,j,nfalgtobasis(N,subst(F.zk[j],x,A))[i]);
up(N,M,I)={
  my(J=M*I,d=idealhnf(N,J[,1]));
  for(k=2,4,d=idealadd(N,d,J[,k]));
  d
};
transfer(N,X,Y,U,I)={
  my(J=idealmul(N,up(N,X,I),up(N,Y,I)),W=matkerint(concat(J,-U)),R=mathnf(W[9..12,]));
  need(up(N,U,R)==J,"integral ideal descent");
  R
};
quad(N,X,Y,U)={
  my(q=List(),a,v);
  for(i=1,4,for(j=i,4,
    a=nfalgtobasis(N,nfeltmul(N,X[,i],Y[,j]));
    if(i!=j,a+=nfalgtobasis(N,nfeltmul(N,X[,j],Y[,i])));
    v=matsolve(U,a);
    need(U*v==a && denominator(v)==1,"integral norm coefficient");
    listput(q,Vec(v))));
  Vec(q)
};
conjmat(B)=flat(matrix(4,4,i,k,nfalgtobasis(B,nfgaloisapply(B,-x,Mod(B.zk[k],B.pol)))[i]));
tab(B)=vector(4,i,vector(4,j,vec4(B,B.zk[i]*B.zk[j])));
relative(B,F,z)={
  my(d=rnfdisc(F,x^2-z)[1],t=2+matsize(idealfactor(F,d))[1],iu=0,eps=B.fu[1],nu,q);
  need(B.disc==F.disc^2*idealnorm(F,d),"relative tower");
  need(B.tu[1]==2 && B.sign==[0,2] && F.sign==[2,0],"CM and roots");
  nu=bnfisunit(B,nfeltdiv(B,eps,nfgaloisapply(B,-x,eps)));
  need(nu[1]==0,"Hasse index"); q=if(nu[2]%2,2,1);
  for(i=0,1,for(j=0,1,iu+=(nfhilbert(F,(-1)^i*F.fu[1]^j,z)==1)));
  [B.disc,F.disc,B.no,F.no,B.tu[1],q,t,4/iu]
};
orbits(N,B,C,U,V,W,m)={
  my(R=bnrinit(C,m,1),seen=List(),ims=List(),ker=0,plain=0,pol=0);
  for(k=0,R.no-1,
    my(I=repideal(C,R,k),v=idealnorm(C,I),J=transfer(N,V,W,U,I),e);
    need(gcd(v,m)==1 && idealnorm(B,J)==v^2,"norm ideal");
    need(idealmul(B,J,nfgaloisapply(B,-x,J))==v*matid(4),"similitude ideal");
    listput(seen,Vec(bnrisprincipal(R,I,0)));
    e=Vec(bnfisprincipal(B,J,0)); listput(ims,e);
    if(e==vector(#e),plain++;pol+=polker(B,J,-x,v,1);ker+=polker(B,J,-x,v,m)));
  need(#Set(Vec(seen))==R.no && ker>0 && R.no%ker==0,"ray enumeration");
  [m,R.no,plain,pol,ker,R.no/ker,#Set(Vec(ims))]
};
twice(N,B,C,U,A,V,W)={
  my(minus=List(),ims=List(),bad=0);
  for(k=0,B.no-1,
    my(I=repideal(B,B,k),v=idealnorm(B,I),J=transfer(N,U,A,V,I),D=transfer(N,V,W,U,J),bar=nfgaloisapply(B,-x,I),Z=idealdiv(B,I,bar));
    need(D==idealmul(B,v,Z),"double reflex ideal");
    listput(minus,Vec(bnfisprincipal(B,Z,0)));
    listput(ims,Vec(bnfisprincipal(C,J,0)));
    bad+=(bnfisprincipal(B,idealmul(B,I,bar),0)!=0));
  [#Set(Vec(minus)),#Set(Vec(ims)),bad]
};
eul(N,p)={
  my(pr=idealprimedec(N,p));
  prod(i=1,#pr,1-'t^pr[i].f)
};
run(a,d,ms)={
  my(b=a^2-d,P=x^4+2*a*x^2+b,Q=x^4+4*a*x^2+4*d,B=bnfinit(P,1),C=bnfinit(Q,1),F=bnfinit(y^2-d,1),G=bnfinit(y^2-b,1),M=nfinit(y^2-b*d),R=polcompositum(P,Q,1)[1],N=nfinit(R[1]),al=R[2],w=R[3],be,U,A,V,W,r,s,o,pm=0,vals);
  need(issquarefree(d) && issquarefree(b) && d>1 && b>1 && d!=b,"square classes");
  need(poldegree(N.pol)==8 && !nfisisom(P,Q) && #nfgaloisconj(B)==2 && #nfgaloisconj(C)==2,"nonnormal pair");
  for(i=1,4,need(bnfcertify([B,C,F,G][i])==1,"bnfcertify"));
  if((w-al)^2+al^2+2*a!=0,w=-w);
  be=w-al;
  need(be^2+al^2==-2*a && (al*be)^2==b && (al+be)==w,"D4 roots");
  U=bindmat(N,B,al); A=bindmat(N,B,be); V=bindmat(N,C,w); W=bindmat(N,C,al-be);
  r=relative(B,F,Mod(y-a,F.pol));s=relative(C,G,Mod(2*y-2*a,G.pol));
  forprime(p=2,127,
    my(t1=eul(B,p),t2=eul(C,p),u=eul(F,p),v=eul(G,p),h=eul(M,p));
    need(t1*v==t2*u && eul(N,p)*u*(1-'t)^2==v*h*t1^2,"local Artin factors");pm++);
  o=vector(#ms,i,orbits(N,B,C,U,V,W,ms[i]));
  vals=[Str(lfun(lfundiv(B.nf,F.nf),1)),Str(lfun(lfundiv(C.nf,G.nf),1))];
  print([a,d,b,r,s,M.disc,N.disc,pm,twice(N,B,C,U,A,V,W),o,conjmat(B),conjmat(C),tab(B),tab(C),quad(N,V,W,U),quad(N,U,A,V),vals]);
  print(["DONE",a,d])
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


def levels(d):
    return [1, 2, 3, 4, 5] if d in (2, 3, 5, 10, 15) else [1, 2, 3]


def gp_rows(folder):
    ver = subprocess.run(["gp", "--version"], capture_output=True, check=True)
    version = (ver.stdout + ver.stderr).decode().splitlines()[0].strip()
    for a, d in FIELDS:
        source = (GP + f"run({a},{d},{levels(d)});\n").encode()
        key = digest(version.encode() + source)
        row = None
        if folder:
            base = folder / f"d{d}-{key[:16]}"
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
                raise RuntimeError(f"GP d={d}: {run.stderr.decode()}")
            rows = [json.loads(line) for line in run.stdout.splitlines()]
            check(len(rows) == 2 and rows[1] == ["DONE", a, d], "GP sentinel")
            row = rows[0]
            if folder:
                atomic(rec, pack(dict(row=row, digest=digest(pack(row)), key=key,
                                      version=version, source=digest(source))) + b"\n")
        check(row[:2] == [a, d], "input identity")
        yield row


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


def algebra(table):
    def mul(x, y):
        return [sum(x[i]*y[j]*table[i][j][k] for i in range(4) for j in range(4))
                for k in range(4)]
    return mul


def apply(mat, x):
    return [sum(a*b for a, b in zip(y, x)) for y in mat]


PAIRS = list(combinations_with_replacement(range(4), 2))
BASIS = [[int(i == j) for i in range(4)] for j in range(4)]


def disc2(n):
    u = prod(int(p) for p, e in factorint(n).items() if e % 2)
    return u if u % 4 == 1 else 4*u


def form(coeff, x):
    return apply(list(zip(*coeff)), [x[i]*x[j] for i, j in PAIRS])


def addstep(x, i, r):
    return [y+r*(i == j) for j, y in enumerate(x)]


def exponent(cols):
    h = hermite_normal_form(Matrix(cols).T)
    check(h.shape == (4, 4), "span rank")
    return int(abs(smith_normal_form(h)[3, 3])), int(abs(h.det()))


def part(n, p):
    out = 1
    while n % p == 0:
        out *= p
        n //= p
    return out


def norm_test(c, other, j, table, target_j, target, disc):
    check(Matrix(j)**2 == eye(4) and Matrix(j).trace() == 0, "conjugation")
    # Homogeneous degree five for the composition after clearing the denominator.
    # Use the 56-point simplex grid of total weight five.
    multiply, dest = algebra(table), algebra(target)
    for i in range(6):
        for k in range(6-i):
            for t in range(6-i-k):
                x = [i, k, t, 5-i-k-t]
                bar = apply(j, x)
                u = form(c, x)
                y = dest(u, apply(target_j, u))
                z = multiply(form(other, u), bar)
                n = Matrix([multiply(x, e) for e in BASIS]).det()
                check(n > 0 and y == [n, 0, 0, 0], "similitude")
                check(z == [n*v for v in x], "double reflex")
    polar = [[v*(1+(i == k)) for v in c[h]] for h, (i, k) in enumerate(PAIRS)]
    ep, _ = exponent(polar)
    check(disc % ep == 0, "polar containment")
    return exponent(c)


def local(c, tj, target, p, m):
    # Unit residues modulo r. The allowed lifts are x + r Z_p^4.
    r = max(p, part(m, p))
    multiply = algebra(target)
    cols = [[v*r*r*(1+(i == k)) for v in c[h]] for h, (i, k) in enumerate(PAIRS)]
    total = kept = 0
    for x in product(range(r), repeat=4):
        y = form(c, x)
        n = multiply(y, apply(tj, y))
        check(n[1:] == [0]*3, "scalar integral norm")
        if n[0] % p == 0:
            continue
        total += 1
        if m % p == 0 and any(z % r for z in y[1:]):
            continue
        kept += 1
        cols.append(y)
        for i in range(4):
            cols.append([z-t for z, t in zip(form(c, addstep(x, i, r)), y)])
    check(kept > 0 and total % kept == 0, "input index")
    e, ix = exponent(cols)
    return [total//kept, part(e, p), part(ix, p), total, kept]


def span(delta_star, coeff_exp, coeff_index, locals_, m, force=None):
    h = prod(row[0] for row in locals_.values())
    ex, index = coeff_exp, coeff_index
    P = 1
    for p, (hp, ep, ix, _, _) in locals_.items():
        check(p <= 2*hp+4 and (hp == 1 or m % p == 0), "exception set")
        P *= p
        ex = ex//part(ex, p)*ep
        index = index//part(index, p)*ix
    c = 4*delta_star*h*h*P*P if force is None else force
    check(c <= 3600*delta_star*h**8, "span budget")
    check(0 < c and c % ex == 0, "span certificate")
    check(ex % m == 0 and index % m**3 == 0, "order index")
    return h, ex, index, c


def analytic(q, K, decimals):
    _, _, h, hp, w, unit, _, _ = K
    u, v = pi_interval()
    scale = 10**32
    z = isqrt(q*scale**2)
    a = Q(4*h*scale, hp*w*unit)
    lo, hi = a*u*u/(z+1), a*v*v/z
    ell = 1+log_interval(q)[0]
    check(lo > 1/(2**20*ell**6) and hi-lo < Q(1, 10**28), "Z lower")
    check(all(lo <= Q(s) <= hi for s in decimals), "Z numeric")
    return [int(10**12*lo), 1+int(10**12*hi)]


def arithmetic(row):
    a, d, b, K, S, c, N, pm, (minus, sim, bad), orbits, j, js, t, ts, rc, sc, zz = row
    check(b == a*a-d and len({disc2(d), disc2(b), disc2(b*d)}) == 3 and
          all(x > 1 and all(e == 1 for e in factorint(x).values()) for x in (d, b)),
          "D4 square classes")
    D, bp, h, hp, w, u, places, ei = K
    Dstar, bs, hs, hps, ws, us, ps, es = S
    check((bp, bs, c) == tuple(map(disc2, [d, b, d*b])), "quadratic fields")
    q = D//bp
    check(D == q*bp and Dstar == q*bs and all(q % y == 0 for y in (bp, bs, c)),
          "common conductor")
    check(N == bp*bs*c*q*q and N <= q**5, "normal discriminant")
    check(pm == 31 and max(factorint(N)) <= 127, "Euler coverage")
    check(w == ws == 2 and u in (1, 2) and us in (1, 2) and
          Q(h, hp*u) == Q(hs, hps*us), "relative h")
    check(Q(h*ei, hp*2**(places-1)) == minus and
          2 <= places <= 2+2*len(factorint(q)), "ambiguous group")
    minus_star = Q(hs*es, hps*2**(ps-1))
    check(minus_star.denominator == 1 and sim % minus_star == 0 and
          2 <= ps <= 2+2*len(factorint(q)), "reflex ambiguous group")
    im = orbits[0][6]
    check(im % minus == 0 and h % im == 0 and hs % im == 0 and
          hs % sim == 0 and h % sim == 0, "reflex image")
    check((2**77*im)**8 >= q, "effective degree")
    check([o[0] for o in orbits] == levels(d), "orders")
    return q, analytic(q, K, zz)


def verify(row):
    q, z = arithmetic(row)
    a, d, b, K, S, c, N, pm, (minus, sim, bad), orbits, j, js, t, ts, rc, sc, zz = row
    ce, ci = norm_test(rc, sc, js, ts, j, t, S[0])
    se, si = norm_test(sc, rc, j, t, js, ts, K[0])
    free = {p: local(rc, j, t, p, 1) for p in [2, 3, 5]}
    out = []
    for m, nr, plain, pol, ker, orbit, im in orbits:
        check(nr == ker*orbit and plain == nr//im and nr == plain*im and
              pol == nr//orbits[0][5] and nr == pol*orbits[0][5] and
              pol % ker == 0 and plain % pol == 0 and im == orbits[0][6], "ray counts")
        loc = free.copy()
        for p in factorint(m):
            loc[int(p)] = local(rc, j, t, int(p), m)
        h, ex, index, bound = span(S[0], ce, ci, loc, m)
        check(orbit % (im*h) == 0 and orbit % orbits[0][5] == 0, "polarized orbit")
        deg = 16*K[0]*b*m**6
        check(deg > 1 and isqrt(deg)**2 == deg, "polarization degree")
        out.append(dict(m=m, ray=nr, plain=plain, polar=pol, kernel=ker,
                        relative=orbit, absolute=2*orbit, H=h, order=m**3, deg=deg,
                        exact_C=ex, span_index=index, bound=bound, local=loc))
    return dict(a=a, d=d, b=b, K=K, reflex=S, k3=c, normal=N, q=q,
                minus=minus, im=orbits[0][6], dual_image=sim, bad=bad,
                coeff=[ce, ci, se, si], Z12=z, orbits=out)


def mixed_separation(duplicate=False):
    # D4 acts on vertices by i -> r +/- i and on edges by the left endpoint.
    G = list(product(range(4), range(2)))
    labels = []
    for edge, first in product(range(2), range(2)):
        if duplicate:
            first = 0
        for i in range(4):
            support = tuple(t for t, (r, s) in enumerate(G) if
                            i in {(r-s*edge+(-1)**s*j) % 4 for j in [first, first+1]})
            labels.append(support)
    check(all(len(s) == 4 for s in labels) and len(set(labels)) == 16, "mixed supports")
    # Evaluate fourth differences at 1 in each support, all 16 outputs.
    M = []
    for support in labels:
        v = [0]*16
        for step in product((0, 1), repeat=4):
            x = [1]*8
            for i, j in zip(support, step):
                x[i] += j
            for k, label in enumerate(labels):
                v[k] += (-1)**sum(step)*prod(x[i] for i in label)
        M.append(v)
    check(Matrix(M) == eye(16), "mixed differences")
    return len(labels)


def involution():
    # On Q(i,sqrt(2)), conjugate i only. Coefficients of x*sigma(x) in the
    # rational basis (1,i,sqrt(2),i*sqrt(2)). The rank defect is rational.
    coeff = []
    for i, j in PAIRS:
        row = [0]*4
        z = (-1 if i & j & 1 else 1)*(2 if i & j & 2 else 1)
        row[i ^ j] = z*((-1)**(j % 2) + (i != j)*(-1)**(i % 2))
        coeff.append(row)
    return coeff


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


def budgets(zexp=20, omega=25, ded=2, extra=0, main=1400, n=20, pack_exp=223,
            depth=20, reg=1221):
    # Positivity costs delta^(1/ded), transfer to one costs delta.
    check(ded > 1, "multiplicity")
    check(8*Q(11, 4)**2 < 64 and 16*64*Q(11, 4) < 2**12 and
          2*2**12 <= 2**14, "strip constants")
    check(Q(1, 2**17*4)-Q(2**14, 2**34) >= Q(1, 2**zexp), "Z exponent")
    check(19**6 < 2**26 and 2*10*2**zexp*19**6 <= 2**51, "relative constant")
    small = list(primerange(2, 256))
    check(4**(4*len(small)) <= 2**(4*omega)*prod(small), "omega loss")
    check(8*(51+1+omega) <= 616 and 2*616+12 == 1244, "q exponent")
    check((2*prod(primerange(2, 17)))**4 < 2**1024 and
          1+10+16+extra <= (114-96)*4, "shared closure")
    check(114+7+2 <= 124 and 2*124+21 == 269, "mixed rows")
    check(n-6 > 13 and 6+2*n <= 46 and 46+2 <= 48, "slope margin")
    check(6+4*(6+48) < pack_exp and pack_exp+48 <= 271, "packing")
    check(2*271+6+1 <= 550 and 550+269 <= 820 and 4*271 == 1084, "point gap")
    check(depth <= n and n+2*48+269+12-depth+2 <= 380, "unaveraged primes")
    check(400+820+1 <= reg and max(reg, 820) <= main, "regulator")
    check(1084+2*124 <= main and 1024*main == 1433600, "final exponent")


def same_index(data):
    pair = data[57]["orbits"][1:3]
    check([x["H"] for x in pair] == [6, 6] and
          [x["exact_C"] for x in pair] == [8, 9], "least multiplier")


def controls(rows, data):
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

    def change(d, path, v, label, reason, fn=arithmetic):
        r = copy.deepcopy(rows[d])
        dst = r
        for i in path[:-1]:
            dst = dst[i]
        dst[path[-1]] = v
        reject(label, reason, lambda: fn(r))

    change(2, [2], 2, "equal square classes", "D4 square classes")
    change(2, [4, 1], 8, "identify the real fields", "quadratic fields")
    change(2, [4, 0], rows[2][3][0], "identify quartic discriminants", "common conductor")
    change(2, [5], 8, "forget third quadratic", "quadratic fields")
    change(2, [6], rows[2][6]//data[2]["q"], "one Artin factor", "normal discriminant")
    change(2, [7], 30, "drop ramified local test", "Euler coverage")
    change(10, [3, 3], 1, "use absolute h", "relative h")
    change(2, [3, 5], 2, "change Hasse index", "relative h")
    change(2, [3, 4], 4, "add fourth roots", "relative h")
    change(10, [3, 6], 3, "omit real ramification", "ambiguous group")
    change(10, [3, 7], 1, "omit unit norms", "ambiguous group")
    change(2, [4, 6], 5, "overcount reflex ramification", "reflex ambiguous group")
    change(10, [8, 0], 2, "use wrong minus image", "ambiguous group")
    change(2, [9, 0, 6], 3, "corrupt im R", "reflex image")
    change(2, [16, 1], "1", "wrong reflex quotient", "Z numeric")
    change(2, [14, 0, 0], 2, "scale norm map", "similitude", verify)
    change(2, [15, 0, 0], 2, "scale dual map", "double reflex", verify)
    change(2, [11], eye(4).tolist(), "trivial conjugation", "conjugation", verify)
    change(3, [9, 0, 5], 1, "ordinary for polarized", "ray counts", verify)
    change(2, [9, 1, 4], 1, "drop a stabilizer class", "ray counts", verify)
    r = copy.deepcopy(rows[2])
    r[9][1][4:6] = [4, 2]
    reject("copy maximal degree to order", "polarized orbit", lambda: verify(r))
    reject("V4 rank four", "span rank", lambda: exponent(involution()))
    reject("identify adjacent CM types", "mixed supports", lambda: mixed_separation(True))
    y = data[57]["orbits"][1]
    c, i = data[57]["coeff"][:2]
    reject("omit local unit restriction", "span certificate",
           lambda: span(data[57]["reflex"][0], c, i, y["local"], 2, 1))
    reject("inflate multiplier", "span budget",
           lambda: span(data[57]["reflex"][0], c, i, y["local"], 2, 10**60))
    false = copy.deepcopy(data)
    false[57]["orbits"][2]["exact_C"] = 8
    reject("least C depends only on index", "least multiplier", lambda: same_index(false))
    reject("simple zero multiplicity", "multiplicity", lambda: budgets(ded=1))
    reject("halve analytic loss", "Z exponent", lambda: budgets(zexp=19))
    reject("round omega down", "omega loss", lambda: budgets(omega=24))
    reject("unbudgeted auxiliary field", "shared closure", lambda: budgets(extra=46))
    reject("extra determinant digit", "cyclic length", lambda: local_lengths(1))
    reject("insufficient n", "slope margin", lambda: budgets(n=19))
    reject("drop packing constant", "packing", lambda: budgets(pack_exp=222))
    reject("only linear length", "unaveraged primes", lambda: budgets(depth=0))
    reject("lose last minimum", "regulator", lambda: budgets(reg=820))
    reject("forget torsion lifts", "final exponent", lambda: budgets(main=1331))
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
    args = p.parse_args()
    if args.archive:
        custody(args.archive)
    if args.checkpoint:
        args.checkpoint.mkdir(parents=True, exist_ok=True)
    budgets()
    n = mixed_separation()
    lengths = local_lengths()
    check(Matrix(involution()).rank() == 2, "V4 control")
    rows = {r[1]: r for r in gp_rows(args.checkpoint)}
    check(len(rows) == len(FIELDS) == 36, "field count")
    data = {d: verify(row) for d, row in rows.items()}
    same_index(data)
    cases = list(data.values())
    orbits = [o for x in cases for o in x["orbits"]]
    check(any(x["K"][3] > 1 and x["K"][2] > x["K"][3] for x in cases) and
          any(x["im"] != x["dual_image"] for x in cases) and
          any(x["orbits"][0]["relative"] > x["im"] for x in cases) and
          any(o["relative"] > x["im"]*o["H"] for x in cases for o in x["orbits"]),
          "witnesses")
    results = dict(cases=cases, controls=controls(rows, data), inputs=digest(pack(rows)),
                   archive=ARCHIVE if args.archive else None)
    summary = dict(fields=len(cases), bnfcertify=4*len(cases), local_Euler=sum(r[7] for r in rows.values()),
                   nonmaximal=sum(o["m"] > 1 for o in orbits), orbits=len(orbits),
                   ray_ideals=sum(o["ray"] for o in orbits), mixed_rows=n, lengths=lengths,
                   nontrivial_real_class=sum(x["K"][3] > 1 for x in cases),
                   nontrivial_minus_class=sum(x["K"][2] > x["K"][3] for x in cases),
                   max_Q=max(o["absolute"] for o in orbits), max_least_C=max(o["exact_C"] for o in orbits),
                   rejected=len(results["controls"]), digest=digest(pack(results)))
    if args.checkpoint:
        name = "checked-"+digest(Path(__file__).read_bytes())[:16]+".json"
        atomic(args.checkpoint / name, pack(dict(summary=summary, results=results)) + b"\n")
    print(json.dumps(summary, sort_keys=True))
    print(json.dumps(results["controls"], sort_keys=True))


if __name__ == "__main__":
    main()
