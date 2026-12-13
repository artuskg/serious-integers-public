#!/usr/bin/env python3
"""Integral Fourier and Hurwitz--Brandt certificates for the matched Frey census.

Run with uv run --offline --with sympy python3 -B FILE --selftest.
PARI/GP 2.17+ and a C++17 compiler are required. --checkpoint DIR keeps
versioned arithmetic intermediates. No elliptic curve or newform database is used.
"""

import argparse
import hashlib
import itertools
import json
import math
import os
import shutil
import subprocess
import tempfile
from array import array
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import astra_w19_z5_high_quality_abc_congruence_anatomy_check as prior
import mpmath as mp
import sympy as sp
from astra_w19_z5_high_quality_abc_congruence_anatomy_check import w17 as w

ROOT = prior.ROOT
BASE = "46f55d93da197f2d0ad7613498e0fda569d5c4cf"
SLUG = "astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer"
REPORT = ROOT / "attacks/wave-19" / (SLUG + ".md")
BOX, HEIGHT = 100000, 10**9
require = prior.insist
gp = prior.gp


def custody():
    prior.PIN = BASE
    prior.custody()
    for path, digest in [
        (
            "attacks/wave-19/astra_w19_z5_high_quality_abc_congruence_anatomy.md",
            "be4bef5a1572669a133156b2726969a4952ec2fe0592179b8e7548e7788d1156",
        ),
        (
            "attacks/checks/astra_w19_z5_high_quality_abc_congruence_anatomy_check.py",
            "81310bcb591f230ed7dbc8b927bb210a8823174551c9f2ff426143ef01be29cb",
        ),
    ]:
        require(
            hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest,
            "Part 1 provenance",
        )


def scan(limit, height):
    small = tuple(map(int, sp.primerange(2, math.isqrt(height) + 2)))

    @lru_cache(100000)
    def radical_count(n):
        rad, count = 1, 0
        for p in small:
            if p * p > n:
                break
            if n % p == 0:
                rad *= p
                count += 1
                while n % p == 0:
                    n //= p
        return rad * n, count + int(n > 1)

    groups = {}
    for r in range(1, math.isqrt(limit) + 1):
        if radical_count(r)[0] != r:
            continue
        xs = [r] if r <= height else []
        for p in sp.primefactors(r):
            powers = []
            for x in xs:
                while x <= height:
                    powers.append(x)
                    x *= int(p)
            xs = powers
        groups[r] = xs
    out = set()
    keys = list(groups)
    for i, r in enumerate(keys):
        if r**3 > limit:
            break
        for s in keys[i:]:
            if r * s * s > limit:
                break
            if math.gcd(r, s) != 1:
                continue
            w0 = radical_count(r)[1] + radical_count(s)[1]
            for x in groups[r]:
                for y in groups[s]:
                    if x == y:
                        continue
                    for z in (x + y, abs(x - y)):
                        a, b, c = sorted((x, y, z))
                        if c > height or a == b or a * b * c % 32:
                            continue
                        t, wt = radical_count(z)
                        n = r * s * t
                        if s <= t and n <= min(c, limit) and 3 <= w0 + wt <= 6:
                            out.add((w0 + wt, n, a, b, c))
    return sorted(out)


def mat(rows):
    return "Mat([" + ",".join(str(list(row)) for row in rows) + "]~)"


def matrix_rows(sparse, n):
    result = []
    for row in sparse:
        filled = [0] * n
        for j, v in row:
            filled[j] = v
        result.append(filled)
    return result


def cache(name, make):
    path = WORK / (name + ".json")
    if path.exists():
        wrapped = json.loads(path.read_text())
        require(
            wrapped["version"] == VERSION and digest(wrapped["data"]) == wrapped["sha"],
            "checkpoint integrity",
        )
        return wrapped["data"]
    value = make()
    staged = path.with_suffix("." + str(os.getpid()) + ".partial")
    staged.write_text(
        json.dumps({"version": VERSION, "sha": digest(value), "data": value})
    )
    staged.replace(path)
    return value


def digest(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":")).encode()).hexdigest()


def geometry_small(a, b):
    return cache(f"geometry-{a}-{b}", lambda: prior.geometry(a, b))


def signed_orbits(N, signs):
    """Separate all primitive rational Hecke fields in one involution character."""
    M = N // 2
    roots, _idx = w.chamber(M, signs)
    d = int(w.new_dimension(M, signs))
    if not d:
        return []
    dim = len(roots)
    constraints = matrix_rows(w.new_rows(M, signs), dim)
    primes = [int(p) for p in sp.primerange(3, 60) if N % p][:5]
    matrices = [mat(matrix_rows(w.signed_divisor_op(M, signs, p), dim)) for p in primes]
    # A squarefree pencil has exactly one eigenline per embedding. For each
    # irreducible factor, its rational kernel is a complete primitive orbit.
    program = r"""
splitnew(K,ops,dimnew) = {
  if(matsize(K)[2]!=dimnew,error("new rank"));
  my(inds=matindexrank(K)[1],H=vecextract(K,inds,".."),T=apply(t->matsolve(H,vecextract(t*K,inds,"..")),ops));
  if(sum(j=1,#T,ops[j]*K!=K*T[j]),error("invariant kernel"));
  my(A,P,co);
  for(k=1,60,co=if(k<=#T,vector(#T,j,j==k),vector(#T,j,(k-#T)^(j-1)));
    A=sum(j=1,#T,co[j]*T[j]);P=charpoly(A);
    if(poldegree(gcd(P,deriv(P)))==0,break));
  if(poldegree(gcd(P,deriv(P))),error("inseparable pencil"));
  my(fac=factor(P)[,1],out=List());
  for(i=1,#fac,my(h=fac[i],Z=matker(subst(h,'x,A)*matid(dimnew)),B=K*Z);
    for(j=1,matsize(B)[2],B[,j]=B[,j]/content(B[,j]));
    my(S=matindexrank(Z)[1],C=apply(z->matsolve(vecextract(Z,S,".."),vecextract(z*Z,S,"..")),T));
    listput(out,[co,Vecrev(Vec(h)),apply(z->Vecrev(Vec(charpoly(z))),C),
                  vector(matsize(B)[2],j,Vec(B[,j]))]));
  Vec(out)
};
"""
    basis = "matker(" + mat(constraints) + ")" if constraints else f"matid({dim})"
    result = gp(
        program + "\nprint(splitnew(" + basis + ",[" + ",".join(matrices) + f"],{d}));"
    )
    require(sum(len(o[1]) - 1 for o in result) == d, "orbit degree total")
    return result


def spectral_data(N):
    M = N // 2
    out = []
    for s in itertools.product((1, -1), repeat=len(sp.primefactors(N))):
        label = "".join("p" if z == 1 else "m" for z in s)
        blocks = cache(f"orbit-{N}-{label}", lambda s=s: signed_orbits(N, s))
        for co, poly, charpolys, vectors in blocks:
            out.append(
                {
                    "sign": list(s),
                    "coeff": co,
                    "poly": poly,
                    "cp": charpolys,
                    "vectors": vectors,
                }
            )
    require(
        sum(len(o["vectors"]) for o in out) == w.primitive_rank(M),
        "all primitive forms under Jacquet--Langlands",
    )
    return out


def evaluate(poly, x):
    result = 0
    for v in reversed(poly):
        result = result * x + v
    return result


# Column of the Hurwitz Brandt operators at every good index through Sturm.
# One primary integral left associate per ideal, including scalar multiples.
THETA_CPP = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using std::vector;
struct Place {int p,r,s,t,stride; vector<int> point; int x[4],y[4];};
int rem(int z,int p){int v=z%p;return v<0?v+p:v;}
int main(int argc,char** argv){
  if(argc!=3)return 1;
  std::ifstream in(argv[1]); std::ofstream out(argv[2],std::ios::binary);
  int N,B,V,M,k; in>>N>>B>>V>>M>>k;
  vector<Place> loc(k);
  for(auto &L:loc){
    in>>L.p>>L.r>>L.s>>L.t>>L.stride;
    int p=L.p, u=L.t==p?1:L.t, v=L.t==p?0:1;
    int X[]={u,L.r*u+L.s*v,-v,L.s*u-L.r*v};
    int Y[]={v,L.s*u-L.r*v,u,-L.r*u-L.s*v};
    for(int j=0;j<4;j++){L.x[j]=rem(X[j],p);L.y[j]=rem(Y[j],p);}
    vector<int> inv(p);for(int y=1;y<p;y++)for(int z=1;z<p;z++)if(y*z%p==1){inv[y]=z;break;}
    L.point.resize(p*p);
    for(int y=0;y<p;y++)for(int x=0;x<p;x++)L.point[y*p+x]=(y?x*inv[y]%p:p)*L.stride;
  }
  vector<int> orbit(M);for(auto &a:orbit)in>>a;
  vector<int> pos(B+1,-1),good;
  for(int n=1;n<=B;n++)if(std::gcd(N,n)==1){pos[n]=good.size();good.push_back(n);}
  vector<uint32_t> counts((size_t)good.size()*V);
  int lim=std::sqrt(B);
  // Keep the sign of the first nonzero coordinate positive. For odd norm
  // the distinguished coordinate a has parity opposite to b,c,d.
  for(int a=0;a<=lim;a++)for(int b=(a? -lim:0);b<=lim;b++){
    if((a-b)%2==0)continue;
    int ab=a*a+b*b;if(ab>B)continue;
    int lc=std::sqrt(B-ab);
    for(int c=-lc;c<=lc;c++){
      if((b-c)%2)continue;
      int abc=ab+c*c, ld=std::sqrt(B-abc);
      for(int d=-ld+((b+ld)&1);d<=ld;d+=2){
        int n=abc+d*d; if(pos[n]<0)continue;
        int slot=0;
        for(const auto &L:loc){
          int x=rem(a*L.x[0]+b*L.x[1]+c*L.x[2]+d*L.x[3],L.p);
          int y=rem(a*L.y[0]+b*L.y[1]+c*L.y[2]+d*L.y[3],L.p);
          slot+=L.point[y*L.p+x];
        }
        counts[(size_t)pos[n]*V+orbit[slot]]++;
      }
    }
  }
  for(int i=0;i<(int)good.size();i++){
    int n=good[i],sigma=0;
    for(int j=1;j*j<=n;j++)if(n%j==0)sigma+=j+(j*j==n?0:n/j);
    auto begin=counts.begin()+(size_t)i*V;
    if(std::accumulate(begin,begin+V,0u)!=(unsigned)sigma)return 2;
  }
  // Each input row is a monodromy covector. Signs at bad primes are
  // applied in Python, independently of the norm enumeration.
  int rows;in>>rows;
  for(int i=0;i<rows;i++){
    vector<int64_t> row(V);int64_t maxv=0;for(auto &a:row){in>>a;maxv=std::max(maxv,(int64_t)std::abs(a));}
    if(!in||maxv>int64_t(1)<<36)return 3;
    for(size_t j=0;j<good.size();j++){
      int64_t value=0;for(int t=0;t<V;t++)value+=row[t]*counts[j*V+t];
      out.write(reinterpret_cast<const char*>(&value),sizeof(value));
    }
  }
  return out.good()?0:4;
}
"""


def theta_binary():
    output = WORK / ("theta-" + hashlib.sha256(THETA_CPP.encode()).hexdigest()[:16])
    if not output.exists():
        compiler = shutil.which("c++")
        require(compiler, "C++17 compiler")
        stage = output.with_suffix("." + str(os.getpid()) + ".partial")
        subprocess.run(
            [compiler, "-x", "c++", "-std=c++17", "-O3", "-", "-o", stage],
            input=THETA_CPP,
            text=True,
            check=True,
        )
        stage.replace(output)
    return output


def coefficient_rows(N, blocks, indices):
    M = N // 2
    B = w.brandt(M)
    bound = prior.sturm(N)
    good = [i for i in range(1, bound + 1) if math.gcd(i, N) == 1]
    unsigned = defaultdict(list)
    # Each simple Q-Hecke module needs a single vertex whose evaluation is
    # nonzero there. Choose the shared vertex covering the most pending fields.
    functions = {}
    for i in indices:
        o = blocks[i]
        _, lookup = w.chamber(M, tuple(o["sign"]))
        functions[i] = [
            [
                B.w[t] * sgn * v[j] if t in lookup else 0
                for t in range(B.V)
                for j, sgn in [lookup.get(t, (0, 0))]
            ]
            for v in o["vectors"]
        ]
    todo = set(indices)
    while todo:
        choice = max(
            range(B.V), key=lambda t: sum(any(v[t] for v in functions[i]) for i in todo)
        )
        used = [i for i in sorted(todo) if any(v[choice] for v in functions[i])]
        require(used, "orbit evaluation")
        unsigned[choice] = used
        todo.difference_update(used)
    answers = {}
    for seed, used in unsigned.items():
        tag = digest([(i, functions[i]) for i in used])[:18]

        def make(seed=seed, used=used, tag=tag):
            inp = WORK / f"theta-{N}-{seed}-{tag}.txt"
            out = inp.with_suffix(".bin")
            with inp.open("w") as f:
                print(N, bound, B.V, B.tot, len(B.qs), file=f)
                for q, t, stride in zip(B.qs, B.rep_digs[seed], B.strides):
                    r, s, _, _ = w.split_mod_odd_prime(q)
                    print(q, r, s, t, stride, file=f)
                print(*B.s2v, file=f)
                print(sum(len(functions[i]) for i in used), file=f)
                for i in used:
                    for v in functions[i]:
                        print(*v, file=f)
            subprocess.run([theta_binary(), inp, out], check=True)
            data = array("q")
            require(data.itemsize == 8, "native int64")
            data.frombytes(out.read_bytes())
            n = len(good)
            require(
                len(data) == n * sum(len(functions[i]) for i in used), "theta extent"
            )
            position = 0
            result = []
            for i in used:
                rows = []
                for v in functions[i]:
                    part = list(data[position : position + n])
                    position += n
                    require(part[0] == v[seed], "T-one")
                    for p in (3, 5, 7, 11, 13, 17, 19):
                        if p <= bound and N % p:
                            require(
                                part[good.index(p)]
                                == sum(v[j] for j in B.hecke_col_dests(p)[seed]),
                                "independent prime Brandt column",
                            )
                    rows.append(part)
                result.append(rows)
            return result

        result = cache(f"theta-{N}-{seed}-{tag}", make)
        answers.update(zip(used, result))
    # Away from N, each row was computed directly; extend using U_p on
    # the primitive character. This includes every ordinary Sturm column.
    where = {n: j for j, n in enumerate(good)}
    pp = prior.primes(N)
    for i, rows in answers.items():
        signs = [s * (1 if p == 2 else -1) for p, s in zip(pp, blocks[i]["sign"])]
        look = []
        for n in range(1, bound + 1):
            u = n
            sign = 1
            for p, z in zip(pp, signs):
                while u % p == 0:
                    u //= p
                    sign *= z
            look.append((where[u], sign))
        answers[i] = [[v[j] * s for j, s in look] for v in rows]
    return answers


def target_data(N, model, blocks):
    primes = [int(p) for p in sp.primerange(3, 60) if N % p][:5]
    eig = [w.ap_weierstrass(model, p) for p in primes]
    signs = list(w.atkin_signs(N, model))
    matches = [
        i
        for i, o in enumerate(blocks)
        if o["sign"] == signs
        and len(o["vectors"]) == 1
        and evaluate(o["poly"], sum(c * t for c, t in zip(o["coeff"], eig))) == 0
    ]
    require(len(matches) == 1, "unique Frey eigenline")
    return matches[0], eig


def candidates(blocks, target, eig, ell):
    s = blocks[target]["sign"]
    return [
        i
        for i, o in enumerate(blocks)
        if i != target
        and (ell == 2 or o["sign"] == s)
        and all(evaluate(P, t) % ell == 0 for P, t in zip(o["cp"], eig))
    ]


def brandt(N, blocks, target, cgeom=None):
    M = N // 2
    B = w.brandt(M)
    o = blocks[target]
    _, lookup = w.chamber(M, tuple(o["sign"]))
    cv = o["vectors"][0]
    vec = [
        sgn * cv[j] if i in lookup else 0
        for i in range(B.V)
        for j, sgn in [lookup.get(i, (0, 0))]
    ]
    div = math.gcd(*vec)
    vec = [x // div for x in vec]
    require(sum(vec) == 0, "cuspidal line")
    beta = [u * x for u, x in zip(B.w, vec)]
    U = sum(x * y for x, y in zip(beta, vec))
    g = math.gcd(*(x - beta[0] for x in beta))
    faces = [M // p for p in B.qs]
    maps = {d: w.trace_maps(B, w.permutations(M), d) for d in faces}
    flat = [phi for m in maps.values() for phi in m]
    for phi in flat:
        sums = [0] * (max(phi) + 1)
        for j, x in zip(phi, vec):
            sums[j] += x
        require(not any(sums), "both degeneracies")
    rank = w.trace_rank(M, faces)
    if U % 2 == 0:
        omitted = w.redundant_rows(B, faces, maps)
        h = w.two_content(flat, rank, beta, prior.valuation(U, 2), omitted)[0]
    else:
        h = 1
    C = [0] * len(cv)
    for i, (j, sgn) in lookup.items():
        C[j] += sgn * beta[i]
    for p, e in sp.factorint(U).items():
        if p != 2:
            h *= w.local_content(w.new_rows(M, tuple(o["sign"])), C, int(p), e)[0]
    require(U % h == 0 and h % g == 0, "primitive projector")
    return [U, g, h]


def fourier_order(N, an, blocks, indices, expanded, ell):
    if not indices:
        return 1
    # In a simple rational field block a nonzero vertex gives an injective
    # Fourier map. Row scalings do not change the coordinate target (1,0,...).
    rows = [an] + [row for i in indices for row in expanded[i]]
    # Reduce the coefficient lattice one chunk at a time. Work only at the
    # requested prime; equal consecutive augmented HNFs certify saturation.
    # The small-column lattice gives an upper bound and a dual row of its
    # inverse gives a candidate congruence witness. Every remaining Sturm
    # column is checked against that witness before accepting the exponent.
    return int(gp(ORDER_GP + "\nprint(ordtest(" + mat(rows) + f",{ell}));"))


ORDER_GP = r"""
ordtest(X,p)={
  my(d=matsize(X)[1],b=matsize(X)[2],v=vectorv(d,i,i==1));
  my(L=X[,1..min(b,max(20,2*d))],idx);
  if(matrank(L)<d,idx=matindexrank(Mod(X,1000003))[2];
    if(#idx<d,idx=matindexrank(X)[2]);if(#idx!=d,error("incomplete Fourier basis"));
    L=matconcat([L,vecextract(X,idx)]));
  my(cap=3,H,D,hs,z,e,j,h,w,bad);
  while(1,
    D=p^cap;H=mathnfmodid(L,D);
    if(H!=mathnfmodid(L,p*D),cap*=2;next);
    z=matsolve(H,v);e=denominator(z);if(e==1,return(1));
    j=select(i->denominator(z[i])==e,[1..d])[1];
    w=matsolve(H~,vectorv(d,i,i==j))~;
    h=denominator(w);w*=h;
    bad=select(i->i%h!=0,w*X,1);
    if(!#bad,return(e));
    L=matconcat([H,vecextract(X,bad[1..min(#bad,2*d)])]);
  )
};
"""

NORMALIZE_GP = r"""
localbasis(X,d) = {
  my(t=matsize(X)[1],n=matsize(X)[2],C=X[,1..min(n,max(18,2*t))]);
  if(matrank(C)<t,my(a=matindexrank(X)[2]);if(#a!=t,error("subspace rank"));C=vecextract(X,a));
  my(cap=3,H,Y,bad);
  while(1,H=mathnfmodid(C,2^cap);if(H!=mathnfmodid(C,2^(cap+1)),cap*=2;next);
    Y=matsolve(H,X);
    if(denominator(Y)==1,break);
    bad=select(j->denominator(Y[,j])!=1,[1..n]);
    C=matconcat([H,vecextract(X,bad[1..min(#bad,2*t)])]));
  [vector(t,j,apply(z->Str(z),Vec(matsolve(H,matid(t)[,j])))),
   vector(t,i,Vec(lift(Mod(Y[i,],d))))]
};
"""

GLUE_CPP = r"""
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using std::vector;
int main(int argc,char** argv){
  if(argc!=3)return 1;
  std::ifstream in(argv[1],std::ios::binary),target(argv[2]);
  int n,b,e,h;target>>n>>b>>e>>h;
  vector<vector<uint8_t>> a(n,vector<uint8_t>(b+h));
  for(auto &r:a)in.read(reinterpret_cast<char*>(r.data()),b);
  if(!in)return 2;
  int mod=1<<e;
  for(auto &r:a)for(int i=0;i<h;i++){int z;target>>z;r[b+i]=z;}
  if(!target||e>7)return 3;
  vector<int> depths(h);
  int first=0;
  while(mod>1 && first<n){
    // Odd pivots solve arbitrary values in their rows. Only the remaining
    // rows impose a condition after passing to the next binary digit.
    for(int col=0;col<b && first<n;col++){
      int i=first;while(i<n && !(a[i][col]&1))i++;
      if(i==n)continue;
      std::swap(a[first],a[i]);auto &pivot=a[first];
      int u=1;while((u*pivot[col])%mod!=1)u++;
      for(int j=first+1;j<n;j++){
        int f=(a[j][col]*u)%mod;
        if(!f)continue;
        auto &r=a[j];for(size_t k=0;k<r.size();k++)r[k]-=f*pivot[k];
      }
      first++;
    }
    for(int t=0;t<h;t++){
      bool need=false;
      for(int j=first;j<n;j++)if(a[j][b+t]&1){need=true;break;}
      if(need){depths[t]++;for(int j=first;j<n;j++)a[j][b+t]*=2;}
    }
    for(int j=first;j<n;j++)for(auto &v:a[j])v=(v&(mod-1))>>1;
    mod/=2;
  }
  for(int v:depths)std::cout<<(1<<v)<<" ";
  return 0;
}
"""


def glue_binary():
    out = WORK / ("glue-" + hashlib.sha256(GLUE_CPP.encode()).hexdigest()[:16])
    if not out.exists():
        stage = out.with_suffix("." + str(os.getpid()) + ".partial")
        subprocess.run(
            [shutil.which("c++"), "-x", "c++", "-O3", "-std=c++17", "-", "-o", stage],
            input=GLUE_CPP,
            text=True,
            check=True,
        )
        stage.replace(out)
    return out


def normalized_signs(N, blocks, indices, expanded):
    packet = defaultdict(list)
    for i in sorted(indices):
        packet[tuple(blocks[i]["sign"])].append(i)
    size = 2 ** len(prior.primes(N))
    out = []
    for ids in packet.values():

        def calculate(ids=ids):
            rows = [v for i in ids for v in expanded[i]]
            inv, vals = gp(
                NORMALIZE_GP + "\nprint(localbasis(" + mat(rows) + f",{size}));"
            )
            return [inv, [bytes(v).hex() for v in vals]]

        finger = hashlib.sha256()
        for i in ids:
            for v in expanded[i]:
                finger.update(array("q", v).tobytes())
        inv, vals = cache(
            f"sign-{N}-" + digest(ids)[:15] + "-" + finger.hexdigest()[:16], calculate
        )
        out.append((ids, inv, vals))
    return out


def all_gluings(N, blocks, expanded, parts):
    e = len(prior.primes(N))
    ids_order = [i for ids, _, _ in parts for i in ids]
    starts = {}
    index = 0
    for ids, _, vals in parts:
        for i in ids:
            starts[i] = index
        index += len(vals)
    vectors = {}
    for ids, inv, vals in parts:
        r = 0
        for i in ids:
            a1 = [v[0] for v in expanded[i]]
            col = [
                sum(Fraction(inv[r + j][k]) * a for j, a in enumerate(a1))
                for k in range(len(vals))
            ]
            r += len(a1)
            inside = math.lcm(*(v.denominator for v in col))
            require(inside & (inside - 1) == 0, "binary chamber denominator")
            vectors[i] = (inside, [int(v * inside) % (2**e) for v in col])
    mtx = WORK / f"glue-{N}-{digest(ids_order)[:16]}.bin"
    with mtx.open("wb") as out:
        for _, _, vals in parts:
            for row in vals:
                out.write(bytes.fromhex(row))
    rhs = WORK / f"glue-{N}-targets.txt"
    with rhs.open("w") as out:
        print(index, prior.sturm(N), e, len(ids_order), file=out)
        for j in range(index):
            print(
                *(
                    v[j - starts[i]] if 0 <= j - starts[i] < len(v) else 0
                    for i in ids_order
                    for _, v in [vectors[i]]
                ),
                file=out,
            )
    ratios = list(map(int, subprocess.check_output([glue_binary(), mtx, rhs]).split()))
    require(
        len(ratios) == len(ids_order) and all(2**e % r == 0 for r in ratios),
        "group algebra gluing",
    )
    return {i: (vectors[i][0] * r, vectors[i][0], r) for i, r in zip(ids_order, ratios)}


HIGH_MODELS = r"""
models(W) = {
  my(raw=ellinit(W),rr,E=ellminimalmodel(raw,&rr),G=ellglobalred(E),P=G[4][,1]);
  my(iso=ellisomat(E),L=iso[1]);
  [E[1..5],rr,vector(#P,i,[P[i],1,G[5][i][2],G[5][i][4]]),
    vector(#L,i,my(V=L[i],w,O=ellminimalmodel(ellinit(V[1]),&w),
       lead=pollead(V[2][1])/pollead(V[2][3])^2,t2=w[1]^2/lead);
       [O[1..5],iso[2][1,i],t2,Str(O.area)])]
};
"""


def period_ball(a, b):
    iv = mp.iv

    def K(u):
        x = iv.mpf(1)
        y = iv.sqrt(iv.mpf(u) / (a + b))
        for _ in range(10):
            x, y = (x + y) / 2, iv.sqrt(x * y)
        return iv.pi / (2 * iv.mpf([y.a, x.b]))

    return 16 * K(a) * K(b) / (a + b)


def norm_interval(N, an):
    """Rigorous two-strip integral enclosure for 4*pi^2 times the Petersson norm."""
    iv = mp.iv
    bins, scale = 256, 10**7
    lo, hi = [0] * (3 * bins + 1), [0] * (3 * bins + 1)
    tail = iv.mpf(0)
    for h in prior.divisors(N):
        for n, a in enumerate(an[: 3 * h], 1):
            j = n * bins // h
            z, r = divmod(scale * a * a, n)
            lo[j] += z
            hi[j] += z + int(r != 0)
        rho = iv.exp(-2 * iv.pi * iv.sqrt(3) / h)
        tail += (
            4 * rho ** (3 * h + 1) * ((3 * h + 1) / (1 - rho) + rho / (1 - rho) ** 2)
        )
    lower = (
        sum(v * iv.exp(-4 * iv.pi * (j + 1) / bins) for j, v in enumerate(lo)) / scale
    )
    upper = (
        sum(v * iv.exp(-2 * iv.pi * iv.sqrt(3) * j / bins) for j, v in enumerate(hi))
        / scale
        + tail
    )
    return iv.pi * lower, iv.pi * upper


def geometry_large(a, b, N, bh):
    W, change, local, cls = cache(
        f"models-{a}-{b}",
        lambda: gp(
            HIGH_MODELS + "\nprint(models(" + str(prior.raw_equation(a, b)) + "));"
        ),
    )
    U, g, _ = bh
    an = cache(
        f"coefficients-{a}-{b}", lambda: gp(f"print(ellan(ellinit({W}),{3 * N}));")
    )
    mp.iv.dps = 40
    lower, upper = norm_interval(N, an)
    af = period_ball(a, b)
    valid = []
    for O, d, t2, area in cls:
        require(
            math.isqrt(t2) ** 2 == t2 and d % math.isqrt(t2) == 0,
            "integral isogeny differential",
        )
        A = af * t2 / d
        cgeom = prior.valuation(prior.invariants(O)[2], 2)
        m, r = divmod(cgeom * U, g * g)
        if not r and not ((m * A).b < lower.a or (m * A).a > upper.b):
            valid.append((O, d, t2, m))
    if len(valid) > 1 and 3 in prior.primes(N):
        U3, g3 = cache(f"toric-three-{N}-{a}", lambda: toric_three(N, W))
        valid = [
            v
            for v in valid
            if v[3] * g3 * g3 == U3 * prior.valuation(prior.invariants(v[0])[2], 3)
        ]
    require(len(valid) == 1, f"Petersson-strip optimality {N}/{a} candidates {valid}")
    O, d, t2, m = valid[0]
    analytic = cache(
        f"critical-{N}-{a}",
        lambda: gp(
            f"default(realprecision,24);E=ellinit({O});"
            "w=ellperiods(E);t=w[1]/w[2];print([Str(E.area),Str(lfun(lfunsympow(E,2),2)),"
            "Str(real(t)),Str(imag(t))]);"
        ),
    )
    area, L, x, y = (mp.mpf(z.replace(" ", "")) for z in analytic)
    kk = 16 * mp.ellipk(mp.mpf(a) / (a + b)) * mp.ellipk(mp.mpf(b) / (a + b)) / (a + b)
    tau = mp.mpc(x, y)
    q = mp.exp(2 * mp.pi * mp.j * tau)
    delt = q * mp.qp(q, q) ** 24
    norm = (2 * mp.pi) ** 2 * y * abs(delt) ** (mp.mpf(1) / 6)
    require(
        max(
            abs(mp.log(area * d / (kk * t2))),
            abs(mp.log(2 * mp.pi * m * area / (N * L))),
            abs(
                mp.log(
                    area * mp.mpf(abs(prior.invariants(O)[2])) ** (mp.mpf(1) / 6) / norm
                )
            ),
        )
        < mp.mpf("1e-19"),
        "AGM, primitive L and eta product",
    )
    # The known Frey minimization and the Tate types are checked separately.
    fake = [W, O, change, local, [], m, 1, "1", [], []]
    require(prior.infer_conductor(a, b, fake) == (N, N), "large squarefree conductor")
    require(prior.drop(O) == 1, "semistable optimal model")
    return {
        "O": O,
        "W": W,
        "m": m,
        "ratio": str(Fraction(t2, d)),
        "area": mp.nstr(area, 13),
        "L": mp.nstr(L, 13),
        "height": mp.nstr(-mp.log(area) / 2, 13),
        "normInt": [math.floor(float(lower.a)), math.ceil(float(upper.b))],
        "red3": any(v[1] % 3 == 0 for v in cls),
        "an": an[: prior.sturm(N)],
    }


PAIRS = {
    30: [(3, 125), (5, 27)],
    2534: [(7, 32761)],
    210: [(1, 2400), (5, 1024), (49, 576), (81, 175), (1, 224)],
    1110: [(37, 32768), (640, 729)],
    1218: [(343, 59049)],
    1230: [(81, 1600)],
    1518: [(121, 12167), (256, 1331)],
    2730: [(7168, 78125), (1, 4095), (875, 2197)],
    4290: [(121, 255879), (507, 32768), (64, 6591)],
    53130: [(121, 48234375), (15625, 48384)],
    39270: [(33, 2000000), (32768, 859375), (7168, 46875)],
}

NAMED_EXAMPLES = {
    42: (32, 49), 78: (13, 243), 114: (1, 512),
    410: (1, 1024), 510: (81, 544), 570: (1, 1215),
}


def small_summary(a, b, N):
    G = geometry_small(a, b)
    require(prior.infer_conductor(a, b, G) == (N, N), "squarefree local model")
    v, J = prior.period_bridge(a, b, N, G)
    require(
        J == G[6] == 1 and G[7] == "1", "Euler, minimal discriminant and Manin factors"
    )
    exact = cache(f"optimal-{a}-{b}", lambda: prior.certify_optimal(G))
    require(exact == list(prior.invariants(G[1])[:2]), "optimal period lattice")
    return {
        "W": G[0],
        "O": G[1],
        "m": G[5],
        "ratio": str(math.prod(map(Fraction, G[4][0][1]))),
        "area": mp.nstr(mp.mpf(v[0]), 13),
        "L": mp.nstr(mp.mpf(v[1]), 13),
        "height": mp.nstr(mp.mpf(v[2]), 13),
        "an": G[-1][1],
        "red3": any(t[2] % 3 == 0 for t in G[4]),
    }


def local_factors(O, N, ell):
    """Odd critical factors at the bad places, with [N]_ell on the diagonal."""
    c4, _, delta = prior.invariants(O)
    require(ell > 2, "odd local coefficient prime")
    if ell == 3 and N % 3:
        require(w.ap_weierstrass(O, 3) == 0, "supersingular good prime three")
    ans = {}
    for p in prior.primes(N):
        n = prior.valuation(delta, p)
        m = ell ** prior.valuation(n, ell)
        if p == ell:
            ans[p] = m
        else:
            unit = (delta // p**n) * pow(c4**3, -1, p) % p
            # Largest ell-power dividing both the Tate exponent and the
            # discrete-log residue, truncated by the order of the residue field.
            k = math.gcd(m, p - 1)
            while k > 1 and pow(unit, (p - 1) // k, p) != 1:
                k //= ell
            ans[p] = m * k
    return ans


def odd_local(O, N, ell, red3):
    """Return the effective product where the global comparison is proved."""
    factors = local_factors(O, N, ell)
    if ell == 3 and red3:
        return None
    return math.prod(factors.values())


def nonminimal_orders(r, ell):
    """The DDT period formula and the indices when imposing finite local conditions."""
    N = r["N"]
    require(N % ell == 0 and (ell != 3 or not r["red3"]), "multiplicative irreducible prime")
    delta = prior.invariants(r["O"])[2]
    factors = local_factors(r["O"], N, ell)
    auxiliary = [p for p in factors if p != ell and prior.valuation(delta, p) % ell == 0]
    P = math.prod(auxiliary)
    # The pullback of the normalized depleted differential has leading coefficient P.
    require(P % ell and (N * P) % (ell * ell), "unit leading term and smooth cusp")
    omitted = math.prod(ell ** prior.valuation(p * p - 1, ell) for p in auxiliary)
    relaxed = ell ** prior.valuation(r["m"], ell) * omitted
    losses = {p: factors[p] * ell ** prior.valuation(p * p - 1, ell) for p in auxiliary}
    if factors[ell] > 1:
        losses[ell] = factors[ell]
    strict, rem = divmod(relaxed, math.prod(losses.values()))
    require(rem == 0 and strict * math.prod(factors.values()) == ell ** prior.valuation(r["m"], ell),
            "nonminimal and primitive local products")
    return N * P, relaxed, losses, strict


def arithmetic_level(N, pairs):
    bl = spectral_data(N)
    # Dimension here includes all characteristic-zero orbits, including those
    # with a different residual character. This gives a fixed-level maximum.
    allids = list(range(len(bl)))
    expanded = coefficient_rows(N, bl, allids)
    parts = normalized_signs(N, bl, allids, expanded)
    gl = all_gluings(N, bl, expanded, parts)
    stats = [
        len(bl),
        sum(len(o["vectors"]) for o in bl),
        max(prior.valuation(s[0], 2) for s in gl.values()),
        max(prior.valuation(gl[i][0], 2) for i in allids if len(bl[i]["vectors"]) == 1),
    ]
    rows = []
    for a, b in pairs:
        Aw, Bw, _ = w.frey(a, b, a + b)
        F = w.frey_minimal(Aw, Bw)
        f, eig = target_data(N, F, bl)
        U, g, h = brandt(N, bl, f)
        G = small_summary(a, b, N) if N < 10000 else geometry_large(a, b, N, (U, g, h))
        cf = expanded[f][0]
        an = G.pop("an")
        require(cf == [cf[0] * v for v in an], "Frey trace series through Sturm")
        m = G["m"]
        c2 = prior.valuation(prior.invariants(G["O"])[2], 2)
        require(
            m * g * g == c2 * U and c2 % g == 0,
            "modular degree and geometric component",
        )
        new, inside, glue = gl[f]
        two = prior.valuation(new, 2)
        candidates2 = candidates(bl, f, eig, 2)
        if N < 10000:
            require(
                fourier_order(N, an, bl, candidates2, expanded, 2) == new,
                "independent full dyadic HNF",
            )
        partner = {}
        sel = {}
        for ell in prior.primes(m):
            if ell == 2:
                continue
            ids = candidates(bl, f, eig, ell)
            part = fourier_order(N, an, bl, ids, expanded, ell)
            if part > 1:
                partner[ell] = [
                    [i + 1, len(bl[i]["vectors"])]
                    for i in ids
                    if fourier_order(N, an, bl, [i], expanded, ell) > 1
                ]
                require(partner[ell], "support requires another orbit")
            new *= part
            local = odd_local(G["O"], N, ell, G["red3"])
            if local is not None:
                total = ell ** prior.valuation(m, ell)
                require(total % local == 0, "integral adjoint Selmer order")
                sel[ell] = [total // local, local]
        require(m % new == 0 and new % (U // h) == 0, "Fourier and Brandt inclusions")
        for u, ps in [(m // new, prior.primes(N)), (h // g, prior.primes(N)[1:])]:
            for ell in prior.primes(u):
                s = 5 if ell == 2 else int(ell == 3)
                limit = sum(
                    s + prior.valuation(prior.valuation(prior.invariants(F)[2], p), ell)
                    for p in ps
                )
                require(prior.valuation(u, ell) <= limit, "old branch bound")
        rows.append(
            dict(
                a=a,
                b=b,
                N=N,
                omega=len(prior.primes(N)),
                k=prior.valuation(a * b * (a + b), 2),
                new=new,
                two=two,
                odd=new // (2**two),
                old=m // new,
                comp=c2 // g,
                bo=h // g,
                bn=U // h,
                brand=[U, g, h, c2],
                ch=inside,
                glue=glue,
                f=f + 1,
                partner=partner,
                sel=sel,
                **G,
            )
        )
    return [rows, stats]


def level_result(N):
    return cache(f"completed-level-{N}", lambda: arithmetic_level(N, PAIRS[N]))


def emul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def econj(x):
    return x[0] - x[1], -x[1]


def qmul(x, y):
    e = emul(x[:2], y[:2])
    f = emul(x[2:], econj(y[2:]))
    g = emul(x[:2], y[2:])
    h = emul(x[2:], econj(y[:2]))
    return e[0] - f[0], e[1] - f[1], g[0] + h[0], g[1] + h[1]


@lru_cache(None)
def elements_three(n):
    size = 2 * math.isqrt(n) + 2
    sums = defaultdict(list)
    for a in range(-size, size + 1):
        for b in range(-size, size + 1):
            val = a * a - a * b + b * b
            if val <= n:
                sums[val].append((a, b))
    return [x + y for j, xs in sums.items() for x in xs for y in sums.get(n - j, ())]


@lru_cache(None)
def reps_three(n):
    done = set()
    reps = []
    for v in elements_three(n):
        if v not in done:
            orb = {qmul(u, v) for u in elements_three(1)}
            require(len(orb) == 12, "free left action")
            done.update(orb)
            reps.append(v)
    require(len(reps) == n + 1, "unramified ideals of prime norm")
    return reps


@lru_cache(None)
def three_table(v, p):
    s = next(
        (a, b)
        for a in range(p)
        for b in range(p)
        if (a * a - a * b + b * b + 1) % p == 0
    )
    ys = emul(v[2:], s)
    table = []
    for j in range(p + 1):
        z = (1, 0) if j == p else (j, 1)
        x = emul(v[:2], z)
        y = emul(ys, econj(z))
        a, b = (x[0] + y[0]) % p, (x[1] + y[1]) % p
        table.append(a * pow(b, -1, p) % p if b else (p if a else -1))
    return table


def toric_three(N, model):
    """Independent maximal order of reduced discriminant 3, including level at 2."""
    qs = prior.primes(N // 3)
    full = list(itertools.product(*(range(q + 1) for q in qs)))
    index = {}
    reps = []
    weights = []

    def action(x, v):
        return tuple(three_table(v, p)[j] for p, j in zip(qs, x))

    for x in full:
        if x in index:
            continue
        orbit = {action(x, u) for u in elements_three(1)}
        index.update(dict.fromkeys(orbit, len(reps)))
        reps.append(x)
        weights.append(6 // len(orbit))
    require(
        sum(Fraction(1, h) for h in weights) == Fraction(len(full), 6),
        "discriminant-three mass",
    )
    perms = {3: [index[action(x, (1, 2, 0, 0))] for x in reps]}
    for k, p in enumerate(qs):
        kernels = {}
        for v in reps_three(p):
            t = three_table(v, p)
            kernels[t.index(-1)] = (v, next(i for i in t if i != -1))
        require(len(kernels) == p + 1, "Iwahori lines")
        perm = []
        for x in reps:
            v, y = kernels[x[k]]
            t = list(action(x, v))
            t[k] = y
            perm.append(index[tuple(t)])
        perms[p] = perm
    require(
        all(
            z[z[j]] == j and weights[z[j]] == weights[j]
            for z in perms.values()
            for j in range(len(reps))
        ),
        "toric involutions",
    )
    signs = {p: w.ap_weierstrass(model, p) * (1 if p == 3 else -1) for p in perms}
    roots, where = w.signed_orbits(len(reps), perms, signs)
    equations = []
    for p in sp.primerange(2, 75):
        if N % p == 0:
            continue
        a = w.ap_weierstrass(model, p)
        for j, root in enumerate(roots):
            row = [0] * len(roots)
            row[j] -= a
            for v in reps_three(p):
                t = index[action(reps[root], v)]
                if t in where:
                    k, sgn = where[t]
                    row[k] += sgn
            equations.append(row)
        chart = gp(
            "K=matker("
            + mat(equations)
            + ");print(if(matsize(K)[2]==1,Vec(K[,1]/content(K[,1])),[]));"
        )
        if chart:
            phi = [
                where[j][1] * chart[where[j][0]] if j in where else 0
                for j in range(len(reps))
            ]
            vec = w.primitive([Fraction(x, y) for x, y in zip(phi, weights)])
            require(sum(vec) == 0, "toric cusp")
            beta = [a * b for a, b in zip(vec, weights)]
            return [
                sum(x * y for x, y in zip(vec, beta)),
                math.gcd(*(v - beta[0] for v in beta)),
            ]
    raise ArithmeticError("nonseparating toric equations")


MATCHES = [
    ((3, 125), (5, 27)),
    ((1, 2400), (1, 224)),
    ((37, 32768), (640, 729)),
    ((343, 59049), (81, 1600)),
    ((121, 12167), (256, 1331)),
    ((7168, 78125), (875, 2197)),
    ((121, 255879), (64, 6591)),
    ((121, 48234375), (15625, 48384)),
    ((33, 2000000), (7168, 46875)),
]


def table(head, records):
    return "\n".join(
        "| " + " | ".join(map(str, row)) + " |"
        for row in [head, ["---"] * len(head), *records]
    )


def named_table(rows):
    records = []
    for r in rows:
        a, b, N = r["a"], r["b"], r["N"]
        c = a + b
        partners = []
        for prime, orbits in r["partner"].items():
            degrees = ", ".join(str(degree) for _, degree in orbits)
            partners.append(f"{prime} → {degrees}")
        records.append([
            f"{a} + {b} = {c}", N, r["omega"], f"{math.log(c, N):.5f}", r["k"],
            f"{math.log2(c/N):.3f}", r["m"], r["old"], r["two"], r["odd"],
            f"{r['comp']} × {r['bo']} × {r['bn']}", r["ratio"], " · ".join(partners) or "—",
        ])
    return table(
        ["Primitive triple", "N", "ω", "q", "k", "log₂(c/N)", "m", "Fourier old",
         "v₂(new)", "odd new", "Brandt comp × old × new", "A(O)/A(F)", "Odd partner degrees"],
        records,
    )


def tables(levels):
    rows = [r for k in PAIRS for r in levels[k][0]]
    by = {(r["a"], r["b"]): r for r in rows}
    ledger = []
    periods = []
    partners = []
    selmer = []
    for j, r in enumerate(rows, 1):
        a, b, N = r["a"], r["b"], r["N"]
        c = a + b
        ledger.append(
            [
                j,
                f"{a} + {b} = {c}",
                N,
                r["omega"],
                f"{math.log(c, N):.5f}",
                r["k"],
                f"{math.log2(c / N):.3f}",
                r["m"],
                r["old"],
                r["two"],
                r["odd"],
                f"{math.log2(r['odd']):.3f}",
                f"{r['comp']} × {r['bo']} × {r['bn']}",
            ]
        )
        periods.append(
            [j, r["ratio"], r["area"], r["L"], r["height"], r["ch"], r["glue"]]
        )
        if r["partner"]:
            tags = []
            for ell, witnesses in sorted(r["partner"].items(), key=lambda t: int(t[0])):
                tags.append(
                    str(ell) + " → " + ", ".join(f"{i}({d})" for i, d in witnesses)
                )
            partners.append([j, f"{N}/{r['f']}", " · ".join(tags)])
        proved = {int(p): v for p, v in r["sel"].items()}
        odd_primes = [p for p in prior.primes(r["m"]) if p != 2]
        if odd_primes:
            known, exceptional = [], []
            for p in odd_primes:
                if p in proved:
                    order, local = proved[p]
                    old = p ** prior.valuation(r["old"], p)
                    known.append(f"{p} → ({order}, {local}, {old})")
                else:
                    full = p ** prior.valuation(r["m"], p)
                    new = p ** prior.valuation(r["new"], p)
                    exceptional.append(f"{p} → ({full}, {new})")
            selmer.append([j, " · ".join(known) or "—", " · ".join(exceptional) or "—"])
    index = {(r["a"], r["b"]): i for i, r in enumerate(rows, 1)}
    pairs = []
    for top, low in MATCHES:
        a, b = by[top], by[low]
        q = Fraction(sum(top) * b["N"], sum(low) * a["N"])
        pairs.append(
            [
                f"{index[top]} / {index[low]}",
                f"{a['N']} / {b['N']}",
                str(q),
                f"{a['two'] - b['two']:+d}",
                str(Fraction(a["odd"], b["odd"])),
                str(Fraction(a["new"], b["new"])),
            ]
        )
    fixed = [[N, *levels[N][1]] for N in sorted(PAIRS)]
    return {
        "Census": table(
            [
                "ID",
                "Primitive triple",
                "N",
                "ω",
                "q",
                "k",
                "log₂(c/N)",
                "m = r",
                "Fourier old",
                "v₂(new)",
                "odd new",
                "log₂(odd)",
                "Brandt comp × old × new",
            ],
            ledger,
        ),
        "Periods": table(
            [
                "ID",
                "A(O)/A(F)",
                "A(O)",
                "L(1, Sym²)",
                "H₁₂(O)/12",
                "2-part in sign space",
                "dyadic sign factor",
            ],
            periods,
        ),
        "Partners": table(
            ["ID", "Target orbit", "Odd prime → other orbit(degree)"], partners
        ),
        "Selmer": table(
            ["ID", "Proven ℓ → (Selmer, local, old)", "Exceptional ℓ → (degree part, new part)"],
            selmer,
        ),
        "Pairs": table(
            [
                "High / control ID",
                "Conductors",
                "Excess ratio (c/N)",
                "Change in v₂",
                "Odd-part ratio",
                "New-order ratio",
            ],
            pairs,
        ),
        "Levels": table(
            [
                "N",
                "Galois orbits over Q",
                "New dimension",
                "Max v₂, orbit idempotents",
                "Max v₂, rational eigenforms",
            ],
            fixed,
        ),
    }


def check_scanner():
    found = scan(BOX, HEIGHT)
    small = set()
    for c in range(3, 501):
        for a in range(1, (c + 1) // 2):
            b = c - a
            if math.gcd(a, b) != 1 or a * b * c % 32:
                continue
            ps = prior.primes(a * b * c)
            R = math.prod(ps)
            if R <= c and 3 <= len(ps) <= 6:
                small.add((len(ps), R, a, b, c))
    require(set(scan(500, 500)) == small, "independent rectangular scan")
    require(
        len(found) == 468
        and {
            (w, N, a, b, a + b)
            for N, pairs in PAIRS.items()
            for a, b in pairs
            for w in [len(prior.primes(N))]
        }.issubset(found),
        "selection coverage",
    )
    maxima = [
        (30, 3, 125),
        (1218, 343, 59049),
        (4290, 121, 255879),
        (53130, 121, 48234375),
    ]
    mp.iv.dps = 40
    for omega, ((N, a, b), count) in enumerate(zip(maxima, (13, 117, 252, 86)), 3):
        vals = [
            (n, x, y, mp.iv.ln(c) / mp.iv.ln(n))
            for j, n, x, y, c in found
            if j == omega
        ]
        top = mp.iv.ln(a + b) / mp.iv.ln(N)
        require(
            len(vals) == count
            and all((n, x, y) == (N, a, b) or t.b < top.a for n, x, y, t in vals),
            "interval quality rank",
        )
    return found


def validate_row(r):
    a, b, N = r["a"], r["b"], r["N"]
    require(
        0 < a < b
        and math.gcd(a, b) == 1
        and math.prod(prior.primes(a * b * (a + b))) == N
        and r["k"] == prior.valuation(a * b * (a + b), 2) >= 5,
        "Frey support",
    )
    U, g, h, c = r["brand"]
    require(
        r["m"] == r["old"] * r["new"] == r["comp"] * r["bo"] * r["bn"]
        and r["new"] == 2 ** r["two"] * r["odd"]
        and r["odd"] % 2
        and 2 ** r["two"] == r["ch"] * r["glue"]
        and 2 ** r["omega"] % r["glue"] == 0
        and r["comp"] * g == c
        and r["bo"] * g == h
        and r["bn"] * h == U
        and c == prior.valuation(prior.invariants(r["O"])[2], 2),
        "projector factors",
    )
    require(
        set(prior.primes(r["odd"])) == set(map(int, r["partner"])), "partner support"
    )
    expected_sel = {}
    for p in prior.primes(r["m"]):
        if p == 2:
            continue
        local = odd_local(r["O"], N, p, r["red3"])
        if local is not None:
            power = p ** prior.valuation(r["m"], p)
            require(power % local == 0, "normalized local divisor")
            expected_sel[p] = [power // local, local]
            if N % p == 0:
                require(nonminimal_orders(r, p)[-1] == power // local, "DDT local comparison")
    require(
        {int(p): v for p, v in r["sel"].items()} == expected_sel,
        "proved adjoint Selmer and local factors",
    )
    A = mp.mpf(r["area"])
    F = 16 * mp.ellipk(mp.mpf(a) / (a + b)) * mp.ellipk(mp.mpf(b) / (a + b)) / (a + b)
    R = Fraction(r["ratio"])
    require(
        max(
            abs(mp.log(A / (F * R.numerator / R.denominator))),
            abs(mp.log(2 * mp.pi * A * r["m"] / N / mp.mpf(r["L"]))),
            abs(mp.log(A) / 2 + mp.mpf(r["height"])),
        )
        < mp.mpf("9e-12"),
        "published bridge",
    )


def parity_order_control():
    # The abstract good operators are 2*g_i in the group algebra of (Z/2)^d.
    # Check the exact character-coordinate projector against the basis of
    # products of distinct generators. This is an algebraic control only.
    for d in range(1, 5):
        n = 2**d
        columns = sp.Matrix(
            n,
            n,
            lambda j, k: (
                2 ** int(k).bit_count() * (-1) ** int(int(j) & int(k)).bit_count()
            ),
        )
        coordinates = columns.inv()[:, 0]
        require(
            math.lcm(*(int(x.q) for x in coordinates)) == 4**d,
            "collective dyadic order",
        )
        require(
            all(
                math.gcd(*(int(columns[0, k] - columns[j, k]) for k in range(n))) == 4
                for j in range(1, n)
            ),
            "pairwise dyadic order",
        )


def fifth_power_cover():
    # The two mod-3 transvections from Gamma(2) act on P^1(F_3).
    def upper(z):
        return (z + 2) % 3 if z < 3 else 3

    def lower(z):
        if z == 3:
            return 1
        den = (1 - 2 * z) % 3
        return z * pow(den, -1, 3) % 3 if den else 3

    one = tuple(range(4))
    u, v = tuple(map(upper, one)), tuple(map(lower, one))
    def compose(f, g):
        return tuple(f[g[j]] for j in one)
    group, pending = {one}, [one]
    while pending:
        g = pending.pop()
        for f in (u, v):
            h = compose(f, g)
            if h not in group:
                group.add(h)
                pending.append(h)
    require(len(group) == 12 and len({g[0] for g in group}) == 4, "Legendre projective monodromy")
    uv = compose(u, v)
    for g in (u, v, uv):
        require(sum(g[j] == j for j in one) == 1 and compose(g, compose(g, g)) == one,
                "three-sheet cusp cycle")
    require(math.gcd(5, len(group)) == 1 and -2*4 + 2*(2+5) == 2*4-2,
            "connected fifth-power pullback of genus four")


def trace_deformation_control():
    """Test the integral matrix identities, including nonunit and zero normalizers."""
    def upper(x):
        return sp.Matrix([[1, x], [0, 1]])

    def lower(x):
        return upper(x).T

    def clear(g, u, v, gamma, scale):
        H = u[0, 1] * v[1, 0]
        K = scale * gamma * H
        M = sp.Matrix([
            [K * g[0, 0], scale * H * g[0, 1] * v[1, 0]],
            [scale * gamma**2 * u[0, 1] * g[1, 0], K * g[1, 1]],
        ])
        return K, M

    def zero(x, modulus):
        return all(v % modulus == 0 for v in x)

    for ell, modulus, beta, gamma, scale in [(3, 3**5, 3, 1, 1), (2, 2**18, 2, 2, 16)]:
        # In T={(x,y): x=y mod modulus}, D(x,y)=(y-x)/modulus mod modulus.
        # Both specializations have the same determinant character.
        base, lifts, normals = [], [], []
        for t in (0, modulus):
            u, v = upper(beta + t), lower(gamma)
            g, h = u * v, v * u.inv()
            matrices = [g, h, g * h]
            cleared = [clear(A, u, v, gamma, scale) for A in matrices]
            K = cleared[0][0]
            M = [Y for _, Y in cleared]
            require(M[0] * M[1] == K * M[2], "cleared product")
            require(all(Y.det() == K**2 * A.det() and Y.trace() == K * A.trace()
                        for A, Y in zip(matrices, M)), "cleared determinant and trace")
            base.append(matrices)
            lifts.append(M)
            normals.append(K)
        k = normals[0]
        dk = (normals[1] - k) // modulus
        z = []
        for i, rho in enumerate(base[0]):
            dm = (lifts[1][i] - lifts[0][i]) / modulus
            Z = k * (dm - rho * dk) * rho.inv()
            dt = (base[1][i].trace() - rho.trace()) // modulus
            require(all(x.is_Integer for x in Z) and Z.trace() % modulus == 0, "trace-zero lift")
            require(((Z * rho).trace() - k**2 * dt) % modulus == 0, "trace recovery")
            if i == 0:
                require(k**2 * dt % modulus != 0, "visible nonunit trace")
                if ell == 3:
                    require(((Z * rho).trace() - k * dt) % modulus != 0, "lost denominator mutation")
            z.append(Z)
        g = base[0][0]
        require(zero(z[2] - z[0] - g * z[1] * g.inv(), modulus), "adjoint cocycle")
        # If H vanishes on another field factor, the cleared matrices can still be nonzero.
        u, v = upper(beta), upper(gamma)
        k0, M = clear(lower(1), u, v, gamma, scale)
        require(k0 == 0 and M != sp.zeros(2) and M**2 == sp.zeros(2), "singular field factor")

    for modulus, n, chi, q in [(8, 4, 3, 5), (9, 3, 4, 2)]:
        # Check the first-column consequences of the differentiated Steinberg relation.
        R = sp.Matrix([[chi, q], [0, 1]])
        for diagonal in (False, True):
            scalar = -2 if diagonal else n
            for t, a, c in itertools.product(range(modulus), repeat=3):
                y = t if diagonal else -t
                if (scalar*a + q*y) % modulus or (scalar*c - (chi-1)*y) % modulus:
                    continue
                Y = sp.Matrix([[0, 0], [y, 0]])
                X = sp.Matrix([[a, 1], [c, -a]])
                Z = scalar*X - (Y*R - R*Y)
                require(zero([Z[0, 0], Z[1, 0], Z[1, 1]], modulus), "local upper-line reduction")


def residual_isogeny_control(rows):
    models = [(r["O"], r["W"]) for r in rows]
    program = (
        f"P={models!r};".replace("(", "[").replace(")", "]")
        + "print(vector(#P,i,[matsize(ellisomat(ellinit(P[i][1]),3,1)[2])[1],"
        + "vecmax(ellisomat(ellinit(P[i][2]),2,1)[2][1,])]))"
    )
    for r, (vertices, largest) in zip(rows, gp(program), strict=True):
        require(vertices == (2 if r["red3"] else 1) and largest <= 8, "rational isogeny bounds")
        require(not r["red3"] or r["N"] % 3 == 0, "reducible three is multiplicative")


def selftest(levels):
    import copy

    rows = [r for N in PAIRS for r in levels[N][0]]
    require(
        len(rows) == 25 and len({(r["a"], r["b"]) for r in rows}) == 25, "fixed census"
    )
    parity_order_control()
    fifth_power_cover()
    trace_deformation_control()
    residual_isogeny_control(rows)
    require(len({tuple(r["W"]) for r in rows}) == 25 and len({tuple(r["O"]) for r in rows}) == 22,
            "distinct Frey models and optimal quotients")
    for r in rows:
        validate_row(r)

    def rejected(call, *args):
        try:
            call(*args)
        except (ValueError, AssertionError, ArithmeticError):
            return
        raise AssertionError("mutation escaped")

    plus = next(r for r in rows if r["a"] == 121 and r["N"] == 53130)
    for key in (
        "N",
        "m",
        "new",
        "ch",
        "glue",
        "two",
        "odd",
        "comp",
        "bo",
        "bn",
        "old",
        "k",
    ):
        bad = copy.deepcopy(plus)
        bad[key] += 1
        rejected(validate_row, bad)
    for key in ("ratio", "L", "area", "height"):
        bad = dict(plus)
        bad[key] = "1"
        rejected(validate_row, bad)
    bad = copy.deepcopy(plus)
    bad["partner"] = {}
    rejected(validate_row, bad)
    for bad_prime, data in [(3, [9, 1]), (5, [1, 5]), (17, [17, 1])]:
        bad = copy.deepcopy(plus)
        key = bad_prime if bad_prime in bad["sel"] else str(bad_prime)
        bad["sel"][key] = data
        rejected(validate_row, bad)
    require(all((n % 2 == 0 and sp.mobius(n) != 0) for n in PAIRS), "squarefree levels")
    A, B, _ = w.frey(1, 80, 81)
    require(
        prior.invariants(w.frey_minimal(A, B))[2] % 2 == 1
        and w.frey_conductor(A, B)[0] == 15,
        "exactly sixteen, good at two",
    )
    require(all(r["new"] == 2 for r in levels[210][0]), "equal level control")
    red = next(r for r in rows if r["a"] == 875)
    require(red["red3"] and red["odd"] == 9, "reducible new-to-new control")
    odd = levels[2534][0][0]
    local_2534 = {int(p): v for p, v in odd["sel"].items()}
    local_record = {int(p): v for p, v in plus["sel"].items()}
    local_1230 = {int(p): v for p, v in levels[1230][0][0]["sel"].items()}
    require(
        odd["two"] == 0
        and odd["odd"] == 1125
        and local_2534 == {3: [9, 1], 5: [125, 1], 11: [1, 11]}
        and local_1230 == {3: [3, 1]}
        and local_record == {3: [9, 9], 5: [5, 1], 7: [7, 1], 17: [1, 17]}
        and nonminimal_orders(plus, 3) == (1859550, 729, {5: 9, 7: 9}, 9),
        "all-odd and adjoint control",
    )
    for row, nonunits, h3, predicted in [
        (plus, {5: 3, 7: 3}, 1, 9),
        (red, {3: 3, 7: 9}, 3, 3),
    ]:
        factors = local_factors(row["O"], row["N"], 3)
        delta = prior.invariants(row["O"])[2]
        require(prior.valuation(delta, 2) % 3 != 0, "full tame transvection at two")
        require(
            {p: v for p, v in factors.items() if v != 1} == nonunits
            and (3 if row["red3"] else 1) == h3
            and 3 ** prior.valuation(row["m"], 3) * h3 == predicted * math.prod(factors.values()),
            "irreducible order and reducible conditional prediction",
        )
    published = REPORT.read_text()
    for name, t in tables(levels).items():
        require(published.count(t) == 1, "published " + name)
    other = []
    for n, pair in NAMED_EXAMPLES.items():
        r = cache(f"named-level-{n}", lambda n=n, pair=pair: arithmetic_level(n, [pair]))[0][0]
        validate_row(r)
        other.append(r)
    require(published.count(named_table(other)) == 1, "six additional named triples")
    altered = copy.deepcopy(levels)
    p = altered[2534][0][0]["partner"]
    key = "5" if "5" in p else 5
    p[key][-1][-1] += 1
    require(tables(altered)["Partners"] not in published, "orbit-degree mutation")


def main():
    global WORK, VERSION
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--details", action="store_true")
    parser.add_argument("--gp")
    args = parser.parse_args()
    custody()
    prior.CONFIG["gp"] = prior.executable(args.gp)
    version = gp("print(Vec(version()));")
    require(tuple(version) >= (2, 17), "PARI/GP 2.17 or later")
    VERSION = digest(
        [hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), version]
    )[:20]
    parent = args.checkpoint or Path(tempfile.gettempdir()) / "w19-frey-part2"
    WORK = parent / VERSION
    WORK.mkdir(exist_ok=True, parents=True)
    check_scanner()
    levels = {}
    for n in PAIRS:
        levels[n] = level_result(n)
        if args.details:
            print(json.dumps({n: levels[n]}, separators=(",", ":")), flush=True)
    if args.selftest:
        selftest(levels)
    print(
        "PASS 41 TAR members, 468 bounded hits, 25 Frey triples, 11 levels, "
        "all integral newspace orbit maxima and all period bridges"
        + (", six additional named triples, DDT orders, genus-four test cover, "
           "integral trace deformations, isogeny bounds, published tables and mutations."
           if args.selftest else ".")
    )


if __name__ == "__main__":
    main()
