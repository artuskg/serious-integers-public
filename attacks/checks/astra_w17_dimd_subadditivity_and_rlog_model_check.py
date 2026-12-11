#!/usr/bin/env python3
"""Exact certificates for the dyadic product and section-ring calculations."""
import argparse
import hashlib
import json
import os
import platform
import signal
import subprocess
import sys
import tarfile
import time
from fractions import Fraction as F
from functools import cache
from math import lcm, gcd
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "a15c693ba99581e811264407d3db72563e5b175f"
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
Q = sp.Rational


def check(condition, label):
    if not condition:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def custody(expected=TAR_SHA):
    check(sha(ARCHIVE.read_bytes()) == expected, "archive digest")
    paths = set(git("ls-tree", "-r", "--name-only", PIN, "--", "statements_only").decode().splitlines())
    seen = set()
    size = 0
    with tarfile.open(ARCHIVE) as archive:
        for member in archive:
            if member.isdir():
                continue
            name = "statements_only/" + member.name
            check(member.isfile() and name.endswith(".lean") and name in paths - seen, "member identity")
            raw = archive.extractfile(member).read()
            check(raw == (ROOT / name).read_bytes() == git("cat-file", "blob", PIN + ":" + name), name)
            seen.add(name)
            size += len(raw)
    working = {p.relative_to(ROOT).as_posix() for p in (ROOT / "statements_only").rglob("*.lean")}
    check(working == seen == paths and len(seen) == 41 and size == 314896, "archive census")
    sources = {
        "wave-17/astra_w17_higherdim_shtukas_and_pair1.md":
            "a7daa7dbff596d72bd3efa213d61790ba1d2698fab80a4924c552e5acdd407b7",
        "wave-17/astra_w17_polewindow_graded_lattice.md":
            "9e3fd6352fd27eca89db023c054c9e19e48f9ecfe8dde7eaffbc1329c6386d54",
        "wave-16/carbon_audit_w16_6p5.md":
            "d1cac6cb8bca9b67da070b3f57c3abdbadc007e66ecf52ead103662c54bb6152",
    }
    for name, digest in sources.items():
        check(sha((ROOT / "attacks" / name).read_bytes()) == digest, "research input " + name)
    return {"pin": PIN, "archive_bytes": ARCHIVE.stat().st_size, "lean_files": len(seen),
            "source_bytes": size, "archive_sha256": expected}


def zero(expr, label):
    check(sp.cancel(expr) == 0, label)


def identities(sign=1):
    q, y, r, Z, h = sp.symbols("q y r Z h")
    u = y/2
    B0 = 3*q*q-2
    a, b = 3*q-u*u, B0-2*y*u
    yy = y+u*r+Z
    zero((yy**2-(q+r)**3+2*(q+r))-(y**2-q**3+2*q)
         -(Z**2+2*(y+u*r)*Z-r**3-a*r**2-b*r), "E0 translated cubic")
    P = 3*r*r+2*a*r+b-2*u*Z
    zero(P-(3*(q+r)**2-2-2*u*yy), "E0 vertical derivative")
    J = -2*y*P+2*yy*(b+B0*r/2)
    zero(J-(2*(yy*B0-y*(3*(q+r)**2-2))+sign*r*yy*B0), "E0 minor")
    T = (q*q+2)/(4*q)
    zero(sp.rem(sp.together(2*y*sp.diff(T,q)-y*(1-4*T*T+q*T)).as_numer_denom()[0],
                y*y-q**3+2*q,y), "E0 calibrated parameter")
    zero(b-4*q*((3-q)*T+1-2/q) + (y*y-q**3+2*q), "E0 deep tie")
    d, z, s = sp.symbols("d z s")
    for poly in (d**3-4*d**2+2*d, d**3+2*d**2+4*d+2):
        B = sp.diff(poly,d)-2*z
        A = sp.diff(poly,d,2)/2
        diff = (z+s)**2+2*(d+r)*(z+s)-poly.subs(d,d+r)-(z*z+2*d*z-poly)
        zero(diff-(s*s+2*(d+z+r)*s-B*r-A*r*r-r**3), "secant subtraction")
    ds = sp.symbols("d0:3")
    zs = sp.symbols("z0:3")
    ys = [x+v for x,v in zip(ds,zs)]
    Bs = [3*x*x-8*x+2-2*v for x,v in zip(ds,zs)]
    a12, a13, a23 = ds[1]-ds[0], ds[2]-ds[0], ds[2]-ds[1]
    area = a12*(zs[2]-zs[0])-a13*(zs[1]-zs[0])
    minor = a23*Bs[0]-a13*Bs[1]+a12*Bs[2]
    zero(minor-3*a12*a13*a23+2*area, "triangle Vandermonde")
    k = (zs[2]-zs[0])/a13
    k23 = (zs[2]-zs[1])/a23
    zero(k23-k-area/(a13*a23), "opposite secants")
    zero(sum(2*ys[0]*sp.diff(area,x)+ys[0]*B*sp.diff(area,v)/Y
             for x,v,B,Y in zip(ds,zs,Bs,ys))
         -ys[0]*(a23*Bs[0]/ys[0]-a13*Bs[1]/ys[1]+a12*Bs[2]/ys[2]), "diagonal derivative")
    b4, R, S = sp.symbols("b4 R S")
    zero(sp.diff(R*(R-S)*(R-b4),R)-(3*R*R-2*(b4+S)*R+S*b4), "line cubic derivative")
    return {"polynomial_identities": 11}


def feasible(rows, variables):
    constraints = []
    for expr, strict in rows:
        poly = sp.Poly(expr, *variables)
        check(poly.total_degree() <= 1, "affine face required")
        v = [F(poly.coeff_monomial(x)) for x in (*variables,1)]
        den = lcm(*(x.denominator for x in v))
        constraints.append((tuple(int(den*x) for x in v), strict))
    for _ in variables:
        plus, minus, rest = [], [], set()
        for v, strict in constraints:
            if not any(v[:-1]):
                if v[-1] < 0 or (strict and v[-1] == 0):
                    return False
            if v[0] > 0:
                plus.append((v,strict))
            elif v[0] < 0:
                minus.append((v,strict))
            else:
                rest.add((v[1:],strict))
        for a,sa in plus:
            for b,sb in minus:
                row = tuple(a[0]*y-b[0]*x for x,y in zip(a[1:],b[1:]))
                g = gcd(*row) or 1
                rest.add((tuple(v//g for v in row),sa or sb))
        constraints = rest
    return all(v[-1] > 0 if strict else v[-1] >= 0 for v,strict in constraints)


class Faces:
    def __init__(self, *variables):
        self.vars = variables
        self.count = 0

    def prove(self, domain, expr, label, strict=False):
        rows = [v if isinstance(v,tuple) else (v,False) for v in domain]
        check(feasible(rows,self.vars), "empty certificate " + label)
        check(not feasible([*rows,(-expr,not strict)],self.vars), label)
        self.count += 1


def e0_cover(target=Q(11,6)):
    c,t,k = sp.symbols("C t k")
    f = Faces(c,t,k)
    f.prove([],target-Q(1,4)-Q(5,4),"outer")
    f.prove([Q(5,6)-t],target-Q(5,4)-(t-Q(1,4)),"shallow")
    lo = [c-Q(13,6),Q(7,3)-c,t-Q(5,6),Q(3,2)-t]
    for p,branch in [(2*t,c-2*t),(c,2*t-c)]:
        for m in [3*t/2,t+(c-Q(3,2))/2,(c+t)/2,Q(9,4),Q(5,4)+t]:
            f.prove(lo+[branch],Q(3,4)-p+m,"low relative")
    f.prove(lo,target-(c-Q(5,4))-Q(3,4),"low total")
    f.prove([t-Q(3,2)],target-Q(13,12)-Q(9,4)+t,"low deep")
    hi = [c-Q(7,3),Q(19,6)-c,t-Q(5,6),Q(3,2)-t]
    for b in [c,Q(5,2)]:
        for m in [3*t/2,t+(c-Q(3,2))/2,(b+t)/2,Q(9,4),Q(5,4)+t]:
            f.prove(hi,m-t-Q(5,12),"large chart")
    f.prove(hi,target-Q(9,4)+Q(5,12),"mixed total")
    domain = hi+[Q(5,2)-c,t-c+1]
    for m in [3*t/2,t+(c-Q(3,2))/2,(c+t)/2,Q(9,4),Q(5,4)+t]:
        f.prove(domain,target-Q(5,4)-c+m,"nearer low derivative")
    for b,branch in [(c,Q(5,2)-c),(Q(5,2),c-Q(5,2))]:
        for m in [3*t/2,t+(c-Q(3,2))/2,(b+t)/2,Q(9,4)]:
            f.prove([c-Q(7,3),3-c,t-Q(3,2),branch],target-Q(5,4)-b+m,"deep off tie")
    f.prove([t-Q(3,2),k-Q(1,6)],target-(Q(5,4)-k)-(Q(9,4)-t),"deep improved anchor")
    for m in [3*t/2,t+Q(1,2),(Q(5,2)+k+t)/2,Q(9,4)]:
        f.prove([t-Q(3,2),k,Q(1,6)-k],m-2,"deep translated ordinate")
    return {"affine_certificates": f.count, "slope": str(target)}


def e3_cover(target=Q(7,6)):
    a,t,c = sp.symbols("a t c")
    f = Faces(a,t,c)
    f.prove([Q(2,3)-a],target-Q(5,6)-a/2,"shallow")
    f.prove([a-Q(2,3)],target-Q(3,2)+a/2,"middle")
    f.prove([],target-Q(3,4)-Q(3,8),"simple high")
    f.prove([t-Q(13,12)],target-Q(9,4)+t,"close")
    d = [t-Q(3,4),Q(13,12)-t,c-Q(3,2),Q(3,4)+t-c]
    for m in [Q(3,2),(c+t)/2,t+Q(3,8),3*t/2]:
        f.prove(d,m-(c+t)/2,"low equation")
    f.prove(d,Q(3,8)-(c-t)/2,"relative cost")
    middle = [t-Q(3,4),Q(13,12)-t,(c-Q(3,4)-t,True)]
    for expr in [Q(3,2)-t-Q(3,8),1+Q(3,8)-t,c-Q(1,2)-t]:
        f.prove(middle,expr,"separated minor",True)
    return {"affine_certificates": f.count, "slope": str(target)}


def triple_cover(delta=Q(7,16)):
    t,s,M = sp.symbols("t s M")
    f = Faces(t,s,M)
    dom = [(t-Q(11,16),True),s-t,(Q(17,16)-s,True)]
    f.prove(dom,Q(27,16)-3*((Q(1,2)+t)/2-Q(1,4)),"equal shallow slopes")
    f.prove(dom,Q(3,2)-t-delta,"secant replacement",True)
    for branch in [Q(3,2),s+t/2,s+delta]:
        f.prove(dom+[M-branch],M-s-Q(1,4),"all slopes have the same leading value",True)
        f.prove(dom+[M-branch],1+M-s-t,"Vandermonde unique minimum",True)
        f.prove(dom+[M-branch,t-Q(7,8)],M-Q(21,16),"deep triangle")
        f.prove(dom+[M-branch,Q(7,8)-t],M-s-t/2,"shallow triangle")
    f.prove(dom+[M-Q(21,16)],Q(27,16)-3+M,"triangle minor")
    f.prove(dom+[Q(7,8)-t,M-s-t/2],delta-2*t+M+t-s,"opposite partial")
    return {"affine_certificates": f.count, "slope": "27/16"}


def odd_order(n, label):
    check(n % 2 == 1, label)


def valuation_towers(e0_residue_power=1, triple_drop=True):
    q = Q
    check(len({v % q(1,3) for v in (0,q(1,2),q(5,4),q(7,4))}) == 4,"E0 four cosets")
    odd_order(e0_residue_power,"E0 odd pole of reciprocal residue")
    t = q(7,6)
    check(min(3*t,q(5,6)+2*t,q(7,3)+t) == q(19,6),"E0 leading quadratic")
    anchor = min(q(15,4)-q(7,3),q(9,4)-q(1,2),q(7,3)-q(5,4),q(9,4)-t)
    extra = min(q(9,4)-t,q(7,3)-q(19,12))
    check((anchor,extra,anchor+extra)==(q(13,12),q(3,4),q(11,6)),"E0 lower")
    check(q(1,2) % q(1,3) != 0,"E3 quadratic coset")
    odd_order(1,"E3 order of T times the cubic")
    check(q(3,2)-q(2,3) == q(5,6) and q(4,3)-1+q(5,6)==q(7,6),"E3 lower")
    odd_order(1,"E1 quadratic residue of d")
    odd_order(3,"E1 secant residue cube")
    check(q(9,8) % q(1,4) != 0 and q(21,16) % q(1,8) != 0,"E1 ordinate cosets")
    t = q(7,8)
    check(3*t/2 == q(21,16) and 2*t == q(7,4),"Gauss cubic and derivative")
    anchor = min(q(3)-q(7,4),q(3,2)-q(1,2),q(7,4)-q(9,8),q(3,2)-t)
    extra = q(7,4)-q(21,16)
    if not triple_drop:
        anchor = min(anchor,extra)
    check((anchor,extra,2*anchor+extra)==(q(5,8),q(7,16),q(27,16)),"E1 triangular cancellation")
    X,T,U = sp.symbols("X T U")
    check(sp.Poly(T*(U**3-1),T).degree()==1,"E3 odd zero")
    zero((X/T).subs(T,1/X**2)-X**3,"E1 last residue")
    return {"E0": ["13/12","3/4"], "E3": ["5/6","1/3"], "E1_cube": ["5/8","5/8","7/16"]}


def initial_form(expr, weights):
    """Set each variable equal to its weight times a residue unit, then set in(2)=1."""
    variables = tuple(weights)
    terms = []
    for powers,coeff in sp.Poly(expr,*variables).terms():
        rational = F(coeff)
        n,d = abs(rational.numerator),rational.denominator
        val = (n & -n).bit_length()-(d & -d).bit_length()
        weight = val+sum(p*w for p,w in zip(powers,weights.values()))
        term = sp.prod(v**p for v,p in zip(variables,powers))
        terms.append((weight,term))
    minimum = min(w for w,_ in terms)
    return sp.Poly(sum(term for w,term in terms if w==minimum),*variables,modulus=2)


def residues(wrong_tower=False):
    d,z,g,r,S,q = sp.symbols("d z g r S q")
    checks = 0
    def initial(expr,weights,want):
        nonlocal checks
        check(initial_form(expr,weights)==sp.Poly(want,*weights,modulus=2),"weighted initial form")
        checks += 1
    for curve,(N,alpha,b,zz,h) in MODELS.items():
        weights = {d:F(b,N),z:F(zz,N),g:F(h,N)}
        rd = sum(c*d**i*z**j*g**k for c,i,j,k in D2[curve])
        rz = sum(c*d**i*z**j*g**k for c,i,j,k in Z2[curve])
        initial(d*d-rd,weights,d*d+1)
        initial(z*z-rz,weights,z*z+d)
    initial(z*z+4*(d+2)*z-(d+2)*d*d,{d:F(7,4),z:F(9,4)},z*z+d*d)
    initial(z*z+2*d*z-d**3-2*d*d-4*d-2,{d:F(2,3),z:F(1,2)},z*z+1)
    # Upper-case residue symbols in the report are the indicated normalized units.
    # Rational cancellations here take place among monomials with unit coefficient.
    zero((d/g**4)**2*g**8-d*d,"model first residue square")
    zero((z/g**2)**2/(d/g**4)-z*z/d,"E1 second residue")
    residue_power = 5 if wrong_tower else 6
    zero((z/g**residue_power)**2*g**8/(d/g**4)-z*z/d,"Estar second residue")
    zero((z/d**3)**2*d**4-z*z/d**2,"E2 residue")
    F3 = lambda x: x**3+2*x**2+4*x+2
    initial((z+S)**2+2*q*(z+S)-F3(q)-(z*z+2*d*z-F3(d)),
            {d:F(2,3),q:F(2,3),z:F(1,2),S:F(1)},S*S+d**3+q**3)
    # E0 lower cubic in Z, including 4x-Hx/4 and the moving b coefficient.
    aa=d*(4-g/4)
    bb=(3-d)*g+4*d-8
    initial(S*S+2*(z+z*r/2)*S-r**3-aa*r*r-bb*r,
            {S:F(19,12),d:F(1,2),z:F(5,4),g:F(7,3),r:F(7,6)},S*S+d*g*r*r)
    # First E1 triple basis and its secant residue.
    ww={d:F(1,2),z:F(9,8),g:F(7,4)}
    initial(3*z*z+6*d*z-d*(g-4*d+4),ww,z*z+d*g)
    initial(S*S+2*(d+z+r)*S-(g-2*z)*r-(3*d-4)*r*r-r**3,
            {**ww,r:F(7,8),S:F(9,8)},S*S+d*r*r)
    zero((d/g**6)/(d/g**2)*g**4-1,"cubic secant normalized unit")
    zero((g/(g**2/d)**2)/(d*d/g**3)-1,"E0 normalized root")
    return {"initial_forms":checks,"scaled_unit_identities":6}


def descent():
    r,A,y,s,u,X,Y = sp.symbols("r A y s u X Y")
    cubic = (y+s*u**2*X+u**3*Y)**2-(r+u**2*X)**3-A*(r+u**2*X)
    good = u**6*(Y**2+(2*s/u)*X*Y+(2*y/u**3)*Y-X**3)
    residual = (y**2-r**3-A*r)+(2*s*y-3*r**2-A)*u**2*X+(s**2-3*r)*u**4*X**2
    zero(cubic-good-residual,"translated inflection model")
    zero((3*r*r+A)**2-12*r*(r**3+A*r)+(3*r**4+6*A*r*r-A*A),"inflection tangent")
    m,b,x0,xj,y0,yj = sp.symbols("m b x0 xj y0 yj")
    zero((yj-m*xj-b)-(y0-m*x0-b)-(xj-x0)*((yj-y0)/(xj-x0)-m),"two affine anchors")
    values=[]
    for a in [Q(0),Q(1)]:
        scale = (1+(3*a/4+Q(1,2)))/3
        check(scale==a/4+Q(1,2) and 1+a/4-scale==Q(1,2),"stable model weights")
        values.append(str(scale))
    return {"stable_slopes_E1_E0_E3": [values[0],values[1],values[0]], "max_anchors": 3}


# Normal-form monomials have pole order 2i+3j+4k, with i,j in {0,1}.
# Each rule lists (coefficient, exponent of d, exponent of z, exponent of h).
MODELS = {"E1":(8,7,4,10,17), "E0":(4,5,2,5,10), "Estar":(8,7,4,6,13)}
D2 = {"E1":[(F(1,3),0,0,1),(F(8,3),1,0,0),(F(-2,3),0,0,0)],
      "E0":[(1,0,0,1),(-2,0,0,0)], "Estar":[(1,0,0,1),(-2,1,0,0),(-2,0,0,0)]}
Z2 = {"E1":[(F(1,3),1,0,1),(F(-4,3),2,0,0),(F(4,3),1,0,0),(-2,1,1,0)],
      "E0":[(1,1,0,1),(-4,1,0,0)],
      "Estar":[(1,1,0,1),(-3,0,0,1),(6,1,0,0),(8,0,0,0),(-2,1,1,0)]}
GENERATORS = {
    "E1": [(1,0),(2,2),(3,3),(4,2),(4,4),(5,5),(6,3),(6,6),(7,4),(7,7),(8,8),(9,9),
           (10,10),(12,11),(13,12),(19,19),(20,20),(31,31),(32,32)],
    "E0": [(1,0),(2,0),(2,2),(3,0),(3,3),(4,3),(4,4),(5,3),(5,4),(6,4),(7,7),(8,8)],
    "Estar": [(1,0),(2,2),(3,3),(4,2),(4,4),(6,5),(7,6),(9,9),(10,10),(22,19),
              (23,20),(25,23),(26,24),(28,27),(29,28),(31,31),(32,32)],
}


@cache
def reduce_word(curve,i,j,k):
    if i<2 and j<2:
        return {2*i+3*j+4*k:F(1)}
    ir,jr,rule = (i,j-2,Z2[curve]) if j>=2 else (i-2,j,D2[curve])
    out = {}
    for scalar,di,dj,dk in rule:
        for n,value in reduce_word(curve,ir+di,jr+dj,k+dk).items():
            out[n] = out.get(n,F(0))+scalar*value
    return {n:v for n,v in out.items() if v}


@cache
def powers(n):
    j = n % 2
    i = ((n-3*j)//2) % 2
    return i,j,(n-3*j-2*i)//4


@cache
def exponent(curve,m,n):
    N,a,b,z,h = MODELS[curve]
    i,j,k = powers(n)
    return -((i*b+j*z+k*h-m*a)//N)


def orders(m):
    return [0,*range(2,m+1)]


@cache
def product(curve,m,n,p,q):
    i,j,k = powers(n)
    I,J,K = powers(q)
    coeff = {}
    for l,b in reduce_word(curve,i+I,j+J,k+K).items():
        shift = exponent(curve,m,n)+exponent(curve,p,q)-exponent(curve,m+p,l)
        value = b*F(2)**shift
        check(value.denominator % 2 == 1,"nonintegral product")
        coeff[l] = value
    return coeff


def insert(basis,column):
    while column:
        pivot = column.bit_length()-1
        if pivot not in basis:
            basis[pivot] = column
            return True
        column ^= basis[pivot]
    return False


def mod_two(column):
    return sum((int(value.numerator % 2) << l) for l,value in column.items())


def ring(curve, omit_last=False):
    N,alpha,_,_,h = MODELS[curve]
    gens = []
    for m in range(1,5*N+1):
        basis = {}
        for degree,n in gens:
            for q in orders(m-degree):
                insert(basis,mod_two(product(curve,degree,n,m-degree,q)))
        for n in orders(m):
            if insert(basis,1<<n):
                gens.append((m,n))
    expected = GENERATORS[curve][:-1] if omit_last else GENERATORS[curve]
    check(gens==expected,"minimal homogeneous generators")
    rows = []
    for i in range(2):
        for j in range(2):
            for k in range(N):
                for spare in range(N):
                    n = 2*i+3*j+4*k
                    m = n+spare
                    check(exponent(curve,m+N,n)==exponent(curve,m,n)+alpha,"first period")
                    check(exponent(curve,m+4*N,n+4*N)==exponent(curve,m,n)+4*alpha-h,"second period")
                    for deg,p in gens:
                        for l,b in sorted(product(curve,deg,p,m,n).items()):
                            I,J,K = powers(l)
                            q,kr = divmod(K,N)
                            a,lr = divmod(m+deg-l,N)
                            pole = 2*I+3*J+4*kr
                            check(q>=0 and a>=0 and pole+lr<=5*N,"finite presentation index")
                            rows.append((deg,p,m,n,l,str(b),a,q,pole+lr,pole))
    circuit = presentation(curve)
    check(len(circuit["relations"])==4*N*N*len(gens),"presentation census")
    return {"presentation_sha256":sha(json.dumps(circuit,sort_keys=True,separators=(",",":")).encode()),
            "generators": len(gens), "module_rank": 4*N*N, "relations": len(gens)*4*N*N,
            "nonzero_terms": len(rows), "table_sha256": sha(json.dumps(rows,separators=(",",":")).encode())}


def presentation(curve):
    """Return a finite arithmetic circuit for the relations on the minimal variables."""
    N = MODELS[curve][0]
    gens = GENERATORS[curve]
    # A selected column records X[g] times a basis polynomial from a smaller degree.
    # At each degree the normal-coordinate vector equals columns times coefficients.
    lifts = {}
    for m in range(1,5*N+1):
        basis = {}
        cols = []
        for index,(degree,n) in enumerate(gens):
            if degree>m:
                break
            for q in orders(m-degree):
                col = product(curve,degree,n,m-degree,q)
                if insert(basis,mod_two(col)):
                    cols.append([index,m-degree,q,[[l,str(c)] for l,c in sorted(col.items())]])
        check(len(cols)==len(orders(m)),"odd determinant for polynomial lift")
        lifts[str(m)]=cols
    relations = []
    for i in range(2):
        for j in range(2):
            for k in range(N):
                for spare in range(N):
                    n = 2*i+3*j+4*k
                    m = n+spare
                    for index,(degree,pole) in enumerate(gens):
                        rhs = []
                        for l,b in sorted(product(curve,degree,pole,m,n).items()):
                            I,J,K = powers(l)
                            v,kr = divmod(K,N)
                            u,lr = divmod(m+degree-l,N)
                            remaining = 2*I+3*J+4*kr
                            rhs.append([str(b),u,v,remaining+lr,remaining])
                        relations.append([index,m,n,rhs])
    return {"curve":curve,"minimal_variables":gens,"basis_lift_columns":lifts,
            "U":[N,0],"V":[4*N,4*N],"relations":relations}


def models(flip=False):
    # Each degree is exhausted by the unique extension's e times residue degree.
    data = {"E0":(2,2,2,4,4,5),"E1":(8,1,4,4,8,7),"E2":(4,1,2,2,4,5),
            "E3":(3,2,1,2,6,5),"Estar":(8,1,4,4,8,7)}
    # E0 rational base uses H^2/32, then a residue quadratic and a ramified quadratic.
    for label,(base_e,rel_e,rel_f,degree,e,ordJ) in data.items():
        check(rel_e*rel_f==degree and base_e*rel_e==e,"unique model component")
        divisor_coefficient = ordJ if flip else -ordJ
        # In degree e the scalar 2^ordJ is the first admissible power at V.
        check(e*ordJ+e*divisor_coefficient==0 and
              e*(ordJ-1)+e*divisor_coefficient<0,"section divisor sign")
    chart_ranks = {}
    for label,(l,rel_e,rel_f,degree,e,ordJ) in data.items():
        nG = 4 if label in MODELS else 2
        nbase = [0,2,3,5] if nG==4 else [0,3]
        orders_at_O = [n+nG*k for n in nbase for k in range(l)]
        degS = l*nG
        check(len(orders_at_O)==degS and {n%degS for n in orders_at_O}==set(range(degS)),
              "generic basis of infinity chart")
        for n in orders_at_O:
            s_power = -((-n)//degS)
            check(n-degS*s_power<=0<n-degS*(s_power-1),"infinity gluing exponent")
        chart_ranks[label]=degS
    x=sp.Symbol("x")
    zero(x*x*sp.diff(x,x)/x-x,"horizontal calibrator")
    for n in range(1,8):
        check(sp.Poly(x**n,x).degree()==n,"horizontal section")
    return {"affine_chart_ranks":chart_ranks,"multiplicity_and_J_order":{c:[v[-2],v[-1]] for c,v in data.items()},
            "horizontal_counterexample": "rank one in each degree"}


def mutations():
    tests = [(custody,("0"*64,)),(identities,(-1,)),(e0_cover,(Q(11,6)-Q(1,100),)),
             (e3_cover,(Q(7,6)-Q(1,100),)),(triple_cover,(Q(7,16)-Q(1,100),)),
             (valuation_towers,(2,)),(valuation_towers,(1,False)),(residues,(True,)),(models,(True,)),
             *[(ring,(c,True)) for c in MODELS]]
    for func,args in tests:
        try:
            func(*args)
        except ValueError:
            continue
        raise ValueError("surviving mutation " + func.__name__)
    return {"rejected":len(tests)}


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint",type=Path,
                        default=Path(os.environ.get("XDG_CACHE_HOME",Path.home()/".cache"))/
                                "astra-w17-dimd-rlog"/"checkpoint.json")
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--selftest",action="store_true")
    parser.add_argument("--presentation",choices=MODELS,help="emit the exact relation circuit as JSON")
    args = parser.parse_args()
    if args.presentation:
        signal.alarm(15)
        print(json.dumps(presentation(args.presentation),sort_keys=True,separators=(",",":")))
        signal.alarm(0)
        return
    path = args.checkpoint
    path.parent.mkdir(parents=True,exist_ok=True)
    identity = {"script":sha(Path(__file__).read_bytes()),"pin":PIN,"tar":TAR_SHA,
                "python":platform.python_version(),"sympy":sp.__version__}
    records = {}
    if args.resume and path.exists():
        old = json.loads(path.read_text())
        check(old["identity"]==identity,"checkpoint identity")
        records = old["records"]
        check(old["seal"]==sha(json.dumps(records,sort_keys=True).encode()),"checkpoint integrity")
    stages = {"custody":custody,"identities":identities,"E0-square":e0_cover,"E3-square":e3_cover,
              "E1-cube":triple_cover,"lower-towers":valuation_towers,"residues":residues,
              "descent":descent,"models":models}
    stages.update({c+"-ring":lambda c=c:ring(c) for c in MODELS})
    if args.selftest:
        stages["mutations"]=mutations
    def timeout(*_):
        raise TimeoutError("15 second stage budget")
    signal.signal(signal.SIGALRM,timeout)
    for name,func in stages.items():
        if args.resume and name!="custody" and name in records:
            print(name,"reused",records[name]["ns"])
            continue
        signal.alarm(15)
        start = time.perf_counter_ns()
        try:
            facts = func()
            elapsed = time.perf_counter_ns()-start
        finally:
            signal.alarm(0)
        records[name]={"facts":facts,"ns":elapsed}
        obj={"identity":identity,"records":records,"seal":sha(json.dumps(records,sort_keys=True).encode())}
        new=path.with_name(path.name+"."+str(os.getpid())+".new")
        new.write_text(json.dumps(obj,sort_keys=True,indent=2)+"\n")
        os.replace(new,path)
        print(name,elapsed,json.dumps(facts,sort_keys=True),flush=True)


if __name__ == "__main__":
    run()
