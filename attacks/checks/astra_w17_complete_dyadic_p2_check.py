#!/usr/bin/env -S uv run --offline --with sympy python3 -B
"""Dyadic Tate cylinders, exact logarithmic certificates and their symbolic verifier."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
import tarfile
import time
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from pathlib import Path

import sympy as sp

PIN = "7f5ff3cf0b8e8aed4f1418116b0a9c2639bf4206"
SEAL = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
ROOT = Path(__file__).resolve().parents[2]


def need(ok, why):
    if not ok:
        raise ValueError(why)


def val(n):
    """Order on nonzero integers or odd-denominator fractions; zero has infinite order."""
    if not n:
        return math.inf
    n = F(n)
    a, b = abs(n.numerator), n.denominator
    return (a & -a).bit_length() - (b & -b).bit_length()


def inv(a):
    l, n, m, p, q = a
    b2, b4, b6 = l*l+4*n, l*m+2*p, m*m+4*q
    b8 = (l*l+4*n)*q-l*m*p+n*m*m-p*p
    return b2*b2-24*b4, -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6


def change(a, r, s, t):
    l, n, m, p, q = a
    return (l+2*s, n+3*r-l*s-s*s, m+l*r+2*t,
            p+2*n*r+3*r*r-m*s-l*(t+r*s)-2*s*t,
            q+p*r+n*r*r+r**3-m*t-l*r*t-t*t)


def reduction(coeff, delta_order, residue_mod=lambda a,modulus:a%modulus):
    """Record x=d+r, y=z+s*d+t, including the translations in the double-root loop."""
    a = coeff
    r0 = s0 = t0 = 0

    def bit(value, place):
        return residue_mod(value,2*place)//place

    def move(r=0, s=0, t=0):
        nonlocal a, r0, s0, t0
        a = change(a, r, s, t)
        r0, s0, t0 = r0+r, s0+s, t0+s0*r+t

    def finish(kind):
        if kind == "I2*" and residue_mod(a[0],4) == 0:
            move(t=4)
        return kind, a, (r0, s0, t0)

    if not delta_order or residue_mod(a[0],2):
        return finish("I"+str(delta_order))
    r = residue_mod(a[3],2)
    move(r=r,t=residue_mod(r*(1+a[1]+a[3])+a[4],2))
    move(s=residue_mod(a[1],2))
    if residue_mod(a[4],4):
        kind = "II"
    elif residue_mod(a[3],4):
        kind = "III"
    elif residue_mod(a[2],4):
        return finish("IV")
    else:
        move(t=2*bit(a[4],4))
        move(r=2*bit(a[3],4))
        if residue_mod(a[4],16):
            return finish("I0*")
        if residue_mod(a[1],4):
            h = v = 4
            j = 1
            while j <= delta_order:
                if bit(a[2],v):
                    return finish(f"I{j}*")
                move(t=v*bit(a[4],h*v))
                v *= 2
                j += 1
                if bit(a[3],2*h):
                    return finish(f"I{j}*")
                move(r=h*bit(a[4],h*v))
                h *= 2
                j += 1
            raise ValueError("inconsistent additive component count")
        if residue_mod(a[2],8):
            return finish("IV*")
        move(t=4*bit(a[4],16))
        if residue_mod(a[3],16):
            kind = "III*"
        elif residue_mod(a[4],64):
            kind = "II*"
        else:
            raise ValueError("nonminimal dyadic equation")
    # Depress the cubic to six bits. The centre remains an ordinary integer.
    move(r=residue_mod(-a[1]*pow(3,-1,64),64))
    if kind == "II" and residue_mod(a[2],4) == 0 and residue_mod(a[3],4):
        move(s=1)
    elif kind == "III" and residue_mod(a[2],4) == 0:
        move(t=2*bit(a[4],4))
    elif kind == "III*" and residue_mod(a[0],4) == 0:
        move(s=2*bit(a[4],32))
    return finish(kind)


# A nonnegative entry is an exact valuation. "~k" means valuation at least k,
# including the zero coefficient. K,J are the two remainder coefficients mod H.
@dataclass(frozen=True)
class Order:
    lo: int
    exact: bool


def order(s):
    return Order(int(str(s).lstrip("~")), not str(s).startswith("~"))


@dataclass(frozen=True)
class Cell:
    label: str
    coeff: tuple
    alpha: F
    u: F
    v: F
    key: F | None
    rem: tuple


def cell(label, orders, alpha, u, v, key=None, rem=""):
    return Cell(label, tuple(map(order, orders.split())), F(alpha), F(u), F(v),
                None if key is None else F(key), tuple(map(order, rem.split())))


# Tests use coefficient bounds in Tate coordinates, never equation identifiers.
CELLS = (
    cell("II-m1", "~1 ~6 1 ~1 1", "1/2","1/2","1/2"),
    cell("II-p2", "~1 ~6 ~2 ~2 1", "5/6","2/3","1/2"),
    cell("II-qL", "1 0 ~2 1 1", "7/8","1/2","3/4","13/8","1 ~2"),
    cell("II-qH", "~2 0 ~2 1 1", 1,"1/2","3/4","7/4","1 ~2"),
    cell("III-m1", "~1 ~6 1 1 ~2", "1/2","1/2",1,"3/2","2 ~2"),
    cell("III-l1", "1 ~6 ~2 1 ~3", "7/8","1/2","5/4","17/8","2 ~3"),
    cell("III-m2", "~2 ~6 2 1 ~3", "9/8","1/2","5/4","19/8","2 ~3"),
    cell("III-deep", "~2 ~6 ~3 1 ~3", "5/4","1/2","5/4","5/2","2 ~3"),
    cell("IV", "~1 ~1 1 ~2 ~2", "1/3","2/3",1),
    cell("I0-m2", "~1 ~1 2 ~3 3", "5/6","7/6","3/2"),
    cell("I0-l1", "1 ~1 ~3 ~3 3", 1,"5/4","3/2"),
    cell("I0-deep", "~2 ~1 ~3 ~3 3", "7/6","4/3","3/2"),
    cell("I1", "~1 1 2 ~3 ~4", "3/4","5/4","7/4"),
    cell("star-l1", "1 1 ~3 ~3 ~5", 1,"3/2",2),
    cell("I2-m3", "~2 1 3 3 4", "11/8","3/2","9/4","29/8","3 ~5"),
    cell("I2-deep", "~2 1 ~4 3 4", "3/2","3/2","9/4","15/4","3 ~5"),
    cell("I3", "~2 1 3 ~4 ~6", "5/4","7/4","9/4"),
    cell("star-deep", "~2 1 ~4 ~4 ~7", "3/2",2,"5/2"),
    cell("IV*", "~1 ~2 2 ~3 ~4", "2/3","4/3",2),
    cell("IIIs-l1", "1 ~6 ~3 3 ~5", 1,"3/2","5/2","7/2","4 ~5"),
    cell("IIIs-m3", "~2 ~2 3 3 ~5", "11/8","3/2","11/4","33/8","4 ~6"),
    cell("IIIs-l2", "2 ~2 ~4 3 ~5", "13/8","3/2","11/4","35/8","4 ~6"),
    cell("IIIs-deep", "~3 ~2 ~4 3 ~5", "7/4","3/2","11/4","9/2","4 ~6"),
    cell("IIs-l1", "1 ~6 ~3 ~4 5", 1,"7/4","5/2"),
    cell("IIs-m3", "~2 ~6 3 ~4 5", "7/6","11/6","5/2"),
    cell("IIs-deep", "~2 ~6 ~4 ~4 5", "3/2",2,"5/2"),
)


def compatible(n, o):
    v = val(n)
    return v == o.lo if o.exact else v >= o.lo


def candidates(kind):
    if kind in ("II","III","IV","IV*","III*","II*","I0*"):
        prefix = {"III*":"IIIs-", "II*":"IIs-", "I0*":"I0-"}.get(kind, kind+"-")
        allowed = [c for c in CELLS if c.label.startswith(prefix) or c.label == kind]
    else:
        j = int(kind[1:-1])
        labels = (["I1"] if j == 1 else ["star-l1", "I2-m3","I2-deep"] if j == 2
                  else ["star-l1","I3"] if j == 3 else ["star-l1","star-deep"])
        allowed = [c for c in CELLS if c.label in labels]
    return allowed


def choose(kind, a):
    l, n, m, p, q = a
    for c in candidates(kind):
        if all(compatible(t, o) for t, o in zip(a, c.coeff)):
            if c.rem and not all(compatible(t, o) for t, o in
                                 zip((2*(3*p-n*n), 9*q-n*p), c.rem)):
                continue
            return c
    raise ValueError("no matching normalized coefficient cell: "+kind)


# Affine forms c+i*x+j*y. A half-plane stores integer coefficients and a
# strictness bit. Fourier-Motzkin uses only positive sums in an ordered group.
def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))


def mul(k, x):
    return tuple(k*a for a in x)


def const(k):
    return (k,0,0)


def half(expr, strict=False):
    f = tuple(F(a) for a in expr)
    den = math.lcm(*(a.denominator for a in f))
    nums = tuple(int(a*den) for a in f)
    g = math.gcd(*nums) or 1
    return (*(n//g for n in nums), int(strict))


def feasible(rows):
    pos, neg, plain = [], [], []
    for c,i,j,s in rows:
        if j:
            (pos if j > 0 else neg).append((c,i,j,s))
        else:
            plain.append((c,i,s))
    for c,i,j,s in pos:
        for d,k,h,t in neg:
            plain.append((j*d-h*c,j*k-h*i,s or t))
    lb = ub = None
    for c,i,s in plain:
        if not i:
            if c < 0 or (not c and s):
                return False
        elif i > 0:
            if lb is None or -c*lb[1] > lb[0]*i:
                lb = (-c,i,s)
            elif -c*lb[1] == lb[0]*i:
                lb = (lb[0],lb[1],s or lb[2])
        else:
            if ub is None or c*ub[1] < ub[0]*(-i):
                ub = (c,-i,s)
            elif c*ub[1] == ub[0]*(-i):
                ub = (ub[0],ub[1],s or ub[2])
    if lb is None or ub is None:
        return True
    gap = ub[0]*lb[1]-lb[0]*ub[1]
    return gap > 0 or (gap == 0 and not (lb[2] or ub[2]))


def survives(rows, clauses):
    """Is some conjunction of one alternative per clause feasible?"""
    if not feasible(rows):
        return False
    if not clauses:
        return True
    choices, rest = clauses[0], clauses[1:]
    return any(survives(rows+(h,), rest) for h in choices)


UNIT = Order(0, True)


def mon(o, expr):
    return (add(const(o.lo), expr), o.exact)


def clauses_for(terms, thresholds=None, strict=True):
    # For an equality no term can be uniquely least. For a logarithmic test
    # a uniquely least exact term must strictly exceed the requested threshold.
    clauses = []
    for i,(value,exact) in enumerate(terms):
        if not exact:
            continue
        alts = [half(sub(value, v)) for j,(v,_) in enumerate(terms) if j != i]
        if thresholds is not None:
            alts.extend(half(sub(value, t), strict) for t in thresholds)
        kept = []
        for h in dict.fromkeys(alts):
            c,x,y,s = h
            if x or y:
                kept.append(h)
            elif c > 0 or (not c and not s):
                break
        else:
            clauses.append(tuple(kept))
    return clauses


def add_order(o, k):
    return Order(o.lo+k, o.exact)


def upper(cell, omit=(), linear_exclusion=False):
    """Disprove every strict violation of scalar and pole bounds."""
    l,n,m,p,q = cell.coeff
    A, B = (0,1,0), (0,0,1)
    if cell.key is None:
        faces = [("line",A,None,())]
    else:
        u = cell.u
        need(p.exact and p.lo == 2*u and 1+n.lo > u, "bad critical radius")
        faces = [
            ("outside",A,mul(2,A),(half(sub(const(u), A), True),)),
            ("inside",A,const(2*u),(half(sub(A, const(u)), True),)),
            ("key",const(u),A,(half(sub(A, const(2*u))),)),
        ]
        if linear_exclusion:
            faces[-1] = ("boundary",const(u),const(2*u),())
    checks = 0
    for face,a,h,domain in faces:
        eq = [mon(UNIT,mul(2,B)), mon(l,add(a,B)), mon(m,B), mon(UNIT,mul(3,a)),
              mon(n,mul(2,a)), mon(p,a), mon(q,const(0))]
        fixed = clauses_for(eq)
        if h is not None:
            k,j = cell.rem
            rhs = [mon(UNIT,add(a,h)), mon(n,h), mon(k,a), mon(j,const(0))]
            fixed += clauses_for(eq[:3]+rhs)
        uterms = [mon(Order(1,True),B), mon(l,a), mon(m,const(0))]
        vterms = ([mon(UNIT,h)] if h is not None else
                  [mon(UNIT,mul(2,a)),mon(add_order(n,1),a),mon(p,const(0))])
        vterms += [mon(l,B)]
        targets = [const(cell.alpha),
                   add(const(cell.alpha-cell.u/2),mul(F(1,2),a)),
                   add(const(cell.alpha-cell.v/3),mul(F(1,3),B))]
        if h is not None:
            targets.append(add(const(cell.alpha-cell.key/4), mul(F(1,4),h)))
        if linear_exclusion:
            targets = targets[:1]
        for idx,r in enumerate(targets):
            clauses = list(fixed)
            if "d" not in omit:
                clauses += clauses_for(uterms,[add(a,r)],not linear_exclusion)
            if "z" not in omit:
                clauses += clauses_for(vterms,[add(B,r)],not linear_exclusion)
            if h is not None and "H" not in omit:
                # DH = 2(d+n/3)U. A unique least summand in the product suffices.
                factors = [mon(Order(1,True),a), mon(add_order(n,1),const(0))]
                terms = [(add(f,v), fe and ve) for f,fe in factors for v,ve in uterms]
                clauses += clauses_for(terms,[add(h,r)],not linear_exclusion)
            if "matrix" not in omit:
                # With xi=DU/U, eta=DV/V, l^2+4n+12d=xi*eta+l*(xi-eta).
                det = [mon(Order(2*l.lo,l.exact),const(0)), mon(add_order(n,2),const(0)),
                       mon(Order(2,True),a)]
                clauses += clauses_for(det,[mul(2,r),add(const(l.lo),r)],not linear_exclusion)
            clauses = sorted(set(clauses),key=lambda c:(len(c),c))
            if survives(domain, clauses):
                raise ValueError(f"upper unresolved: {cell.label}, {face}, objective {idx}")
            checks += 1
    return checks


def polynomial_square_test(linear, rhs):
    """Solve Z^2+LZ=R over F2[P,T] exactly by binary linear algebra."""
    support = set(linear) | set(rhs)
    axes = range(2)
    bounds = [max(max((p[i] for p in linear),default=0),
                  max((p[i] for p in rhs),default=0)//2) for i in axes]
    columns = []
    for a,b in itertools.product(*(range(n+1) for n in bounds)):
        col = {(2*a,2*b)} ^ {(a+i,b+j) for i,j in linear}
        columns.append(col)
        support |= col
    order_bits = {p:1<<i for i,p in enumerate(sorted(support))}
    pivots = {}
    for col in [*columns,rhs]:
        word = sum(order_bits[p] for p in col)
        while word:
            pivot = word.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = word
                break
            word ^= pivots[pivot]
    # The last column reduces to zero precisely when RHS lies in the image.
    return not word


def initial_options(items, target):
    """Every possible initial polynomial, allowing optional boundary coefficients."""
    exact, optional = set(), []
    for o, extra, point in items:
        w = o.lo+extra
        need(w >= target, "term below proposed Newton face")
        if w != target:
            continue
        if o.exact:
            exact ^= {point}
        else:
            optional.append(point)
    for yes in itertools.product((False, True),repeat=len(optional)):
        result = set(exact)
        for bit,point in zip(yes,optional):
            if bit:
                result ^= {point}
        yield result


def lower(c):
    l,n,m,p,q = c.coeff
    u,v = c.u,c.v
    if c.key is None:
        # Symbols P=in(2), T=in(d).
        linear = [(l,u,(l.lo,1)),(m,0,(m.lo,0))]
        rhs = [(UNIT,3*u,(0,3)),(n,2*u,(n.lo,2)),(p,u,(p.lo,1)),(q,0,(q.lo,0))]
        dv = min(2*u,1+n.lo+u,p.lo,l.lo+v)
    else:
        h = c.key
        need(p.exact and p.lo % 2 == 1 and 2*u == p.lo and h > 2*u
             and 1+n.lo > u,"first initial quadratic")
        # P=S^2, in(d)=S^k. T=in(H) is independent.
        k,j = c.rem
        deg = p.lo
        linear = [(l,u,(2*l.lo+deg,0)),(m,0,(2*m.lo,0))]
        rhs = [(UNIT,u+h,(deg,1)),(n,h,(2*n.lo,1)),
               (k,u,(2*k.lo+deg,0)),(j,0,(2*j.lo,0))]
        dv = min(h,l.lo+v)
    polys = []
    for linear0 in initial_options(linear,v):
        for rhs0 in initial_options(rhs,2*v):
            need(not polynomial_square_test(linear0,rhs0),"split second initial quadratic")
            polys.append([sorted(linear0),sorted(rhs0)])
    du = min(1+v,l.lo+u,m.lo)
    gains = [du-u,dv-v]
    if c.key is not None:
        gains.append(1+min(u,n.lo)+du-c.key)
    need(min(gains) >= c.alpha,"derivation fails on the valuation basis")
    e = math.lcm(*(x.denominator for x in (u,v,c.key or u)))
    need((e*c.alpha).denominator == 1,"nonintegral vertical coefficient")
    return {"initial_quadratics":polys,"generator_gain_bounds":list(map(str,gains)),
            "degree_over_base":2 if c.key is None else 4, "e":e,"a_V":int(e*c.alpha)}


def coefficients_for(kind, j=0, l_order=None):
    # Terminal Tate cylinders before the secondary changes of frame.
    masks = {"II":"~1 ~1 ~1 ~1 1","III":"~1 ~1 ~1 1 ~2","IV":"~1 ~1 1 ~2 ~2",
             "I0*":"~1 ~1 ~2 ~3 3","IV*":"~1 ~2 2 ~3 ~4",
             "III*":"~1 ~2 ~3 3 ~5","II*":"~1 ~2 ~3 ~4 5"}
    if kind in masks:
        return tuple(map(order, masks[kind].split()))
    k = (j-1)//2
    masks = ([l_order,1,k+2,"~"+str(k+3),"~"+str(2*k+4)] if j%2 else
             [l_order,1,"~"+str(k+3),k+3,"~"+str(2*k+5)])
    return tuple(map(order,masks))


@cache
def discriminant_polys(remainder):
    variables = sp.symbols("l n m p q")
    l,n,m,p,q = variables
    if remainder:
        q += n*p
    return tuple(sp.Poly(f,*variables).terms() for f in inv((l,n,m,p,q)))


def taylor_order(poly, residues, bits, cap):
    """Taylor coefficients mod 2^cap on the whole symbolic box, including its tails."""
    mask = (1<<cap)-1
    out = {}
    for powers, coeff in poly:
        terms = {():int(coeff) & mask}
        for k,r,b in zip(powers,residues,bits):
            new = {}
            for t in range(k+1):
                c = (math.comb(k,t)*r**(k-t) << (b*t)) & mask
                if c:
                    for start,value in terms.items():
                        product = (value*c) & mask
                        if product:
                            new[start+(t,)] = product
            terms = new
        for monomial, value in terms.items():
            out[monomial] = (out.get(monomial,0)+value) & mask
    low = min((val(value) for value in out.values() if value), default=cap)
    if low == cap:
        return cap, set()
    axes = {i for powers,value in out.items() if val(value)==low
            for i,k in enumerate(powers) if k}
    return int(low),axes


def scan_invariants(orders, rem=None, cap=20):
    """A partition by open coefficient balls; no pointwise elliptic equations."""
    orders = list(orders)
    if rem:
        # q=np+2^j W gives precisely the J condition, since 9 is odd.
        n,p,q = orders[1],orders[3],orders[4]
        j = rem[1].lo
        need(not rem[1].exact and 3+n.lo+p.lo >= j, "incompatible remainder mask")
        if q.exact:
            need(n.exact and p.exact and n.lo+p.lo == q.lo < j, "lost exact q")
        else:
            need(min(n.lo+p.lo,j) >= q.lo, "lost q bound")
        orders[4] = order("~"+str(j))
    b = tuple(o.lo+int(o.exact) for o in orders)
    r = tuple(1<<o.lo if o.exact else 0 for o in orders)
    c4,delta = discriminant_polys(bool(rem))
    stack, answers, count = [(r,b)],set(),0
    while stack:
        residues,bits = stack.pop()
        v, axes = taylor_order(delta,residues,bits,cap)
        need(v < cap,"discriminant precision exceeded")
        if not axes:
            c,axes = taylor_order(c4,residues,bits,(v+2)//3)
            if not axes:
                count += 1
                answers.add((v,min(v,3*c)))
                continue
        i = min(axes,key=lambda t:bits[t])
        nb = tuple(k+(t==i) for t,k in enumerate(bits))
        other = tuple(r+(1<<bits[i])*(t==i) for t,r in enumerate(residues))
        stack.extend(((residues,nb),(other,nb)))
    return sorted(answers),count


def family(c):
    label = c.label
    if label in ("IV","IV*"):
        return label
    if label.startswith("IIIs"):
        return "III*"
    if label.startswith("IIs"):
        return "II*"
    if label.startswith("III"):
        return "III"
    if label.startswith("II"):
        return "II"
    return label.split("-")[0]+"*"


COMPONENTS = {"II":1,"III":2,"IV":3,"I0*":5,"IV*":7,"III*":8,"II*":9}


def components(kind):
    if kind in COMPONENTS:
        return COMPONENTS[kind]
    return 5+int(kind[1:-1])


def tail_lemma():
    """Leading-order comparisons affine in k. Check the endpoint and the slope."""
    # (slope, intercept), where j=2k+1 or 2k+2 and l=1 or l>=2.
    tests = 0
    for odd in (True,False):
        kmin = 2 if odd else 1
        for l in (1,2):
            b2 = 2 if l == 1 else 3
            if odd:
                b8 = (2,5)        # n*m^2
                competitors = [(2,4+2*l),(2,7),(2,5+l),(2,6)]
                b6,b4 = (2,4),(1,min(l+2,4))
            else:
                b8 = (2,6)        # -p^2
                competitors = [(2,5+2*l),(2,8),(2,6+l),(2,7)]
                b6,b4 = (2,6),(1,4)
            target = (2,b8[1]+2*b2)
            for (s,t),(u,v) in [(c,b8) for c in competitors]+[
                    ((3*b4[0],3+3*b4[1]),target), ((2*b6[0],2*b6[1]),target),
                    ((b4[0]+b6[0],b2+b4[1]+b6[1]),target)]:
                need(s>=u and (s-u)*kmin+t-v>0,"infinite-tail leading term")
                tests += 1
            need(3+b4[0]*kmin+b4[1]>2*b2,"infinite-tail c4")
            need(target[1]==(1 if odd else 2)+(8 if l==1 else 10),"tail constant")
    return tests


def classification():
    rows, blocks = [],0

    def record(c, kind, orders, rem=None):
        nonlocal blocks
        values,count = scan_invariants(orders,rem)
        blocks += count
        for nu,stable12 in values:
            conductor = nu+1-components(kind)
            excess = c.alpha-F(stable12+conductor-2,12)
            rows.append((c.label,kind,nu,conductor,conductor-2,str(c.alpha),str(excess)))

    for c in CELLS:
        if c.label in ("star-l1","star-deep"):
            for j in range(2 if c.label=="star-l1" else 4,10):
                kind = f"I{j}*"
                record(c,kind,coefficients_for(kind,j,1 if c.label=="star-l1" else "~2"))
        else:
            record(c,family(c),c.coeff,c.rem)
    return rows,blocks


def poly_matches(poly, o, variables):
    terms = sp.Poly(poly,*variables).as_dict()
    zero = (0,)*len(variables)
    v = val(int(terms.get(zero,0)))
    return ((v==o.lo if o.exact else v>=o.lo) and
            all(val(int(c)) >= o.lo+int(o.exact) for k,c in terms.items() if k!=zero))


def box_variables(orders, variables):
    return tuple((1<<o.lo if o.exact else 0)+(1<<(o.lo+int(o.exact)))*x
                 for o,x in zip(orders,variables))


def entry_proof():
    """Parity of the cusp and residual cubic, and divisibilities at the finite Tate steps."""
    bits = (0,1)
    for n,p,q in itertools.product(bits,repeat=3):
        r,t = p,(p*(1+n+p)+q)%2
        s = (n+r)%2
        need((p+r*r)%2==0 and (q+p*r+n*r*r+r**3-t*t)%2==0 and
             (n+3*r-s*s)%2==0,"singular translation or tangent")
    for b,c,d in itertools.product(bits,repeat=3):
        need((c+2*b*c+3*c*c)%2==0 and (d+c*c+b*c*c+c**3)%2==(d+b*c)%2,
             "residual cubic derivative/translation")
    xs = sp.symbols("L N M P Q R")
    for kind in ("II","III","II*","III*"):
        before = coefficients_for(kind)
        a = box_variables(before,xs)
        changed = change(a,2**before[1].lo*xs[-1],0,0)
        need(all(poly_matches(v,o,xs) for v,o in zip(changed,before)),
             "depressing the cubic lost a Tate condition")
    # Check the next central translation, before the double/triple-root test.
    for depth,old,after in [(1,"~1 ~1 ~2 ~2 ~2","~1 ~1 ~2 ~2 ~3"),
                            (2,"~1 ~2 ~3 ~3 ~4","~1 ~2 ~3 ~3 ~5")]:
        for bit in bits:
            box = list(map(order,old.split()))
            box[-1] = Order(2*depth+int(not bit),bool(bit))
            a = box_variables(box,xs)
            changed = change(a,0,0,(1<<depth)*bit)
            need(all(poly_matches(v,order(o),xs) for v,o in zip(changed,after.split())),
                 "ordinate translation lost a Tate condition")
    return 24


def identities():
    d,z,l,n,m,p,q,a,b = sp.symbols("d z l n m p q a b")
    rhs = d**3+n*d*d+p*d+q
    relation = z*z+(l*d+m)*z-rhs
    u,v = sp.diff(relation,z),-sp.diff(relation,d)
    deriv = lambda g: sp.diff(g,d)*u+sp.diff(g,z)*v
    h = d*d+(2*n*d+p)/3
    k,j = 2*(3*p-n*n)/9,q-n*p/9
    eqs = [deriv(relation),deriv(u)-l*u-2*v,deriv(v)-(6*d+2*n)*u+l*v,
           deriv(h)-2*(d+n/3)*u,v-3*h+l*z,rhs-(d+n/3)*h-k*d-j,
           (a-l)*(b+l)-(a*b+l*(a-b)-l*l)]
    need(all(sp.expand(e)==0 for e in eqs),"symbolic derivation or remainder identity")
    return len(eqs)


def secondary(kind, residues):
    l,n,m,p,q = residues
    if kind=="II" and m%4==0 and p%4:
        return 1,0
    if kind=="III" and m%4==0:
        return 0,2*((q//4)%2)
    if kind=="III*" and l%4==0:
        return 2*((q//32)%2),0
    if kind=="I2*" and l%4==0:
        return 0,4
    return 0,0


def mask_scan():
    # Every vector stands for a full product of five independent formal balls.
    # Only selector bits are enumerated. The identities retain all higher bits.
    xs = sp.symbols("L N M P Q")

    def formal_residue(expr,modulus):
        terms = sp.Poly(expr,*xs).as_dict()
        need(all(int(v)%modulus==0 for powers,v in terms.items() if any(powers)),
             "selector depends on an unexamined digit")
        return int(terms.get((0,)*5,0))%modulus

    required = {"II":(2,0,2,2,0),"III":(2,0,3,0,3),"I0*":(2,0,3,0,0),
                "III*":(3,0,4,0,6),"II*":(2,0,4,0,0),"I2*":(2,0,4,0,0)}
    totals,volume = {},0
    kinds = ["II","III","IV","I0*","IV*","III*","II*"]+[f"I{j}*" for j in range(1,10)]
    for kind in kinds:
        j = int(kind[1:-1]) if kind.startswith("I") and kind[1].isdigit() else 0
        box = list(coefficients_for(kind,j,"~1"))
        if kind in ("II","III","II*","III*"):
            box[1] = order("~6")
        bits = tuple(max(k,o.lo+o.exact) for k,o in
                     zip(required.get(kind,(2 if j>=2 else 0,0,0,0,0)),box))
        common = max(8,*bits)
        choices = [range(1<<o.lo if o.exact else 0, 1<<k, 1<<(o.lo+o.exact))
                   for k,o in zip(bits,box)]
        local = 0
        for r in itertools.product(*choices):
            s,t = secondary(kind,r)
            raw = tuple(v+(1<<k)*x for v,k,x in zip(r,bits,xs))
            # The discriminant only bounds the loop. Prove exit even with its
            # least sufficient bound, using the actual coefficient selector.
            symbol,a,frame = reduction(raw,max(1,j),formal_residue)
            need(symbol==kind and frame==(0,s,t),"formal Tate execution disagrees")
            l,n,m,p,q = a
            matched = []
            for c in candidates(kind):
                if all(poly_matches(v,o,xs) for v,o in zip(a,c.coeff)) and all(
                        poly_matches(v,o,xs) for v,o in zip((2*(3*p-n*n),9*q-n*p),c.rem)):
                    matched.append(c.label)
            need(len(matched)==1,f"nonexhaustive polynomial mask for {kind}")
            label = matched[0]
            totals[label] = totals.get(label,0)+1
            local += 1
        lifts = 1 << (5*common-sum(bits))
        expected = 1 << (5*common-sum(o.lo+o.exact for o in box))
        need(local*lifts==expected,"residue mass missing")
        # Count everything on the same grid without interpreting chart presentations as curves.
        volume += expected << (5*(12-common))
    need(set(totals)=={c.label for c in CELLS},"unrealized cells")
    return totals,volume


@cache
def geometric_certificate(c):
    data = lower(c)
    data["all_rank_objectives"] = upper(c)
    if c.key:
        data["outside_quadratic_faces_excluded"] = upper(c,linear_exclusion=True)
    return data


def residue(x, bits):
    modulus = 1<<bits
    if hasattr(x,"mod2"):
        value = x.mod2(bits)
        need(isinstance(value,int),"mod2(bits) must return an integer residue")
        return value%modulus
    q = F(x)
    need(q.denominator%2==1,"coefficient is not integral at two")
    return (q.numerator*pow(q.denominator,-1,modulus))%modulus


def maclane_alpha2_complete(a1,a2,a3,a4,a6):
    """Exact 2-integral rationals or compatible mod2(bits) oracles for nonsingular inputs."""
    args = (a1,a2,a3,a4,a6)
    if all(not hasattr(x,"mod2") for x in args):
        need(bool(inv(tuple(map(F,args)))[1]),"singular equation")
    bits = 8
    while True:
        a = tuple(residue(x,bits) for x in args)
        c4,delta = inv(a)
        nu = val(delta)
        if nu+8 <= bits:
            break
        bits *= 2
    nu = int(nu)
    kind,changed,frame = reduction(a,nu)
    base = dict(kodaira=kind,delta_order=nu,precision_bits=bits,coefficient_residues=list(a),
                frame=dict(zip(("r","s","t"),frame)),coordinates="x=d+r, y=z+s*d+t")
    if not kind.endswith("*") and kind[1:].isdigit():
        return dict(**base,alpha_2="0",b_2="0",b_3="0",e=1,a_V=0,D_log="O_bar",
                    conductor=int(nu>0),swan=0,stable="0",excess="0",cell="semistable",
                    witnesses=["d","z","-d/z","U","V"],valuation="generic integral special fibre",
                    basis=["1","z"],model="normal Weierstrass model",
                    upper_proof="smooth, node matrix, and infinity parameter",
                    lower_proof="integral invariant derivation on generic special-fibre DVR")
    c = choose(kind,changed)
    f = nu+1-components(kind)
    stable = F(min(nu,3*val(c4)),12)
    cert = geometric_certificate(c)
    e,av = cert["e"],cert["a_V"]
    weight = c.key or c.u
    bounds = {"1":str(c.alpha),"d":str(2*c.alpha-c.u),"z":str(3*c.alpha-c.v)}
    if c.key:
        bounds["H"] = str(4*c.alpha-c.key)
    return dict(**base,cell=c.label,alpha_2=str(c.alpha),b_2=str(c.u),b_3=str(c.v),
                conductor=f,swan=f-2,stable=str(stable),excess=str(c.alpha-stable-F(f-2,12)),
                e=e,a_V=av,D_log=f"O_bar - {av} V_vert",T="H" if c.key else "d",
                T_weight=str(c.key or c.u),H="d^2+(2*n*d+p)/3" if c.key else None,
                local_equation="z^2+(l*d+m)*z=d^3+n*d^2+p*d+q",
                derivatives="U=2*z+l*d+m, V=3*d^2+2*n*d+p-l*z",
                witnesses=["d","z","U","V"]+(["H"] if c.key else []),
                gain_bounds=bounds,gain_bound_rule="R <= bound[1] and deg(G)*R-w(G) <= bound[G]",
                upper_proof="upper(cell) excludes every scalar and generator violation",
                valuation="weighted Gauss on T, unique graded-irreducible prolongation",
                basis=["1","d","z","d*z"] if c.key else ["1","z"],
                model=f"normalize P^1 over Z_2 in K(E) using T^{weight.denominator}/2^{weight.numerator}",
                lower_and_upper=cert)


def verify_certificate(data):
    a = data["coefficient_residues"]
    need(len(a)==5 and all(type(v) is int for v in a),"invalid certificate residues")
    expected = maclane_alpha2_complete(*a)
    need(json.dumps(expected,sort_keys=True)==json.dumps(data,sort_keys=True),
         "certificate replay disagrees")
    return True


def custody():
    path = ROOT/"attacks/wave-15r/statements_only.tar"
    raw = path.read_bytes()
    need(len(raw)==346624 and hashlib.sha256(raw).hexdigest()==SEAL,"archive seal")
    with tarfile.open(path,"r:") as tf:
        members = [m for m in tf if m.isfile()]
    need(len(members)==41 and sum(m.size for m in members)==314896,"archive inventory")
    return {"bytes":len(raw),"regular_members":len(members),"sha256":SEAL}


def demand_rejection(fn, *args, **kwargs):
    try:
        fn(*args,**kwargs)
    except ValueError:
        return 1
    raise ValueError("mutation unexpectedly passed")


def mutations():
    from dataclasses import replace
    cells = {c.label:c for c in CELLS}
    c = cells["III-l1"]
    count = demand_rejection(lower,replace(c,alpha=c.alpha+F(1,8)))
    count += demand_rejection(upper,replace(c,alpha=c.alpha-F(1,8)))
    count += demand_rejection(upper,c,omit=("H",))
    count += demand_rejection(lower,replace(c,key=2*c.u))
    count += demand_rejection(lower,replace(c,v=c.v+F(1,4)))
    count += demand_rejection(upper,replace(cells["star-deep"],u=F(5,2)))
    count += demand_rejection(lower,replace(cells["I0-deep"],coeff=tuple(
        map(order,"~2 ~1 ~3 ~3 ~3".split()))))
    # Replacing the independent odd pole by a square gives a split initial cover.
    need(polynomial_square_test(set(),{(2,0)}) and not polynomial_square_test(set(),{(1,0)}),
         "inseparable factorization control")
    need(polynomial_square_test({(0,0)},{(0,2),(0,1)}) and
         not polynomial_square_test({(0,0)},{(0,1)}),"Artin-Schreier control")
    need(feasible((half((0,1,0)),half((0,-1,0)))) and
         not feasible((half((0,1,0),True),half((0,-1,0)))),"strict boundary control")
    count += 3
    # Known unsealed control, also exercised after an odd-denominator change
    # and through an opaque residue oracle with a nonrational coefficient.
    control = (0,0,0,-1,0)
    expected = ("7/8","1/2","5/4",8,7)

    class Digit:
        def __init__(self,n,perturb=False):
            self.n, self.perturb = n,perturb

        def mod2(self,bits):
            # Lacunary nonperiodic tail with its first digit beyond the selected chart.
            return self.n + (sum(1<<(k*k) for k in range(5,math.isqrt(bits-1)+1))
                             if self.perturb else 0)

    for args in (control,change(control,F(2,3),F(4,5),F(2,7)),
                 tuple(Digit(n,i==4) for i,n in enumerate(control))):
        res = maclane_alpha2_complete(*args)
        need(tuple(res[k] for k in ("alpha_2","b_2","b_3","e","a_V"))==expected,
             "coordinate transport or residue-oracle regression")
    need(verify_certificate(res),"certificate replay")
    count += demand_rejection(verify_certificate,dict(res,a_V=res["a_V"]+1))
    for j in (40,41,400):
        k = (j-1)//2
        for l,expected_alpha,offset in ((2,"1",8),(4,"3/2",10)):
            m,p = (1<<(k+2),0) if j%2 else (0,1<<(k+3))
            res = maclane_alpha2_complete(*change((l,2,m,p,0),13,3,29))
            need((res["kodaira"],res["delta_order"],res["alpha_2"])==
                 (f"I{j}*",j+offset,expected_alpha),"unbounded Tate loop regression")
    for args,kind in [((0,0,1,0,0),"I0"),((1,0,0,0,32),"I5")]:
        res = maclane_alpha2_complete(*args)
        need(res["kodaira"]==kind and res["alpha_2"]=="0" and verify_certificate(res),
             "semistable certificate replay")
    count += demand_rejection(maclane_alpha2_complete,0,0,0,0,0)
    count += demand_rejection(maclane_alpha2_complete,F(1,2),0,0,-1,0)
    count += demand_rejection(maclane_alpha2_complete,0,0,0,-16,0)
    return {"rejected_mutations_and_negative_controls":count,"interface_controls":11}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coeff",nargs="*",help="five 2-integral integer or rational coefficients")
    parser.add_argument("--selftest",action="store_true",help="add proof mutations and interface controls")
    parser.add_argument("--cylinders",action="store_true",help="print the complete invariant table")
    parser.add_argument("--verify-certificate",metavar="FILE",help="replay JSON output, using - for stdin")
    args = parser.parse_args()
    timings = {}

    def stage(name, fn):
        tick = time.perf_counter_ns()
        answer = fn()
        timings[name] = time.perf_counter_ns()-tick
        return answer

    seal = stage("archive",custody)
    if args.verify_certificate:
        src = sys.stdin.read() if args.verify_certificate=="-" else Path(args.verify_certificate).read_text()
        verify_certificate(json.loads(src))
        print("Verified coefficient residues, Tate frame, upper cover, lower divisor and ring.")
        return
    if args.coeff:
        need(len(args.coeff)==5,"expected five coefficients")
        print(json.dumps(maclane_alpha2_complete(*args.coeff),indent=2))
        return
    algebra = stage("identities",identities)
    entry = stage("tate_entry",entry_proof)
    boxes,volume = stage("exhaustive_masks",mask_scan)
    facts = stage("all_rank_and_divisor",lambda:{c.label:geometric_certificate(c) for c in CELLS})
    infinite = stage("infinite_tail",tail_lemma)
    rows,blocks = stage("discriminant_cylinders",classification)
    need(set(boxes)==set(facts),"coverage and proof mismatch")
    spectrum = sorted({F(r[-1]) for r in rows})
    result = dict(archive=seal,identities=algebra,entry_checks=entry,cells=len(facts),selector_boxes=sum(boxes.values()),
                  normalized_mod4096_chart_presentations=volume,discriminant_boxes=blocks,
                  rank_objectives=sum(c["all_rank_objectives"] for c in facts.values()),
                  linear_exclusions=sum(c.get("outside_quadratic_faces_excluded",0) for c in facts.values()),
                  tail_comparisons=infinite,excess_spectrum=list(map(str,spectrum)))
    if args.selftest:
        result["controls"] = stage("mutations",mutations)
    if args.cylinders:
        result["rows_through_I9star"] = rows
    result["certificate_sha256"] = hashlib.sha256(json.dumps(
        [facts,boxes,volume,rows],sort_keys=True,separators=(",",":")).encode()).hexdigest()
    result["stage_ns"] = timings
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
