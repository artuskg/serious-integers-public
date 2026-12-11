#!/usr/bin/env python3
"""Exact dyadic logarithmic certificates from a finite rational witness pencil."""
from __future__ import annotations

import argparse
import hashlib
import getpass
import itertools
import json
import math
import os
import signal
import subprocess
import tarfile
import tempfile
import time
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

import sympy as sp
from sympy.polys.fields import field

K, x = field("x", sp.QQ)
A = K.ring
X = A.gens[0]
ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
SEAL = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rat(a):
    return Q(int(a.numerator), int(a.denominator))


def v2(a):
    a = rat(a)
    require(bool(a), "valuation requires a nonzero coefficient")
    n, d = abs(a.numerator), a.denominator
    return (n & -n).bit_length() - (d & -d).bit_length()


def change(a, r, s, t):
    i, j, k, l, m = a
    return (i + 2*s, j + 3*r - i*s - s*s, k + i*r + 2*t,
            l + 2*j*r + 3*r*r - k*s - (t+r*s)*i - 2*s*t,
            m + l*r + j*r*r + r**3 - k*t - i*r*t - t*t)


def invariants(a):
    i, j, k, l, m = a
    b, c, d = i*i+4*j, i*k+2*l, k*k+4*m
    h = i*i*m+4*j*m-i*k*l+j*k*k-l*l
    return b*b-24*c, -b*b*h-8*c**3-27*d*d+9*b*c*d, h, d


def tate(a, frame=None):
    """Dyadic specialization of Tate's algorithm and Ogg's conductor formula."""
    def translate(model, r, s, t):
        if frame is not None:
            old_r, old_s, old_t = frame
            frame[:] = (old_r+r,old_s+s,old_t+old_s*r+t)
        return change(model,r,s,t)

    c4, delta, _, _ = invariants(a)
    require(delta != 0, "singular input")
    n = v2(delta)

    def result(k, components):
        f = n+1-components
        return (k, n, f, f-2)

    if not n:
        return ("I0", 0, 0, 0)
    if c4 % 2:
        return (f"I{n}", n, 1, 0)
    i, j, k, l, m = a
    r = l % 2
    a = translate(a, r, 0, (r*(1+j+l)+m) % 2)
    _, _, b8, b6 = invariants(a)
    if a[4] % 4:
        return result("II", 1)
    if b8 % 8:
        return result("III", 2)
    if b6 % 8:
        return result("IV", 3)
    a = translate(a, 0, a[1] % 2, 2*((a[4]//4) % 2))
    b, c, d = a[1]//2, a[3]//4, a[4]//8
    if (d*d+b*b*c*c) % 2:
        return result("I0*", 5)
    if (c-b*b) % 2:
        a = translate(a, 2*(c % 2), 0, 0)
        m, h, v = 1, 4, 4
        while m+5 <= n+1:
            e = a[4]//(h*v)
            if (a[2]//v) % 2:
                return result(f"I{m}*", m+5)
            a = translate(a, 0, 0, v*(e % 2))
            v *= 2
            m += 1
            if (a[3]//(2*h)) % 2:
                return result(f"I{m}*", m+5)
            a = translate(a, h*((a[4]//(h*v) * (a[1]//2)) % 2), 0, 0)
            h *= 2
            m += 1
        raise ValueError("inconsistent double-root discriminant bound")
    a = translate(a, 2*(b % 2), 0, 0)
    if (a[2]//4) % 2:
        return result("IV*", 7)
    a = translate(a, 0, 0, -4*((a[4]//16) % 2))
    if a[3] % 16:
        return result("III*", 8)
    if a[4] % 64:
        return result("II*", 9)
    raise ValueError("nonminimal input at 2")


# A value on a ray is a continuous piecewise affine function of its depth.
# Store the affine line on each open interval. Its endpoint limits agree.
@dataclass(frozen=True)
class PL:
    cuts: tuple
    lines: tuple

    def at(self, r):
        c, m = self.lines[bisect_right(self.cuts, r)]
        return c+m*r

    def germ(self, r, side):
        i = bisect_right(self.cuts, r)
        if side < 0 and i and self.cuts[i-1] == r:
            i -= 1
        c, m = self.lines[i]
        return c+m*r, side*m

    def __add__(self, other):
        return combine(self, other, "add")

    def __sub__(self, other):
        return self + other.scale(-1)

    def scale(self, n):
        return PL(self.cuts, tuple((c*n, m*n) for c, m in self.lines))


def line(c=0, m=0):
    return PL((), ((Q(c), Q(m)),))


ZERO, ONE = line(), line(1)


def middle(a, b):
    if a is None:
        return b-1 if b is not None else Q(0)
    return a+1 if b is None else (a+b)/2


@cache
def combine(a, b, op):
    ends = sorted(set(a.cuts) | set(b.cuts))
    out, cuts = [], []

    def append(lo, value):
        if not out or value != out[-1]:
            if out:
                cuts.append(lo)
            out.append(value)

    for lo, hi in zip([None]+ends, ends+[None]):
        r = middle(lo, hi)
        l1 = a.lines[bisect_right(a.cuts, r)]
        l2 = b.lines[bisect_right(b.cuts, r)]
        c, m = l1[0]-l2[0], l1[1]-l2[1]
        if op == "add":
            append(lo, (l1[0]+l2[0], l1[1]+l2[1]))
            continue
        cross = -c/m if m else None
        inner = cross is not None and (lo is None or lo < cross) and (hi is None or cross < hi)
        for low, high in ([(lo,cross),(cross,hi)] if inner else [(lo,hi)]):
            v = c+m*middle(low,high)
            append(low, l1 if (v <= 0 if op == "min" else v >= 0) else l2)
    return PL(tuple(cuts),tuple(out))


def envelope(items, op="min"):
    it = iter(items)
    ans = next(it)
    for p in it:
        ans = combine(ans, p, op)
    return ans


def slopes(coeff):
    """Multiset of conjugate values, from the lower Newton polygon."""
    hull = []
    for j, a in enumerate(coeff):
        if not a:
            continue
        point = (j, Q(v2(a)))
        while len(hull) >= 2:
            i, u = hull[-2]
            k, v = hull[-1]
            if (v-u)*(j-k) < (point[1]-v)*(k-i):
                break
            hull.pop()
        hull.append(point)
    return [-(v-u)/(k-i) for (i,u),(k,v) in zip(hull,hull[1:]) for _ in range(k-i)]


@cache
def factor(poly):
    if not poly:
        raise ValueError("zero polynomial has no finite valuation")
    unit, factors = poly.factor_list()
    return v2(unit) + sum(n*v2(g.LC) for g,n in factors), tuple((g.monic(), n) for g,n in factors)


@cache
def rf_factors(q):
    c, fs = factor(q.numer)
    d, gs = factor(q.denom)
    return c-d, fs+tuple((g,-n) for g,n in gs)


@cache
def conjugate_values(g, h):
    if h.degree() == 0:
        return (Q(v2(h.LC)),)
    matrix = []
    p = h
    for _ in range(g.degree()):
        matrix.append([sp.QQ.to_sympy(p.get((j,), sp.QQ.zero)) for j in range(g.degree())])
        p = (X*p) % g
    coeff = sp.Matrix(matrix).charpoly().all_coeffs()
    return tuple(sorted(set(slopes([Q(c) for c in reversed(coeff)]))))


def joint_values(g, elements):
    """Correlate conjugate values exactly, even when g splits over Q_2."""
    records = {Q(0): {}}
    selector = A.one
    for h in sorted(elements, key=lambda q: (q.degree(), str(q))):
        vals = conjugate_values(g, h)
        if len(vals) == 1:
            for rec in records.values():
                rec[h] = vals[0]
            continue
        mult = 1
        while len({mult*s+v for s in records for v in vals}) < len(records)*len(vals):
            mult += 1
        joint = ((selector**mult % g)*h) % g
        present = set(conjugate_values(g, joint))
        old = records
        records = {}
        for s, rec in old.items():
            for v in vals:
                if mult*s+v in present:
                    records[mult*s+v] = {**rec, h: v}
        selector = joint
    return list(records.values())


@cache
def taylor(g, p):
    coeff = []
    for j in range(p.degree()+1):
        h = p % g
        if h:
            coeff.append((j,h))
        p = p.diff(X)/(j+1)
    return tuple(coeff)


def root_rays(factors):
    for g in factors:
        terms = {p: taylor(g,p) for p in factors}
        elements = {h for series in terms.values() for _,h in series}
        for rec in joint_values(g, elements):
            values = {p: envelope(line(rec[h], j) for j,h in series) for p,series in terms.items()}
            yield str(g), rec, values


@dataclass(frozen=True)
class Fn:
    p: object
    q: object

    def __post_init__(self):
        object.__setattr__(self, 'p', K(self.p))
        object.__setattr__(self, 'q', K(self.q))


def base(f):
    return Fn(K(f), K.zero)


Y = Fn(K.zero, K.one)


def deriv(f, cubic):
    return Fn(2*cubic*f.q.diff(x) + cubic.diff(x)*f.q, 2*f.p.diff(x))


def centre(f):
    return -f.p/f.q if f.q else None


def degree(f, cubic):
    """Degree of a nonconstant function from the primitive equation for x over K(f)."""
    if not f.q:
        return 2*max(f.p.numer.degree(), f.p.denom.degree())
    # A common denominator expresses f=(a+bY)/c. Remove the x-only content.
    den = f.p.denom.lcm(f.q.denom)
    a = f.p.numer * den.exquo(f.p.denom)
    b = f.q.numer * den.exquo(f.q.denom)
    terms = [K(a*a)-K(b*b)*cubic, K(-2*a*den), K(den*den)]
    common = A.one
    for v in terms:
        common = common.lcm(v.denom)
    polys = [v.numer*common.exquo(v.denom) for v in terms]
    content = polys[0].gcd(polys[1]).gcd(polys[2])
    return max(p.degree() for p in polys if p)-content.degree()


def poly_values(q, vals):
    c, fs = rf_factors(q)
    v = line(c)
    for g, n in fs:
        v = v + vals[g].scale(n)
    return v


def display(f):
    if not f.q:
        return str(f.p)
    if f.q == 1:
        return "Y" if not f.p else f"Y + ({f.p})"
    return f"({f.p}) + ({f.q})*Y"


class Pencil:
    """Exact simultaneous tropicalization of a finite list on Y^2=F(x)."""
    def __init__(self, cubic, functions):
        self.cubic = cubic
        self.functions = list(dict.fromkeys(functions))
        self.centres = list(dict.fromkeys([K.zero]+[c for f in self.functions
                                  if (c := centre(f)) is not None]))
        self.norms = [cubic-c*c for c in self.centres]
        self.dist = [[a-b for b in self.centres] for a in self.centres]
        # Both signs are possible over a fixed geometric x. Include mirror distances.
        self.mirror = [[-a-b for b in self.centres] for a in self.centres]
        items = self.norms + [z for row in self.dist+self.mirror for z in row if z]
        items += [f.q if f.q else f.p for f in self.functions]
        self.factors = sorted({p for z in items for p,n in rf_factors(z)[1]}, key=str)

    def charts(self):
        for g, rec, vals in root_rays(self.factors):
            @cache
            def v(q):
                return poly_values(q, vals)
            sep = ONE+v(self.cubic).scale(Q(1,2))
            high = [combine(v(n).scale(Q(1,2)), v(n)-sep, "max") for n in self.norms]
            # Identical PL branches are interchangeable within this root ray.
            cuts = set().union(*(h.cuts for h in high))
            for i,a in enumerate(high):
                for b in high[:i]:
                    cuts.update(combine(a,b,"max").cuts)
            cuts = sorted(cuts)
            for lo,hi in zip([None]+cuts,cuts+[None]):
                r = middle(lo,hi)
                k = max(range(len(high)), key=lambda i:high[i].at(r))
                for sign, row in [(1,self.dist[k]),(-1,self.mirror[k])]:
                    yz = {c: combine(high[k],v(d),"min") if d else high[k]
                          for c,d in zip(self.centres,row)}
                    fv = {f: v(f.q)+yz[centre(f)] if f.q else v(f.p) for f in self.functions}
                    yield g, rec, sign*self.centres[k], lo, hi, fv, vals, high[k]
                    if not self.centres[k]:
                        break


def points(p, lo, hi):
    """Check both infinite ends and every exact finite vertex of a PL maximum."""
    cuts = [r for r in p.cuts if (lo is None or r>lo) and (hi is None or r<hi)]
    if lo is None and p.lines[0][1]<0 or hi is None and p.lines[-1][1]>0:
        return None
    if lo is not None:
        cuts.insert(0, lo)
    if hi is not None:
        cuts.append(hi)
    return cuts or [Q(0)]


def coset_order(vectors):
    if not vectors:
        return 1
    den = math.lcm(*(a.denominator for v in vectors for a in v))
    vv = [(int(a*den),int(b*den)) for a,b in vectors]
    minors = [den*den] + [den*c for v in vv for c in v]
    minors += [a*d-b*c for (a,b),(c,d) in itertools.combinations(vv,2)]
    return den*den//math.gcd(*minors)


def basis_at(values, rates, degrees, target):
    eligible = sorted((f for f in degrees if rates[f] >= target), key=lambda f: degrees[f])
    for t in eligible:
        tv, tm = values[t]
        if not tm:
            continue
        gens, vec = [], []
        order = 1
        for f in eligible:
            v, m = values[f]
            coords = (v-tv*m/tm, m/tm)
            new = coset_order(vec+[coords])
            if new > order:
                vec.append(coords)
                gens.append(f)
                order = new
            if order == degrees[t]:
                return t, gens
    return None


def cosets_distinct(pairs):
    return len({(v % 1, m) for v,m in pairs}) == len(pairs)


def describe(rec):
    return {str(k): str(v) for k,v in rec.items() if k.degree()>0}


def integral_model(certificate, functions, d, z, bounds, alpha):
    if not certificate:
        return None
    w = {f:tuple(map(Q,certificate["weights"][display(f)])) for f in functions}
    if any(bounds[f] is None or bounds[f] > n*alpha-w[f][0] for f,n in ((d,2),(z,3))):
        return None
    for t in functions:
        if t == z:
            monomials = [(0,0),(1,0),(2,0)]
            n = 3
        elif not t.q and t.p.denom.degree()==0:
            k = t.p.numer.degree()
            monomials = list(itertools.product(range(k),range(2)))
            n = 2*k
        else:
            continue
        tv, tm = w[t]
        if not tm or bounds.get(t) is None or bounds[t] > n*alpha-tv:
            continue
        cosets = set()
        for i,j in monomials:
            v, m = (i*a+j*b for a,b in zip(w[d],w[z]))
            cosets.add(((v-tv*m/tm) % 1,(m/tm) % 1))
        if len(cosets) != n:
            continue
        e = math.lcm(*(v.denominator for v in (tv,w[d][0],w[z][0])))
        av = e*alpha
        require(av.denominator==1, "divisor coefficient must be integral")
        chain = [[display(d),str(w[d][0])]]
        if t != d and t != z:
            # The field basis supplies the unique monic key expansion.
            shift = -d.p.numer.get((0,),0)/d.p.numer.LC
            coeff = t.p.numer.shift(shift)
            initial = min(v2(a)+j*w[d][0] for (j,),a in coeff.items())-v2(t.p.denom.LC)
            if tv > initial:
                chain.append([display(t),str(tv)])
        return dict(T=display(t), weight=str(tv), e=e, a_V=int(av), key_chain=chain,
                    ordinate=[display(z),str(w[z][0])], global_generator_costs={
                        display(f):str(bounds[f]) for f in dict.fromkeys((d,z,t))})
    return None


def evaluate_chart(cubic, d, z, witnesses, probes):
    functions = list(dict.fromkeys([*witnesses, *probes, d,z]))
    ds = {f: deriv(f,cubic) for f in functions}
    pencil = Pencil(cubic, functions+list(ds.values()))
    degrees = {f:degree(f,cubic) for f in functions}
    objectives = [None,d,z]
    best = [None]*3
    certificates = [None]*3
    model_orders = {f:2*f.p.numer.degree() for f in functions if not f.q and f.p.denom.degree()==0}
    model_orders.update({d:2,z:3})
    model_bounds = {}
    cells = 0
    for g,rec,centre_y,lo,hi,fv,vals,high in pencil.charts():
        gain = {f:fv[p]-fv[f] for f,p in ds.items()}
        rate = envelope(gain[f] for f in witnesses)
        for obj,n in model_orders.items():
            if obj in model_bounds and model_bounds[obj] is None:
                continue
            cost = rate.scale(n)-fv[obj]
            ks = points(cost,lo,hi)
            if ks is None:
                model_bounds[obj] = None
            else:
                m = max(cost.at(r) for r in ks)
                model_bounds[obj] = max(m,model_bounds.get(obj,m))
        for j, (obj, n) in enumerate(zip(objectives, (1,2,3))):
            p = rate if obj is None else rate.scale(n)-fv[obj]
            knots = points(p,lo,hi)
            if knots is None:
                return None
            mx = max(p.at(r) for r in knots)
            if best[j] is not None and mx < best[j]:
                continue
            if best[j] is None or mx > best[j]:
                best[j],certificates[j] = mx,None
            if certificates[j]:
                continue
            # Flat open intervals can require an interior Gauss point for a basis.
            inside = sorted({r for v in (rate,*fv.values()) for r in v.cuts
                             if (lo is None or lo < r) and (hi is None or r < hi)})
            candidates = list(dict.fromkeys(knots+inside+[middle(l,h) for l,h in
                                              zip([lo]+inside,inside+[hi])]))
            for r in candidates:
                if p.at(r) != mx:
                    continue
                local_rate = rate.at(r)
                rates = {f:h.at(r) for f,h in gain.items()}
                for side in (-1,1):
                    if (side < 0 and lo == r) or (side > 0 and hi == r):
                        continue
                    w = {f:fv[f].germ(r,side) for f in functions}
                    pole_pairs = [(Q(0),Q(0)), w[d], w[z]]
                    if obj is not None and not cosets_distinct(pole_pairs[:j+1]):
                        continue
                    base_cert = basis_at(w,rates,degrees,local_rate)
                    if not base_cert:
                        continue
                    t, gens = base_cert
                    certificates[j] = dict(root=g, conjugate=describe(rec), depth=str(r), side=side,
                        ordinate=str(centre_y), rho=str(local_rate), T=display(t), degree=degrees[t],
                        generators=[display(f) for f in gens],
                        weights={display(f):[str(xi) for xi in w[f]] for f in functions},
                        gains={display(f):str(rr) for f,rr in rates.items()})
                    break
                if certificates[j]:
                    break
        cells += 1
    if not certificates[0]:
        return None
    model = integral_model(certificates[0],functions,d,z,model_bounds,best[0])
    return dict(model=model, alpha=str(best[0]), beta2=str(2*best[0]-best[1]) if certificates[1] else None,
                beta3=str(3*best[0]-best[2]) if certificates[2] else None,
                upper=[str(v) for v in best], critical=certificates[0], pole_critical=certificates[1:],
                witnesses=[display(f) for f in witnesses], coordinates=[display(d),display(z)],
                factors=[str(p) for p in pencil.factors], root_intervals=cells)


def rational_roots(p):
    return [rat(-h.get((0,),0)/h.LC) for h,j in factor(p.numer)[1] if h.degree()==1]


def square_root(q):
    q = rat(q)
    if q < 0:
        return None
    a,b = math.isqrt(q.numerator),math.isqrt(q.denominator)
    return Q(a,b) if a*a == q.numerator and b*b == q.denominator else None


def sym(q):
    return sp.QQ(q.numerator,q.denominator)


def charts(cubic, n):
    coeff = cubic.numer
    c2 = rat(coeff.get((2,),0))
    cusp = rat(coeff.get((1,),0)).numerator % 2
    roots = sorted(rational_roots(cubic))
    def integral_cusp(q):
        return (q-cusp == 0 or v2(q-cusp)>0)
    pairs = [(a,b) for a,b in itertools.combinations(roots,2) if v2(a-b)>=2]
    centres = [(a+b)/2 for a,b in pairs] + [a for a in roots if integral_cusp(a)]
    centres += [Q(cusp)]+[Q(cusp+sgn*(2**j)) for j in range(1,2+n//6) for sgn in (1,-1)]
    axes = []
    for r in dict.fromkeys(centres):
        q = rat(coeff.evaluate(X, sym(r)))
        root = square_root(q)
        tangent = int(rat(c2+3*r).numerator % 2)
        slopes0 = [Q(tangent),Q(1-tangent)]
        if root:
            slopes0.insert(0,rat(cubic.numer.diff(X).evaluate(X,sym(r)))/(2*root))
        # Lift the ordinate and tangent from the cusp; exact sections get priority.
        t0 = q.numerator % 2
        ts = list(dict.fromkeys(([root,-root] if root is not None else [])+[Q(t0),Q(-t0)]))
        D = x-sym(r)
        for t in ts:
            for s in dict.fromkeys(slopes0):
                z = Fn(-sym(s)*D-sym(t), K.one)
                axes.append((r,base(D),z,s,t))
    return axes,roots


def solve_additive(cubic,n,seeds=()):
    axes,roots = charts(cubic,n)
    axes = list(dict.fromkeys([*seeds,*axes]))
    best = None
    for level in range(3):
        for r,d,z,s,t in axes:
            extras = []
            if level:
                h = cubic.diff(x)-2*sym(s)*(sym(s)*d.p+sym(t))
                extras += [base(K(g)) for g,m in factor(h.numer)[1] if g.degree()>1]
                for a in dict.fromkeys([r]+sorted(roots, key=lambda a:abs(a-r))):
                    h = x-sym(a)
                    extras.append(Fn(z.p/h,z.q/h))
                    # The x-part of D((Y-t)/(x-a)), written in the z basis.
                    dz = deriv(extras[-1],cubic)
                    p = dz.p-dz.q*z.p
                    if p:
                        extras += [base(K(g)) for g,m in factor(p.numer)[1] if g.degree()>1]
                extras.append(Y)
            if level==0:
                sets = [([d,z],[d,z])]
            elif level==1:
                # Each extra coordinate is independently tested. A successful
                # scalar certificate need not certify either principal part.
                sets = [([d,z,h],[d,z,h]) for h in dict.fromkeys(extras) if h not in (d,z)]
            else:
                sets = [([d,z,*dict.fromkeys(extras)], [d,z])]
            for ws, probes in sets:
                res = evaluate_chart(cubic,d,z,ws,probes)
                if res and res["beta2"] is not None and res["beta3"] is not None and res["model"]:
                    return res
                if res and (best is None or sum(res[k] is not None for k in ("beta2","beta3")) >
                            sum(best[k] is not None for k in ("beta2","beta3"))):
                    best=res
    return best or {"alpha":None, "beta2":None, "beta3":None,
                    "status":"finite chart search exhausted"}


def maclane_alpha2(a1,a2,a3,a4,a6):
    """Exact rational input, dyadically integral and minimal. Uncertified fields are None."""
    a = tuple(Q(v) for v in (a1,a2,a3,a4,a6))
    u = math.lcm(*(v.denominator for v in a))
    require(u%2==1, "input must be integral at 2")
    model = tuple(int(v*u**i) for v,i in zip(a,(1,2,3,4,6)))
    frame = [0,0,0]
    invari = tate(model,frame)
    i,j,k,l,m = model
    if invari[2]<=1:
        data = dict(alpha="0", beta2="0", beta3="0", critical="generic special-fibre DVR",
                    model=dict(T="x",weight="0",e=1,a_V=0,key_chain=[["x","0"]]),
                    coordinates=["x","y"], witnesses=["x","-x/y","Dx","Dy"] if i%2 else ["x","-x/y"])
    else:
        cubic = x**3+j*x*x+l*x+m+((i*x+k)/2)**2
        r,s,t = frame
        changed = change(model,r,s,t)
        d = base(x-r)
        slope = Q(s)+Q(i,2)
        intercept = Q(t)+Q(i*r+k,2)
        seeds = []
        for tangent in dict.fromkeys([slope+(changed[1]%2),slope]):
            z = Fn(-K(sym(tangent))*d.p-K(sym(intercept)),K.one)
            seeds.append((Q(r),d,z,tangent,intercept))
        data = solve_additive(cubic,invari[1],seeds)
        c4,delta,_,_ = invariants(model)
        if invari[1]%3 and invari[3]%2 and (not c4 or 3*v2(c4)>=v2(delta)):
            data["inertia"] = "SL(2,3)"
    if invari[2]>1:
        r = invari[1]-4
        outer = max(Q(r),1+Q(r,2))
        data["universal_interval"] = ["0",str(outer)]
        data["universal_witnesses"] = ["x","Y"]
    else:
        outer = Q(0)
    data["alpha_low"] = data["alpha"] if data["alpha"] is not None else "0"
    data["alpha_up"] = data["alpha"] if data["alpha"] is not None else str(outer)
    data["status"] = ("certified" if data["alpha"] is not None and data["beta2"] is not None
                      and data["beta3"] is not None and data.get("model") else "partial")
    if data.get("model"):
        data["key_chain"] = data["model"]["key_chain"]
    return dict(tate=invari, unit_scale=u, scaled_model=model, **data)


def suite():
    # Input fixtures only. The solver receives five coefficients and no row identifier.
    for name,a,b in [("minus-one",-1,0),("minus-two",-2,0),("plus-one",1,0),
                     ("minus-one-plus-two",-1,2),("minus-three-plus-four",-3,4),
                     ("plus-four",4,0),("plus-two-plus-two",2,2)]:
        yield name,(0,0,0,a,b)
    for a,b in ((1,3),(8,1),(1,8)):
        yield f"split-{a}-{b}",(0,b-a,0,-a*b,0)
    for name,coeffs in [
        ("new-II",(0,0,0,16,19)),("new-IV",(0,0,0,16,9)),("new-IV-star",(0,0,0,64,36)),
        ("new-II-star-a",(2,0,0,0,32)),("new-II-star-b",(2,0,0,16,96)),
        ("new-III-star",(0,-23,0,-24,0))]:
        yield name,coeffs


def plateau():
    f = x**3+4*x
    d = x-2
    u = Fn(-16*x/d**3,8/d**3)
    h = Fn(u.p-1,u.q)
    const = u.p*u.p+u.q*u.q*f
    lin = 2*u.p*u.q
    require(const*d**4+32*u.p*d*d+64*h.p*d-128 == 0 and
            lin*d**4+32*u.q*d*d+64*h.q*d == 0,"quartic relation for the plateau")
    require(deriv(h,f)==Fn(24*h.p/d-64/d**2+8*u.p,24*h.q/d+8*u.q),
            "derivative on the plateau")
    require(degree(h,f)==4, "degree of the plateau parameter")
    return dict(d="x-2", u="8*(Y-2*x)/(x-2)^3", parameter="u-1", degree=4,
                depth=["0","5/4"], rho="5/4", outside="5/2-c for c>5/4 on this ray")


def custody():
    data = ARCHIVE.read_bytes()
    require(hashlib.sha256(data).hexdigest()==SEAL,"archive digest mismatch")
    pin = "a3f9b6aaec372ac74863263d5baf273aa2c49bba"
    lines = subprocess.check_output(["git","ls-tree","-r",pin,"--","statements_only/statements_only"],
                                    cwd=ROOT,text=True).splitlines()
    git = {path:head.split()[-1] for line0 in lines for head,path in [line0.split("\t",1)]
           if path.endswith(".lean")}
    seen = set()
    with tarfile.open(ARCHIVE) as tf:
        for m in tf.getmembers():
            if not m.isfile():
                continue
            path = "statements_only/"+m.name
            require(path in git and path not in seen,"unexpected archive member")
            blob = tf.extractfile(m).read()
            digest = hashlib.sha1(f"blob {len(blob)}\0".encode()+blob).hexdigest()
            require(digest==git[path] and blob==(ROOT/path).read_bytes(),"source custody mismatch")
            seen.add(path)
    require(len(seen)==41 and seen==set(git),"archive member set mismatch")
    return dict(sha256=SEAL,regular=len(seen),bytes=len(data),source_commit=pin)


def checked_row(coeffs):
    result = maclane_alpha2(*coeffs)
    require(result.get("model") and all(result.get(f) is not None for f in ("alpha","beta2","beta3")),
            f"incomplete suite certificate for {coeffs}")
    c4, delta, _, _ = invariants(coeffs)
    result["j"] = str(Q(c4**3,delta))
    return result


def verify_rows(results):
    rows = [results[n]["value"] for n,_ in suite()]
    groups = {(r["tate"][0],r["tate"][1]) for r in rows[10:]}
    require({("II",4),("IV",4),("IV*",8),("II*",11),("III*",10)} <= groups, "new fibre coverage")
    require(sum(r.get("inertia")=="SL(2,3)" for r in rows[10:])>=2,"new inertia coverage")
    require(len(set(r["j"] for r in rows[10:]))==len(rows[10:]) and
            not set(r["j"] for r in rows[10:]).intersection(r["j"] for r in rows[:10]),
            "new rows must have new distinct j-invariants")
    return dict(complete=len(rows), new=len(rows)-10, one_prime=sum(bool(r["model"]) for r in rows))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def packed(value):
    return json.dumps(value,sort_keys=True,separators=(",",":")).encode()


def load_checkpoint(path, identity):
    obj = json.loads(path.read_text())
    require(obj["identity"]==identity and sha(packed(obj["stages"]))==obj["content_sha256"],
            "checkpoint belongs to other inputs or failed integrity")
    return obj["stages"]


def save_checkpoint(path, identity, stages):
    path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent,prefix=".maclane-",delete=False) as f:
        name = Path(f.name)
        try:
            f.write(packed(dict(identity=identity,stages=stages,content_sha256=sha(packed(stages)))))
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            name.unlink(missing_ok=True)
            raise
    try:
        os.replace(name,path)
    finally:
        name.unlink(missing_ok=True)


def selftest():
    f = x**3+16*x+19
    d,z = base(x),Fn(-1,K.one)
    require(degree(d,f)==2 and degree(z,f)==3,"projection degree mutation")
    require(basis_at({d:(Q(1,2),Q(1))},{d:Q(1,2)},{d:2},Q(1,2)) is None,
            "missing extension generator accepted")
    require(evaluate_chart(f,d,z,[d],[d,z]) is None, "deleted covering witness accepted")
    cert = evaluate_chart(f,d,z,[d,z],[d,z])
    require(cert["alpha"]=="1/2" and Q(cert["upper"][0])>Q(3,8) and
            min(map(Q,cert["critical"]["gains"].values()))<Q(5,8), "perturbed endpoints accepted")
    g = X*X-X+2
    recs = joint_values(g,{X,X-1})
    require({(r[X],r[X-1]) for r in recs}=={(0,1),(1,0)}, "conjugate correlation mutation")
    # The degree and evidence checks use changed data, including an odd-denominator input.
    shifted = change((2,0,0,0,32),5,7,-3)
    ref = maclane_alpha2(*(Q(a,3**i) for a,i in zip(shifted,(1,2,3,4,6))))
    require(tuple(ref[k] for k in ("alpha","beta2","beta3"))==("1","7/4","5/2"),
            "unit coordinate change altered the pointed certificate")
    for a in ((0,0,1,1,0),(1,0,0,2,0)):
        good = maclane_alpha2(*a)
        require(good["alpha"]=="0" and good["model"]["a_V"]==0,"semistable specialization")
    for bad in ((0,0,0,0,0),(0,0,0,0,16)):
        try:
            tate(bad)
        except ValueError:
            pass
        else:
            raise ValueError("singular or nonminimal input accepted")
    with tempfile.TemporaryDirectory() as area:
        p=Path(area)/"state.json"
        save_checkpoint(p,"test",{"one":1})
        require(load_checkpoint(p,"test")=={"one":1},"checkpoint round trip")
        p.write_text(p.read_text().replace('"one":1','"one":2'))
        try:
            load_checkpoint(p,"test")
        except ValueError:
            pass
        else:
            raise ValueError("changed checkpoint accepted")
    return dict(checks=["degree on the double cover","insufficient field basis","deleted upper witness",
                        "lowered upper and raised lower","incompatible conjugate values",
                        "odd-unit scale and translation","semistable frames","singular and nonminimal input","altered checkpoint"])


def state_path():
    scratch = Path(Path.cwd().anchor)/"Volumes"/"AgentScratch"
    if scratch.is_mount():
        where = scratch/getpass.getuser()/"w17-maclane"
    else:
        where = Path(os.environ.get("XDG_CACHE_HOME",Path.home()/".cache"))/"w17-maclane"
    return where/"certificates.json"


def deadline(signum,frame):
    raise TimeoutError("15 s stage deadline")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--curve",nargs=5,metavar=("a1","a2","a3","a4","a6"),type=Q)
    cli.add_argument("--resume",action="store_true")
    cli.add_argument("--selftest",action="store_true")
    cli.add_argument("--checkpoint",type=Path,default=state_path())
    args = cli.parse_args()
    signal.signal(signal.SIGALRM,deadline)
    signal.alarm(15)
    start = time.monotonic()
    seal = custody()
    seal_elapsed = time.monotonic()-start
    signal.alarm(0)
    if args.curve:
        signal.alarm(15)
        result = maclane_alpha2(*args.curve)
        signal.alarm(0)
        print(json.dumps(result,sort_keys=True,indent=2))
        return
    identity = sha(packed([SEAL,sha(Path(__file__).read_bytes()),sp.__version__]))
    records = load_checkpoint(args.checkpoint,identity) if args.resume and args.checkpoint.exists() else {}
    print(f"custody {seal['regular']} members {seal['bytes']} bytes {seal_elapsed:.6f}s",flush=True)
    stages = [(n,lambda a=a:checked_row(a)) for n,a in suite()]
    stages += [("plateau",plateau),("aggregate",lambda:verify_rows(records))]
    if args.selftest:
        stages += [("negative",selftest)]
    for name, job in stages:
        if name in records:
            print(f"{name} resumed",flush=True)
            continue
        signal.alarm(15)
        started = time.monotonic()
        try:
            value = job()
        finally:
            signal.alarm(0)
        elapsed = time.monotonic()-started
        records[name] = dict(seconds=round(elapsed,6),value=value)
        save_checkpoint(args.checkpoint,identity,records)
        print(f"{name} {elapsed:.6f}s {value.get('alpha','ok')}",flush=True)
    evidence = {n:records[n]["value"] for n,_ in stages}
    print(f"evidence_sha256={sha(packed(evidence))} total={time.monotonic()-start:.6f}s",flush=True)


if __name__=="__main__":
    main()
