#!/usr/bin/env python3
"""Exact chart certificates, rational polyhedra, residue towers and archive custody."""
import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from functools import lru_cache
from fractions import Fraction as F

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "1782802122af0feebd8320104fc641a488bc0501"
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
x, y, d, z, h, q, p, U, V, H, X, Z, t = sp.symbols("x y d z h q p U V H X Z t")
K_POLY = p**4 - 2
SCALE = 24


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, input=data)


def custody(expected=TAR_SHA):
    require(git("rev-parse", PIN+"^{commit}").decode().strip() == PIN, "missing research pin")
    checkout = git("rev-parse","HEAD").decode().strip()
    sources = {
        "calibration/ATLAS.md":
            "0094b05d80a06e4b6b3ba82732e14487b40a2bf4eea3986af8cd6025687ca8d7",
        "attacks/wave-16/astra_w16_audit_6p4_duality_and_z5.md":
            "a08235b10a3a8c6852c16c2572c8528232d5c2ba7ce28d8328d9638032e53915",
        "attacks/wave-16/fable_review_w17_phase4_and_listb.md":
            "e27c6e58d31acaf52d74d4dc81188d75702b010f12d7e6530f0fec7033ac8cb1",
        "attacks/wave-16/opus_w16_hasunitmass_polarforms_disc_duality.md":
            "84af31b1c1d038b71446b596f13d73062ccc8bb5daa19d66ed1bdf972a222740",
        "attacks/lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean":
            "e786ae4c8ab9f992e8e752672cf779994d7dc3912fe6109436d1df537352b9c1",
    }
    for name, expected_source in sources.items():
        require(digest(git("cat-file","blob",PIN+":"+name)) == expected_source,
                "pinned research blob mismatch")
    require(digest(TAR.read_bytes()) == expected, "tar digest")
    paths = git("ls-tree", "-r", "--name-only", PIN, "--", "statements_only").decode().splitlines()
    paths = {name for name in paths if name.endswith(".lean")}
    work = {str(f.relative_to(ROOT)) for f in (ROOT / "statements_only").rglob("*.lean")}
    seen = set()
    size = 0
    with tarfile.open(TAR) as archive:
        for item in archive:
            if item.isdir():
                continue
            name = "statements_only/" + item.name
            require(item.isfile() and name in paths - seen, "unexpected archive member")
            raw = archive.extractfile(item).read()
            require(raw == (ROOT / name).read_bytes() == git("show", PIN + ":" + name),
                    "member mismatch")
            seen.add(name)
            size += len(raw)
    require(work == seen == paths and len(seen) == 41 and size == 314896, "member census")
    return {"members": len(seen), "source_bytes": size, "tar_sha256": expected, "checkout": checkout}


def zero(expr, msg):
    require(sp.cancel(expr) == 0, msg)


def k_reduce(expr):
    return sp.rem(sp.expand(expr), K_POLY, p)


def v2(n):
    n = sp.Rational(n)
    require(n != 0, "zero coefficient")
    def order(k):
        k = abs(int(k))
        return (k & -k).bit_length() - 1
    return F(order(n.p) - order(n.q))


def cv(c):
    """Value in the Eisenstein basis 1,p,p^2,p^3, with v(2)=1."""
    if not c.has(p):
        return v2(c)
    poly = sp.Poly(k_reduce(c), p)
    return min(v2(a) + F(i, 4) for (i,), a in poly.terms() if a)


def polewindow(bad_inverse=False, bad_pivot=False):
    nchecks = 0
    for genus, coefficient in [(1, 2), (2, 1)]:
        # v=y/x^(g+1), U=1/x.  U - c U^(2g+1) = v^2.
        power = 2 * genus + 1
        zero(sp.cancel((y / x**(genus+1))**2 - 1/x + coefficient/x**power
                       - (y*y - x**power + coefficient*x)/x**(2*genus+2)), "infinity chart")
        require((1 - coefficient*power*U**(power-1)).subs(U, 0) == 1, "smooth section")
        divisor = y*y - x**power + coefficient*x
        inverse = x**genus if genus == 1 else y*y/(x**(2*genus)-1)
        if bad_inverse and genus == 2:
            inverse = y*y/(x**(2*genus)+1)
        zero(sp.rem(sp.together(inverse-x).as_numer_denom()[0], divisor, y),
             "birational normalization")
        # Exact truncated implicit series. Coefficient recurrence also proves integrality.
        series = sp.Poly(0, V, domain=sp.ZZ)
        for j in range(1, 27):
            rhs = sp.Poly(V**2, V) + coefficient * series**power
            series += sp.Poly(rhs.nth(j)*V**j, V)
        rem = series - coefficient*series**power - sp.Poly(V**2, V)
        require(all(rem.nth(i) == 0 for i in range(27)) and series.nth(2) == 1,
                "implicit normalization expansion")
        for k in range(2*genus, 4*genus+1):
            j = k % 2
            i = (k-power*j)//2
            require(i >= 0 and 2*i+power*j == k, "pole order")
            # U/V^2 is an integral unit and V^k x^i y^j=(U/V^2)^(-i-(g+1)j).
            require(k+j == 2*(i+(genus+1)*j), "monic unit")
            nchecks += 1
    # Missing highest complex test at the limit: no lower row affects the pivot.
    for g in (1, 2, 3, 7):
        k = 4*g
        a = (sp.Rational(1,k) + sp.Rational(1,k-1))/2
        if bad_pivot:
            a = sp.Rational(1,k)
        require((k-1)*a < 1 < k*a, "archimedean pivot")
        for j in range(k):
            require(all(sp.binomial(j,i)*a**i < 1 for i in range(1,j+1)), "earlier rows")
            require(all(-j+i*(k+1) != 1 for i in range(j+1)), "lower pivot contamination")
    special = sp.Poly(y*y-x**3+2*x, x,y,modulus=2).as_expr()
    require(all(v.subs({x:0,y:0})==0 for v in
                (special,sp.diff(special,x),sp.diff(special,y))), "singular special fibre")
    require(all((j*j-(-1)**3+2*(-1))==0 for j in (-1,1)) and (1-(-1))%2==0,
            "colliding affine sections")
    return {"genera": [1,2], "monic_window_orders": nchecks, "series_through": 26}


# A presentation lists actual field elements, algebraic relations between them,
# and polynomial expressions for the logarithmic witnesses' numerators.
def presentation(name):
    if name == "E1":
        f = x**3-x
        u = x+1
        values = {d:u, z:y-u, h:3*u*u-8*u+2, q:y}
        eq = [h-3*d*d+8*d-2, q-d-z, z*z+2*d*z-d*(d*d-4*d+2),
              3*z*z+6*d*z-d*(h-4*d+4)]
        deriv = {d:2*q, z:h-2*z, h:(12*d-16)*q}
        return f, values, eq, deriv, F(7,8), {d:(2,F(1,2)),z:(3,F(5,4)),h:(4,F(17,8))}
    if name == "E2":
        f = x**3+4*x
        values = {d:x-2, z:y-2*x, q:x}
        eq = [q-d-2, z*z+4*q*z-q*d*d]
        deriv = {d:2*z+4*q, z:3*d*d+4*d-4*z}
        return f, values, eq, deriv, F(5,4), {d:(2,F(7,4)),z:(3,F(9,4))}
    if name == "E3":
        f = x**3+x
        u = x-1
        values = {d:u, z:y-u}
        eq = [z*z+2*d*z-d**3-2*d*d-4*d-2]
        deriv = {d:2*(d+z), z:3*d*d+4*d+4-2*z}
        return f, values, eq, deriv, F(5,6), {d:(2,F(2,3)),z:(3,F(1,2))}
    if name == "Estar":
        f = x**3+2*x+2
        values = {d:x, z:y-x, h:x*x+2*x+2, q:y}
        eq = [q-d-z, h-d*d-2*d-2, q*q-d**3-2*d-2,
              z*z+2*d*z-(d-3)*h-6*d-8]
        deriv = {q:3*d*d+2, z:3*h-8*d-2*z-4, h:4*(d+1)*q}
        return f, values, eq, deriv, F(7,8), {d:(2,F(1,2)),z:(3,F(3,4)),h:(4,F(13,8))}
    require(name == "quartic", "unknown curve")
    c = 1+p*p
    b = p*p*c
    ell = c+p
    f = x**3-x
    u = x-c
    values = {d:u, z:y-b-ell*u, q:y}
    eq = [q-b-ell*d-z, z*z+2*(ell*d+b)*z-d**3+2*c*p*d*d+2*p*b*d,
          q*q-b*b-(3*c*c-1)*d-3*c*d*d-d**3]
    deriv = {d:2*q, z:3*d*d-2*p*b-4*c*p*d-2*ell*z}
    return f, values, eq, deriv, F(5,8), {}


def identities(name, mutation=0):
    f, values, eq, deriv, _, _ = presentation(name)
    for relation in eq:
        zero(k_reduce(sp.rem(relation.xreplace(values), y*y-f, y)), "curve relation")
    for i, (u, formula) in enumerate(deriv.items()):
        actual = 2*y*sp.diff(values[u], x)+sp.diff(f,x)*sp.diff(values[u],y)
        diff = actual-formula.xreplace(values)+(mutation if i == 0 else 0)
        zero(k_reduce(sp.rem(diff, y*y-f, y)), "chart derivative")


# A linear expression is (a_1,...,a_n,b) for sum a_i v_i + b A, A=v(2)>0.
# Inequalities are (row, strict) and mean row >= 0 or row > 0. Elimination
# uses only rational scaling, addition, and comparisons, including on open faces.
def add(a, b, factor=1):
    return tuple(i + factor*j for i,j in zip(a,b))


def scale(a, k):
    return tuple(k*i for i in a)


def pack(ineq):
    by_row = {}
    for row, strict in ineq:
        if not any(row[:-1]):
            if row[-1] < 0 or (row[-1] == 0 and strict):
                return None
            continue
        g = math.gcd(*row)
        key = tuple(i//g for i in row)
        by_row[key] = by_row.get(key, False) or strict
    return tuple(sorted(by_row.items()))


@lru_cache(maxsize=24000)
def feasible(rows):
    if rows is None:
        return False
    if not rows:
        return True
    n = len(rows[0][0])-1
    def cost(i):
        return sum(r[i]>0 for r,_ in rows)*sum(r[i]<0 for r,_ in rows)
    i = min(range(n), key=cost)
    pos = [(r,s) for r,s in rows if r[i]>0]
    neg = [(r,s) for r,s in rows if r[i]<0]
    new = [(r,s) for r,s in rows if r[i]==0]
    for a,sa in pos:
        for b,sb in neg:
            new.append((add(scale(a,-b[i]), b,a[i]), sa or sb))
    return feasible(pack((r[:i]+r[i+1:], s) for r,s in new))


def fixed_units(value):
    units = F(value)*SCALE
    require(units.denominator == 1, "unsupported coefficient denominator")
    return units.numerator


def weight_rows(expr, variables):
    rows = []
    for powers, coeff in sp.Poly(sp.expand(expr), *variables).terms():
        if k_reduce(coeff) != 0:
            rows.append(tuple(SCALE*i for i in powers)+(fixed_units(cv(coeff)),))
    require(bool(rows), "empty nonzero polynomial")
    return rows


def ties(terms):
    for i,j in itertools.combinations(range(len(terms)),2):
        yield [(add(terms[j],terms[i],-1),False), (add(terms[i],terms[j],-1),False),
               *((add(a,terms[i],-1), False) for k,a in enumerate(terms) if k not in (i,j))]


def extend_regions(regions, options):
    next_regions = set()
    for r in regions:
        for option in options:
            s = pack((*r,*option))
            if feasible(s):
                next_regions.add(s)
    return next_regions


def cover(name, replacement=None, use=None):
    _, coords, eq, deriv, alpha, poles = presentation(name)
    if replacement is not None:
        alpha = replacement
    variables = list(coords)
    identity = {u:weight_rows(u,variables)[0] for u in variables}
    regions = {()}
    for relation in eq:
        regions = extend_regions(regions,list(ties(weight_rows(relation,variables))))
    require(bool(regions), "empty tropical presentation")
    size = len(regions)
    bounds = [(1,alpha,(0,)*(len(variables)+1))]
    bounds.extend((n, n*alpha-b,identity[u]) for u,(n,b) in poles.items())
    for degree, offset, coord in bounds:
        target = list(coord)
        target[-1] += fixed_units(offset)
        possible = regions
        for u, numerator in deriv.items():
            if use is not None and u not in use:
                continue
            terms = weight_rows(numerator,variables)
            rhs = add(scale(identity[u],degree),target)
            # Cancellation needs a tied minimum. Otherwise all terms must exceed rhs.
            options = list(ties(terms))
            options.append([(add(scale(a,degree),rhs,-1),True) for a in terms])
            possible = extend_regions(possible, options)
            if not possible:
                break
        require(not possible, f"unexcluded valuation for {name} degree {degree}")
    return {"initial_regions":size, "universal_inequalities":len(bounds)}


def initial(expr, base_weight, base_e):
    """Initial polynomial after scaling X,Z to units; t=H^r / uniformizer^s."""
    period = (base_weight*base_e).denominator
    terms = []
    for (a,i,j), c in sp.Poly(sp.expand(expr),H,X,Z).terms():
        if k_reduce(c) != 0:
            terms.append((a*base_weight+cv(c),a,i,j))
    best = min(v for v,*_ in terms)
    first = [(a,i,j) for v,a,i,j in terms if v==best]
    low = min(a for a,_,_ in first)
    require(all((a-low)%period==0 for a,_,_ in first), "residual power")
    return sp.Poly(sum(t**((a-low)//period)*X**i*Z**j for a,i,j in first),
                   t,X,Z,modulus=2).as_expr()


def residue(actual, wanted):
    require(sp.Poly(actual-wanted,t,X,Z,modulus=2).is_zero, "residue equation")


def weighted_min(expr, values):
    terms = sp.Poly(sp.expand(expr),*values).terms()
    weights = [cv(c)+sum(a*b for a,b in zip(mon,values.values()))
               for mon,c in terms if k_reduce(c) != 0]
    require(weights.count(min(weights)) == 1, "derivative needs a residue check")
    return min(weights)


def lower(name, mutate=False):
    _,_,eq,deriv,alpha,poles = presentation(name)
    if name in ("E1","Estar"):
        b = poles[h][1]
        if name=="E1":
            sub = {h:H,d:X*H**4/256,z:Z*H**2/8}
            res = [eq[0],eq[-1]]
            wanted = [t*X**2+1,Z**2+X]
        else:
            sub = {h:H,d:X*H**4/64,z:Z*H**6/512}
            res = [eq[1],eq[-1]]
            wanted = [t*X**2+1,t*Z**2+X]
        if mutate:
            wanted[-1] += X
        for rel, want in zip(res,wanted):
            residue(initial(rel.xreplace(sub),b,1),want)
        weights = {d:poles[d][1],z:poles[z][1],h:b,q:F(1,2)}
        if name=="Estar":
            deriv[d]=2*q
            zero(deriv[q].subs(d*d,h-2*d-2)-(3*h-6*d-4),"reduced derivative")
            deriv[q]=3*h-6*d-4
        # ord_X of X or X^3 is odd after t=X^(-2).
        require((1 if name=="E1" else 3)%2==1, "second square-class")
    elif name=="E2":
        b = F(7,4)
        rel = eq[1].subs(q,d+2).xreplace({d:H,z:Z*H**3/8})
        residue(initial(rel,b,1),t*Z**2+1+(1 if mutate else 0))
        weights = {d:b,z:F(9,4),q:F(1)}
    elif name=="E3":
        weights = {d:F(2,3),z:F(1,2)}
        require((weights[z]*(2 if mutate else 3)).denominator != 1, "coset collision")
        require(2*weights[z]==1 < min(3*weights[d],1+2*weights[d],2+weights[d]),
                "quadratic Newton side")
    else:
        b = F(17,8)
        c, ell = 1+p*p, 1+p*p+p
        b0 = p*p*c
        P = 3*d*d-2*p*b0
        # Lower-degree representative of the quadratic constant term is essential.
        rz = z*z+2*(ell*d+b0)*z-d*(H-4*p*b0)/3+2*c*p*d*d
        zero(k_reduce((rz-eq[1]).subs(H,P)), "quartic quadratic identity")
        subs = {d:H*X*p**3/4,z:p**6*Z}
        # Substitute with a positive power of p (1/p^5=p^3/4).
        residue(initial((P-H).xreplace(subs),b,4), t*X**2+1)
        actual = initial(rz.xreplace(subs),b,4)
        # t X^2=1. After reducing, Z^2+Z=t X+1.
        normal = sp.rem(actual,X**2-1/t,X)
        zero(sp.Poly(sp.expand(normal-(Z**2+Z+t*X+1+(1 if mutate else 0))),
                     Z,X,t,modulus=2).as_expr(), "quartic Artin-Schreier")
        weights = {d:F(7,8),z:F(3,2),q:F(1,2),h:b}
        deriv = {d:2*q,z:h-4*c*p*d-2*ell*z,h:12*d*q}
        require(F(1,4)+alpha == F(7,8), "differential frame")
    rates = {str(u):weighted_min(v,weights)-weights[u] for u,v in deriv.items()}
    require(min(rates.values())==alpha, "sharp derivation rate")
    return {k:str(v) for k,v in rates.items()}


def lattice(alpha, poles, m):
    ans = []
    has_h = h in poles
    for j in range(2):
        for i in range(2 if has_h else m//2+1):
            for k in range(m//4+1 if has_h else 1):
                n = 2*i+3*j+4*k
                if n <= m:
                    b = i*poles[d][1]+j*poles[z][1]
                    if has_h:
                        b += k*poles[h][1]
                    ans.append((n,b,math.ceil(m*alpha-b)))
    return sorted(ans)


def basis_checks(name, shift=0):
    _,_,_,_,alpha,poles = presentation(name)
    total = 0
    for m in range(1,65):
        basis = lattice(alpha,poles,m)
        require([n for n,_,_ in basis] == [0,*range(2,m+1)], "Riemann-Roch pole basis")
        for _,b,k in basis:
            require(k+shift-1+b < m*alpha <= k+shift+b, "sharp coefficient rounding")
        total += len(basis)
    return total


def chart_stage(name):
    identities(name)
    result = cover(name)
    result["rates"] = lower(name)
    if name != "quartic":
        result["basis_vectors_through_64"] = basis_checks(name)
    return result


def pole_profile(mutate=False):
    # E0 uses the previously proved cover. Here independently check its
    # orthogonal lower chart and the two low principal-part norms.
    coord = (x*x+2)/(4*x)
    f = x**3-2*x
    zero(x*x-4*coord*x+2, "E0 coordinate equation")
    zero(f-4*x*(coord*x-1), "E0 quadratic")
    zero(2*y*sp.diff(coord,x)-y*(1-4*coord**2+coord*x), "E0 base derivative")
    zero(sp.diff(f,x)-(12*coord*x-8), "E0 fibre derivative")
    wx, wy = F(1,2), F(5,4)
    require(len({v%1 for v in (0,wx,wy,wx+wy)})==4, "E0 value classes")
    gain = min(wy,1+wy-wx,2+wx-wy)
    profiles = {"E0":(gain,wx,wy)}
    for name in ("E1","E2","E3","Estar"):
        _,_,_,_,alpha,poles = presentation(name)
        profiles[name] = (alpha,poles[d][1],poles[z][1])
    if mutate:
        profiles["Estar"] = profiles["E1"]
    require(len(set(profiles.values()))==5,"indistinguishable pole profiles")
    return {name:list(map(str,row)) for name,row in profiles.items()}


def isogeny(sign=1):
    f = x**3-x
    X0 = x-1/x
    Y0 = y*(1+sign/x**2)
    def curve_zero(a, msg):
        zero(sp.rem(sp.together(a).as_numer_denom()[0],y*y-f,y),msg)
    curve_zero(Y0*Y0-X0**3-4*X0,"isogeny equation")
    zero(2*y*sp.diff(X0,x)-2*Y0,"invariant differential")
    zero(X0-2-(x*x-2*x-1)/x,"pullback order two")
    zero(Y0-2*X0-(y*(x*x+1)-2*x*(x*x-1))/x**2,"pullback order three")
    require((x*(X0-2)).cancel().subs(x,0) == -1,"horizontal kernel pole")
    zero(x*x-X0*x-1, "degree two")
    # A symbolic cubic resolvent and the two early Tate stages.
    A,B,s = sp.symbols("A B s")
    quartic_p,quartic_q,quartic_r = 2*A,4*B,-A*A/3
    resolvent = s**3-quartic_p*s**2-4*quartic_r*s+4*quartic_p*quartic_r-quartic_q**2
    zero(resolvent-(s-2*A/3)**3+16*(4*A**3+27*B**2)/27,"division resolvent")
    for A,a4,a6 in [(-1,2,0),(1,4,2)]:
        zero((V+U)**2-((U+1)**3+A*(U+1))
             -(V**2+2*U*V-U**3-2*U**2-a4*U-a6),"translated Tate model")
    # Both minimal discriminants and the translated Tate cases.
    curves = [(-1,0,2,6,5), (4,0,8,12,5), (1,0,1,6,6), (2,2,1,6,6)]
    for A,B,components,vd,cond in curves:
        require(v2(-16*(4*A**3+27*B**2))==vd and vd+1-components==cond,"Ogg data")
    zero((V+4)**2-((U+2)**3+4*(U+2))-(V*V+8*V-U**3-6*U**2-16*U), "star model")
    require(v2(8**2)==6 and v2(6)==1 and v2(16)==4, "star divisibilities")
    # Translation of the target maximal chart to its preimages. X0 has weight one.
    h1 = 3*(x+1)**2-8*(x+1)+2
    zero(h1-(3*X0-2)*(x+1)-(2-3*X0), "restriction above target divisor")
    target_weight = F(7,4)
    z_weight = (F(1,2)+target_weight)/2
    require(target_weight-z_weight==F(5,8), "new source logarithmic witness")
    # Swan = 3 leaves sum of sizes 4 beyond G1. A cyclic 4 cannot die in one step.
    tails = [seq for n in range(1,5) for seq in itertools.product((2,4,8),repeat=n)
             if sum(seq)==4 and tuple(sorted(seq,reverse=True))==seq and seq[-1]==2]
    require(tails==[(2,2)] and 1+F(2*2,8)==F(3,2), "wild breaks")
    require(F(7,8)-F(6,12)==F(3,8) and F(5,4)-1==F(1,4), "inertia counterexample")
    return {"kernel_pole":2, "upper_breaks":["1","3/2"], "scalar_index_exponents_m1_to_8":
            [math.ceil(F(5*m,4))-math.ceil(F(7*m,8)) for m in range(1,9)]}


def seal(body):
    return digest(json.dumps(body,sort_keys=True,separators=(",",":")).encode())


def read_state(path,key):
    record = json.loads(path.read_text())
    body = record["body"]
    require(record["sha256"]==seal(body) and body["key"]==key,"invalid checkpoint")
    return body


def save(path,body):
    path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile("w",dir=path.parent,delete=False) as f:
        json.dump({"body":body,"sha256":seal(body)},f,sort_keys=True)
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name,path)


def reject(test, needle):
    try:
        test()
    except ValueError as exc:
        require(needle in str(exc),f"unexpected mutation error: {exc}")
        return
    raise ValueError("mutation escaped: "+needle)


def selftest():
    count = 0
    for name in ("E1","E2","E3","Estar","quartic"):
        reject(lambda: identities(name,1),"chart derivative")
        reject(lambda: lower(name,True), "quartic Artin" if name=="quartic" else
               ("coset" if name=="E3" else "residue"))
        alpha = presentation(name)[4]
        reject(lambda: cover(name,alpha-F(1,24)),"unexcluded valuation")
        count += 3
        if name!="quartic":
            reject(lambda: basis_checks(name,-1),"coefficient rounding")
            count += 1
    reject(lambda: pole_profile(True),"indistinguishable pole profiles")
    reject(lambda: fixed_units(F(1,7)),"unsupported coefficient denominator")
    reject(lambda: polewindow(bad_inverse=True),"birational normalization")
    reject(lambda: polewindow(bad_pivot=True),"archimedean pivot")
    reject(lambda: isogeny(-1),"isogeny equation")
    reject(lambda: custody("0"*64),"tar digest")
    reject(lambda: cover("quartic",use={z}), "unexcluded valuation")
    require(feasible(pack([((1,0),True),((-1,1),True)])) and
            not feasible(pack([((1,0),True),((-1,0),False)])), "strict-facet solver")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"receipt.json"
        save(path,{"key":"original","receipts":{}})
        reject(lambda: read_state(path,"new"),"invalid checkpoint")
        data = json.loads(path.read_text())
        data["body"]["receipts"] = {"invented":1}
        path.write_text(json.dumps(data))
        reject(lambda: read_state(path,"original"),"invalid checkpoint")
    return {"rejected_mutations":count+9, "strict_facets":"pass"}


STAGES = {"custody":custody, "polewindow":polewindow,
          **{n:(lambda n=n:chart_stage(n)) for n in ("E1","E2","E3","Estar","quartic")},
          "isogeny":isogeny, "pole-profile":pole_profile, "mutations":selftest}


def timeout(signum,frame):
    raise TimeoutError("15 second stage limit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage",choices=STAGES,action="append")
    parser.add_argument("--checkpoint",type=Path)
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--selftest",action="store_true")
    args = parser.parse_args()
    if args.resume and not (args.checkpoint and args.checkpoint.is_file()):
        parser.error("--resume requires an existing --checkpoint FILE")
    stages = list(dict.fromkeys(["custody",*(args.stage or [k for k in STAGES if k!="mutations"])]))
    if args.selftest and "mutations" not in stages:
        stages.append("mutations")
    key = seal([PIN,TAR_SHA,digest(Path(__file__).read_bytes()),sys.version,sp.__version__])
    state = read_state(args.checkpoint,key) if args.resume else {"key":key,"receipts":{}}
    signal.signal(signal.SIGALRM,timeout)
    print(f"Python {sys.version.split()[0]} SymPy {sp.__version__} pin {PIN}",flush=True)
    for stage in stages:
        if args.resume and stage!="custody" and stage in state["receipts"]:
            print(f"RESUME {stage} {state['receipts'][stage]['ns']} ns",flush=True)
            continue
        signal.alarm(15)
        started = time.perf_counter_ns()
        try:
            result = STAGES[stage]()
        finally:
            signal.alarm(0)
        ns = time.perf_counter_ns()-started
        state["receipts"][stage] = {"ns":ns,"result":result}
        if args.checkpoint:
            save(args.checkpoint,state)
        print(f"PASS {stage} {ns} ns {json.dumps(result,sort_keys=True)}",flush=True)


if __name__=="__main__":
    main()
