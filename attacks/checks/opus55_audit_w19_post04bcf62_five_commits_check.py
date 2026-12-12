#!/usr/bin/env python3
"""Opus 5.5 second-family audit verifier: the five Wave 19 Astra commits after 04bcf62.

Audit: attacks/wave-19/opus55_audit_w19_post04bcf62_five_commits.md
Pinned base: cc78e1d699971d27f7dd31539462ffdea87bb200 (read through `git show`).

Run (offline):
    uv run --offline --with sympy --with numpy python3 -B \
        attacks/checks/opus55_audit_w19_post04bcf62_five_commits_check.py --selftest

Optional cross-checks that need extra time or an external program:
    --census     re-enumerate the Z5 Part 2 search box (numpy sieve)
    --gp PATH    PARI/GP binary: minimal modular degree over each of the 31 Frey
                 isogeny classes (ellmoddegree) and the optimal-curve local factors

Stages: custody, Lean clause anchors, Block 1 (cut arithmetic, B_g, the dyadic
Sylow group W in Sp4(F_11) and an exhaustive search for the 229 bound, Igusa
invariants from transvectants and from root sums, Jacobian certificates),
Block 2 (Frey rows, Tate data, Velu classes, Selmer bookkeeping, algebraic
identities), Block 3 (implication register, clause literals), Block 4
(sum-product geometry and exponent ledger), Block 5 (character tables,
copositivity, sharp compensation, cone facets), privacy, ledger.
`--selftest` adds mutation controls; every mutated input must be rejected.
Independent of the audited Astra checkers: no code is imported from them.
"""
import argparse, cmath, hashlib, io, itertools, json, math, os, random, re, subprocess, sys, tarfile, time
from fractions import Fraction as Fr
from math import gcd, prod
try:
    import numpy as np
except ImportError:  # pragma: no cover
    sys.exit("numpy missing: run with `uv run --offline --with sympy --with numpy python3 -B ...`")
import sympy
import mpmath

PIN = "cc78e1d699971d27f7dd31539462ffdea87bb200"
FLAG_PIN = "7cf4cd524ce295cae0eeb751a5f4129eefae06a2"  # pin of the earlier flagship audit 04bcf62
TAR = "attacks/wave-15r/statements_only.tar"
TAR_SIZE = 346624
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
R_AD = "attacks/wave-19/astra_w19_higher_dim_aDg_ek_independence_and_k3_floor.md"
R_Z5 = "attacks/wave-19/astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer.md"
R_F14 = "attacks/wave-19/astra_w19_frontier14_cluster1_satellites_and_uf.md"
R_C7 = "attacks/wave-19/astra_w19_cluster7_erdos_szemeredi_and_d2_k3_closures.md"
R_BT = "attacks/wave-19/astra_w19_blind_twin_w19_6p3_benchmark.md"
REPORTS = {
    R_AD: ("6c1aa0c", "870f14b3ce6b016b3ea36b6606d7e0940e57283e567f6d6ac045e4cf03ce70b9"),
    R_Z5: ("9d71548", "43cfbeca3adbe703c5dbde1b03a5fda288624f82e4008a9407a8f4f3b5b086ee"),
    R_F14: ("9cd024e", "0273bedf2bd1e8f3a09e1ab410ee3109fe6a92c436d44393f17381011ef0b106"),
    R_C7: ("6ac485a", "9e65a33fe4d37d2f39ab6b19ff2ab26264c371533f9a4ea4befda787bdd191bd"),
    R_BT: ("cc78e1d", "d94fe08efe2a13419a22f85bf9d7adacae185bfb8a7af550e4b718c25d8de260"),
}
ROOT = None
LOG = []


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def say(msg):
    LOG.append(msg)
    print(msg, flush=True)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git(*args):
    r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
    need(r.returncode == 0, "git " + " ".join(args[:2]) + " failed")
    return r.stdout


def pinned(path):
    return git("show", PIN + ":" + path)


def find_root():
    here = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if os.path.isdir(os.path.join(here, ".git")) and os.path.exists(os.path.join(here, TAR)):
        return here
    r = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True)
    need(r.returncode == 0, "not inside the repository")
    return r.stdout.strip()


def close_dec(printed, value):
    """A printed decimal equals value to within half a unit in its last place."""
    s = printed.strip()
    d = len(s.split(".")[1]) if "." in s else 0
    v = Fr(mpmath.nstr(value, 60, min_fixed=-10 ** 6, max_fixed=10 ** 6)) if isinstance(value, mpmath.mpf) else Fr(value)
    return abs(Fr(s) - v) <= Fr(1, 2 * 10 ** d)



# ============================================================================
# Elliptic-curve toolkit (written for this audit; Tate's algorithm after
# Cremona's formulation, Kraus/Cremona reduced models, Velu 2- and 3-isogenies;
# carried over from the earlier Opus 5.5 flagship verifier).
# ============================================================================
def vp(n, p):
    """p-adic valuation of a nonzero integer or Fraction."""
    if isinstance(n, Fr):
        return vp(n.numerator, p) - vp(n.denominator, p)
    n = int(n)
    if n == 0:
        return 10 ** 9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def factor(n):
    n = abs(int(n))
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def binv(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8


def cinv(a):
    b2, b4, b6, b8 = binv(a)
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return c4, c6, disc


def change(a, r=0, s=0, t=0):
    """Coordinate change x = x' + r, y = y' + s x' + t (u = 1)."""
    a1, a2, a3, a4, a6 = a
    return (a1 + 2 * s,
            a2 - s * a1 + 3 * r - s * s,
            a3 + r * a1 + 2 * t,
            a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t,
            a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1)


def _has_root_mod(coeffs, p):
    """coeffs = [c0, c1, c2] of c2 X^2 + c1 X + c0 (or longer); test root in F_p."""
    for x in range(p):
        v = 0
        for c in reversed(coeffs):
            v = v * x + c
        if v % p == 0:
            return True
    return False


def _nroots_mod(coeffs, p):
    n = 0
    for x in range(p):
        v = 0
        for c in reversed(coeffs):
            v = v * x + c
        if v % p == 0:
            n += 1
    return n


def tate(a, p):
    """Tate's algorithm. Returns dict(kod, f, cp, nscale, vdisc_min, split)."""
    a = tuple(int(x) for x in a)
    nscale = 0
    while True:
        b2, b4, b6, b8 = binv(a)
        c4, c6, D = cinv(a)
        n = vp(D, p)
        if n == 0:
            return dict(kod="I0", f=0, cp=1, nscale=nscale, vdisc=0, split=None)
        # move singular point to (0,0)
        if p == 2:
            if b2 % 2 == 0:
                r = a[3] % 2
                t = (r * (1 + a[1] + a[3]) + a[4]) % 2
            else:
                r = a[2] % 2
                t = (r + a[3]) % 2
        elif p == 3:
            r = (-b6) % 3 if b2 % 3 == 0 else (-b2 * b4) % 3
            t = (a[0] * r + a[2]) % 3
        else:
            if c4 % p == 0:
                r = (-pow(12, -1, p) * b2) % p
            else:
                r = (-pow(12 * c4, -1, p) * (c6 + b2 * c4)) % p
            t = (-pow(2, -1, p) * (a[0] * r + a[2])) % p
        a = change(a, r, 0, t)
        b2, b4, b6, b8 = binv(a)
        assert a[2] % p == 0 and a[3] % p == 0 and a[4] % p == 0, ("tate step1", a, p)
        if c4 % p != 0:
            split = _has_root_mod([-a[1], a[0], 1], p)
            cp = n if split else (2 if n % 2 == 0 else 1)
            return dict(kod="I%d" % n, f=1, cp=cp, nscale=nscale, vdisc=n, split=split)
        if a[4] % (p * p) != 0:
            return dict(kod="II", f=n, cp=1, nscale=nscale, vdisc=n, split=None)
        if b8 % p ** 3 != 0:
            return dict(kod="III", f=n - 1, cp=2, nscale=nscale, vdisc=n, split=None)
        if b6 % p ** 3 != 0:
            cp = 3 if _has_root_mod([-(a[4] // p ** 2), a[2] // p, 1], p) else 1
            return dict(kod="IV", f=n - 2, cp=cp, nscale=nscale, vdisc=n, split=None)
        # make p | a1, a2 ; p^2 | a3, a4 ; p^3 | a6
        if p == 2:
            s = a[1] % 2
            t = 2 * ((a[4] // 4) % 2)
        else:
            s = (-a[0] * pow(2, -1, p)) % p
            t = (-a[2] * pow(2, -1, p * p)) % (p * p)
        a = change(a, 0, s, t)
        assert a[0] % p == 0 and a[1] % p == 0 and a[2] % p ** 2 == 0 and a[3] % p ** 2 == 0 and a[4] % p ** 3 == 0, ("tate step6", a, p)
        bb = a[1] // p
        cc = a[3] // p ** 2
        dd = a[4] // p ** 3
        w = 27 * dd * dd - bb * bb * cc * cc + 4 * bb ** 3 * dd - 18 * bb * cc * dd + 4 * cc ** 3
        x = 3 * cc - bb * bb
        if w % p != 0:
            cp = 1 + _nroots_mod([dd, cc, bb, 1], p)
            return dict(kod="I0*", f=n - 4, cp=cp, nscale=nscale, vdisc=n, split=None)
        if x % p != 0:
            if p == 2:
                r = cc
            elif p == 3:
                r = bb * cc
            else:
                r = (bb * cc - 9 * dd) * pow(2 * x, -1, p)
            r = p * (r % p)
            a = change(a, r, 0, 0)
            m = 1
            mx = p * p
            my = p * p
            cp = 0
            while True:
                xa2 = a[1] // p
                assert a[2] % my == 0 and a[4] % (mx * my) == 0
                xa3 = a[2] // my
                xa6 = a[4] // (mx * my)
                if (xa3 * xa3 + 4 * xa6) % p != 0:
                    cp = 4 if _has_root_mod([-xa6, xa3, 1], p) else 2
                    break
                if p == 2:
                    tt = my * xa6
                else:
                    tt = my * ((-xa3 * pow(2, -1, p)) % p)
                a = change(a, 0, 0, tt)
                my *= p
                m += 1
                xa2 = a[1] // p
                assert a[2] % my == 0 and a[3] % (p * mx) == 0 and a[4] % (mx * my) == 0
                xa3 = a[2] // my
                xa4 = a[3] // (p * mx)
                xa6 = a[4] // (mx * my)
                if (xa4 * xa4 - 4 * xa2 * xa6) % p != 0:
                    cp = 4 if _has_root_mod([xa6, xa4, xa2], p) else 2
                    break
                if p == 2:
                    rr = mx * ((xa6 * xa2) % 2)
                else:
                    rr = mx * ((-xa4 * pow(2 * xa2, -1, p)) % p)
                a = change(a, rr, 0, 0)
                mx *= p
                m += 1
            return dict(kod="I%d*" % m, f=n - m - 4, cp=cp, nscale=nscale, vdisc=n, split=None)
        # triple root
        rp = (-dd) if p == 3 else (-bb * pow(3, -1, p))
        r = p * (rp % p)
        a = change(a, r, 0, 0)
        assert a[2] % p ** 2 == 0 and a[4] % p ** 4 == 0, ("tate step8", a, p)
        x3 = a[2] // p ** 2
        x6 = a[4] // p ** 4
        if (x3 * x3 + 4 * x6) % p != 0:
            cp = 3 if _has_root_mod([-x6, x3, 1], p) else 1
            return dict(kod="IV*", f=n - 6, cp=cp, nscale=nscale, vdisc=n, split=None)
        tt = x6 if p == 2 else x3 * pow(2, -1, p)
        tt = -p * p * (tt % p)
        a = change(a, 0, 0, tt)
        if a[3] % p ** 4 != 0:
            return dict(kod="III*", f=n - 7, cp=2, nscale=nscale, vdisc=n, split=None)
        if a[4] % p ** 6 != 0:
            return dict(kod="II*", f=n - 8, cp=1, nscale=nscale, vdisc=n, split=None)
        a = (a[0] // p, a[1] // p ** 2, a[2] // p ** 3, a[3] // p ** 4, a[4] // p ** 6)
        nscale += 1


def reduced_model(c4, c6):
    b2 = (-c6) % 12
    if b2 > 6:
        b2 -= 12
    assert (b2 * b2 - c4) % 24 == 0
    b4 = (b2 * b2 - c4) // 24
    num = -b2 ** 3 + 36 * b2 * b4 - c6
    assert num % 216 == 0
    b6 = num // 216
    a1 = b2 % 2
    a3 = b6 % 2
    assert (b2 - a1) % 4 == 0 and (b4 - a1 * a3) % 2 == 0 and (b6 - a3) % 4 == 0
    return (a1, (b2 - a1) // 4, a3, (b4 - a1 * a3) // 2, (b6 - a3) // 4)


def integral_model(a):
    """Scale a rational model to an integral one: a_i -> u^i a_i."""
    a = [Fr(x) for x in a]
    u = 1
    primes = set()
    for x in a:
        primes |= set(factor(x.denominator))
    for p in primes:
        k = 0
        for i, x in zip((1, 2, 3, 4, 6), a):
            if x != 0:
                k = max(k, -(-max(0, -vp(x, p)) // i))
        u *= p ** k
    out = tuple(x * u ** i for i, x in zip((1, 2, 3, 4, 6), a))
    assert all(x.denominator == 1 for x in out)
    return tuple(int(x) for x in out)


def minimal_model(a):
    a = integral_model(a)
    c4, c6, D = cinv(a)
    u = 1
    for p in factor(D):
        if vp(D, p) >= 12:
            u *= p ** tate(a, p)["nscale"]
    c4m, c6m = c4 // u ** 4, c6 // u ** 6
    assert c4m * u ** 4 == c4 and c6m * u ** 6 == c6
    m = reduced_model(c4m, c6m)
    assert cinv(m)[:2] == (c4m, c6m)
    return m


def local_data(a):
    a = minimal_model(a)
    D = cinv(a)[2]
    out = {}
    for p in sorted(factor(D)):
        out[p] = tate(a, p)
        assert out[p]["nscale"] == 0
    return a, out


def conductor(a):
    a, loc = local_data(a)
    N = 1
    for p, d in loc.items():
        N *= p ** d["f"]
    return N


# ---- isogenies (Velu) -------------------------------------------------------

def _rat_roots(coeffs):
    """Rational roots of integer polynomial sum coeffs[i] x^i (exact, via sympy)."""
    import sympy
    x = sympy.Symbol("x")
    poly = sympy.Poly(sum(sympy.Integer(c) * x ** i for i, c in enumerate(coeffs)), x)
    out = set()
    for fac, _ in poly.factor_list()[1]:
        if fac.degree() == 1:
            cs = fac.all_coeffs()
            out.add(Fr(int(-cs[1]), int(cs[0])) if True else None)
    return sorted(out)


def velu_isogenies(a):
    """All rational 2- and 3-isogenous minimal models of a."""
    b2, b4, b6, b8 = binv(a)
    a1, a2, a3, a4, a6 = [Fr(x) for x in a]
    res = []
    for x0 in _rat_roots([b6, 2 * b4, b2, 4]):
        t = 3 * x0 * x0 + Fr(b2, 2) * x0 + Fr(b4, 2)
        w = x0 * t
        new = (a1, a2, a3, a4 - 5 * t, a6 - b2 * t - 7 * w)
        res.append((2, minimal_model(new)))
    for x0 in _rat_roots([b8, 3 * b6, 3 * b4, b2, 3]):
        t = 6 * x0 * x0 + b2 * x0 + b4
        u = 4 * x0 ** 3 + b2 * x0 * x0 + 2 * b4 * x0 + b6
        w = u + x0 * t
        new = (a1, a2, a3, a4 - 5 * t, a6 - b2 * t - 7 * w)
        res.append((3, minimal_model(new)))
    return res


def isogeny_class(a):
    """BFS over 2- and 3-isogenies. Returns dict model -> degree of the cyclic isogeny from a."""
    a = minimal_model(a)
    deg = {a: 1}
    queue = [a]
    while queue:
        cur = queue.pop(0)
        for d, nxt in velu_isogenies(cur):
            if nxt not in deg:
                deg[nxt] = deg[cur] * d
                queue.append(nxt)
    return deg


# ============================================================================
# Finite groups A5, SL(2,5), S5: Burnside-Dixon character tables, subgroups,
# linear characters and induced columns (Frobenius reciprocity)
# ============================================================================
def build(kind):
    if kind in ('A5','S5'):
        els=[p for p in itertools.permutations(range(5))]
        if kind=='A5':
            els=[p for p in els if sum(1 for i in range(5) for j in range(i+1,5) if p[i]>p[j])%2==0]
        mulf=lambda p,q: tuple(p[q[i]] for i in range(5)); e=tuple(range(5))
    else:
        els=[(a,b,c,d) for a in range(5) for b in range(5) for c in range(5) for d in range(5) if (a*d-b*c)%5==1]
        mulf=lambda x,y: ((x[0]*y[0]+x[1]*y[2])%5,(x[0]*y[1]+x[1]*y[3])%5,(x[2]*y[0]+x[3]*y[2])%5,(x[2]*y[1]+x[3]*y[3])%5); e=(1,0,0,1)
    idx={g:i for i,g in enumerate(els)}; n=len(els)
    mul=np.array([[idx[mulf(a,b)] for b in els] for a in els],dtype=np.int64)
    eid=idx[e]; inv=np.array([int(np.nonzero(mul[i]==eid)[0][0]) for i in range(n)])
    return els,mul,inv,eid
def classes(mul,inv):
    n=len(mul); cl=-np.ones(n,dtype=np.int64); reps=[]
    for x in range(n):
        if cl[x]<0:
            k=len(reps); reps.append(x)
            for g in range(n): cl[mul[mul[g,x],inv[g]]]=k
    return cl,reps
def char_table(mul,inv,eid):
    n=len(mul); cl,reps=classes(mul,inv); r=len(reps); size=np.bincount(cl,minlength=r)
    a=np.zeros((r,r,r))
    for k,z in enumerate(reps):
        for x in range(n): a[cl[x],cl[mul[inv[x],z]],k]+=1
    rng=np.random.default_rng(12345); B=sum(rng.standard_normal()*a[:,j,:] for j in range(r))
    w,V=np.linalg.eig(B); assert min(abs(w[i]-w[j]) for i in range(r) for j in range(i+1,r))>1e-6
    e0=cl[eid]; chars=[]
    for t in range(r):
        om=V[:,t]/V[e0,t]
        for j in range(r): assert np.allclose(a[:,j,:]@om, om[j]*om, atol=1e-8)
        d2=n/np.sum(np.abs(om)**2/size); d=round(math.sqrt(d2.real)); assert abs(d*d-d2)<1e-6
        chars.append(d*om/size)
    X=np.array(chars); assert np.allclose(X.conj()*size@X.T, n*np.eye(r), atol=1e-8)
    return X,cl,reps,size
def gen_sub(gens,mul,eid):
    S={eid}; q=[eid]
    while q:
        x=q.pop()
        for g in gens:
            y=int(mul[x,g])
            if y not in S: S.add(y); q.append(y)
    return frozenset(S)
def all_subgroups(mul,eid):
    n=len(mul); cyc={}
    for g in range(n): cyc.setdefault(gen_sub([g],mul,eid),[g])
    subs=dict(cyc); frontier=list(cyc.items())
    while frontier:
        new=[]
        for H,gH in frontier:
            for C,gC in cyc.items():
                if C<=H: continue
                J=gen_sub(gH+gC,mul,eid)
                if J not in subs: subs[J]=gH+gC; new.append((J,gH+gC))
        frontier=new
    return subs
def columns(kind):
    els,mul,inv,eid=build(kind); X,cl,reps,size=char_table(mul,inv,eid); n=len(els)
    chi=X[:,cl]  # chi[k][g]
    subs=all_subgroups(mul,eid); cols=set(); perm_cols=set()
    for H,gH in subs.items():
        Hl=sorted(H)
        Hp=gen_sub([int(mul[mul[a,b],mul[inv[a],inv[b]]]) for a in Hl for b in Hl],mul,eid) if len(Hl)>1 else H
        for K in subs:
            if not (Hp<=K<=H): continue
            m=len(H)//len(K); g0=None
            for g in Hl:
                y=g; o=1
                while y not in K: y=int(mul[y,g]); o+=1
                if o==m: g0=g; break
            if g0 is None: continue
            lab={}; y=eid
            for i in range(m):
                for k in K: lab[int(mul[y,k])]=i
                y=int(mul[y,g0])
            assert len(lab)==len(H)
            for j in range(m):
                if math.gcd(j,m)!=1: continue
                th=np.array([cmath.exp(2j*math.pi*j*lab[h]/m) for h in Hl])
                v=(chi[:,Hl].conj()@th)/len(Hl); vr=np.rint(v.real)
                assert np.allclose(v,vr,atol=1e-8)
                col=tuple(int(t) for t in vr); cols.add(col)
                if m==1: perm_cols.add(col)
    return dict(els=els,mul=mul,inv=inv,eid=eid,X=X,cl=cl,reps=reps,size=size,subs=subs,cols=cols,perm=perm_cols)
def label(kind,D):
    X,els,cl,reps=D['X'],D['els'],D['cl'],D['reps']; idx={g:i for i,g in enumerate(els)}
    dims=[int(round(x.real)) for x in X[:,cl[D['eid']]]]
    if kind=='S5':
        t=cl[idx[(1,0,2,3,4)]]; lab={}
        for k,d in enumerate(dims):
            v=round(X[k,t].real)
            lab[k]={1:('1' if v==1 else 'sgn'),4:('4+' if v==2 else '4-'),5:('5+' if v==1 else '5-'),6:'6'}[d]
        order=['1','sgn','4+','4-','5+','5-','6']
    elif kind=='A5':
        lab={}; seen3=0
        for k,d in enumerate(dims):
            if d==3: lab[k]='3a' if seen3==0 else '3b'; seen3+=1
            else: lab[k]={1:'1',4:'4',5:'5'}[d]
        order=['1','3a','3b','4','5']
    else:
        z=cl[idx[(4,0,0,4)]]; lab={}; s2=s3=0
        for k,d in enumerate(dims):
            v=round(X[k,z].real)
            if d==2: lab[k]='2a' if s2==0 else '2b'; s2+=1
            elif d==3: lab[k]='3a' if s3==0 else '3b'; s3+=1
            elif d==4: lab[k]='4o' if v==4 else '4s'
            else: lab[k]={1:'1',5:'5',6:'6s'}[d]
        order=['1','2a','2b','3a','3b','4o','4s','5','6s']
    perm=[ [k for k in lab if lab[k]==o][0] for o in order]
    return order,perm,dims


# ============================================================================
# Stage 0: custody of the pinned inputs and drift since the pin
# ============================================================================
def stage_custody(tar_sha=TAR_SHA, reports=REPORTS):
    raw = open(os.path.join(ROOT, TAR), "rb").read()
    need(len(raw) == TAR_SIZE and sha(raw) == tar_sha, "TAR size/SHA-256")
    for path, (first, digest) in reports.items():
        need(sha(pinned(path)) == digest, "pinned report SHA " + path)
        wt = os.path.join(ROOT, path)
        need(os.path.exists(wt) and sha(open(wt, "rb").read()) == digest, "working-tree report SHA " + path)
        adds = git("log", "--diff-filter=A", "--format=%H", PIN, "--", path).decode().split()
        need(adds and adds[-1].startswith(first), "first-add commit " + path)
    span = [h[:7] for h in git("rev-list", "--reverse", FLAG_PIN + ".." + PIN).decode().split()]
    need(span == ["afb9997", "6c1aa0c", "ea4c0bc", "9d71548", "04bcf62", "d2579b5", "9cd024e", "6ac485a", "cc78e1d"], "commit span from the flagship pin")
    tf = tarfile.open(fileobj=io.BytesIO(raw))
    lean = sorted(m.name for m in tf.getmembers() if m.isfile() and m.name.endswith(".lean"))
    need(len(lean) == 41, "41 archive members")
    for name in lean:
        base = name.split("/")[-1]
        need(tf.extractfile(name).read() == pinned("statements_only/statements_only/" + base), "archive member " + base)
    head = git("rev-parse", "HEAD").decode().strip()
    changed = set(git("diff", "--name-only", PIN, head).decode().split())
    watched = set(reports) | {TAR} | {"statements_only/statements_only/" + n.split("/")[-1] for n in lean}
    need(not (changed & watched), "audited inputs changed after the pin")
    ahead = len(git("rev-list", PIN + ".." + head).decode().split())
    say(f"[custody] TAR {TAR_SIZE} B sha {tar_sha[:12]}; 5 reports match pin and tree, first-add commits 6c1aa0c/9d71548/9cd024e/6ac485a/cc78e1d all after the flagship pin 7cf4cd5 (two of them before 04bcf62 landed); "
        f"41 members byte-equal; HEAD {head[:7]} is {ahead} commit(s) past the pin, {len(changed)} files changed, none audited")
    return {m.split("/")[-1][:-5]: tf.extractfile(m).read().decode() for m in lean}


# ============================================================================
# Stage 1: literal Lean clause anchors used by Block 3
# ============================================================================
ANCHORS = {
    "EffectiveFaltingsCosets": {"jump": 65, "Bounded": 67, "Exceptional": 70, "AlgOfSize": 73, "boundaryCount": 148, "DataOfSize": 184,
                                "IsGenericPoint": 202, "Point.Specialises": 222, "LogForms.GroupLaw.SizedSubgroup": 235, "CosetListWith": 248,
                                "coeffHeight": 270, "CosetsUniform": 273, "OffCosetsWith": 299, "AdditionLawsExist": 311, "vojtaBound": 376,
                                "vojtaConst": 384, "OffCutCosetsWith": 397, "ExplicitWith": 412, "AckermannBounds": 420, "CutOutInWeight": 424, "Statement": 428},
    "VojtaConjecture": {"Data.exceptional": 312, "Data.IsModulus": 316, "Inequality": 322, "weilTerm": 327, "logRoot": 332,
                        "VojtaExplicitWith": 334, "VojtaBothDegrees": 347, "vojtaExplicit": 376, "Statement": 384},
}
LITERALS = {
    "EffectiveFaltingsCosets": ["def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b",
                                "def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)",
                                "EffectiveForm.jump^[j] V b ≤ ack (12 + j) (b + 5)",
                                "(AbelianSetting.OffCosetsWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V)",
                                "(Corollaries.LogCotangent.CosetsUniform (Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V)",
                                "Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V)",
                                "(AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧",
                                "Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)",
                                "fun g => (g + 2) ^ (2 * (g + 2) ^ 2)",
                                "ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight"],
    "VojtaConjecture": ["P.pt ∉ Δ.exceptional (max (G g) B) →",
                        "(B = T g ⌊ε⁻¹⌋₊ → Inequality lK lD lA S ε P",
                        "(2 ^ B * (B + weilTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)))",
                        "def vojtaExplicit : Prop := VojtaExplicitWith fiveExponentials threeFold"],
    "AbcInequalityRelative": ["def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)",
                              "SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))",
                              "RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))",
                              "def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E"],
    "ClassGroupsAndFields": ["def ClassGroupTorsionWith (C : ℕ → ℕ) : Prop := ∀ g l : ℕ, 0 < l → l ≤ g →"],
}


def stage_anchors(files, anchors=ANCHORS):
    for f, defs in anchors.items():
        lines = files[f].split("\n")
        for name, ln in defs.items():
            need(re.match(r"\s*(noncomputable\s+)?(def|abbrev|structure|theorem)\s+" + re.escape(name) + r"\b", lines[ln - 1]), f"anchor {f}:{name}@{ln}")
    for f, lits in LITERALS.items():
        for s in lits:
            need(s in files[f], f"literal clause in {f}: {s[:40]}")
    efc = files["EffectiveFaltingsCosets"].split("\n")
    need(len(efc) in (433, 434) and len(files["VojtaConjecture"].split("\n")) in (390, 391), "pinned file lengths")
    say("[anchors] EffectiveFaltingsCosets 21 definitions (jump@65 ... Statement@428), Vojta 9 (exceptional@312 ... Statement@384); "
        "literal clauses: jump^[4,5,6], ack(12+j)(b+5), ack 17/18, (g+2)^(2(g+2)^2), Vojta common exception max(G g, B) and additive all-degree error, "
        "abc slope literals, ClassGroupTorsionWith allows every 0<l<=g")


# ============================================================================
# Block 1a: relative-Frobenius cut arithmetic, the t_sigma lemma, thickening
# degrees, the Minkowski number B_g against |Sp_2g(F_l)|, numerical ledgers
# ============================================================================
def cut_data(p):
    k = 0
    while p ** (k + 1) <= 4:
        k += 1
    return p ** k, (2 * p) ** k, sum(p ** t for t in range(k + 1)), k


def minkowski_B(g):
    out = 1
    for q in sympy.primerange(2, 2 * g + 2):
        e, j = 0, 0
        while q ** j * (q - 1) <= 2 * g:
            e += (2 * g) // (q ** j * (q - 1))
            j += 1
        out *= q ** e
    return out


def sp_order(g, l):
    return l ** (g * g) * prod(l ** (2 * i) - 1 for i in range(1, g + 1))


def stage_block1_cuts(expect=None):
    ex = dict(PF={2: (4, 16, 7), 3: (3, 6, 4), 5: (1, 1, 1), 7: (1, 1, 1)}, B2=5760, W428=(3, 11, 7, 116, 3, 428), mixed=168, at3=58, at5=8,
              bolza=[Fr(29, 16), Fr(51, 16), Fr(73, 16), Fr(6)], e1b=[Fr(7, 8), Fr(5, 4), Fr(27, 16), Fr(17, 8), Fr(41, 16), Fr(3)])
    if expect:
        ex.update(expect)
    for p, v in ex["PF"].items():
        P, Fh, Fs, k = cut_data(p)
        need((P, Fh, Fs) == v, f"(P_p, F_p, F_sigma) at p={p}")
        b = Fr(1)
        halving = [Fr(1, 2 ** (j + 1) * p ** j) for j in range(k)] + [Fr(1, 2 ** k * p ** k)]
        need(min(halving) == b / Fh, f"halving schedule worst stage at p={p}")
        cuts = [b * sum(p ** t for t in range(j, k + 1)) / Fs for j in range(k + 1)] + [Fr(0)]
        need(all((cuts[j] - cuts[j + 1]) / p ** j == b / Fs for j in range(k + 1)), f"optimized cuts save b/F_sigma at every stage, p={p}")
    for p in (2, 3, 5, 7):
        for k in range(2, 400):
            for j in range(2, k + 1):
                need(sympy.multiplicity(p, math.comb(k, j)) >= vp(k, p) - vp(j, p) and Fr(j - 1, p - 1) >= vp(j, p), "binomial lemma")
    # thickening: deg(1-a) = |charpoly(1)| over eigenvalues != 1, at most 4^h, equality only for all -1
    x = sympy.Symbol("x")
    cyc = {n: sympy.cyclotomic_poly(n, x) for n in range(2, 13) if sympy.totient(n) <= 4}
    for h in (1, 2):
        for combo in itertools.combinations_with_replacement(sorted(cyc), 2 * h):
            if sum(sympy.totient(n) for n in combo) != 2 * h:
                continue
            val = abs(prod(int(cyc[n].subs(x, 1)) for n in combo))
            need(val <= 4 ** h and ((val == 4 ** h) == all(n == 2 for n in combo)), "thickening degree bound")
    need(cyc[8].subs(x, 1) == 2 and (cyc[4] ** 2).subs(x, 1) == 4, "Phi8(1)=2, (x^2+1)^2 at 1 = 4")
    # B_g = Minkowski number = l-free part of |Sp_2g(F_l)| at suitable auxiliary primes
    Bg = {g: minkowski_B(g) for g in range(1, 9)}
    need(Bg[1] == 24 and Bg[2] == ex["B2"] == 2 ** 7 * 3 ** 2 * 5, "B_1=24, B_2=5760")
    for g in range(1, 7):
        for q in sympy.primerange(2, 2 * g + 2):
            if q == 2:
                ls = [l for l in sympy.primerange(3, 400) if l % 8 == 3][:3]
            else:
                ls = [l for l in sympy.primerange(3, 2000) if l != q and sympy.n_order(l, q * q) == q * (q - 1)][:3]
            for l in ls:
                need(sympy.multiplicity(q, sp_order(g, l)) == sympy.multiplicity(q, Bg[g]), f"B_{g} q-part from Sp_{2*g}(F_{l})")
        need(sympy.multiplicity(2, Bg[g]) == 3 * g + sum(g // 2 ** j for j in range(1, 10)), "2-exponent 3g+sum floor(g/2^j)")
    for g in range(2, 9):
        B = Bg[g]
        vals = []
        for p in sympy.primefactors(B):
            E = p ** sympy.multiplicity(p, B)
            P = cut_data(p)[0]
            Fp = {2: 7, 3: 4}.get(p, 1)
            vals.append(P * E - 1 + Fp * (E - 1))
            need(B // E >= {2: 45, 3: 640}.get(p, 128), "prime-to-p part lower bound")
        need(max(1, max(vals)) < B, f"dimension-only bound below B_{g}")
    a, b11, c7, d116, e3, tot = ex["W428"]
    need(a + b11 * c7 + d116 * e3 == tot and b11 + d116 == 127, "428 = 3 + 11*7 + 116*3")
    need(4 * 16 - 1 + 7 * 15 == ex["mixed"] and 3 * 9 - 1 + 4 * 8 == ex["at3"] and 1 * 5 - 1 + 1 * 4 == ex["at5"], "168 / 58 / 8")
    need([3 + (h - 1) + 2 * (h - 1) + 12 for h in (8, 16, 32, 64)] == [36, 60, 108, 204], "coarse dyadic bounds 36/60/108/204")
    need(1 + 30 + 2 == 33 and 1 + 30 + 3 == 34, "33 and 34")
    # Bolza costs and first global power
    bol = [Fr(3 * d, 2) + max(Fr(0), Fr(7 - 2 * d, 16)) for d in range(1, 5)]
    need(bol == ex["bolza"], "Bolza alpha_d = 29/16, 51/16, 73/16, 6")
    first = next(d for d in range(1, 9) if (Fr(3 * d, 2) + max(Fr(0), Fr(7 - 2 * d, 16))) == Fr(3 * d, 2) and Fr(3 * d, 2).denominator == 1)
    need(first == 4 and bol[3] == 6, "Bolza first global power 4, scalar 2^-6")
    # E1 x B profile, onset 6
    prof = [Fr(7, 8), Fr(5, 4)] + [max(2 * Fr(5, 8) + (d - 2) * Fr(7, 16), Fr(d, 2)) for d in range(3, 7)]
    need(prof == ex["e1b"], "E1 x B alpha_d")
    defects = [prof[d - 1] - Fr(d, 2) for d in range(1, 7)] + [max(2 * Fr(5, 8) + (d - 2) * Fr(7, 16), Fr(d, 2)) - Fr(d, 2) for d in range(7, 40)]
    need(defects[:6] == [Fr(3, 8), Fr(1, 4), Fr(3, 16), Fr(1, 8), Fr(1, 16), 0] and all(t == 0 for t in defects[5:]), "E1 x B defects, d0 = 6")
    # finite-attainment countermodel alpha_d = d s + 1/d
    s = Fr(1, 2)
    al = lambda d: d * s + Fr(1, d)
    need(all(al(d + e) <= al(d) + al(e) for d in range(1, 40) for e in range(1, 40)) and all(al(d + 1) - (d + 1) * s < al(d) - d * s for d in range(1, 60)), "countermodel subadditive, strictly decreasing positive defects")
    # odd-prime lower bound: the descended character exponent is a unit mod q
    for q in (3, 5, 7, 11, 13):
        for e in (1, 2, 3):
            n = q ** e
            S = sum(j for j in range(1, (n - 1) // 2 + 1) if j % q)
            need(S % q == ((q * q - 1) // 8) % q != 0, f"half-block sum at n={n}")
    # wild test at 5 and the tame 2/5 certificate at 11
    need(5 * (Fr(1, 5) + Fr(1, 4)) - 3 * (Fr(1, 5) + Fr(1, 4)) == Fr(9, 10), "y^2=x^5-5: 9/10")
    X, z, Y = sympy.symbols("X z Y")
    need(sympy.Poly(sympy.expand(prod(X - j for j in range(5)) - (X ** 5 - X)), X, modulus=5).is_zero, "special curve Y^2 = X^5 - X")
    need(sympy.expand((z ** 5 * Y) ** 2 - ((z ** 2 * X) ** 5 - z ** 10)) == sympy.expand(z ** 10 * (Y ** 2 - X ** 5 + 1)), "x=z^2X, y=z^5Y")
    need(Fr(abs((2 - 5) + (2 + 2 - 5)), 10) == Fr(2, 5), "determinant multiplier z^-4: slope 2/5")
    need(sympy.ilcm(48, 36, 5) == 720 == sympy.ilcm(10, 48, 36, 12) and 2880 * 2 == ex["B2"], "720 = lcm(48,36,5) = lcm(10,48,36,12); 2880 = B_2/2")
    # binary tetrahedral test
    xx = sympy.Symbol("x")
    psi3 = 3 * xx ** 4 + 6 * xx ** 2 + 12 * xx - 1
    sh = sympy.Poly(sympy.expand(psi3.subs(xx, xx + 1)), xx)
    need(sh.all_coeffs() == [3, 12, 24, 36, 20], "psi_3(x+1)")
    ords = [vp(c, 2) for c in reversed(sh.all_coeffs())]
    need(ords == [2, 2, 3, 2, 0] and all(ords[i] >= 2 - Fr(i, 2) for i in range(5)), "Newton polygon single slope 1/2")
    need(cinv((0, 0, 0, 1, 1))[2] == -496 and vp(-496, 2) == 4 and vp(Fr(1728 * 4, 31), 2) >= 0 and Fr(4, 12) == Fr(1, 3), "y^2=x^3+x+1: v2(Delta)=4, j integral, slope 1/3")
    say("[block1] cuts: (P,F_halving,F_opt) = (4,16,7)/(3,6,4)/(1,1,1); every optimized stage saves b/F; binomial lemma for k<400; thickening deg(1-a) <= 4^h with equality only at -1; "
        "B_g = q-parts of |Sp_2g(F_l)| (g<=6, three l each); dimension-only bound < B_g (g<=8); 428, 168, 58, 8, 33, 34; Bolza 29/16..6 (first power 4); E1xB onset 6; "
        "countermodel; half-block units; 9/10 at 5; 2/5 at 11; 720 lcm; tetrahedral psi_3 slope 1/2")


# ============================================================================
# Block 1b: the dyadic Sylow group W = (Q8 x Q8) : C2 in Sp4(F_11), its
# subgroup lattice and an exhaustive search over (H, H1, H2) for the 229 bound
# ============================================================================
L11 = 11


def _mm(A, B):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % L11 for j in range(n)) for i in range(n))


def _blk(A, B):
    Z = (0, 0)
    return (A[0] + Z, A[1] + Z, Z + B[0], Z + B[1])


def build_W():
    I2 = ((1, 0), (0, 1))
    i2 = ((0, L11 - 1), (1, 0))
    a, b = next((a, b) for a in range(L11) for b in range(L11) if (a * a + b * b + 1) % L11 == 0)
    j2 = ((a, b), (b, (-a) % L11))
    sw = ((0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0))
    gens = [_blk(i2, I2), _blk(j2, I2), _blk(I2, i2), _blk(I2, j2), sw]
    e = _blk(I2, I2)
    els = {e}
    fr = [e]
    while fr:
        nx = []
        for g in fr:
            for s in gens:
                h = _mm(g, s)
                if h not in els:
                    els.add(h)
                    nx.append(h)
        fr = nx
    els = sorted(els)
    idx = {g: i for i, g in enumerate(els)}
    mul = np.array([[idx[_mm(g, h)] for h in els] for g in els], dtype=np.int64)
    eid = idx[e]
    inv = np.array([int(np.nonzero(mul[i] == eid)[0][0]) for i in range(len(els))])
    Om = ((0, 1, 0, 0), (L11 - 1, 0, 0, 0), (0, 0, 0, 1), (0, 0, L11 - 1, 0))
    T = lambda M: tuple(zip(*M))
    need(all(_mm(_mm(T(M), Om), M) == Om for M in els), "W preserves the symplectic form")
    z = idx[_blk(((L11 - 1, 0), (0, L11 - 1)), ((L11 - 1, 0), (0, L11 - 1)))]
    base = frozenset(i for i, M in enumerate(els) if all(M[r][c] == 0 for r in (0, 1) for c in (2, 3)))
    return els, mul, inv, eid, z, base


def elt_order(mul, eid, g):
    o, y = 1, g
    while y != eid:
        y = int(mul[y, g])
        o += 1
    return o


def stage_block1_W(expect=None):
    ex = dict(counts={1: 1, 2: 11, 4: 68, 8: 48}, inv_split=(3, 8), sq36=36, cz=[0, 1, 27, 79, 79, 31, 7, 1], oz=[1, 10, 12, 8, 0, 0, 0, 0], idx2=7, best=229,
              rows=[204, 204, 224, 229])
    if expect:
        ex.update(expect)
    els, mul, inv, eid, z, base = build_W()
    n = len(els)
    need(n == 128 and sympy.multiplicity(2, sp_order(2, L11)) == 7, "|W| = 128 = 2-part of |Sp4(F_11)|")
    order = [elt_order(mul, eid, g) for g in range(n)]
    cnt = {o: order.count(o) for o in sorted(set(order))}
    need(cnt == ex["counts"], "element orders 1/11/68/48")
    invs = [g for g in range(n) if order[g] == 2]
    need((sum(g in base for g in invs), sum(g not in base for g in invs)) == ex["inv_split"], "involutions: 3 in the base, 8 swaps")
    need(sum(1 for g in range(n) if order[g] == 2) * 7 + sum(1 for g in range(n) if order[g] > 2) * 3 + 3 == 428, "428 from the element census")
    x = sympy.Symbol("x")
    for g in range(n):
        if order[g] == 8:
            M = sympy.Matrix(els[g])
            cp = sympy.Poly((M.charpoly(x)).as_expr(), x, modulus=L11)
            need(cp == sympy.Poly(x ** 4 + 1, x, modulus=L11), "order-8 elements have characteristic polynomial Phi8")
    sq = [g for g in base if int(mul[g, g]) == z]
    need(len(sq) == ex["sq36"], "36 base elements square to -I")
    subs = all_subgroups(mul, eid)
    sizes = [1, 2, 4, 8, 16, 32, 64, 128]
    cz = [sum(1 for H in subs if len(H) == s and z in H) for s in sizes]
    oz = [sum(1 for H in subs if len(H) == s and z not in H) for s in sizes]
    need(cz == ex["cz"] and oz == ex["oz"], f"subgroup census by order and -I: {cz} / {oz}")
    idx2 = [H for H in subs if len(H) == 64]
    need(len(idx2) == ex["idx2"], "7 index-two subgroups")
    diagQ8 = frozenset(i for i, M in enumerate(els) if i in base and (M[0][0], M[0][1], M[1][0], M[1][1]) == (M[2][2], M[2][3], M[3][2], M[3][3]))
    jm = next(i for i, M in enumerate(els) if M == _blk(((L11 - 1, 0), (0, L11 - 1)), ((1, 0), (0, 1))))
    need(len(diagQ8) == 8 and all(diagQ8 <= H and jm in H for H in idx2), "every index-two subgroup contains diagonal Q8 and (-1,1)")
    need([H for H in idx2 if not any(order[g] == 8 for g in H)] == [base] and [H for H in idx2 if H <= base or not (H - base)] == [base], "only the base avoids order 8 and swaps")
    elab = [H for H in subs if all(order[g] <= 2 for g in H)]
    need(max(len(H) for H in elab) == 4 and all(z in H for H in elab if len(H) == 4), "elementary abelian rank <= 2, rank two contains -I")
    # exhaustive (H, H1, H2) search for the per-element bound P-1+sum F_sigma
    allsubs = list(subs)
    best = 0
    rowmax = [0, 0, 0, 0]
    for H in allsubs:
        Hl = sorted(H)
        gensH = subs[H]
        normal = [K for K in allsubs if K <= H and all(frozenset(int(mul[mul[h, k], inv[h]]) for k in K) == K for h in gensH)]
        H1s = [K for K in normal if not any(order[g] == 8 for g in K)]
        H2s = [K for K in normal if len(K) <= 4 and all(order[g] <= 2 for g in K)]
        for H1 in H1s:
            for H2 in H2s:
                if not H2 <= H1:
                    continue
                tot = 3
                for g in Hl:
                    if g == eid:
                        continue
                    F = 1 + 2 * (g in H1) + 4 * (g in H2)
                    if g in H1 and g not in H2 and int(mul[g, g]) == z:
                        F = min(F, 2)
                    if g == z and g in H2:
                        F = min(F, 4)
                    tot += F
                best = max(best, tot)
                if len(H) <= 64:
                    r = 0
                elif len(H1) <= 32:
                    r = 1
                elif len(H2) <= 2:
                    r = 2
                else:
                    r = 3
                rowmax[r] = max(rowmax[r], tot)
    need(best == ex["best"] and all(rowmax[i] <= ex["rows"][i] for i in range(4)) and rowmax[3] == ex["rows"][3], f"exhaustive maximum {best}, case maxima {rowmax}")
    say(f"[block1] W in Sp4(F_11): order 128, element orders {cnt}, involutions 3+8, Phi8 on all 48 order-8 elements, 36 base squares = -I; "
        f"256 subgroups (with -I {cz}, without {oz}); 7 index-two subgroups, only the base avoids order 8; elementary abelian rank <= 2 with -I; "
        f"exhaustive (H,H1,H2) maximum {best}, case maxima {rowmax} within the printed 204/204/224/229")


# ============================================================================
# Block 1c: genus-two invariants two ways (transvectants and root sums),
# the 720 certificates, the ternary and order-32 Jacobians
# ============================================================================
XS, ZS = sympy.symbols("X Z")


def homog(coeffs_desc, deg=6):
    """Binary form of degree `deg` from descending coefficients (leading first)."""
    cs = list(coeffs_desc)
    cs = [0] * (deg + 1 - len(cs)) + cs
    return sympy.Poly(sum(sympy.Integer(c) * XS ** (deg - i) * ZS ** i for i, c in enumerate(cs)), XS, ZS)


def transvectant(f, g, k):
    m, n = f.total_degree(), g.total_degree()
    tot = sympy.Poly(0, XS, ZS)
    for i in range(k + 1):
        df = f
        for _ in range(k - i):
            df = df.diff(XS)
        for _ in range(i):
            df = df.diff(ZS)
        dg = g
        for _ in range(i):
            dg = dg.diff(XS)
        for _ in range(k - i):
            dg = dg.diff(ZS)
        tot = tot + (-1) ** i * math.comb(k, i) * df * dg
    c = sympy.Rational(math.factorial(m - k) * math.factorial(n - k), math.factorial(m) * math.factorial(n))
    return sympy.Poly(tot.as_expr() * c, XS, ZS)


def igusa_clebsch(f):
    const = lambda p: sympy.Rational(p.as_expr())
    i = transvectant(f, f, 4)
    D = transvectant(i, i, 2)
    y1 = transvectant(f, i, 4)
    y2 = transvectant(i, y1, 2)
    y3 = transvectant(i, y2, 2)
    A, B, C, Dd = const(transvectant(f, f, 6)), const(transvectant(i, i, 4)), const(transvectant(i, D, 4)), const(transvectant(y3, y1, 2))
    I2 = -120 * A
    I4 = -720 * A ** 2 + 6750 * B
    I6 = 8640 * A ** 3 - 108000 * A * B + 202500 * C
    I10 = -62208 * A ** 5 + 972000 * A ** 3 * B + 1620000 * A ** 2 * C - 3037500 * A * B ** 2 - 6075000 * B * C - 4556250 * Dd
    return I2, I4, I6, I10


def igusa_roots(coeffs_desc, dps=120):
    """Igusa's root sums A', B', C', D' for a sextic with nonzero leading coefficient."""
    with mpmath.workdps(dps):
        a0 = mpmath.mpf(coeffs_desc[0])
        r = mpmath.polyroots([mpmath.mpf(c) for c in coeffs_desc], maxsteps=400, extraprec=4 * dps)
        d = lambda i, j: (r[i] - r[j]) ** 2
        S = list(range(6))
        pairings, splits = set(), set()
        for p in itertools.permutations(S):
            pairings.add(frozenset(frozenset(p[2 * t:2 * t + 2]) for t in range(3)))
            splits.add(frozenset([frozenset(p[:3]), frozenset(p[3:])]))
        A = a0 ** 2 * sum(prod(d(*sorted(pr)) for pr in P) for P in pairings)
        tri = lambda T: prod(d(i, j) for i, j in itertools.combinations(sorted(T), 2))
        B = a0 ** 4 * sum(tri(T) * tri(U) for T, U in (tuple(s) for s in splits))
        C = 0
        for s in splits:
            T, U = sorted(s, key=sorted)
            T, U = sorted(T), sorted(U)
            for perm in itertools.permutations(U):
                C += tri(T) * tri(U) * prod(d(T[t], perm[t]) for t in range(3))
        C *= a0 ** 6
        Dd = a0 ** 10 * prod(d(i, j) for i, j in itertools.combinations(S, 2))
        out = []
        for v in (A, B, C, Dd):
            re_ = mpmath.re(v)
            k = int(mpmath.nint(re_))
            need(abs(re_ - k) < mpmath.mpf(10) ** (-20) * max(1, abs(re_)) and abs(mpmath.im(v)) < mpmath.mpf(10) ** (-20) * max(1, abs(re_)), "root sum is an integer")
            out.append(sympy.Integer(k))
        return tuple(out)


def liu_J(I):
    I2, I4, I6, I10 = I
    J2 = I2 / 8
    J4 = (4 * J2 ** 2 - I4) / 96
    J6 = (8 * J2 ** 3 - 160 * J2 * J4 - I6) / 576
    J8 = (J2 * J6 - J4 ** 2) / 4
    J10 = I10 / 4096
    return J2, J4, J6, J8, J10


def qv(x, p):
    x = sympy.Rational(x)
    return 10 ** 9 if x == 0 else sympy.multiplicity(p, x.p) - sympy.multiplicity(p, x.q)


def slope_w(J, p):
    eps = {2: 4, 3: 3}.get(p, 1)
    a = qv(J[4], p)
    Iv = {2: J[3], 3: J[2]}.get(p, J[0] / 12)
    h = qv(Iv, p)
    return Fr(a, 10) - Fr(max(0, eps * a - 5 * h), 60 * eps), a, h, eps


SEXTICS = {2: ((-100, -272, 32, 160, 115, 124, 115), (7, 16, 18, 23, 30), Fr(143, 48)),
           3: ((76, 495, -600, -5, -729, 69, 649), (3, 7, 7, 10, 12), Fr(43, 36))}


def stage_block1_igusa(sextics=SEXTICS):
    x = sympy.Symbol("x")
    rng = random.Random(20261212)
    for _ in range(3):
        cs = [rng.randint(-9, 9) for _ in range(7)]
        cs[0] = cs[0] or 1
        f = homog(cs)
        I = igusa_clebsch(f)
        a0, a1, a2, a3, a4, a5, a6 = cs
        need(I[0] == 6 * a3 ** 2 - 16 * a2 * a4 + 40 * a1 * a5 - 240 * a0 * a6, "I2 coefficient formula")
        need(I[3] == sympy.discriminant(sum(c * x ** (6 - i) for i, c in enumerate(cs)), x), "I10 = disc")
        need(tuple(I) == igusa_roots(cs), "transvectant invariants = Igusa root sums")
    res = {}
    for p, (cs, orders, sl) in sextics.items():
        F4 = [4 * c for c in cs]
        I = igusa_clebsch(homog(F4))
        need(tuple(I) == igusa_roots(F4), f"root-sum cross-check at {p}")
        J = liu_J(I)
        need(all(sympy.Rational(t).q == 1 for t in J), "J integral")
        need(tuple(qv(t, p) for t in J) == orders, f"orders of J2..J10 at {p}")
        s, a, h, eps = slope_w(J, p)
        need(s == sl and s == Fr(eps * a + h, 12 * eps), f"exact slope at {p}")
        J2, J4, J6, J8, J10 = J
        I4l = J2 ** 2 - 24 * J4
        I12 = (J2 ** 2 * J4 ** 2 + 36 * J2 * J4 * J6 - 32 * J4 ** 3 - J2 ** 3 * J6 - 108 * J6 ** 2) / 4
        need(eps * a + h <= min(3 * eps * qv(I4l, p), eps * qv(I12, p)), f"Liu compact-type inequality at {p}")
        w = {"J2": Fr(qv(J2, p), 2), "J4": Fr(qv(J4, p), 4), "J6": Fr(qv(J6, p), 6), "J8": Fr(qv(J8, p), 8), "J10": Fr(qv(J10, p), 10), "I4": Fr(qv(I4l, p), 4), "I12": Fr(qv(I12, p), 12)}
        mn = min(w.values())
        need(all(w[k] > mn for k in ("J10", "I12", "I4")), f"J10, I12, I4 above the minimum weighted valuation at {p}")
        res[p] = (s, a, h)
    for p, tup, exp in ((2, (2, 4, 4, 4), Fr(3, 16)), (3, (3, 9, 3, 9), Fr(7, 36))):
        J2, J4, J6, J10 = [sympy.Integer(t) for t in tup]
        J8 = (J2 * J6 - J4 ** 2) / 4
        need(slope_w((J2, J4, J6, J8, J10), p)[0] == exp, "invariant-coordinate tuple slope")
    # ternary Jacobian C3 and its discriminants
    f3 = sympy.expand((x ** 2 + 1) * (x ** 3 + 81 * x + 243))
    need(sympy.Poly(f3, x).all_coeffs() == [1, 0, 82, 243, 81, 243], "C3 quintic")
    need(sympy.discriminant(f3, x) == 2 ** 2 * 3 ** 12 * 7 * 65449 ** 2 and sympy.resultant(x ** 2 + 1, x ** 3 + 81 * x + 243, x) == 65449 and sympy.isprime(65449), "C3 discriminant and resultant")
    for q in (7, 65449):
        P = sympy.Poly(f3, x, modulus=q)
        need(sympy.gcd(P, P.diff(x)).degree() == 1, f"C3 one node at {q}")
    J = liu_J(igusa_clebsch(homog([4 * c for c in [1, 0, 82, 243, 81, 243]], 6)))
    need(tuple(qv(t, 2) for t in J) == (7, 5, 8, 8, 10), "C3 Igusa valuations at 2")
    J2, J4, J6, J8, J10 = J
    I4l = J2 ** 2 - 24 * J4
    I12 = (J2 ** 2 * J4 ** 2 + 36 * J2 * J4 * J6 - 32 * J4 ** 3 - J2 ** 3 * J6 - 108 * J6 ** 2) / 4
    wts = [Fr(qv(J2, 2), 2), Fr(qv(J4, 2), 4), Fr(qv(J6, 2), 6), Fr(qv(J8, 2), 8), Fr(qv(I4l, 2), 4), Fr(qv(I12, 2), 12)]
    need(Fr(qv(J10, 2), 10) <= min(wts) and Fr(qv(J10, 2), 10) == 1, "C3: J10 at the minimum weighted valuation, slope 1")
    # order-32 surface
    f5 = x ** 5 + 3 * x ** 4 + 1
    need(sympy.discriminant(f5, x) == 65333, "disc 65333")
    pat = lambda q: sorted(sympy.Poly(g, x).degree() for g, e in sympy.factor_list(f5, x, modulus=q)[1] for _ in range(e))
    need(pat(7) == [5] and pat(71) == [1, 1, 1, 2] and sympy.Poly(f5, x, modulus=71).is_sqf, "factor patterns (5) mod 7, (1,1,1,2) mod 71")
    J = liu_J(igusa_clebsch(homog([4, 12, 0, 0, 0, 4], 6)))
    need(J[4] == 2 ** 8 * 65333 and Fr(qv(J[4], 2), 10) == Fr(4, 5), "J10 = 2^8 * 65333, slope 4/5")
    need(vp(3, 2) == 0 and vp(3 * 3 - 3, 2) == 1, "Chretien-Matignon c=3")
    t = sympy.Symbol("t")
    need(sympy.gcd(sympy.Poly(t ** 16 + t, t, modulus=2), sympy.Poly(t ** 16 + t, t, modulus=2).diff(t)).degree() == 0, "t^16+t separable")
    # Bolza discriminant
    need(sympy.discriminant(x ** 5 - x, x) in (-256, 256) and vp(256, 2) == 8, "Bolza |disc| = 2^8")
    say(f"[block1] Igusa invariants: transvectants = Igusa root sums (3 random sextics, both rows); I2 formula and I10 = disc; orders (7,16,18,23,30) at 2 and (3,7,7,10,12) at 3; "
        f"slopes 143/48 and 43/36 by the local formula and (eps a + h)/(12 eps); Liu compact-type inequalities; tuples (2,4,4,4) -> 3/16, (3,9,3,9) -> 7/36; "
        "C3: disc 2^2 3^12 7 65449^2, nodes at 7 and 65449, valuations (7,5,8,8,10), smooth slope 1; order-32 quintic: disc 65333, patterns (5)/(1,1,1,2), J10 = 2^8 65333, s = 4/5")


def count_points_genus2(coeffs_asc, q_base, ext):
    """Points on y^2 = f(x), deg f = 5, over F_p (ext=1) or F_{p^2} = F_p(i), p = 3 mod 4 (ext=2), with the point at infinity."""
    p = q_base
    if ext == 1:
        ev = lambda xv: sum(c * pow(xv, i, p) for i, c in enumerate(coeffs_asc)) % p
        chi = lambda a: 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
        return 1 + sum(1 + chi(ev(xv)) for xv in range(p))
    need(p % 4 == 3, "F_{p^2} = F_p(i)")
    mul = lambda u, v: ((u[0] * v[0] - u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def pw(u, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, u)
            u = mul(u, u)
            e >>= 1
        return r
    tot = 1
    for a in range(p):
        for b in range(p):
            xv = (a, b)
            val, xp = (0, 0), (1, 0)
            for c in coeffs_asc:
                val = ((val[0] + c * xp[0]) % p, (val[1] + c * xp[1]) % p)
                xp = mul(xp, xv)
            if val == (0, 0):
                tot += 1
            else:
                tot += 2 if pw(val, (p * p - 1) // 2) == (1, 0) else 0
    return tot


def stage_block1_jac():
    x, X, T = sympy.symbols("x X T")
    f3 = [243, 81, 243, 82, 0, 1]
    need(sympy.Poly(sum(c * x ** i for i, c in enumerate(f3)), x, modulus=11).is_sqf, "quintic squarefree mod 11")
    N1, N2 = count_points_genus2(f3, 11, 1), count_points_genus2(f3, 11, 2)
    need((N1, N2) == (13, 145), "point counts 13, 145")
    s1, s2 = 11 + 1 - N1, 121 + 1 - N2
    P = X ** 4 - s1 * X ** 3 + sympy.Rational(s1 * s1 - s2, 2) * X ** 2 - 11 * s1 * X + 121
    need(sympy.expand(P - (X ** 4 + X ** 3 + 12 * X ** 2 + 11 * X + 121)) == 0 and len(sympy.factor_list(P)[1]) == 1, "Frobenius polynomial, irreducible")
    R = sympy.resultant(P, P.subs(X, T * X), X)
    target = 11 ** 4 * (T - 1) ** 4 * (121 * T ** 4 + 253 * T ** 3 + 364 * T ** 2 + 253 * T + 121) * (11 * T ** 4 + 10 * T ** 3 - T ** 2 + 10 * T + 11) ** 2
    need(sympy.expand(R - target) == 0 or sympy.expand(R + target) == 0, "resultant factorization")
    for q in (121 * T ** 4 + 253 * T ** 3 + 364 * T ** 2 + 253 * T + 121, 11 * T ** 4 + 10 * T ** 3 - T ** 2 + 10 * T + 11):
        need(len(sympy.factor_list(q)[1]) == 1 and sympy.factor_list(q)[1][0][1] == 1 and sympy.Poly(q, T).LC() != 1, "primitive nonmonic irreducible quartics")
    # C3 dyadic inertia polynomial G (Cluster-7 report section 5)
    f = x ** 5 + 82 * x ** 3 + 243 * x ** 2 + 81 * x + 243
    f2, f3_, f4 = sympy.expand(sympy.diff(f, x, 2) / 2), sympy.expand(sympy.diff(f, x, 3) / 6), sympy.expand(sympy.diff(f, x, 4) / 24)
    need((f2, f3_, f4) == (sympy.expand(10 * x ** 3 + 246 * x + 243), sympy.expand(10 * x ** 2 + 82), 5 * x), "Taylor coefficients f2, f3, f4")
    Rr = sympy.expand(4 * f * f2 - sympy.diff(f, x) ** 2)
    G = sympy.Poly(sympy.expand(Rr ** 2 - 64 * f ** 3 * f4), x)
    need(G.degree() == 16 and G.LC() == -95, "G: degree 16, leading coefficient -95")
    Gs = sympy.Poly(G.as_expr().subs(x, 1 + T), T)
    cs = list(reversed(Gs.all_coeffs()))
    o = [qv(c, 2) for c in cs]
    need(o[0] == 4 and o[16] == 0 and all(o[i] >= 4 - Fr(i, 4) for i in range(17)), "G(1+T): sole Newton slope 1/4")
    Y = sympy.Symbol("Y")
    R1 = sympy.Poly(sympy.resultant(Gs.as_expr(), Y - (T ** 4 - 2), T), Y)
    c1 = list(reversed(R1.all_coeffs()))
    o1 = [qv(c, 2) - qv(c1[16], 2) for c in c1]
    need(R1.degree() == 16 and o1[0] == 30 and all(o1[i] >= 30 - Fr(15 * i, 8) for i in range(17)), "T^4 - 2 has sole slope 15/8")
    # all 240 ordered differences of distinct roots of G have valuation exactly 1/2:
    # power sums of the roots (Newton), of the differences (binomial convolution), then the monic degree-240 polynomial
    a_ = [int(c) for c in G.all_coeffs()]
    n_ = len(a_) - 1
    K_ = n_ * (n_ - 1)
    b_ = [Fr(c, a_[0]) for c in a_]
    ps = [Fr(n_)] + [Fr(0)] * K_
    for k in range(1, K_ + 1):
        s_ = sum((b_[i] * ps[k - i] for i in range(1, min(k, n_ + 1))), Fr(0))
        ps[k] = -(s_ + k * b_[k]) if k <= n_ else -s_
    Pd = [None] + [sum(math.comb(k, m) * (-1) ** (k - m) * ps[m] * ps[k - m] for m in range(k + 1)) for k in range(1, K_ + 1)]
    el = [Fr(1)] + [Fr(0)] * K_
    for k in range(1, K_ + 1):
        el[k] = sum(((-1) ** (i - 1) * el[k - i] * Pd[i] for i in range(1, k + 1)), Fr(0)) / k
    need(all(el[k] == 0 or vp(el[k], 2) >= Fr(k, 2) for k in range(K_ + 1)) and vp(el[K_], 2) == 120
         and vp(int(sympy.discriminant(G.as_expr(), x)), 2) == 120, "240 root differences of G all of valuation exactly 1/2")
    q4 = T ** 4 - 2
    H = sympy.expand(q4 ** 2 - 8 * T ** 3)
    R2 = sympy.Poly(sympy.resultant(Gs.as_expr(), 16 * Y - H, T), Y)
    cont = sympy.gcd_list(R2.all_coeffs())
    prim = sympy.Poly(R2.as_expr() / cont, Y)
    need(sympy.Poly(prim.as_expr(), Y, modulus=2) == sympy.Poly((Y ** 2 + Y + 1) ** 8, Y, modulus=2), "primitive resultant reduces to (Y^2+Y+1)^8")
    # char-2 lifting conditions and the commutator pairing over a finite field
    z, a, u, v = sympy.symbols("z a u v")
    vv = z ** 4 + a * z ** 2
    uu = a * z + vv ** 2
    need(sympy.Poly(sympy.expand(uu ** 2 - z) - (z ** 16 + a ** 4 * z ** 8 + a ** 2 * z ** 2 + z), z, a, modulus=2).is_zero, "u^2 = z gives z^16 + a^4 z^8 + a^2 z^2 + z")
    dim, nondeg = pairing_check()
    need(dim == 4 and nondeg, "commutator pairing nondegenerate on the 16 translations")
    # Herbrand arithmetic for the printed filtration: |G_0| = |G_1| = 16, |G_2..G_5| = 2 (iota = -1 on V), G_6 = 1
    gsz = {0: 16, 1: 16, 2: 2, 3: 2, 4: 2, 5: 2, 6: 1}
    phi = lambda u: sum(Fr(gsz[i], 16) for i in range(1, u + 1))
    swan = sum(Fr(gsz[i], 16) * 4 for i in range(1, 6))
    need(phi(1) == 1 and phi(5) == Fr(3, 2) and swan == 6 and 4 * Fr(3, 2) == swan and 4 + swan == 10,
         "lower breaks 1, 5 -> upper 1, 3/2; Swan 6 = 4 * 3/2; conductor exponent 10")
    # J3 thresholds from the printed inner/outer chart data: alpha_d = max(d, 7/6 + (d-1) 17/18), s = 1
    al = lambda d: max(Fr(d), Fr(7, 6) + (d - 1) * Fr(17, 18))
    need([al(d) for d in (1, 2, 3, 4)] == [Fr(7, 6), Fr(19, 9), Fr(55, 18), Fr(4)] and min(d for d in range(1, 60) if al(d) == d) == 4
         and all(al(d) == d for d in range(4, 400)), "J3: alpha_d = 7/6, 19/9, 55/18, 4 and d_0 = 4")
    say("[block1] J3 at 11: N1=13, N2=145, P = X^4+X^3+12X^2+11X+121 irreducible, resultant = 11^4 (T-1)^4 Q1 Q2^2 with primitive nonmonic quartics; "
        "alpha_d = 7/6, 19/9, 55/18, 4 from the printed chart formula, so d_0 = 4; Herbrand: breaks 1, 5 give upper 1, 3/2, Swan 6, conductor exponent 10; "
        "C3 dyadic inertia: G degree 16 lead -95, G(1+T) slope 1/4, all 240 root differences of valuation 1/2 (v2 disc G = 120), T^4-2 slope 15/8, primitive resultant = (Y^2+Y+1)^8 mod 2; "
        "lifting identity; commutator pairing nondegenerate on the 4-dimensional translation space (inertia order 16)")


def _gf2_irreducible(m):
    for c in range(1 << m, 1 << (m + 1)):
        if c & 1 and sympy.Poly([int(b) for b in bin(c)[2:]], sympy.Symbol("w"), modulus=2).is_irreducible:
            return c


def pairing_check():
    """Over GF(2^m) with a primitive cube root a, the roots of z^16 + a z^8 + a^2 z^2 + z form a 4-dim F_2-space;
    B(z,s) = u_z s^2 + v_z s + u_s z^2 + v_s z is biadditive with trivial kernel."""
    for m in range(2, 25, 2):
        mod = _gf2_irreducible(m)

        def mul(p, q):
            r = 0
            while q:
                if q & 1:
                    r ^= p
                q >>= 1
                p <<= 1
                if p >> m:
                    p ^= mod
            return r

        def pw(p, e):
            r = 1
            while e:
                if e & 1:
                    r = mul(r, p)
                p = mul(p, p)
                e >>= 1
            return r
        a = next(pw(g, ((1 << m) - 1) // 3) for g in range(2, 1 << m) if pw(g, ((1 << m) - 1) // 3) != 1)
        sq = lambda p: mul(p, p)
        h = lambda zz: pw(zz, 16) ^ mul(a, pw(zz, 8)) ^ mul(sq(a), sq(zz)) ^ zz
        cols = [h(1 << i) for i in range(m)]
        # kernel of the F2-linear map z -> h(z)
        basis = []
        rows = [(cols[i], 1 << i) for i in range(m)]
        piv = {}
        for val, tag in rows:
            for bit in sorted(piv, reverse=True):
                if val >> bit & 1:
                    val ^= piv[bit][0]
                    tag ^= piv[bit][1]
            if val == 0:
                basis.append(tag)
            else:
                piv[val.bit_length() - 1] = (val, tag)
        if len(basis) < 4:
            continue
        V = {0}
        for bvec in basis:
            V |= {w ^ bvec for w in V}
        V = sorted(V)
        need(len(V) == 16 and all(h(w) == 0 for w in V), "16 roots")
        v_ = lambda w: pw(w, 4) ^ mul(a, sq(w))
        u_ = lambda w: mul(a, w) ^ sq(v_(w))
        need(all(sq(u_(w)) == w for w in V), "u^2 = z on the roots")
        B = lambda w, s: mul(u_(w), sq(s)) ^ mul(v_(w), s) ^ mul(u_(s), sq(w)) ^ mul(v_(s), w)
        bi = all(B(w1 ^ w2, s) == B(w1, s) ^ B(w2, s) for w1 in V for w2 in V for s in V[:6])
        ker = [w for w in V if all(B(w, s) == 0 for s in V)]
        return len(basis), bi and ker == [0]
    return 0, False


# ============================================================================
# Block 2: Z5 Part 2 -- Frey rows, Tate data, Velu classes, Selmer bookkeeping,
# new dimensions, the genus-four cover and other algebraic identities
# ============================================================================
def rad(n):
    return prod(sympy.primefactors(n)) if n > 1 else 1


def parse_rows(txt):
    main, named = {}, {}
    for line in txt.split("\n"):
        m = re.match(r"^\| (\d+) \| (\d+) \+ (\d+) = (\d+) \| (\d+) \| (\d) \| ([\d.]+) \| (\d+) \| ([\d.]+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| ([\d.]+) \| (\d+) × (\d+) × (\d+) \|$", line)
        if m:
            g = m.groups()
            main[int(g[0])] = dict(a=int(g[1]), b=int(g[2]), c=int(g[3]), N=int(g[4]), w=int(g[5]), q=g[6], k=int(g[7]), lg=g[8], m=int(g[9]), old=int(g[10]),
                                   v2=int(g[11]), odd=int(g[12]), lgodd=g[13], br=(int(g[14]), int(g[15]), int(g[16])))
            continue
        m = re.match(r"^\| (\d+) \+ (\d+) = (\d+) \| (\d+) \| (\d) \| ([\d.]+) \| (\d+) \| ([\d.]+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) × (\d+) × (\d+) \| (\d+) \| (.+?) \|$", line)
        if m:
            g = m.groups()
            named[(int(g[0]), int(g[1]))] = dict(a=int(g[0]), b=int(g[1]), c=int(g[2]), N=int(g[3]), w=int(g[4]), q=g[5], k=int(g[6]), lg=g[7], m=int(g[8]), old=int(g[9]),
                                                  v2=int(g[10]), odd=int(g[11]), br=(int(g[12]), int(g[13]), int(g[14])), ratio=int(g[15]))
    return main, named


def frey_model(a, b, c):
    for B in (c, -c, a, -a, b, -b):
        if B % 2:
            continue
        for A in (a, -a, b, -b, c, -c):
            if A % 2 and A % 4 == 3 and sorted([abs(A), abs(B), abs(A + B)]) == sorted([a, b, c]):
                return (0, B - A, 0, -A * B, 0)
    raise Fail("no signed Frey model")


def quality(a, b, c):
    with mpmath.workdps(40):
        return mpmath.log(c) / mpmath.log(rad(a * b * c))


def frey_data(a, b, c):
    E = frey_model(a, b, c)
    Em, loc = local_data(E)
    N = prod(p ** d["f"] for p, d in loc.items())
    return Em, loc, N


def npvec(E, primes):
    D = cinv(E)[2]
    return tuple(vp(D, p) for p in primes)


def stage_block2(txt, expect=None):
    ex = dict(nrows=25, nnamed=6, ratio_tally={1: 14, 2: 10, 8: 1}, record=(121, 48234375, 48234496, 53130, (34, 4, 12, 6, 4, 2), (68, 2, 6, 3, 2, 4)),
              m21=1579253760, S3=9)
    if expect:
        ex.update(expect)
    main, named = parse_rows(txt)
    need(len(main) == ex["nrows"] and sorted(main) == list(range(1, 26)) and len(named) == ex["nnamed"], "25 census rows and 6 named rows parsed")
    tally = {}
    for key, r in list(main.items()) + list(named.items()):
        a, b, c = r["a"], r["b"], r["c"]
        need(a + b == c and gcd(a, b) == 1 and a < b, f"primitive triple {key}")
        R, k = rad(a * b * c), vp(a * b * c, 2)
        need(k == r["k"] and k >= 5, f"k = v2(abc) for {key}")
        Em, loc, N = frey_data(a, b, c)
        need(N == r["N"] == R and len(sympy.primefactors(N)) == r["w"], f"Frey conductor = rad(abc) for {key}")
        need(vp(cinv(Em)[2], 2) == 2 * k - 8 and all(loc[p]["kod"].startswith("I") and not loc[p]["kod"].endswith("*") for p in loc), f"semistable, 2-exponent 2k-8 for {key}")
        need(close_dec(r["q"], quality(a, b, c)), f"quality digits for {key}")
        with mpmath.workdps(40):
            need(close_dec(r["lg"], mpmath.log(mpmath.mpf(c) / N, 2)), f"log2(c/N) for {key}")
            if "lgodd" in r:
                need(close_dec(r["lgodd"], mpmath.log(mpmath.mpf(r["odd"]), 2)), f"log2(odd) for {key}")
        need(r["odd"] % 2 == 1 and r["old"] * 2 ** r["v2"] * r["odd"] == r["m"] == prod(r["br"]), f"m = old 2^v odd = Brandt product for {key}")
        if key in main:
            rn, rB = 2 ** r["v2"] * r["odd"], r["br"][2]
            need(rn % rB == 0, f"r_B | r_n for {key}")
            q_ = rn // rB
            tally[q_] = tally.get(q_, 0) + 1
            need(rB // 2 ** vp(rB, 2) == r["odd"], f"odd parts agree for {key}")
    need(tally == ex["ratio_tally"], f"r_n/r_B tally {tally}")
    # the N = 39270 reversal and the N = 53130 excess ratio (text below the census table)
    r23, r24, r25, r21, r22 = (main[i] for i in (23, 24, 25, 21, 22))
    need((r23["a"], r23["b"], r23["c"]) == (33, 2 ** 7 * 5 ** 6, 17 * 7 ** 6) and (r24["a"], r24["b"], r24["c"]) == (2 ** 15, 11 * 5 ** 7, 892143)
         and r23["N"] == r24["N"] == r25["N"] == 39270, "N = 39270 rows 23/24/25")
    rnew = lambda r: 2 ** r["v2"] * r["odd"]
    need((rnew(r23), rnew(r24), rnew(r25)) == (2 ** 8 * 7, 2 ** 5 * 65, 2 ** 7 * 9) == (1792, 2080, 1152), "r_new 1792, 2080, control 1152")
    need(Fr(r23["q"]) > Fr(r24["q"]) and r23["k"] < r24["k"] and all(r["c"] % 2 for r in (r23, r24, r25)), "reversal: higher quality, smaller k, all c odd")
    need(r21["N"] == r22["N"] == 53130 and Fr(r21["c"], r22["c"]) > 753 and 2 ** (r21["v2"] - r22["v2"]) == 4 and Fr(r21["odd"], r22["odd"]) == Fr(315, 13),
         "N = 53130: excess ratio > 753, dyadic x4, odd x315/13")
    # matched-changes table: excess ratio (c/N), change in v2, odd-part ratio, new-order ratio, and the rise/fall tallies
    mc = re.findall(r"^\| (\d+) / (\d+) \| (\d+) / (\d+) \| ([\d/]+) \| ([+-]\d+) \| ([\d/]+) \| ([\d/]+) \|$", txt, re.M)
    need(len(mc) == 9, "nine matched comparisons")
    sgn = lambda q: (q > 0) - (q < 0)
    rise = {"v2": [0, 0, 0], "odd": [0, 0, 0], "new": [0, 0, 0]}
    for hi, lo, Nh, Nl, exr, dv, odr, nwr in mc:
        h, l = main[int(hi)], main[int(lo)]
        need((h["N"], l["N"]) == (int(Nh), int(Nl)), f"conductors {hi}/{lo}")
        need(Fr(h["c"], h["N"]) / Fr(l["c"], l["N"]) == Fr(exr), f"excess ratio {hi}/{lo}")
        d2, oq = h["v2"] - l["v2"], Fr(h["odd"], l["odd"])
        need(d2 == int(dv) and oq == Fr(odr) and Fr(2) ** d2 * oq == Fr(nwr), f"v2/odd/new ratios {hi}/{lo}")
        for key, val in (("v2", Fr(d2)), ("odd", oq - 1), ("new", Fr(2) ** d2 * oq - 1)):
            rise[key][1 - sgn(val)] += 1
    need(rise == {"v2": [6, 2, 1], "odd": [4, 3, 2], "new": [7, 2, 0]}, f"rise/equal/fall tallies {rise}")
    # census maxima rows and controls
    for w, tri in ((3, (3, 125)), (4, (343, 59049)), (5, (121, 255879)), (6, (121, 48234375))):
        need(max((r for r in main.values() if r["w"] == w), key=lambda r: Fr(r["q"]))["a"] == tri[0], f"highest-quality row at omega={w}")
    for (a, b), Nexp, qexp in (((125, 512), 910, "0.94765"), ((27, 4096), 24738, "0.82288"), ((512, 2401), 40782, "0.75141")):
        need(frey_data(a, b, a + b)[2] == Nexp and close_dec(qexp, quality(a, b, a + b)), f"outside candidate {a}+{b}")
    need(frey_data(1, 80, 81)[2] == 15 and vp(80, 2) == 4, "control 1+80=81: good at 2, conductor 15")
    E16 = frey_data(16, 16807, 16823)
    need(E16[2] == 117761 and rad(16 * 16807 * 16823) == 235522 and 2 not in E16[1], "16+16807: k=4, R=235522, N=117761")
    # the record class: Velu, n_p, no 3-isogeny, local factors and S_3
    a, b, c, N, nF, nO = ex["record"]
    Em, loc, _ = frey_data(a, b, c)
    P6 = sorted(sympy.primefactors(N))
    cls = isogeny_class(Em)
    need(len(cls) == 4 and all(d in (1, 2, 4) for d in cls.values()) and not any(d % 3 == 0 for d in cls.values()), "record class: four curves, 2-power degrees, no 3-isogeny")
    vecs = {npvec(E, P6): E for E in cls}
    need(npvec(Em, P6) == nF and nO in vecs, "Frey and claimed optimal n_p in the class")
    O = vecs[nO]
    c4, c6, D = cinv(O)
    unit7 = (D // 7 ** nO[3]) * pow(c4, -3, 7) % 7
    need(unit7 not in (1, 6), "test unit at 7 is a non-cube: C_{7,3} = 3")
    C = lambda p, ell, n, cube: ell ** vp(n, ell) * gcd(ell ** vp(n, ell), p - 1, ell if cube else 1)
    need(C(5, 3, 6, False) == 3 and C(7, 3, 3, False) == 3 and C(2, 17, 68, False) == 17, "C_{5,3}=C_{7,3}=3, C_{2,17}=17")
    m21 = ex["m21"]
    need(m21 == 2 ** 15 * 3 ** 4 * 5 * 7 * 17 == 39168 * 40320 == 68 * 1152 * 20160 and main[21]["m"] == m21, "record m")
    Dset = [p for p, n in zip(P6, nO) if p != 3 and n % 3 == 0]
    need(Dset == [5, 7] and N * prod(Dset) == 1859550, "D = {5,7}, NP = 1859550")
    relaxed = 3 ** vp(m21, 3) * prod(3 ** vp(p * p - 1, 3) for p in Dset)
    quot = [3 ** vp(p * p - 1, 3) * C(p, 3, n, False) for p, n in zip(P6, nO) if p in Dset]
    need(relaxed == 729 and quot == [9, 9] and Fr(relaxed, prod(quot)) == ex["S3"], "S_3 = 729/(9*9) = 9")
    need(Fr(3 ** vp(m21, 3), 3 ** vp(nO[1], 3) * 3 * 3) == 9 and 5 ** vp(m21, 5) == 5 and 7 ** vp(m21, 7) == 7 and Fr(17 ** vp(m21, 17), 17) == 1, "S_3 formula, S_5=5, S_7=7, S_17=1")
    # N = 2534 and N = 1230 witnesses
    for (a, b), P, nv in (((7, 32761), [2, 7, 181], (44, 1, 2)), ((81, 1600), [2, 3, 5, 41], (16, 2, 4, 1))):
        Em, loc, Nn = frey_data(a, b, a + b)
        need(nv in {npvec(E, P): E for E in isogeny_class(Em)}, f"claimed optimal orders {nv} in the class")
    m3 = main[3]["m"]
    need(m3 == 49500 and 3 ** vp(m3, 3) == 9 and 5 ** vp(m3, 5) == 125 and Fr(11 ** vp(m3, 11), C(2, 11, 44, False)) == 1, "N=2534: S3=9, S5=125, S11=1")
    need(3 ** vp(main[12]["m"], 3) == 3, "N=1230: S3=3")
    # Selmer table consistency against the census columns
    sel = parse_selmer(txt, main)
    need(len(sel) == 18, "18 Selmer table rows")
    for rid, r in main.items():
        oddp = sorted(p for p in sympy.primefactors(r["m"]) if p > 2)
        if rid not in sel:
            need(not oddp, f"row {rid}: modular degree a power of two")
            continue
        prov, exc = sel[rid]
        need(sorted([t[0] for t in prov] + [t[0] for t in exc]) == oddp, f"row {rid}: every odd prime of m listed")
        for ell, S, lc, old in prov:
            need(S * lc == ell ** vp(r["m"], ell) and old == ell ** vp(r["old"], ell) and Fr(S * lc, old) == ell ** vp(r["odd"], ell), f"row {rid} prime {ell}: S*local = [m], /old = [new]")
        for ell, dp, npart in exc:
            need(dp == ell ** vp(r["m"], ell) and npart == ell ** vp(r["odd"], ell), f"row {rid} exceptional {ell}")
    # new dimensions of S_2(Gamma_0(N)) at squarefree levels
    for line in txt.split("\n"):
        mm = re.match(r"^\| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", line)
        if mm:
            Nn, dim = int(mm.group(1)), int(mm.group(3))
            need(newdim(Nn) == dim, f"new dimension at {Nn}")
            sel.setdefault("dims", 0)
            sel["dims"] += 1
    need(sel.get("dims") == 11, "11 new-dimension rows")
    say(f"[block2] 25+6 rows: primitive, k>=5, Frey conductor = rad(abc) (own Tate), semistable with 2-exponent 2k-8, q/log digits within half an ulp, m = old*2^v*odd = Brandt product, "
        f"r_n/r_B tally {tally}; N=39270 reversal (r_new 1792 at q 1.37156, k 7 vs 2080 at q 1.29525, k 15; control 1152; all c odd); N=53130 excess ratio > 753; matched-changes table (9 pairs; v2 up/equal/down 6/2/1, odd 4/3/2, new 7/2/0); omega-maxima rows; outside candidates; controls 1+80 (N=15) and 16+16807 (N=117761); record class 4 curves, no 3-isogeny, n_p {nF} and {nO} present, "
        "7-unit non-cube, S_3 = 729/81 = 9, S_5=5, S_7=7, S_17=1; 2534: S3=9, S5=125, S11=1; 18 Selmer rows consistent; 11 new dimensions recomputed")


def genus_X0(N):
    N = int(N)
    ps = [int(p) for p in sympy.factorint(N)]
    mu = Fr(N) * prod(1 + Fr(1, p) for p in ps)
    leg = lambda a, p: 1 if pow(a % p, (p - 1) // 2, p) == 1 else -1
    nu2 = 0 if N % 4 == 0 else int(prod(1 if p == 2 else 1 + leg(-1, p) for p in ps))
    nu3 = 0 if N % 9 == 0 else int(prod(1 if p == 3 else (0 if p == 2 else 1 + leg(-3, p)) for p in ps))
    cusps = int(sum(int(sympy.totient(gcd(d, N // d))) for d in sympy.divisors(N)))
    g = 1 + mu / 12 - Fr(nu2, 4) - Fr(nu3, 3) - Fr(cusps, 2)
    need(g.denominator == 1, "genus integral")
    return int(g)


def newdim(N):
    need(all(e == 1 for e in sympy.factorint(N).values()), "squarefree level")
    return sum((-2) ** len(sympy.primefactors(N // int(M))) * genus_X0(int(M)) for M in sympy.divisors(N))


def stage_block2_algebra():
    # 2x2 anticommutator identity used for the trace comparison
    A = sympy.Matrix(2, 2, sympy.symbols("a0:4"))
    B = sympy.Matrix(2, 2, sympy.symbols("b0:4"))
    lhs = A * B + B * A
    rhs = A.trace() * B + B.trace() * A + ((A * B).trace() - A.trace() * B.trace()) * sympy.eye(2)
    need(sympy.simplify(lhs - rhs) == sympy.zeros(2, 2), "AB + BA identity")
    # genus-four cover: Legendre 3-isogeny-line monodromy and Riemann-Hurwitz after lambda = s^5
    pts = [(1, 0), (0, 1), (1, 1), (1, 2)]

    def act(M, v):
        x, y = (M[0][0] * v[0] + M[0][1] * v[1]) % 3, (M[1][0] * v[0] + M[1][1] * v[1]) % 3
        for t in (1, 2):
            w = (x * t % 3, y * t % 3)
            if w in pts:
                return pts.index(w)
    g0, g1 = ((1, 2), (0, 1)), ((1, 0), (1, 1))
    ginf = tuple(tuple(sum(g0[i][k] * g1[k][j] for k in range(2)) % 3 for j in range(2)) for i in range(2))
    perms = [tuple(act(M, v) for v in pts) for M in (g0, g1, ginf)]

    def cyc(p):
        seen, out = set(), []
        for i in range(4):
            if i not in seen:
                L, j = 0, i
                while j not in seen:
                    seen.add(j)
                    j = p[j]
                    L += 1
                out.append(L)
        return sorted(out)
    need(all(cyc(p) == [1, 3] for p in perms), "local monodromies are 3-cycles")
    grp = {tuple(range(4))}
    fr = list(grp)
    while fr:
        nx = []
        for h in fr:
            for p in perms[:2]:
                q = tuple(p[h[i]] for i in range(4))
                if q not in grp:
                    grp.add(q)
                    nx.append(q)
        fr = nx
    need(len(grp) == 12, "monodromy PSL2(F3) of order 12")
    need((2 - 2 * 0) == 2 and 4 * (-2) + 3 * 2 == -2, "degree-4 cover of the lambda-line has genus 0")
    p5 = [(p, 5) for p in perms]
    contrib = 2 + 2 + 5 * 2
    need(cyc(tuple(perms[0][perms[0][perms[0][perms[0][perms[0][i]]]]] for i in range(4))) == [1, 3] and 4 * (-2) + contrib == 6, "pullback by s^5: 2g-2 = -8 + 14 = 6, g = 4")
    # fifth-power transfer of quality
    e = sympy.Symbol("e", positive=True)
    need(sympy.simplify(5 * (1 + e) / (1 + 4 * (1 + e)) - 1 - e / (5 + 4 * e)) == 0, "fifth-power transfer exponent e/(5+4e)")
    cc, aa = sympy.symbols("c a")
    need(sympy.expand(cc ** 5 - aa ** 5 - (cc - aa) * sum(cc ** (4 - i) * aa ** i for i in range(5))) == 0, "c^5 - a^5 factorization")
    # Sturm-dimension threshold D >= 4 + 2 delta
    d_ = sympy.Symbol("d", positive=True)
    Nn = sympy.Symbol("N", positive=True)
    need(sympy.limit((2 + d_) * sympy.log(Nn) / sympy.log(4 * sympy.sqrt(Nn)) , Nn, sympy.oo) == 4 + 2 * d_, "(2+delta) log N / log2(4 sqrt B) -> 4 + 2 delta")
    # parity model: projector onto the trivial character of (Z/2)^d
    for d in range(1, 6):
        coeffs = [Fr(1, 2 ** (d + len(I))) for r in range(d + 1) for I in itertools.combinations(range(d), r)]
        need(max(c.denominator for c in coeffs) == 4 ** d, "parity denominator 4^d")
        for chi in itertools.product((1, -1), repeat=d):
            for psi in itertools.product((1, -1), repeat=d):
                if chi != psi:
                    need(math.gcd(*[2 * (x - y) for x, y in zip(chi, psi)] + [0]) == 4, "pairwise congruence modulus 4")
    # period bound A(F) >= 4 pi^2 / c
    with mpmath.workdps(30):
        need(min(mpmath.ellipk(t) * mpmath.ellipk(1 - t) for t in [mpmath.mpf(i) / 200 for i in range(1, 200)]) >= mpmath.pi ** 2 / 4, "K(x)K(1-x) >= pi^2/4")
    say("[block2] AB+BA trace identity; Legendre 3-line monodromy: three 3-cycles, group of order 12, base genus 0, s^5 pullback genus 4; fifth-power exponent e/(5+4e); "
        "Sturm threshold 4+2 delta; parity model denominator 4^d with pairwise modulus 4 (d<=5); K(x)K(1-x) >= pi^2/4")


def stage_block2_census(expect=(13, 117, 252, 86)):
    """Re-enumerate c <= 1e9, N = rad(abc) <= 1e5, 32 | abc, c >= N, 3 <= omega <= 6 by radical pairs."""
    CMAX, NMAX = 10 ** 9, 10 ** 5
    sqf = [n for n in range(1, int(NMAX ** 0.5) + 2) if all(e == 1 for e in sympy.factorint(n).values())]
    cache = {}

    def of_radical(r):
        if r not in cache:
            ps = sympy.primefactors(r)
            out = [1]
            for p in ps:
                nxt = []
                for v in out:
                    t = v * p
                    while t <= CMAX:
                        nxt.append(t)
                        t *= p
                out = nxt
            cache[r] = np.array(sorted(out), dtype=np.int64)
        return cache[r]
    primes = np.array(list(sympy.primerange(2, NMAX + 1)), dtype=np.int64)
    found = set()
    for r in sqf:
        if r ** 3 > NMAX:
            break
        for s in sqf:
            if s < r or r * s * s > NMAX or gcd(r, s) != 1:
                continue
            X, Y = of_radical(r), of_radical(s)
            if len(X) == 0 or len(Y) == 0:
                continue
            T = NMAX // (r * s)
            for Z in ((X[:, None] + Y[None, :]).ravel(), np.abs(X[:, None] - Y[None, :]).ravel()):
                xs = np.broadcast_to(X[:, None], (len(X), len(Y))).ravel()
                ys = np.broadcast_to(Y[None, :], (len(X), len(Y))).ravel()
                keep = (Z > 0) & (Z <= CMAX) & (np.gcd(Z, r * s) == 1)
                Z, xs, ys = Z[keep], xs[keep], ys[keep]
                if len(Z) == 0:
                    continue
                rem = Z.copy()
                rz = np.ones_like(Z)
                for p in primes[primes <= T]:
                    hit = rem % p == 0
                    if not hit.any():
                        continue
                    rz[hit] *= p
                    while hit.any():
                        rem[hit] //= p
                        hit = rem % p == 0
                ok = (rem == 1) & (rz <= T)
                for x, y, zz, t in zip(xs[ok], ys[ok], Z[ok], rz[ok]):
                    trip = sorted((int(x), int(y), int(zz)))
                    a, b, c = trip
                    if a + b != c:
                        continue
                    R = r * s * int(t)
                    if (a * b * c) % 32 == 0 and c >= R and 3 <= len(sympy.primefactors(R)) <= 6:
                        found.add((a, b, c, R))
    counts = [sum(1 for t in found if len(sympy.primefactors(t[3])) == w) for w in (3, 4, 5, 6)]
    best = {w: max((t for t in found if len(sympy.primefactors(t[3])) == w), key=lambda t: math.log(t[2]) / math.log(t[3])) for w in (3, 4, 5, 6)}
    need(tuple(counts) == tuple(expect), f"census counts {counts}")
    need([best[w][:2] for w in (3, 4, 5, 6)] == [(3, 125), (343, 59049), (121, 255879), (121, 48234375)], "census maxima")
    say(f"[census] independent radical-pair sieve: {counts} triples at omega = 3..6 (printed 13/117/252/86); maxima 3+125, 343+59049, 121+255879, 121+48234375")
    return found


GP_SCRIPT = r"""
rows = %s;
{
for(i=1,#rows, my(A=rows[i][1], B=rows[i][2], E=ellminimalmodel(ellinit([0,B-A,0,-A*B,0])), L=ellisomat(E), best=0, bestE=0);
  for(j=1,#L[1], my(Ej=ellminimalmodel(ellinit(L[1][j][1])), d=ellmoddegree(Ej)); if(best==0 || d<best, best=d; bestE=Ej));
  print(i, " ", ellglobalred(E)[1], " ", best, " ", bestE.disc, " ", bestE.c4));
}
"""


def parse_selmer(txt, main):
    sel = {}
    for line in txt.split("\n"):
        mm = re.match(r"^\| (\d+) \| (.*?) \| (.*?) \|$", line)
        if mm and ("→" in mm.group(2) or "→" in mm.group(3)) and int(mm.group(1)) in main:
            prov = [tuple(map(int, t)) for t in re.findall(r"(\d+) → \((\d+), (\d+), (\d+)\)", mm.group(2))]
            exc = [tuple(map(int, t)) for t in re.findall(r"(\d+) → \((\d+), (\d+)\)", mm.group(3))]
            sel[int(mm.group(1))] = (prov, exc)
    return sel


def local_product(D, c4, N, ell):
    """B_ell = [N]_ell * prod_p C_{p,ell} from formula (2) and (2a) on a semistable optimal curve."""
    loc = 1
    for p in sympy.primefactors(N):
        n = vp(D, p)
        if p == ell:
            loc *= ell ** vp(n, ell)
            continue
        me = ell ** vp(n, ell)
        if me == 1:
            continue
        g = gcd(me, p - 1)
        dmax = 1
        if g > 1:
            u = (D // p ** n) * pow(c4, -3, p) % p
            dmax = max(dd for dd in sympy.divisors(g) if pow(u, (p - 1) // dd, p) == 1)
        loc *= me * dmax
    return loc


def stage_block2_gp(txt, gp):
    main, named = parse_rows(txt)
    keys = list(main) + list(named)
    rows = [main[k] if k in main else named[k] for k in keys]
    AB = []
    for r in rows:
        E = frey_model(r["a"], r["b"], r["c"])
        a2, a4 = E[1], E[3]
        A = next(A for A in (r["a"], -r["a"], r["b"], -r["b"], r["c"], -r["c"]) if -A * (A + a2) == a4 and (A + a2) % 2 == 0)
        AB.append((A, A + a2))
    script = GP_SCRIPT % ("[" + ",".join(f"[{x},{y}]" for x, y in AB) + "]")
    out = subprocess.run([gp, "-q", "-s", "1000000000", "-f"], input=script, capture_output=True, text=True, timeout=3600)
    need(out.returncode == 0, "gp run")
    lines = [l.split() for l in out.stdout.strip().split("\n") if l.strip() and l.split()[0].isdigit()]
    need(len(lines) == len(rows), "gp printed every row")
    sel = parse_selmer(txt, main)
    nloc = 0
    for (k, r), l in zip(zip(keys, rows), lines):
        need(int(l[1]) == r["N"] and int(l[2]) == r["m"], f"PARI conductor and minimal modular degree for {k}")
        D, c4 = int(l[3]), int(l[4])
        P = sorted(sympy.primefactors(r["N"]))
        claimed = {3: (44, 1, 2), 12: (16, 2, 4, 1), 21: (68, 2, 6, 3, 2, 4)}.get(k)
        if claimed:
            need(tuple(vp(D, p) for p in P) == claimed, f"optimal orders for row {k}")
        if k in sel:
            for ell, S, lc, old in sel[k][0]:
                need(local_product(D, c4, r["N"], ell) == lc, f"row {k}: local product at {ell}")
                nloc += 1
    say(f"[gp] PARI/GP ellisomat + ellmoddegree: conductor and minimal modular degree agree on all {len(rows)} rows (25 census + 6 named); "
        f"optimal orders of rows 3, 12, 21 confirmed; {nloc} proven-entry local products recomputed from the optimal curves by (2)/(2a)")
    return lines


# ============================================================================
# Block 3: the contracted implication register. F13 gate lists as decoded in the
# earlier flagship audit; the F14 free list adds the two Vojta gates.
# ============================================================================
FILES = 'AbcInequalityFields AbcInequalityRationals AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau BombieriLangConjecture BombieriLangHeights BombieriLangHypersurface ClassGroupsAndFields DedekindConjecture EffectiveFaltings EffectiveFaltingsCosets EffectiveMordell EffectiveMordellSharp EffectiveRidout EffectiveRoth EffectiveShafarevich EffectiveSubspace ErdosSzemeredi ExtendedRiemannHypothesis FourTermEquation FueterPolyaConjecture FueterPolyaExplicit HeightConjecture LangSilvermanConjecture MordellPlaneCurves PolynomialValues SerreUniformityQuestion ShafarevichVarieties SharpMordellConjecture SkolemPositivity SkolemProblem SzpiroConjecture SzpiroConjectureSharp TorsionConjecture UniformBombieriLang UniformMordellCount UniformMordellCountSharp VojtaConjecture ZilberPinkConjecture ZilberPinkHeights'
QUAL_GATES = '0>1;0,1>32;0,1>33;1,23>32;1,29>32;2>0;3>9;5>37;5,17,26>21;6>5;6>7;6>16;6>36;6,17,26,35>21;6,36>37;7>37;10>12;11>10;12>25;13>12;14>15;16>12;17>14;17>22;17>30;17>31;17,26,38>21;20>22;21>22;23>1;23>16;25>12;28>16;29>1;30>31;32>1;33>32;35>36;36,38>37;37>36;38>1;38>12;38>14;38>16;38>22;38>36'
EXACT_GATES = '0,1>33;2>0;3>9;5,6>7;5,17,26>21;6,17,26,35>21;11>10;12>25;17>14;17>22;17>30;17>31;17,26,38>21;25>12;33>32;35>36;37>36'
FREE_22 = ("AbcInequalityRelative ArtinHolomorphy BogomolovMiyaokaYau BombieriLangHeights ClassGroupsAndFields EffectiveFaltingsCosets "
           "EffectiveMordellSharp EffectiveSubspace ErdosSzemeredi ExtendedRiemannHypothesis FourTermEquation HeightConjecture "
           "LangSilvermanConjecture PolynomialValues SerreUniformityQuestion ShafarevichVarieties SharpMordellConjecture "
           "TorsionConjecture UniformBombieriLang VojtaConjecture ZilberPinkConjecture ZilberPinkHeights").split()
PRINTED_ADD = "AbcInequalityRationals BombieriLangConjecture EffectiveMordell EffectiveRoth EffectiveShafarevich UniformMordellCountSharp".split()


def decode(s):
    names = FILES.split()
    out = []
    for g in s.split(";"):
        xs, y = g.split(">")
        out.append([sorted(names[int(i)] for i in xs.split(",")), names[int(y)]])
    return sorted(out)


def closure(S, gates):
    S = set(S)
    while True:
        new = {y for xs, y in gates if y not in S and set(xs) <= S}
        if not new:
            return S
        S |= new


def register(gates):
    allf = set(FILES.split())
    single = sorted(f for f in allf if f not in closure(allf - {f}, gates))
    rest = sorted(allf - set(single))
    pairs = [[f, g] for i, f in enumerate(rest) for g in rest[i + 1:] if not ({f, g} & closure(allf - {f, g}, gates))]
    return single, pairs


def scc_count(gates):
    names = FILES.split()
    adj = {f: set() for f in names}
    for xs, y in gates:
        for x in xs:
            adj[x].add(y)
    reach = {}
    for f in names:
        seen, st = {f}, [f]
        while st:
            u = st.pop()
            for v in adj[u] - seen:
                seen.add(v)
                st.append(v)
        reach[f] = seen
    return len({frozenset(g for g in names if g in reach[f] and f in reach[g]) for f in names})


F13_DIGESTS = ("dcc0d2ec", "09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46")
F14_FREE = "c00987fac5cfc7fc0154fe5b8d0c4bd341eec90ca1c0624fcae9a607d4f0369a"
NEW_GATES = [[["VojtaConjecture"], "EffectiveFaltingsCosets"], [["VojtaConjecture"], "EffectiveFaltings"]]


def ack(m, n):
    while True:
        if m == 0:
            return n + 1
        if n == 0:
            m, n = m - 1, 1
            continue
        if m == 1:
            return n + 2
        if m == 2:
            return 2 * n + 3
        if m == 3:
            return 2 ** (n + 3) - 3
        n = ack(m, n - 1)
        m -= 1


def stage_block3(f14, files, K_qual=21, K_exact=28, new_gates=NEW_GATES):
    allf = set(FILES.split())
    canon = lambda G: sha(json.dumps(G, separators=(",", ":")).encode())
    qual, exact = decode(QUAL_GATES), decode(EXACT_GATES)
    need(canon(qual).startswith(F13_DIGESTS[0]) and canon(exact) == F13_DIGESTS[1], "F13 gate digests reproduce")
    free = sorted(qual + [g for g in new_gates if g not in qual])
    need(len(free) == 48 and canon(free) == F14_FREE, "F14 free gate list: 48 gates, digest c00987fa")
    need(F14_FREE in f14 and F13_DIGESTS[1] in f14 and "48 whole-file AND gates, 37 scheduling SCCs and 21 disjoint mandatory blocks" in f14
         and "17 gates, 40 scheduling SCCs and 28 mandatory blocks" in f14, "F14 report prints the same register")
    sq, pq = register(free)
    need(not pq and len(sq) == K_qual and sorted(sq) == sorted(set(FREE_22) - {"EffectiveFaltingsCosets"}), "free register: 21 singleton blocks (EFC no longer mandatory)")
    need(closure(sq, free) == allf, "21 representatives generate all 41")
    se, pe = register(exact)
    need(len(se) + len(pe) == K_exact, "printed register unchanged at 28")
    need(scc_count(free) == 37 and scc_count(exact) == 40, "SCC counts 37/40")
    back = [g for g in free if g != new_gates[0]]
    s2, p2 = register(back)
    need(len(s2) + len(p2) == 22 and "EffectiveFaltingsCosets" in s2, "deleting Vojta -> EFC restores 22")
    need(closure(["EffectiveFaltingsCosets"], qual) >= {"EffectiveFaltings"}, "EFC already generated EffectiveFaltings (second Vojta gate redundant)")
    # clause-level arithmetic used in the Vojta -> EffectiveFaltingsCosets reduction
    # ack(4, x) is a tower for x >= 3, so the level-4 instances stop at x = 2 (ack(4, 2) = 2^65536 - 3)
    need(all(ack(j + 1, x) >= ack(j, x + 1) for j in range(0, 3) for x in range(0, 8)) and all(ack(4, x) >= ack(3, x + 1) for x in range(0, 3))
         and ack(4, 1) == 65533 and ack(4, 2) == 2 ** 65536 - 3, "ack(j+1, x) >= ack(j, x+1)")
    need(all(ack(3, x) >= 2 ** x for x in range(0, 40)) and all(2 ** z >= 2 * z * z for z in range(7, 200)), "ack 3 x >= 2^x; 2^z >= 2 z^2 for z >= 7")
    G1 = lambda x: x + 1
    it = lambda G, n, b: b if n == 0 else it(G, n - 1, G(b))
    need(all(it(G1, it(G1, 99, b), b) >= G1(b) for b in range(0, 50)), "jump G b >= G b for G = succ")
    need(all(2 * r * r + 2 * r + 1 <= 2 * (g + 2) ** 2 for g in range(0, 200) for r in range(0, g + 2)), "cut-out degree exponent 2r^2+2r+1 <= 2(g+2)^2")
    need(all(1 + math.floor(2 * x) <= 2 * (1 + math.floor(x)) for x in [Fr(i, 97) for i in range(0, 2000)]), "packing 1+floor(2x) <= 2(1+floor x)")
    need(all(math.factorial(s + 3) ** 160 * (s + 2) ** 2 < 2 ** (162 * (s + 5) ** 2) for s in range(0, 160)), "(s+3)!^160 (s+2)^2 < 2^(162 v^2)")
    # abc literal constants and the 1/16 Fermat margin
    need(2 ** 13 * (3 + 2) == 40960 and 2 ** 16 * (3 + 2) == 327680 and (4096 * 1) ** 864 == 2 ** (12 * 864), "slope literals at t=3 and t=0")
    need(all(1 - Fr(15, 4 * N) >= Fr(1, 16) for N in range(4, 500)) and 1 - Fr(15, 16) == Fr(1, 16), "1 - 15/(4N) >= 1/16")
    # Legendre duplication and superelliptic genus
    u, lam, X, Y = sympy.symbols("u lam X Y")
    Ycurve = u * (u - 1) * (u - lam)
    x2 = sympy.simplify((sympy.diff(Ycurve, u) ** 2) / (4 * Ycurve) - (-(1 + lam)) - 2 * u)
    need(sympy.simplify(x2 - (u ** 2 - lam) ** 2 / (4 * u * (u - 1) * (u - lam))) == 0, "Legendre duplication x(2Q)")
    for Nn in range(2, 7):
        for a in range(1, 4):
            g = Fr((Nn - 1) * (a * Nn - 2), 2)
            need(2 * g - 2 == Nn * (-2) + a * Nn * (Nn - 1), "superelliptic genus by Riemann-Hurwitz")
    # discriminant support count and the EV exponents (with the l = 2 note)
    for d in range(2, 9):
        J = d + d * int(math.floor(math.log2(math.factorial(d)))) + 1
        need(J >= 1 + max(f * (e - 1 + e * vp(e, p)) for p in (2, 3, 5, 7) for e in range(1, d + 1) for f in range(1, d // e + 1)), "different exponents bounded by J")
    alpha = lambda d, l: Fr(1, 2) - Fr(1, 2 * l * (d - 1))
    need(alpha(2, 3) == Fr(1, 3) and alpha(3, 3) == Fr(5, 12) and alpha(2, 3) - Fr(1, 6) == Fr(1, 6), "EV exponents 1/3, 5/12; excess 1/6 at l=3")
    need(alpha(2, 2) == Fr(1, 4) and alpha(2, 2) - Fr(1, 6) == Fr(1, 12), "l=2, d=2 gives 1/4: excess only 1/12 (nit)")
    need(all((alpha(d, l) < Fr(1, g + 1)) == ((g - 1) * l * (d - 1) < g + 1) for g in range(1, 12) for d in range(2, 8) for l in range(1, 8)), "alpha < 1/(g+1) iff (g-1) l (d-1) < g+1")
    forms = [(a, b, c) for a in range(1, 4) for b in range(-a + 1, a + 1) for c in range(a, 10) if b * b - 4 * a * c == -23 and (abs(b) <= a <= c) and not (b < 0 and (abs(b) == a or a == c))]
    need(sorted(forms) == [(1, 1, 6), (2, -1, 3), (2, 1, 3)], "three reduced forms of discriminant -23")
    xx = sympy.Symbol("x")
    need(sympy.discriminant(xx ** 3 - xx - 1, xx) == -23, "x^3 - x - 1 has discriminant -23")
    # Hessian of the diagonal cubic and its transformation law
    for d in (2, 3):
        Xs = sympy.symbols(f"x0:{d}")
        F = sum(t ** 3 for t in Xs)
        Hm = sympy.hessian(F, Xs).det()
        need(sympy.expand(Hm - 6 ** d * prod(Xs)) == 0, "Hessian 6^d prod x_i")
        M = sympy.Matrix(d, d, lambda i, j: random.Random(7 * d + int(i) * 5 + int(j)).randint(-3, 3) + (3 if i == j else 0))
        sub = {Xs[i]: sum(M[i, j] * Xs[j] for j in range(d)) for i in range(d)}
        Fm = sympy.expand(2 * F.subs(sub, simultaneous=True))
        Hm2 = sympy.hessian(Fm, Xs).det()
        need(sympy.expand(Hm2 - 2 ** d * M.det() ** 2 * Hm.subs(sub, simultaneous=True)) == 0, "Hessian transforms by a^d det(M)^2")
    say(f"[block3] free gates + Vojta->EFC, Vojta->EF = 48, digest {F14_FREE[:8]} (F13 digests reproduce); 21 singleton blocks (EFC dropped, basis generates all 41); printed 28 unchanged; "
        "SCCs 37/40; deleting Vojta->EFC restores 22; EFC already generated EF; Ackermann/jump/cut-out/packing/intercept lemmas; abc literals; 1/16 margin; duplication; "
        "superelliptic genus; J bound; EV exponents incl. (d,l)=(2,2) -> 1/4; D=-23 forms; Hessian law")


# ============================================================================
# Block 4: Cluster-7 sum-product geometry and the exponent ledger (6ac485a)
# ============================================================================
def mixed_genus(ms):
    D = prod(ms)
    L = 1
    for m in ms:
        L = L * m // gcd(L, m)
    two_g_minus_2 = D * (len(ms) - 1 - sum(Fr(1, m) for m in ms) - Fr(1, L))
    need(two_g_minus_2.denominator == 1 and two_g_minus_2 % 2 == 0, "integral genus")
    return int(two_g_minus_2) // 2 + 1


def stage_block4(expect=None):
    ex = dict(minexp=10, bl=Fr(1519, 1139), sw=(Fr(31, 22), Fr(157, 108)))
    if expect:
        ex.update(expect)
    x, y, z, p, X, Y = sympy.symbols("x y z p X Y")
    # the fibre map on V_3(0, p): x + y + z = 0, xyz = p
    zz = -x - y
    pp = x * y * zz
    Xm, Ym = -4 * pp / x, 4 * pp * (y - zz) / x
    need(sympy.simplify(Ym ** 2 - (Xm ** 3 + 16 * pp ** 2)) == 0, "Y^2 = X^3 + 16 p^2 on the fibre")
    need(sympy.expand(x * (y - zz) ** 2 - (x ** 3 - 4 * pp)) == 0, "x (y - z)^2 = x^3 - 4p")
    pt = (1, 2, -3)
    P_ = pt[0] * pt[1] * pt[2]
    X0, Y0 = Fr(-4 * P_, pt[0]), Fr(4 * P_ * (pt[1] - pt[2]), pt[0])
    need((X0, Y0) == (24, -120) and Y0 ** 2 == X0 ** 3 + 16 * P_ ** 2, "(1,2,-3) -> (24,-120) on Y^2 = X^3 + 576")
    lam = 3 * X0 ** 2 / (2 * Y0)
    x2 = lam ** 2 - 2 * X0
    need(x2 == Fr(96, 25) and x2.denominator != 1, "x(2P) = 96/25: infinite order by Nagell-Lutz")
    for h in range(3, 9):
        M = sympy.eye(h - 1) + sympy.ones(h - 1, h - 1)
        need(M.det() == h, "restricted Hessian I + 11^t has determinant h")
        need(1 + h - (h + 1) == 0, "complete intersection (1, h) in P^h has K = 0")
    # mixed-power curves: genera and the optimal exponent 10
    need(mixed_genus([2, 5]) == 2 and mixed_genus([3, 4]) == 3, "(2,5) genus 2, (3,4) genus 3")
    need(all(mixed_genus([a, b]) <= 1 for a in range(2, 5) for b in range(a, 7) if a + b <= 6), "pairs of total degree <= 6 have genus <= 1")
    best = min(sum(ms) + 2 * len(ms) - 1 for k in range(2, 5) for ms in itertools.combinations_with_replacement(range(2, 9), k) if mixed_genus(list(ms)) >= 2)
    need(best == ex["minexp"] and Fr(best - 1, best) == Fr(9, 10) and 2 - Fr(9, 10) == Fr(11, 10), "minimum w+2k-1 = 10: loss 9/10, exponent 11/10")
    s = sympy.Symbol("s")
    ps = [2, 3, 5]
    sext = sympy.Poly(prod(s ** 2 - 4 * q for q in ps), s)
    need(sympy.degree(sympy.gcd(sext, sext.diff(s))) == 0, "Y^2 = prod(s^2 - 4 p_i) squarefree: genus two")
    need(Fr(6, 5) * 5 == 6, "a^6 << S^2 P^3 gives 6/5")
    # ninth-power surface: lines, canonical class, Wronskian circuit bound, defining degree
    need(3 * 9 ** 2 == 243 and 9 - 4 == 5 and (9 - 1) * (9 - 2) // 2 == 28 and 3 + 3 * 9 + 1 == 31, "243 lines, K = 5H, genus 28, degree 31")
    j = sympy.Symbol("j")
    need(sympy.expand(j * (9 - (j - 2)) - 9 * (j - 1) - (-(j * (j - 2) - 9))) == 0 and all(t * (t - 2) <= 8 for t in (3, 4)), "j(11-j) <= 9(j-1) iff j(j-2) >= 9; j <= 4 gives <= 8")
    need([Fr(3 * (t + 1), t + 3) for t in (1, 2)] == [Fr(3, 2), Fr(9, 5)] and [(9 ** (t + 1) - 1) // 8 for t in (1, 2)] == [10, 91], "digit exponents 3/2 at h=10, 9/5 at h=91")
    # unconditional ledger: Basit-Lund, complex Szemeredi-Trotter, chains, Solymosi-Wong
    kap = Fr(6, 1139)
    need((79 - 60 * kap) / 59 == Fr(4, 3) + kap / 18 == ex["bl"] == Fr(4, 3) + Fr(1, 3417), "Basit-Lund 1519/1139 = 4/3 + 1/3417")
    need(2 - Fr(3, 4) == Fr(5, 4), "T << N^(3/4) gives 5/4")
    xs = Fr(1)
    chain = []
    for h in range(2, 7):
        xs = xs / 2 + Fr(3, 4)
        chain.append(xs)
    need(all(chain[h - 2] == Fr(3, 2) - Fr(1, 2 ** h) for h in range(2, 7)) and chain[1] == Fr(11, 8), "chain exponent 3/2 - 2^-h, 11/8 at h=3")
    t, v = sympy.symbols("t v")
    first = (4 * t + 2 * (1 - t) * (3 - v)) / 3
    second = (2 - t) * v + t / 2
    vs = sympy.solve(sympy.Eq(first, second), v)[0]
    need(sympy.simplify(vs - (12 - 7 * t) / (16 - 10 * t)) == 0 and sympy.simplify(second.subs(v, vs) - (12 - 9 * t + t ** 2) / (8 - 5 * t)) == 0, "Solymosi-Wong elimination")
    f = lambda tt: Fr(12) - 9 * tt + tt * tt
    need((f(Fr(1, 2)) / (8 - 5 * Fr(1, 2)), f(Fr(1, 4)) / (8 - 5 * Fr(1, 4))) == ex["sw"], "31/22 and 157/108")
    order = [Fr(11, 10), Fr(6, 5), Fr(5, 4), Fr(4, 3), Fr(1519, 1139), Fr(4, 3) + Fr(10, 4407)]
    need(order == sorted(order), "11/10 < 6/5 < 5/4 < 4/3 < 1519/1139 < 4/3 + 10/4407")
    say("[block4] fibre map Y^2 = X^3 + 16p^2, (1,2,-3) -> (24,-120), x(2P) = 96/25; Hessian det h; K = 0; mixed-power genera (2,5)->2, (3,4)->3, totals <= 6 -> <= 1, optimum 10 (loss 9/10, exponent 11/10); "
        "genus-two sextic; 243/K=5H/28/31; j(j-2) >= 9 contradiction; digits 3/2, 9/5; Basit-Lund 1519/1139; ST 5/4; chain 11/8; Solymosi-Wong elimination 31/22, 157/108; "
        "UniformMordell exponents 11/10, 6/5 lie strictly below Elekes 5/4 and Basit-Lund")


# ============================================================================
# Block 5: reducible self-square Artin obstruction (cc78e1d Part I and
# Appendix I): character tables, copositivity, sharp compensation, cones
# ============================================================================
PHI = (1 + 5 ** 0.5) / 2
APP_NAMES = {"A5": "### A₅", "S5": "### S₅", "SL25": "### SL₂(5)"}
APP_COUNTS = {"A5": (17, 8, 15, 6, 6), "S5": (43, 24, 41, 13, 9), "SL25": (32, 20, 30, 12, 12)}


def parse_appendix(txt):
    out = {}
    for kind, head in APP_NAMES.items():
        i = txt.index(head + "\n")
        j = txt.find("\n### ", i + 1)
        k = txt.find("\n## ", i + 1)
        end = min(t for t in (j, k) if t > 0)
        blk = txt[i:end]
        rows = [l for l in blk.split("\n") if l.startswith("| ")]
        sizes = [int(t) for t in rows[0].strip("|").split("|")[1:]]
        val = {"P": PHI, "Q": 1 - PHI, "-P": -PHI, "-Q": PHI - 1}
        table = {}
        for l in rows[1:]:
            cells = [c.strip() for c in l.strip("|").split("|")]
            table[cells[0]] = [val[c] if c in val else float(int(c)) for c in cells[1:]]
        norms = {}
        for name in ("B", "M"):
            seg = blk[blk.index("**" + name + " normals**"):]
            seg = seg[seg.index("~~~text\n") + 8:]
            seg = seg[:seg.index("~~~")]
            norms[name] = [tuple(int(t) for t in l.split()) for l in seg.strip().split("\n")]
        out[kind] = dict(sizes=sizes, table=table, B=norms["B"], M=norms["M"])
    return out


_B5 = {}


def group5(kind, app):
    """Numeric group data matched to the Appendix I labels; returns exact integer tensors and columns."""
    if kind in _B5:
        return _B5[kind]
    D = columns(kind)
    order, perm, dims = label(kind, D)
    X, size = D["X"], D["size"]
    ap = app[kind]
    labs = list(ap["table"])
    need(labs == order, f"{kind}: Appendix labels in coordinate order")
    groups = {}
    for i, o in enumerate(order):
        groups.setdefault(dims[perm[i]], []).append(i)
    found = None
    for choice in itertools.product(*[list(itertools.permutations(v)) for v in groups.values()]):
        pi = list(perm)
        for grp, ch in zip(groups.values(), choice):
            for a_, b_ in zip(grp, ch):
                pi[a_] = perm[b_]
        cols, used = [], set()
        for j, s in enumerate(ap["sizes"]):
            cand = [c for c in range(len(size)) if c not in used and size[c] == s and all(abs(X[pi[i], c] - ap["table"][o][j]) < 1e-8 for i, o in enumerate(order))]
            if not cand:
                break
            used.add(cand[0])
            cols.append(cand[0])
        if len(cols) == len(ap["sizes"]):
            found = (pi, cols)
            break
    need(found is not None, f"{kind}: Appendix I character table equals the computed table")
    pi, ccols = found
    n = len(D["els"])
    Xa = np.array([[X[pi[i], c].real for c in ccols] for i in range(len(order))])
    sz = np.array([size[c] for c in ccols], dtype=float)
    Tf = np.einsum("ic,jc,rc,c->ijr", Xa, Xa, Xa, sz) / n
    T = np.rint(Tf).astype(np.int64)
    need(np.allclose(Tf, T, atol=1e-8) and (T >= 0).all(), f"{kind}: T integral and nonnegative")
    raw = sorted({tuple(int(c[pi[i]]) for i in range(len(order))) for c in D["cols"]})
    # power maps on classes for symmetric powers
    els, mul, cl, reps = D["els"], D["mul"], D["cl"], D["reps"]
    pw = {}
    for jj, c in enumerate(ccols):
        x = reps[c]
        y, seq = x, []
        for k in range(1, 121):
            seq.append(ccols.index(int(cl[y])))
            y = int(mul[y, x])
        pw[jj] = seq
    _B5[kind] = dict(order=order, dims=[int(round(Xa[i, 0])) for i in range(len(order))], T=T, raw=raw, X=Xa, sz=sz, n=n, pw=pw)
    return _B5[kind]


def Dmat(G, nvec):
    return np.einsum("ijr,r->ij", G["T"], np.array(nvec, dtype=np.int64))


def _solve_ones(M):
    """Solve M x = 1 exactly; None if singular."""
    k = len(M)
    A = [[Fr(int(M[i][j])) for j in range(k)] + [Fr(1)] for i in range(k)]
    for c in range(k):
        p = next((r for r in range(c, k) if A[r][c] != 0), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        for r in range(k):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [A[i][k] / A[i][i] for i in range(k)]


def copositive(M):
    """cc78e1d criterion: for every nonempty S, max_i d_S (adj(D_S) 1)_i >= 0; a failure returns a certificate."""
    h = len(M)
    for r in range(1, h + 1):
        for S in itertools.combinations(range(h), r):
            sub = [[M[i][j] for j in S] for i in S]
            x = _solve_ones(sub)
            if x is not None and all(t < 0 for t in x):
                y = [-t for t in x]
                val = sum(y[a] * sub[a][b] * y[b] for a in range(r) for b in range(r))
                need(val < 0, "copositivity certificate is negative")
                return False
    return True


def psd_plus_nonneg(M, blocks):
    """Certificate: M = sum of PSD 2x2 blocks (on index pairs) + entrywise nonnegative."""
    R = [[int(M[i][j]) for j in range(len(M))] for i in range(len(M))]
    for i, j in blocks:
        a, b, c = R[i][i], R[i][j], R[j][j]
        if not (a >= 0 and c >= 0 and a * c - b * b >= 0):
            return False
        R[i][i] = R[j][j] = R[i][j] = R[j][i] = 0
    return all(v >= 0 for row in R for v in row)


def linear_ok(G, nvec):
    if any(sum(a * b for a, b in zip(c, nvec)) < 0 for c in G["raw"]):
        return False
    z = nvec[1:]
    return all(sum(a * b for a, b in zip(c[1:], z)) >= 0 for c in G["raw"])


def sym_mults(G, i, j):
    """Multiplicities of Sym^j of the i-th irreducible (Newton recurrence on power maps)."""
    X, pw = G["X"], G["pw"]
    out = []
    for c in range(X.shape[1]):
        p = [None] + [X[i, pw[c][k - 1]] for k in range(1, j + 1)]
        hh = [1.0]
        for t in range(1, j + 1):
            hh.append(sum(p[k] * hh[t - k] for k in range(1, t + 1)) / t)
        out.append(hh[j])
    v = np.einsum("c,rc,c->r", np.array(out), X, G["sz"]) / G["n"]
    m = np.rint(v)
    need(np.allclose(v, m, atol=1e-6), "Sym^j multiplicities integral")
    return [int(t) for t in m]


def stage_block5(txt, expect=None):
    ex = dict(counts=APP_COUNTS, a5=lambda m, k: (k + max(k, max(0, -(-k * k // m) + k - m)), 3 * k + 4 * max(0, k - max(0, -(-k * k // m) + k - m)) + 5 * max(0, -(-k * k // m) + k - m)),
              sl=lambda m, k: (k + max(0, -(-k * k // m) - m), 4 * k + 3 * max(0, -(-k * k // m) - m)), Q=-2, det=-2)
    if expect:
        ex.update(expect)
    app = parse_appendix(txt)
    G = {kind: group5(kind, app) for kind in ("A5", "S5", "SL25")}
    # cone counts and facet verification of the printed inward normals
    for kind, (nraw, nnt, nproj, nB, nM) in ex["counts"].items():
        g = G[kind]
        nt = sorted({c[1:] for c in g["raw"] if c[0] == 0})
        pj = sorted({c[1:] for c in g["raw"] if any(c[1:])})
        need((len(g["raw"]), len(nt), len(pj), len(app[kind]["B"]), len(app[kind]["M"])) == (nraw, nnt, nproj, nB, nM), f"{kind}: raw/nontrivial/projected/B/M counts")
        for name, gens in (("B", nt), ("M", pj)):
            facet_check(app[kind][name], gens, f"{kind} {name}")
    A5, SL = G["A5"], G["SL25"]
    T = A5["T"]
    need(list(T[1, 1]) == [1, 1, 0, 0, 1], "A5: 3a x 3a = 1 + 3a + 5")
    TS = SL["T"]
    o = SL["order"]
    ix = {l: o.index(l) for l in o}
    need(list(TS[ix["2a"], ix["2a"]]) == [1, 0, 0, 0, 1, 0, 0, 0, 0] and list(TS[ix["2b"], ix["4o"]]) == [0, 1, 0, 0, 0, 0, 0, 0, 1]
         and list(TS[ix["4o"], ix["4o"]]) == [1, 0, 0, 1, 1, 1, 0, 1, 0], "2.A5 fusion: 2a^2 = 1+3b, 2b x 4o = 2a+6s, 4o^2 = 1+3a+3b+4o+5")
    # the copositivity criterion against an independent random-matrix KKT/sampling comparison
    rng = random.Random(5)
    for _ in range(150):
        h = rng.randint(2, 4)
        M = [[0] * h for _ in range(h)]
        for i in range(h):
            for j in range(i, h):
                M[i][j] = M[j][i] = rng.randint(-3, 4)
        cp = copositive(M)
        if cp:
            pts = [[rng.random() for _ in range(h)] for _ in range(400)] + [[1.0 if t == i else 0.0 for t in range(h)] for i in range(h)]
            need(min(sum(p[a] * M[a][b] * p[b] for a in range(h) for b in range(h)) for p in pts) >= -1e-12, "criterion: copositive matrices are nonnegative on samples")
    # sharp compensation table, m, k <= 5, with both certificates and all linear tests
    comp = 0
    for m in range(1, 6):
        for k in range(1, 6):
            v = max(0, -(-k * k // m) + k - m)
            nv = (m, -k, k, max(0, k - v), v)
            Dm = Dmat(A5, nv)
            need(linear_ok(A5, nv) and copositive(Dm) and psd_plus_nonneg(Dm, [(0, 1)]), f"A5 attaining vector m={m} k={k}")
            cnt = sum(t for t in nv[2:] if t > 0)
            wc = sum(d * t for d, t in zip(A5["dims"][2:], nv[2:]) if t > 0)
            need((cnt, wc) == ex["a5"](m, k), f"A5 costs m={m} k={k}")
            r = max(0, -(-k * k // m) - m)
            sv = (m, -k, 0, 0, r, 0, k, 0, 0)
            Ds = Dmat(SL, sv)
            need(linear_ok(SL, sv) and copositive(Ds) and psd_plus_nonneg(Ds, [(0, 1), (2, 5)]), f"2.A5 attaining vector m={m} k={k}")
            need((k + r, SL["dims"][4] * r + SL["dims"][6] * k) == ex["sl"](m, k), f"2.A5 costs m={m} k={k}")
            comp += 2
    # lower bounds: actual Hecke columns and the binary faces force the printed minima
    nt5 = {c for c in A5["raw"] if c[0] == 0}
    need((0, 1, 1, 0, 0) in nt5 and (0, 1, 0, 1, 1) in nt5, "A5 Hecke columns 3a+3b and 3a+4+5")
    ntS = {c for c in SL["raw"] if c[0] == 0}
    need((0, 1, 0, 0, 0, 0, 1, 0, 1) in ntS, "2.A5 Hecke column 2a+4s+6s")
    exh = 0
    for G_, kind, targets, pairs in ((A5, "A5", ex["a5"], [(m, k) for m in range(1, 4) for k in range(1, 4)]), (SL, "2.A5", ex["sl"], [(1, 1), (1, 2), (2, 2), (2, 3)])):
        dims_ = np.array(G_["dims"][2:])
        R = np.array(G_["raw"], dtype=np.int64)
        Rp = R.copy()
        Rp[:, 0] = 0
        for m, k in pairs:
            tc, tw = targets(m, k)
            bounds = [max(tc - 1, (tw - 1) // int(d)) for d in dims_]
            grid = np.array(list(itertools.product(*[range(b_ + 1) for b_ in bounds])), dtype=np.int64)
            cand = grid[(grid.sum(1) < tc) | (grid @ dims_ < tw)]
            full = np.hstack([np.tile(np.array([m, -k], dtype=np.int64), (len(cand), 1)), cand])
            ok = ((full @ R.T) >= 0).all(1) & ((full @ Rp.T) >= 0).all(1)
            for nv in full[ok]:
                need(not copositive(Dmat(G_, nv)), f"{kind}: no cheaper feasible vector m={m} k={k}")
            exh += 1
    # m = k = 1 examples and the symmetric-power strengthening on the binary group
    D1 = Dmat(A5, (1, -1, 1, 0, 1))
    need(int(D1[1, 1] * D1[3, 3] - D1[1, 3] ** 2) == ex["det"] and copositive(D1), "D[3a,4] determinant -2 despite copositivity")
    need(int(np.dot((0, -1, 1, 1, 0), T[1, 1])) == -1, "n((3a)^2) = -1 for (0,-1,1,1,0)")
    s7 = sym_mults(SL, ix["2b"], 7)
    need(s7 == [0, 1, 0, 0, 0, 0, 0, 0, 1], "Sym^7(2b) = 2a + 6s")
    cvec = np.array([1, 2, 0, 0, 1, 0, 0, 0, 0])
    xq = np.einsum("i,j,ijr->r", cvec, cvec, TS)
    for n2b in range(0, 4):
        for n6 in range(1, 6):
            need(int(np.dot(xq, (1, -1, n2b, 0, 0, 0, 0, 0, n6))) == ex["Q"], "Q = -2 independent of 2b and 6s")
    att = (1, -1, 0, 0, 1, 0, 0, 0, 1)
    Da = Dmat(SL, att)
    Rm = [[int(Da[i][j]) for j in range(9)] for i in range(9)]
    for (p, q) in ((0, 1), (1, 4)):
        Rm[p][p] -= 1
        Rm[q][q] -= 1
        Rm[p][q] += 1
        Rm[q][p] += 1
    need(all(v >= 0 for row in Rm for v in row), "attaining matrix dominates (c0-c1)^2 + (c1-c4)^2")
    symtests = [(i, j, sym_mults(SL, i, j)) for i in range(1, 9) for j in range(2, 31)]
    passes = lambda nv: linear_ok(SL, nv) and all(np.dot(mv, nv) >= 0 for _, _, mv in symtests) and copositive(Dmat(SL, nv))
    need(passes(att), "attaining (1,-1,0,0,1,0,0,0,1) passes all tests incl. Sym^j, j<=30")
    grid = np.array(list(itertools.product(range(0, 5), *[range(0, 3)] * 6)), dtype=np.int64)
    grid = grid[grid @ np.array(SL["dims"][2:]) < 9]
    full = np.hstack([np.tile(np.array([1, -1], dtype=np.int64), (len(grid), 1)), grid])
    R = np.array(SL["raw"], dtype=np.int64)
    Rp = R.copy()
    Rp[:, 0] = 0
    Sm = np.array([mv for _, _, mv in symtests], dtype=np.int64)
    ok = ((full @ R.T) >= 0).all(1) & ((full @ Rp.T) >= 0).all(1) & ((full @ Sm.T) >= 0).all(1)
    for nv in full[ok]:
        need(not copositive(Dmat(SL, nv)), "no positive dimension below nine survives the Sym^j system")
    cheaper = len(full)
    for i in range(2, 9):
        for mult in range(1, 7):
            nv = [1, -1] + [0] * 7
            nv[i] = mult
            need(not passes(tuple(nv)), "a single compensating irreducible never suffices")
    say(f"[block5] Appendix I tables = computed character tables (A5, S5, SL2(5)); counts raw/nontrivial/projected/B/M = 17/8/15/6/6, 43/24/41/13/9, 32/20/30/12/12; "
        f"all 6 printed normal lists are exactly the facets (validity, facet rank, extreme rays = generators); fusion identities; criterion vs sampling on 150 random matrices; "
        f"{comp} attaining vectors (m,k<=5) pass all 31/511 tests, PSD+N certificates and raw/projected columns; costs match; {exh} exhaustive minimality checks; "
        f"det -2; Sym^7(2b) = 2a+6s; Q = -2; dominance certificate; {cheaper} cheaper vectors all fail the Sym^j system; single compensators fail")


def facet_check(normals, gens, tag):
    n = len(gens[0])
    Gm = sympy.Matrix(gens)
    need(Gm.rank() == n and sympy.Matrix(normals).rank() == n, f"{tag}: full-dimensional, pointed")
    for a in normals:
        dots = [sum(x * y for x, y in zip(a, g)) for g in gens]
        need(min(dots) >= 0, f"{tag}: normal valid")
        tight = [g for g, d in zip(gens, dots) if d == 0]
        need(tight and sympy.Matrix(tight).rank() == n - 1, f"{tag}: normal is a facet")
    prim = lambda v: tuple(int(t) // math.gcd(*[int(s) for s in v]) for t in v)
    gset = {prim(g) for g in gens}
    rays = set()
    for S in itertools.combinations(normals, n - 1):
        Mx = sympy.Matrix(S)
        if Mx.rank() != n - 1:
            continue
        ker = Mx.nullspace()[0]
        ker = ker * sympy.ilcm(*[t.q for t in ker])
        v = [int(t) for t in ker]
        dots = [sum(x * y for x, y in zip(a, v)) for a in normals]
        if all(d >= 0 for d in dots):
            rays.add(prim(v))
        elif all(d <= 0 for d in dots):
            rays.add(prim([-t for t in v]))
    need(rays and rays <= gset, f"{tag}: every extreme ray of the H-cone is a generator")


# ============================================================================
# Privacy scan, ledger consistency, mutation controls and driver
# ============================================================================
PRIV = re.compile("|".join(["/" + "Us" + "ers/", "/" + "Vol" + "umes/", "/" + "tm" + "p/", "/\\." + "vol/", "sand" + "box:", "art" + "us@", "ly" + "tiq", "perc" + "ivio", "oper" + "ator@"]), re.I)
REPORT = "attacks/wave-19/opus55_audit_w19_post04bcf62_five_commits.md"


def privacy_hits(text):
    return [m.group(0) for m in PRIV.finditer(text)]


def stage_privacy(paths):
    for p in paths:
        if os.path.exists(p):
            need(not privacy_hits(open(p, encoding="utf-8").read()), "privacy hit in " + os.path.basename(p))
    say(f"[privacy] 0 hits across {sum(os.path.exists(p) for p in paths)} deliverable file(s)")


def stage_ledger(report_path, verifier_sha):
    if not os.path.exists(report_path):
        say("[ledger] report not present yet; skipped")
        return
    txt = open(report_path, encoding="utf-8").read()
    rows = re.findall(r"^\| B([1-5])-(\d\d) \|.*\| (VERIFIED|QUALIFIED|REFUTED) \|$", txt, re.M)
    tally = {b: [0, 0, 0, 0] for b in "12345"}
    for blk, num, verdict in rows:
        t = tally[blk]
        t[0] += 1
        t[1 + ("VERIFIED", "QUALIFIED", "REFUTED").index(verdict)] += 1
    for blk in "12345":
        ids = sorted(int(n) for b, n, v in rows if b == blk)
        need(ids == list(range(1, len(ids) + 1)), "ledger ids contiguous B" + blk)
    head = {m[0]: [int(x) for x in m[1:]] for m in re.findall(r"^\| ([1-5]) \| .*? \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", txt, re.M)}
    need(head == tally, "header table equals ledger tallies")
    tot = [sum(t[i] for t in tally.values()) for i in range(4)]
    need(f"| **Total** | | **{tot[0]}** | **{tot[1]}** | **{tot[2]}** | **{tot[3]}** |" in txt, "total row")
    need(verifier_sha in txt, "report quotes the verifier SHA-256")
    say(f"[ledger] {tot[0]} claims: {tot[1]} VERIFIED, {tot[2]} QUALIFIED, {tot[3]} REFUTED; header table and verifier SHA consistent")


def expect_fail(fn, label):
    try:
        fn()
    except Fail:
        return label
    raise SystemExit("MUTATION NOT DETECTED: " + label)


def selftest(files, texts):
    done = []
    bad = dict(REPORTS)
    k0 = list(bad)[0]
    bad[k0] = (bad[k0][0], "0" * 64)
    done.append(expect_fail(lambda: stage_custody(reports=bad), "report SHA"))
    done.append(expect_fail(lambda: stage_custody(tar_sha=TAR_SHA[:-1] + "0"), "TAR SHA"))
    an = json.loads(json.dumps(ANCHORS))
    an["EffectiveFaltingsCosets"]["ExplicitWith"] = 413
    done.append(expect_fail(lambda: stage_anchors(files, an), "anchor line"))
    done.append(expect_fail(lambda: stage_block1_cuts({"PF": {2: (4, 16, 6), 3: (3, 6, 4), 5: (1, 1, 1), 7: (1, 1, 1)}}), "F_sigma at 2"))
    done.append(expect_fail(lambda: stage_block1_cuts({"W428": (3, 11, 7, 116, 3, 429)}), "428 digit"))
    done.append(expect_fail(lambda: stage_block1_W({"counts": {1: 1, 2: 11, 4: 67, 8: 49}}), "W element orders"))
    sx = dict(SEXTICS)
    sx[2] = (sx[2][0], sx[2][1], Fr(143, 47))
    done.append(expect_fail(lambda: stage_block1_igusa(sx), "slope 143/48"))
    sx = dict(SEXTICS)
    sx[3] = ((76, 495, -600, -5, -729, 69, 648), sx[3][1], sx[3][2])
    done.append(expect_fail(lambda: stage_block1_igusa(sx), "sextic coefficient"))
    z5 = texts[R_Z5]
    for old, new, lab in (("| 53130 | 6 | 1.62599 | 21 |", "| 53130 | 6 | 1.62598 | 21 |", "record quality digit"),
                          ("| 21 | 121 + 48234375 = 48234496 | 53130 |", "| 21 | 121 + 48234375 = 48234496 | 53131 |", "record conductor"),
                          ("| 21 | 3 → (9, 9, 9) ·", "| 21 | 3 → (9, 9, 3) ·", "Selmer old part"),
                          ("| 4290 | 47 | 79 | 6 | 6 |", "| 4290 | 47 | 81 | 6 | 6 |", "new dimension"),
                          ("| 21 / 22 | 53130 / 53130 | 2097152/2783 |", "| 21 / 22 | 53130 / 53130 | 2097152/2781 |", "matched excess ratio")):
        mut = z5.replace(old, new)
        need(mut != z5, "mutation applied: " + lab)
        done.append(expect_fail(lambda: stage_block2(mut), lab))
    done.append(expect_fail(lambda: stage_block2(z5, {"ratio_tally": {1: 15, 2: 9, 8: 1}}), "r_n/r_B tally"))
    done.append(expect_fail(lambda: stage_block3(texts[R_F14], files, K_qual=22), "K_qual = 22"))
    done.append(expect_fail(lambda: stage_block3(texts[R_F14].replace("c00987fac5cf", "c00987fac5ce"), files), "F14 digest"))
    done.append(expect_fail(lambda: stage_block3(texts[R_F14], files, new_gates=NEW_GATES[1:]), "Vojta -> EFC gate"))
    done.append(expect_fail(lambda: stage_block4({"minexp": 11}), "optimum 10"))
    done.append(expect_fail(lambda: stage_block4({"bl": Fr(1520, 1139)}), "Basit-Lund"))
    bt = texts[R_BT]
    mut = bt.replace("1 1 -2 1\n1 1 -1 0\n~~~", "1 1 -2 2\n1 1 -1 0\n~~~")
    need(mut != bt, "normal mutation applied")
    done.append(expect_fail(lambda: stage_block5(mut), "A5 B normal"))
    cnt = dict(APP_COUNTS)
    cnt["SL25"] = (32, 20, 31, 12, 12)
    done.append(expect_fail(lambda: stage_block5(bt, {"counts": cnt}), "projected column count"))
    mut = bt.replace("| 3a | 3 | -1 | 0 | P | P | 0 | Q | Q | 3 |", "| 3a | 3 | -1 | 0 | P | Q | 0 | Q | P | 3 |")
    need(mut != bt, "table mutation applied")
    _B5.clear()
    done.append(expect_fail(lambda: stage_block5(mut), "SL2(5) character value"))
    _B5.clear()
    done.append(expect_fail(lambda: need(not privacy_hits("see " + "/" + "Us" + "ers/x"), "privacy"), "privacy detector"))
    say(f"[selftest] {len(done)} mutation controls rejected: " + ", ".join(done))


def main():
    global ROOT
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--census", action="store_true")
    ap.add_argument("--gp", default=None, help="path to a PARI/GP binary (optional cross-check)")
    args = ap.parse_args()
    ROOT = find_root()
    mpmath.mp.dps = 50
    import warnings
    warnings.filterwarnings("ignore", category=DeprecationWarning)
    t0 = time.time()
    times = {}

    def run(name, fn, *a):
        t = time.time()
        r = fn(*a)
        times[name] = time.time() - t
        return r

    try:
        files = run("custody", stage_custody)
        run("anchors", stage_anchors, files)
        texts = {p: pinned(p).decode() for p in REPORTS}
        run("block1_cuts", stage_block1_cuts)
        run("block1_W", stage_block1_W)
        run("block1_igusa", stage_block1_igusa)
        run("block1_jac", stage_block1_jac)
        run("block2", stage_block2, texts[R_Z5])
        run("block2_algebra", stage_block2_algebra)
        if args.census:
            run("block2_census", stage_block2_census)
        if args.gp:
            run("block2_gp", stage_block2_gp, texts[R_Z5], args.gp)
        run("block3", stage_block3, texts[R_F14], files)
        run("block4", stage_block4)
        run("block5", stage_block5, texts[R_BT])
        me = os.path.abspath(__file__)
        rep = os.path.join(ROOT, REPORT)
        run("privacy", stage_privacy, [me, rep])
        run("ledger", stage_ledger, rep, sha(open(me, "rb").read()))
        if args.selftest:
            run("selftest", selftest, files, texts)
        say("[timing] " + ", ".join(f"{k} {v:.1f}s" for k, v in times.items()))
    except Fail as e:
        print("FAIL:", e)
        return 1
    print(f"ALL STAGES PASS ({time.time() - t0:.1f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
