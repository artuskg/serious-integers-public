#!/usr/bin/env python3
"""Read-only independent checks. Python 3.12, python-flint, cypari2, sympy.
Give the pinned ZIP as a positional argument. No delivered program is loaded.
Default: all sections. --part selects a restart unit. --selftest runs the
small and frontier sections with mutants unless other sections are selected.
Analytic implications and numerical error derivations are in the audit report.
"""
import argparse
import array
import hashlib
import io
import itertools
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tarfile
import time
import zipfile
from fractions import Fraction as Rat
from cypari2 import Pari
from flint import (ctx, arb, acb, arb_series, acb_series, arb_poly, fmpz_poly,
                   fmpq_poly, fmpq, nmod_poly)
from sympy import primerange

PIN = '47ee7373c49a92c095548020f7e66b572192453207789786bc0475027c51bd1d'
TREE = '8c3d5478ea29beb686fda26c93088e09b2f1e045'
TAR = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
TR = 'beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b'
CO = 'efe3235f1a0564f94728769bdf61da8c2047c7819ef37767a3fb0260be3fdfe7'
P = 41959
M = 2_000_000
F = [3, 13, -15, -18, -1, 1]
G = [41887, -P, 11775, 0, -278, 0, 1]
TARGET = {5: ('1.0764115817', '19.5843717851', 36113150381),
          6: ('1.0893759262', '18.8435975487', 63708906096)}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe(name, mode):
    assert name and not set(name.split('/')) & {'', '.', '..'}
    assert not any(t in name for t in ('\x00', '\\', ':'))
    assert stat.S_IFMT(mode) in (0, stat.S_IFREG)


def git_object(kind, body):
    return hashlib.sha1(kind + b' ' + str(len(body)).encode() + b'\0' + body).digest()


def custody(z):
    names = z.namelist()
    assert len(names) == len(set(k.casefold() for k in names)) == 221
    for item in z.infolist():
        safe(item.filename, item.external_attr >> 16)
        assert not item.flag_bits & 1
    manifest = json.loads(z.read('DELIVERY_MANIFEST.json'))
    assert set(names) - {'DELIVERY_MANIFEST.json'} == set(manifest)
    for k, rec in manifest.items():
        b = z.read(k)
        assert rec == {'bytes': len(b), 'sha256': sha(b)}
    data, = (z.read(k) for k in names if k.endswith('.tar'))
    assert sha(data) == TAR and len(data) == 346624
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:') as tf:
        for ent in tf:
            if ent.isdir() and ent.name == 'statements_only':
                continue
            k = ent.name
            assert ent.isreg() and re.fullmatch(r'statements_only/\w+\.lean', k) and k not in files
            files[k] = tf.extractfile(ent).read()
            assert files[k] == z.read(k)
    assert len(files) == 41
    lean = json.loads(z.read('work/archive_manifest.json'))
    assert sorted(lean, key=lambda v: v['name']) == [dict(name=k, lines=len(b.splitlines()), sha256=sha(b))
                                                    for k, b in sorted(files.items())]
    raw = b''.join(b'100644 ' + PurePosixPath(k).name.encode() + b'\0' + git_object(b'blob', b)
                   for k, b in sorted(files.items()))
    assert git_object(b'tree', raw).hex() == TREE
    print('manifest', len(manifest), 'tree', TREE)


def model(z, gp):
    # Mathematical input only: the already authenticated absolute polynomial.
    text = z.read('work/E24_provisional_reduced.txt').decode().strip()
    assert re.fullmatch(r'[x0-9 *+^\-]+', text)
    E = gp(text)
    assert E.poldegree() == 24 and E.pollead() == 1
    return E


def fields(z):
    gp = Pari()
    gp.allocatemem(512000000, 2000000000)
    ctx.prec = 320
    f = gp.Polrev(F)
    assert gp.isprime(P) and gp.polisirreducible(f) and gp.nfdisc(f) == P**2 == gp.poldisc(f)
    assert gp.polsturm(f) == 5 and gp.znorder(gp.Mod(6, P)) == P-1
    assert degrees(gp, f, 2) == (5,) and degrees(gp, f, 3) == (1, 1, 3)
    assert decomposition(gp, gp.nfinit(f), P) == [(1, 1), (1, 1), (3, 1)]
    # D10 invariant: sum of edge products on a pentagon minus the other five,
    # squared. The twelve undirected cycles pair up by complementation.
    roots = [x.real for x, mult in fmpz_poly(F).complex_roots() if x.imag == 0 and mult == 1]
    assert len(roots) == 5
    pent = []
    for q in itertools.permutations(range(1, 5)):
        a, b, c, d = q
        if a < d and 1 in (a, d):
            rr = [roots[i] for i in (0, a, b, c, d)]
            pent.append(sum(rr[i]*(rr[i-1]-rr[i-2]) for i in range(5))**2)
    assert len(pent) == 6
    res = arb_poly.from_roots(pent).unique_fmpz_poly()
    assert res is not None
    R = gp.Polrev([int(v) for v in res.coeffs()])
    gp('g=' + str(gp.Polrev(G, 'y')) + '; K=bnfinit(g,1)')
    assert gp.polisirreducible(R) and gp.nfisisom(R, gp('g')) != 0
    assert gp('K.disc') == P**4 and gp('K.index') == 6151 and gp('K.sign') == gp('[6,0]')
    assert decomposition(gp, gp('K'), P) == [(3, 1)]*2
    J = f(gp('x')-4302)
    assert all(int(J[j]) % P == 0 for j in range(3))
    unit = -(int(J[0])//P)*pow(int(J[3]), -1, P) % P
    assert unit == pow(16357, 3, P) == 36258
    # Unconditional lower quotients and narrow argument are proved in the report.
    # nfeltsign computes signs at real places, not rounded power-basis coordinates.
    assert list(gp('K.cyc')) == [6]
    for i in range(1, 6):
        assert gp(f'abs(nfeltnorm(K,K.fu[{i}]))') == 1
        assert all(c.type() == 't_INT' for c in gp(f'Vec(charpoly(K.fu[{i}]))'))
    rank = gp('matrank(Mod(matrix(6,6,i,j,if(j==6,1,(1-nfeltsign(K,K.fu[j])[i])/2)),2))')
    assert rank == 5 and list(gp('bnrinit(K,[1,vector(6,i,1)]).cyc')) == [12]
    eq = z.read('work/E24_relative_quartic.txt').decode().strip()
    assert re.fullmatch(r'[xy0-9 ()*+^/\-]+', eq)
    gp('Q=' + eq + '; a=Mod(polcoef(Q,2),g); b=Mod(polcoef(Q,0),g); d=a^2-4*b')
    assert gp('Q==lift(x^4+a*x^2+b)') and gp('matsize(nffactor(K,Q))[1]') == 1
    assert gp('poldegree(nffactor(K,Q)[1,1])') == 4 and gp('rnfdisc(K,Q)[1]') == 1
    # A square root of b in K(sqrt(d)), conjugation negating it, makes order four.
    assert gp('#nfroots(K,x^2-d)') == 0 and gp('#nfroots(K,x^2-b*d)') == 2
    E = model(z, gp)
    assert gp.nfisisom(gp('polresultant(g,Q,y)'), E) != 0 and gp.nfdisc(E) == P**16
    assert gp.polsturm(E) == 0 and decomposition(gp, gp.nfinit(E), P) == [(3, 2)]*4
    print('resolvent', R, 'rank', rank, 'C4, degree 24, local and real checks passed')
    assert gp('bnfcertify(K,1)') == 1
    print('ordinary upper C6 unconditional; narrow C12 with lower quotients')


def degrees(gp, f, ell):
    fac = gp.factormod(f, ell, 1)
    assert all(int(m) == 1 for m in fac[1])
    return tuple(sorted(int(i) for i in fac[0]))


def decomposition(gp, nf, ell):
    return sorted((int(v[2]), int(v[3])) for v in gp.idealprimedec(nf, ell))


def orient(ell, gp):
    # The norm of the two directed differences flips three edge signs.
    if ell == 2:
        x = gp('x'); f = gp.Polrev(F)
        lift, = (v for v in (x*x+2*gp.Polrev(list(bits)) for bits in itertools.product(range(2), repeat=5))
                 if all(int(c) % 4 == 0 for c in gp.Vec(f(v) % f)))
        assert lift == x*x+2*x+2
        D = -int(gp.polresultant(f, (lift-x)*(lift(lift)-x))) % 4
        assert D == 1
        return -1
    f = nmod_poly(F, ell); x = nmod_poly([0, 1], ell)
    u = x.pow_mod(ell, f); v = u.pow_mod(ell, f)
    t = -int(f.resultant((u-x)*(v-x))) % ell
    assert t in (P % ell, (-P) % ell)
    return 1 if t == P % ell else -1


def trace_table(z):
    # PARI degree-only factorizations of BOTH defining polynomials.
    gp = Pari(); gp.allocatemem(512000000)
    E = model(z, gp); f = gp.Polrev(F)
    nf = gp.nfinit(E); disc = int(gp.poldisc(E))
    orders = {(1,)*24: 1, (2,)*12: 2, (3,)*8: 3, (4,)*6: 4,
              (1,)*4+(5,)*4: 5, (6,)*4: 6, (2, 2, 10, 10): 10}
    table = {}; text = io.StringIO(); bad = []
    for ell in primerange(2, M+1):
        delta = 0
        if disc % ell:
            pat = degrees(gp, E, ell)
        else:
            bad.append(ell)
            pairs = decomposition(gp, nf, ell)
            assert all(e == (3 if ell == P else 1) for e, _ in pairs)
            pat = tuple(v for _, v in pairs)
        if ell == P:
            assert pat == (2,)*4
            order = 0; a, b = -1, 0  # twisted invariant line, not the untwisted trace
        else:
            order = orders[pat]
            split = degrees(gp, f, ell)
            assert order in {(5,): (5, 10), (1, 1, 3): (3, 6),
                             (1, 2, 2): (4,), (1,)*5: (1, 2)}[split]
            if split == (5,):
                delta = orient(ell, gp)
                a, b = (0, -1) if delta == 1 else (-1, 1)
                if order == 10:
                    a, b = -a, -b
            else:
                a, b = {1: 2, 2: -2, 3: -1, 4: 0, 6: 1}[order], 0
        table[ell] = a, b
        print(ell, order, delta, a, b, sep=',', file=text)
    assert len(table) == 148933 and table[2] == (1, -1)
    raw = text.getvalue().encode()
    assert sha(raw) == TR and raw == z.read('work/B_genuine_2M/prime_traces.csv')
    print('all prime records', len(table), TR, 'maximal order exceptions', bad)
    return table


def coefficients(z, primes):
    assert sys.byteorder == 'little' and array.array('i').itemsize == 4
    div = array.array('i', [0])*(M+1)
    for l in primes:
        div[l::l] = array.array('i', [l])*(M//l)
    a = array.array('i', [1])*(M+1); b = array.array('i', [0])*(M+1)
    for n in range(2, M+1):
        l = div[n]; j = n//l; h, k = primes[l]
        a[n], b[n] = h*a[j]+k*b[j], k*a[j]+(h+k)*b[j]
        if l != P and not j % l:
            a[n] -= a[j//l]; b[n] -= b[j//l]
    assert sha(a.tobytes()+b.tobytes()) == CO
    for i, v in enumerate([a, b]):
        assert v.tobytes() == z.read('work/B_genuine_2M/a%d.i32' % i)
    print('all coefficient pairs', CO)
    return a, b


def bessel_blocks(nmax):
    # Taylor in t=(n-mid)/mid by the ODE for K0(x(1+t)), degree 89.
    # Cauchy on |t|=1/2 costs K0(x/2), ratio at most 1/16.
    ctx.prec = 576
    h = arb.pi()/P
    lo = 1
    while lo <= nmax:
        mid = lo + lo//32
        hi = min(nmax, mid + mid//32)
        assert 32*max(mid-lo, hi-mid) <= mid
        x = mid*h; xx = x*x
        u = [x.bessel_k(0), -x*x.bessel_k(1)]
        for j in range(1, 89):
            u.append((xx*(u[j-1]+(u[j-2] if j > 1 else 0))-j*j*u[j])/(j*(j+1)))
        poly = arb_poly(u)
        err = arb(0, (x/2).bessel_k(0).upper()*16/(15*16**90))
        for n in range(lo, hi+1):
            val = poly(arb(n-mid)/mid)+err
            if n in (lo, hi):
                assert val.overlaps((n*h).bessel_k(0))
            assert val > 0
            yield n, val
        lo = hi+1


def period(a, b):
    ctx.prec = 576
    pi = arb.pi(); h = pi/P
    zeta = acb(-1, arb(3).sqrt())/2
    lookup = {pow(6, k, P): zeta**(k % 3) for k in range(P-1)}
    phase = [acb(0)] + [lookup[k]*(2*h*k).sin() for k in range(1, P)]
    totals = [acb(0), acb(0)]
    short = 620000
    for k, K in bessel_blocks(4*short):
        if k <= M and (a[k] or b[k]):
            c = phase[k % P]*K
            totals[0] += a[k]*c; totals[1] += b[k]*c
        if k % 4 == 0:
            j = k//4
            c = phase[j % P]*(2*K)
            totals[0] += a[j]*c; totals[1] += b[j]*c
    tail = sum(2*(-w*(m+1)).exp()/(1-(-w).exp()) for w, m in ((h, M), (4*h, short)))
    for sign in (1, -1):
        partial = (totals[0]+(1+sign*arb(5).sqrt())/2*totals[1])*acb(0, (arb(2)/P).sqrt())
        upper = abs(partial)+tail
        assert upper < arb('2.472e-61') and abs(partial) < tail
        print('period', sign, abs(partial).str(14), 'tail', tail.str(15), 'upper', upper.str(15))


# Local series derived from the Euler denominators. A type is its order in A5;
# 0 denotes ramification. m is the period; h bounds the multiplicity of a root.
def local_data():
    x = fmpz_poly([0, 1]); u = 1-x; v = 1-x*x
    return {(5, 1): (u**5, 1, 5), (5, 2): (u*v**2, 2, 3),
            (5, 3): (u*(1+x+x*x)**2, 3, 2), (5, 5): (1-x**5, 5, 1),
            (5, 0): (u, 1, 1), (6, 1): (u**6, 1, 6),
            (6, 2): ((1+x)**2*v**2, 2, 4), (6, 3): ((1-x**3)**2, 3, 2),
            (6, 5): (u*(1-x**5), 5, 2), (6, 0): (u**2, 1, 2)}


def hadamard(D, m, h):
    x = fmpz_poly([0, 1]); C = 1-x**m
    A, rem = divmod(C**h, D)
    assert not rem and A.degree() < m*h
    # Each residue sequence is polynomial on ALL nonnegative indices:
    # binom(j-i+h-1,h-1)=0 for 0<=j<i<=h-1.
    co = [0]*(m*(2*h-1))
    for s in range(m):
        for j in range(2*h-1):
            co[s+m*j] = sum(int(A[s+m*i])*math.comb(j-i+h-1, h-1) for i in range(h))**2
    den = C**(2*h-1)
    num = (fmpz_poly(co)*den) % x**len(co)
    return num, den


def check_locals():
    data = {key: hadamard(*param) for key, param in local_data().items()}
    x = fmpz_poly([0, 1])
    for d in (5, 6):
        assert data[d, 1][0] == fmpz_poly([math.comb(d-1, j)**2 for j in range(d)])
        assert (x+1)*(x+d*d)-(x+d)**2 == (d-1)**2*x
    assert data[5, 2][0] == (1+x)*(1+4*x*x+x**4)
    assert data[6, 2][0] == fmpz_poly([1, 4, 18, 36, 42, 36, 18, 4, 1])
    assert data[6, 5][0] == (1+x**5)*sum(x**i for i in range(5))
    for d in (5, 6):
        assert data[d, 3][0] == (1+x**3)*(1+x)**(6-d)
        assert data[d, 0][0] == (1+x)**(d-5)
    assert data[5, 5][0] == 1
    return [(key, tuple(arb_poly([int(t) for t in poly.coeffs()]) for poly in pair))
            for key, pair in data.items()]


def prime_types():
    gp = Pari(); f = gp.Polrev(F)
    labels = {(1,)*5: 1, (1, 2, 2): 2, (1, 1, 3): 3, (5,): 5}
    ans = [(p, labels[degrees(gp, f, p)] if p != P else 0) for p in primerange(2, 1000001)]
    assert len(ans) == 78498
    return ans


def weighted(r, theta, n=192):
    # Independent of formal hypergeometric power series: two scalar seeds,
    # then the transformed Gauss differential equation about the tilt.
    S, C = (2*theta).sin(), (2*theta).cos()
    z = theta.sin()**2; c = r+arb(1)/2
    f = [z.hypgeom_2f1(r, r, c), S*r*r/c*z.hypgeom_2f1(r+1, r+1, c+1)]
    assert f[0] > 1 and S > 0
    sine = [S]; cosine = [C]
    for k in range(n-1):
        s = sum(sine[k-j]*((j+1)*(j+2)*f[j+2] if j < k else 0)
                + 4*r*(cosine[k-j]*(j+1)*f[j+1]-r*sine[k-j]*f[j]) for j in range(k+1))
        f.append(-s/((k+1)*(k+2)*S))
        sine.append(2*cosine[k]/(k+1)); cosine.append(-2*sine[k]/(k+1))
    return [t*math.factorial(j)/4**j for j, t in enumerate(f)]


def rational(x):
    q = Rat(x)
    return fmpq(q.numerator, q.denominator)


def exact_square(coeff, R):
    assert len(coeff) == 49
    # Form A(u)=Q((1+u)^2) over Q and A(u)A(-u); then u=2iv/c.
    u = fmpq_poly([0, 1]); Q = fmpq_poly([rational(v) for v in coeff])
    A = Q((1+u)**2)
    B = A*A(-u)
    assert A.degree() == 96 and B.degree() == 192 and B(-u) == B
    scale = -4/(rational(R)-fmpq(1, 2))**2
    return [B[2*j]*scale**j for j in range(97)], Q


def polynomial(witness, R, t, mu, theta):
    r = arb(R); c = r-arb(1)/2
    weights, Q = exact_square(witness['coefficients'], R)
    value = arb_poly([arb(v) for v in Q.coeffs()])(-(t/c)**2)
    second = sum(arb(w)*mu[2*j] for j, w in enumerate(weights))/mu[0]
    assert second > 0 and not value.contains(0)
    factor = (r*2*theta.cos().log()).exp()*mu[0]*second.sqrt()/abs(value)
    for key, result in [('quadratic_norm_ball', second), ('normalizer_ball', value), ('ratio_ball', factor)]:
        assert result.is_finite() and result.overlaps(arb(witness[key])), key
    return factor, second


def check_error(v, n, before):
    assert v.is_finite() and (v > 0 if before else v < 0)
    assert v.overlaps(arb(n)) and v.rad() < arb('1e-194')


def frontier(z, mutate):
    ctx.prec = 2048
    data = json.loads(z.read('work/R_frontier48_results.json'))['results']
    assert len(data) == 2
    den = dict(check_locals()); primes = prime_types()
    rho = acb.zeta_zero(1); t = rho.imag; pi = arb.pi()
    assert rho.real == arb(1)/2 and arb(18).zeta_nzeros() == 1
    for d, row in zip((5, 6), data):
        B, R, N = TARGET[d]
        assert (row['B'], row['r'], row['N'], row['degree']) == (B, R, N, d)
        b = arb(B); r = arb(R); theta = (t/r).atan(); c = r-arb(1)/2
        moments = weighted(r, theta)
        wit = row['polynomial_witness']
        gain, square = polynomial(wit, R, t, moments, theta)
        print('degree', d, 'H', moments[0].str(14), 'norm squared', square.str(15), 'gain', gain.str(18))
        if mutate:
            wrong = dict(wit, coefficients=['1']+wit['coefficients'][1:])
            reject('witness '+str(d), polynomial, wrong, R, t, moments, theta)
            wrong = moments[:]; wrong[0] = arb(1)
            reject('moment scale '+str(d), polynomial, wit, R, t, wrong, theta)
        sigma = 2*b-1
        mass = sigma.zeta()**(d*d)
        for p, ty in primes:
            w = arb(p)**(-sigma)
            num, div = den[d, ty]
            mass *= num(w)*(1-w)**(d*d)/div(w)
        assert mass.overlaps(arb(row['second_mass_upper_ball'])) and mass > 1
        # Assemble directly from the contour, not the logarithmic optimizer.
        gamma = (r/2).gamma(); ge = abs((rho/2).gamma())
        excess = (gamma*theta.cos()**(-r/2))**(d-4)
        four = r.gamma()**4/(2*r).gamma()*gain*theta.cos()**(-2*r)
        target = (P*P/pi**(arb(d)/2))**c * (-d*theta*t/2).exp()/ge**d
        both = 4*target*excess*four/c*(mass/(2*(r-b))).sqrt()
        values = [(both*arb(n)**(b-r)).log() for n in [N, N-1]]
        for i, val in enumerate(values):
            check_error(val, row['log_error_N_minus_1' if i else 'log_error_N'], i)
        print('mass', mass.str(15), 'N', N, 'logs', *(v.str(19) for v in values), 'radii', *(v.rad().str(4) for v in values))
        if mutate:
            reject('one tail '+str(d), check_error, values[1]-arb(2).log(), row['log_error_N_minus_1'], True)


# New contours, new coefficient lengths. No binary grid or archived numerator
# is used to form these answers. The final comparison uses the stored balls.
JET = {136: ([2, -2, 2, 0, -1, 1], 2300000, 38, 21, 360, 290, 1024),
       536: ([-4, 6, -4, 2, 0, 1], 9200000, 38, 21, 360, 290, 1024),
       P: (F, 18000000, 29, 12, 220, 68, 512)}


def ideals(q, poly, M0):
    gp = Pari(); f = gp.Polrev(poly); K = gp.nfinit(f)
    assert gp.nfdisc(f) == q*q and gp.polsturm(f) == (5 if q == P else 1)
    bad = int(gp.poldisc(f))
    # Multiply the individual geometric factors in-place, ascending in n.
    a = array.array('I', [0])*(M0+1); a[1] = 1
    for ell in primerange(2, M0+1):
        if bad % ell:
            parts = degrees(gp, f, ell)
            assert parts in ((5,), (1, 2, 2), (1, 1, 3), (1,)*5)
        else:
            parts = tuple(sorted(t for _, t in decomposition(gp, K, ell)))
            assert parts == ((1, 1, 1) if q == P else (1, 1) if ell == 2 else (1, 2))
        for k in parts:
            power = ell**k
            for i in range(1, M0//power+1):
                a[i*power] += a[i]
    print('ideals', q, M0, sum(a), max(a), sha(a.tobytes()))
    return a


def quadrature_errors(q, M0, c, h, Y, r, n, R):
    pi = arb.pi(); o = 0 if q == P else 2
    def outer(x, angle, shift=0):
        A = arb(x)/2
        g = (q/pi**(arb(5)/2))**x * A.gamma()**(5-o)*((x+arb(1))/2).gamma()**o/pi**(o//2)
        v = angle*5/2; u = x+shift
        return (2/pi*g*angle.cos()**(-(5*A+o//2))*(-v*shift).exp()
                * (u*u/v+2*u/v**2+2/v**3))
    assert r >= c > R+2
    trunc = outer(r, arb(1)/8)*5**5*arb(M0)**(arb(5)/4-r)
    alias = 32*(outer(3, arb(1))*arb(R)**(n-1)/((2*pi*h*(c-3)).exp()-1)
                + outer(c+20, arb(1))/((2*pi*h*20).exp()-1))
    mesh = 32*outer(c, arb(27)/20, Y)
    return trunc, alias, mesh


def moment_matrix(a, c, Y):
    from flint import arb_mat
    # Taylor about integer b, u=12*(b-m)/b. For all |u|<=1,
    # Lagrange integral remainder <= (c+Y)_k/k! 12^-k (12/11)^(c+k).
    A = []; centers = []; lo = 1
    while lo < len(a):
        b = lo + lo//12; hi = min(len(a)-1, b+b//12)
        assert 12*max(b-lo, hi-b) <= b
        total = sum(a[lo:hi+1]); k = 1
        if lo != hi:
            while (total*math.comb(c+Y+k-1, k)*12**c*10**(256 if c == 29 else 490) > b**c*11**(c+k)):
                k += 1
        else:
            assert b == lo
        sums = [0]*k
        for i in range(lo, hi+1):
            if a[i]:
                d = b-i; val = a[i]
                for j in range(k):
                    sums[j] += val; val *= d
        centers.append(b)
        A.append([arb(v*12**j)/b**(c+j) for j, v in enumerate(sums)])
        lo = hi+1
    length = max(map(len, A))
    print('moment shape', len(A), length)
    return centers, arb_mat([row+[0]*(length-len(row)) for row in A])


def mesh_values(a, c, Y, h):
    from flint import acb_mat
    centers, A = moment_matrix(a, c, Y)
    block = 128
    bases = [acb(0, -arb(b).log()/h) for b in centers]
    error = arb(0, arb(len(bases))/10**(256 if c == 29 else 490))
    for i in range(0, Y*h+1, block):
        cells = list(range(i, min(i+block, Y*h+1)))
        basis = []
        for j in cells:
            w = acb(c, arb(j)/h); row = [acb(1)]
            for k in range(1, A.ncols()):
                row.append(row[-1]*(w+(k-1))/(12*k))
            basis.append(row)
        vals = acb_mat(basis)*A.transpose()
        for ix, j in enumerate(cells):
            val = sum((vals[ix, l]*(j*ph).exp() for l, ph in enumerate(bases)), acb(0))
            assert val.is_finite()
            yield j, val+acb(error, error)


def numerator(q):
    ctx.prec = 1152 if q == P else 2112
    poly, M0, c, h, Y, r, n = JET[q]
    R = math.isqrt(n-1)+1
    errors = quadrature_errors(q, M0, c, h, Y, r, n, R)
    print(q, 'analytic errors', *(v.str(9) for v in errors))
    err = arb(0, sum(errors).upper())
    a = ideals(q, poly, M0)
    pi = arb.pi(); rho = acb.zeta_zero(1); point = acb(0)
    out = [arb(0) for _ in range(n)]
    for j, value in mesh_values(a, c, Y, h):
        w = acb(c, arb(j)/h)
        base = value*w*(w-1)*(w*(arb(q).log()-5*pi.log()/2)).exp()/(2*pi*h)
        if q == P:
            base *= (w/2).gamma()**5
            # On the critical line the point kernel is real after pairing nodes.
            point += (base*2*(w-arb(1)/2)/((w-arb(1)/2)**2+rho.imag**2)).real*(2 if j else 1)
        else:
            base *= (w/2).gamma()**3*((w+1)/2).gamma()**2/pi
        for t, sign in ((w-2, 1), (w+1, -1)):
            fac = sign*R/t
            term = base*(2 if j else 1)/t
            for k in range(n):
                out[k] += term.real
                term *= fac
        if j % 1024 == 0:
            print(q, 'node', j)
    print(q, 'max numeric radius', max(t.rad().upper() for t in out).str(6))
    if q == P:
        ctx.cap = 2
        assert rho.real == arb(1)/2 and arb(18).zeta_nzeros() == 1
        derivative = acb_series([rho, 1]).zeta()[1]*(rho/2).gamma()*(-rho*pi.log()/2).exp()*rho*(rho-1)
        assert abs(derivative) > arb('0.00276')
        value = (point.real+err) if isinstance(point, acb) else (point+err)
        bound = abs(value/derivative)
        assert bound < arb('1e-55')
        print('critical numerator', value.str(14), 'derivative', abs(derivative).str(15), 'residue', bound.upper().str(14))
    return [v+err for v in out]


def jet_convention(n, R, length):
    assert R == 1+math.isqrt(n-1) and length == n


def compare_jet(z, q, H):
    n = len(H); R = math.isqrt(n-1)+1
    ctx.prec = 8192 if n == 1024 else 3800
    ctx.cap = n
    prefix = 'work/B_'+('even41959_512' if q == P else 'deep%d_1024' % q)
    other = json.loads(z.read(prefix+'/HB%d_jets.json' % q))
    jet_convention(JET[q][-1], R, n)
    assert n == other['NMAX'] == len(other['coefficients'])
    assert all(h.overlaps(arb(b)*(arb(R)/other['RMAX'])**k) for k, (h, b) in
               enumerate(zip(H, other['coefficients'])))
    # Unscaled division followed by a SINGLE rescaling at each requested n.
    s = arb_series([2, 1])
    f = (s/2).gamma()*s.zeta()*s*(s-1)*(-s*arb.pi().log()/2).exp()
    assert f[0].overlaps(arb.pi()/3)
    g = arb_series([v/R**j for j, v in enumerate(H)])*(1/f)
    rows = json.loads(z.read(prefix+'/U%d_norms.json' % q))['rows']
    assert rows[-1]['n'] == n
    for row in rows:
        m = row['n']; rad = math.isqrt(m-1)+1
        assert rad == row['R']
        norm = sum((g[k]*rad**k)**2 for k in range(m)).log()/2
        assert norm.is_finite() and norm.rad() < arb('1e-10') and norm.overlaps(arb(row['lognorm']))
        if m in (256, 512, 1024):
            print('norm', q, m, rad, norm.str(22))
    print('matched', n, 'numerator intervals and', len(rows), 'rows for', q)


def finite_group():
    # SL(2,5) on nonzero vectors is the degree-24 coset action. Recover the
    # order from cycle lengths and verify the spin induction by restriction.
    points = set(itertools.product(range(5), repeat=2))-{(0, 0)}
    hist = {}
    for a, b, c, d in itertools.product(range(5), repeat=4):
        if (a*d-b*c) % 5 != 1:
            continue
        seen = set(); lengths = []
        for x, y in points:
            if (x, y) in seen:
                continue
            k = 0
            while (x, y) not in seen:
                seen.add((x, y)); k += 1
                x, y = (a*x+b*y) % 5, (c*x+d*y) % 5
            lengths.append(k)
        pat = tuple(sorted(lengths)); hist[pat] = hist.get(pat, 0)+1
    assert hist == {(1,)*24: 1, (2,)*12: 1, (3,)*8: 20, (6,)*4: 20,
                    (4,)*6: 30, (1,)*4+(5,)*4: 24, (2, 2, 10, 10): 24}
    x = fmpz_poly([0, 1]); seq = [1+0*x, x]
    for _ in range(4):
        seq.append(x*seq[-1]-seq[-2])
    assert seq[4] == x**4-3*x**2+1
    assert seq[5](2) == 6 and seq[5](-2) == -6
    assert seq[5] % (x*(x*x-1)) == 0 and (seq[5]-1) % (x*x+x-1) == 0
    assert (seq[5]+1) % (x*x-x-1) == 0
    assert 2*6**2+48 == 120
    for d, expected in [(1, (0, 1, 1)), (3, (2, 1, 1)), (5, (2, 2, 2))]:
        inertia = [(d-2*i) % 3 for i in range(d+1)]
        assert tuple(inertia.count(k) for k in range(3)) == expected
        assert (-1)**((d+1)//2+sum(expected[1:])) == {1: -1, 3: 1, 5: -1}[d]
    # Norm and indicator identities for b=psi^2(V), before averaging.
    b = x*x-2
    assert b*b == seq[4]-x*x+3 and b(b) == seq[4]-x*x+1
    assert seq[2]**2 == seq[4]+x*x
    assert [j for j in range(1, 5) if (j-1)**2 <= j] == [1, 2]
    # The prime average of the local geometric series, then strip vs line.
    for l in [2, 3, 5, P]:
        num = l-1-l*(1-x)**2
        assert num == -1+2*l*x-l*x**2
        assert (num*fmpz_poly(list(range(1, 10)))) % x**9 == fmpz_poly([-1]+[(l-1)*j for j in range(2, 10)])
        t = arb(l).sqrt()
        assert (2*l-2*t).overlaps((l-1)*t*2/(t+1))
    y = Rat(9, 16)
    assert Rat(1, 2) < -1+4*y-2*y*y < Rat(4, 5)
    assert arb(4)/5 < 2/(arb(2).sqrt()+1)


def carrier(sign, tail_multiplier=1):
    ctx.prec = 320
    theta = (arb(1)/4).atan(); pi = arb.pi(); N = arb(P)
    C = arb(0)
    for y, w in [(2/N, arb(1)/2), (1/(2*N), arb(-2))]:
        y2 = 1/(N*y*(1+w*w))
        assert (5*y2).contains(2)
        coeff = 1/(2*(pi*(theta.cos()-abs(w)*theta.sin()))**2)
        C += coeff*(y**(-arb(3)/2)+y2**(-arb(3)/2))
        for s in (acb(2), acb(arb(3)/7, arb(9)/5)):
            def B(t, u, v):
                a = (t+1)/2
                return u*v.sqrt()*(N.sqrt()*v)**(-t)*acb(-u*u).hypgeom_2f1(a, a, arb(3)/2, ab=True)
            one = B(s, w, y); two = B(1-s, -w, y2)
            assert abs(one) > 0 and (one+sign*two).contains(0)
    C *= arb(2).zeta()**2/(pi*theta)*tail_multiplier
    assert C < 19152917
    tail = [C*(-theta*T).exp() for T in (700, 1000)]
    assert tail[0] < arb('6.416e-68') and tail[1] < arb('7.751e-100')
    print('vertical', C.str(16), *(v.str(16) for v in tail))


def decoy(det):
    x = fmpz_poly([0, 1])
    # Reduce the cubic character exponent and check the binomial Euler identity.
    # Work modulo the cubic character relation: x models the value omega(l).
    for j in (0, 1, 2):
        chi = x**j
        assert (det*chi**4-chi) % (x**3-1) == 0
        assert (det-1)*chi**2 % (x**3-1) == 0
    assert (1-x**2)*(1+det*x**2) == 1-x**4
    assert orient(2, Pari()) == -1


def small():
    ctx.prec = 320
    finite_group(); check_locals(); carrier(1); decoy(1)
    pi = arb.pi(); frame = 1-3*(-2*pi*(arb(3).sqrt()-1)/3).exp()
    assert arb('0.35247076600922620') < frame < arb('0.35247076600922621')
    assert (P//3, P**2//3) == (13986, 586852560)
    assert 8*arb(2).zeta()**4/arb(3).sqrt() < 64
    lhs = 64*14**36*35**70
    assert lhs < 2**512
    for q in (136, 536):
        assert 1 < q/(4*pi*pi) < 14
    dist = abs(acb.zeta_zero(1)-2)
    assert 14 < dist < 15 and math.isqrt(196-1)+1 == 14 and math.isqrt(197-1)+1 == 15
    # The m=2 shifted obstruction is (s-1)^2, not a constant.
    s = fmpq_poly([0, 1])
    assert fmpq(9, 8)+(s+fmpq(1, 2))*(s-fmpq(5, 2))/2 == (s-1)**2/2
    print('frame', frame.str(20), 'integer endpoint bits', lhs.bit_length())


def reject(label, check, *args):
    try:
        check(*args)
    except AssertionError:
        print('rejected', label)
        return
    raise AssertionError('survived: '+label)


def require_hash(data, h):
    assert sha(data) == h


def mutants(z):
    for bad in ('../x', '/x', 'A/../../x', 'a\\b', 'a/b:c'):
        reject('unsafe '+bad, safe, bad, 0)
    reject('symlink', safe, 'a', stat.S_IFLNK)
    for tag, blob, digest in [('orientation', z.read('work/B_genuine_2M/prime_traces.csv'), TR),
                              ('ledger', b''.join(z.read('work/B_genuine_2M/a%d.i32' % i) for i in [0, 1]), CO)]:
        require_hash(blob, digest)
        reject(tag, require_hash, blob[:5]+bytes([blob[5]^1])+blob[6:], digest)
    reject('Fricke sign', carrier, -1)
    reject('doubled vertical error', carrier, 1, 2)
    reject('decoy determinant sign', decoy, -1)
    reject('NaN interval', check_error, arb('nan'), '0', True)
    reject('reversed cutoff', check_error, arb(1), '1', False)
    reject('nonisolated sign', check_error, arb(0, 1), '0', False)
    reject('old witness', exact_square, ['1']*17, '20')
    # Undefined state at the wrong radius is not a small column.
    jet_convention(512, 23, 512)
    reject('n+1', jet_convention, 512, 23, 513)
    reject('floor radius', jet_convention, 512, 22, 512)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('archive', type=Path, nargs='?', help='defaults to the sole ZIP in the current directory')
    ap.add_argument('--selftest', action='store_true', help='run mutation suite and both independent moment evaluations')
    sections = ['small', 'fields', 'period', 'frontier', '136', '536', '41959']
    ap.add_argument('--part', action='append', choices=sections, help='select restart sections, repeatable')
    opts = ap.parse_args()
    if not __debug__:
        raise RuntimeError('assertions required')
    if opts.archive is None:
        candidates = list(Path.cwd().glob('*.zip'))
        if len(candidates) != 1:
            ap.error('pass the pinned certificate ZIP explicitly')
        opts.archive = candidates[0]
    payload = opts.archive.read_bytes(); require_hash(payload, PIN)
    with zipfile.ZipFile(io.BytesIO(payload)) as z:
        custody(z)
        tasks = opts.part or (['small', 'frontier'] if opts.selftest else sections)
        if opts.selftest:
            mutants(z)
        for part in tasks:
            started = time.monotonic()
            if part == 'small':
                small()
            elif part == 'fields':
                fields(z)
            elif part == 'period':
                period(*coefficients(z, trace_table(z)))
            elif part == 'frontier':
                frontier(z, opts.selftest)
            else:
                q = int(part); compare_jet(z, q, numerator(q))
            print('PASS', part, round(time.monotonic()-started, 3), flush=True)
    print('PASS independent checks:', ', '.join(tasks))


if __name__ == '__main__':
    main()
