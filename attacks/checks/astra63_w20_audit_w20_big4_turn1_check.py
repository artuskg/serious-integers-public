#!/usr/bin/env python3
"""Independent BIG4 T1 audit. Python >=3.10, PARI/GP with modular forms.
Run: python3 -I -B checker.py --selftest [certificate.zip] on the assigned worker.
One ZIP in the current directory is selected if the argument is omitted. No
extraction, execution or import of delivered code. No proof-assistant claims.
"""
import argparse
from array import array
from bisect import bisect_left
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
from itertools import product, combinations
from math import gcd, lcm, prod, isqrt, comb
from pathlib import Path
import gzip
import json
import re
import stat
import subprocess
import sys
import tarfile
import zipfile

N, M, DEGREE = 53130, 1997346, 1579253760  # degree is a supplied input ONLY
BAD = (2, 3, 5, 7, 11, 23)
ZIP = 'd02fefeddf90abfe410e0336930c4da379aa2f4945533eb05f948cfc20595bb2'
TAR = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
LEAN_SET = 'e0531876de8a6ccc8bda89b9e9728a84606cd9dd6ca7f6cac56aff281c09f416'
LOG = 'decae14e8dc196a086be1c7156d475861025fc33f6b305f2ade22e4f5b9c40d1'
COEF = '736f3364320c639d33669cfb238f096abb4f98fe8b2e64bb0278371b2f420207'


class Failure(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Failure(reason)


class Controls:
    def __init__(self, active):
        self.active, self.names = active, []

    def reject(self, name, reason, fn, *args):
        if not self.active:
            return
        try:
            fn(*args)
        except Failure as exc:
            require(str(exc) == reason, f'{name}: wrong rejection: {exc}')
            self.names.append(name)
        else:
            raise Failure('mutation escaped: ' + name)


def digest(b):
    return sha256(b).hexdigest()


def gp(source):
    # No startup file. Even when gp exits 0, reject diagnostics or partial output.
    run = subprocess.run(['gp', '-fq', '-s', '512M'], text=True, capture_output=True,
                         input=source + '\nprint("DONE")\n')
    if run.stderr or run.returncode:
        raise Failure('GP error: ' + run.stderr[:500])
    rows = run.stdout.splitlines()
    require(rows and rows[-1] == 'DONE', 'GP truncated')
    return [json.loads(line) for line in rows[:-1]]


def safe_name(n, mode):
    require(n.startswith('W20-BIG4-6PRO/') and
            all(c not in ('.', '..') and re.fullmatch(r'[a-zA-Z0-9_.-]+', c)
                for c in n.split('/')), 'unsafe member')
    require(stat.S_ISREG(mode), 'special file')


def check_table(data, manifest):
    pairs = [s.split('  ', 1) for s in manifest.decode().splitlines()]
    require(len(pairs) == len(data) == 100 and
            {n: h for h, n in pairs} == {n: digest(v) for n, v in data.items()},
            'manifest mismatch')


def check_lean(files):
    items = sorted(f'{digest(v)}  {k}\n' for k, v in files.items())
    require(len(items) == 41 and digest(''.join(items).encode()) == LEAN_SET, 'source set')


def custody(raw, ctl):
    require(len(raw) == 3222306 and digest(raw) == ZIP, 'outer seal')
    with zipfile.ZipFile(BytesIO(raw)) as z:
        names = z.namelist()
        require(len(names) == 101 == len({s.lower() for s in names}), 'member set')
        for i in z.infolist():
            safe_name(i.filename, i.external_attr >> 16)
            require(i.filename == i.orig_filename and not i.flag_bits & 1 and
                    not any(s.startswith(i.filename + '/') for s in names), 'name collision')
        require(sum(i.file_size for i in z.infolist()) == 3205714, 'expanded bytes')
        data = {n.split('/', 1)[1]: z.read(n) for n in names}  # CRC checked on complete read
    table = data.pop('CHECKSUMS.txt')
    check_table(data, table)
    require(digest(data['REPORT.md']) == '3f06e6e98d53912fe44309d4727e3d195ab5cfeaa494cd97cef6cf179d9cedc9'
            and digest(data['verify.py']) == '6bf6962c9cfe0e14f8e84e0799ae284b38ef53c31437e24199e5309a87ed938b',
            'detached pins')
    b = data['statements_only.tar']
    require(len(b) == 346624 and digest(b) == TAR, 'tar seal')
    with tarfile.open(fileobj=BytesIO(b), mode='r:') as t:
        entries = t.getmembers()
        require(len(entries) == 42 and all((i.isdir() and i.name == 'statements_only') or
                (i.isfile() and re.fullmatch(r'statements_only/\w+\.lean', i.name))
                for i in entries), 'tar members')
        lean = {i.name: t.extractfile(i).read() for i in entries if i.isfile()}
    check_lean(lean)
    require(lean == {k: v for k, v in data.items() if k.endswith('.lean')}, 'tar vs zip')
    b = data['REPLAY_python.log']
    require(len(b) == 20015 and digest(b) == LOG and b == data['REPLAY_optimized.log'], 'logs')
    log = json.loads(b)
    counts = [len(log[k]['negative_controls']) for k in ('geometry', 'LP', 'mass', 'extra_geometry')]
    require(counts == [6, 2, 5, 4] and log['eta']['negative_controls'] == 19 and
            log['Gate_C_closed'] == 0 and not log['D_or_radius_at_53130_computed'], 'primary census')
    root = 'W20-BIG4-6PRO/'
    ctl.reject('parent path', 'unsafe member', safe_name, root+'../file', stat.S_IFREG)
    ctl.reject('link', 'special file', safe_name, root+'file', stat.S_IFLNK)
    ctl.reject('changed report', 'manifest mismatch', check_table, dict(data, **{'REPORT.md': b''}), table)
    ctl.reject('deleted source', 'source set', check_lean, dict(list(lean.items())[1:]))
    print('custody 101/100/41, archived negative controls 36, log', LOG, flush=True)
    return data, log


def divisors(n):
    lo = [i for i in range(1, isqrt(n)+1) if n % i == 0]
    return lo + [n//i for i in reversed(lo) if i*i != n]


def primes(limit):
    keep = bytearray([1])*(limit+1)
    for p in range(2, isqrt(limit)+1):
        if keep[p]:
            keep[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i in range(2, limit+1) if keep[i]]


def check_records(records, good):
    require([r[0] for r in records] == good and len(good) == 148743, 'prime census')
    for p, a, pts in records:
        require(type(p) is type(a) is int and a*a <= 4*p, 'Hasse bound')
        for tw, x, y, r in pts:
            require(all(type(v) is int for v in (tw, x, y, r)) and tw in (0, 1) and
                    0 <= x < p and 0 <= y < p and 1 <= r <= p+1+isqrt(4*p), 'point syntax')


POINTS = r'''
checkpts(v)={
  my(p,a,d,F,P,tw,n=0,ok=1);
  for(i=1,#v,
    p=v[i][1]; a=v[i][2]; d=2;
    while(kronecker(d,p)!=-1,d++);
    for(j=1,#v[i][3],
      P=v[i][3][j]; tw=if(P[1],d,1);
      F=ellinit([0,-(48234375+48234496)*tw,0,48234375*48234496*tw^2,0],p);
      if(!ellisoncurve(F,[P[2],P[3]]) || ellorder(F,[P[2],P[3]])!=P[4],ok=0);
      n++
    )
  ); [ok,n]
};
'''


def point_checks(records):
    # Integer lists only; no archive strings become GP source.
    ops = ['print(checkpts(' + json.dumps(records[i:i+500], separators=(',', ':')) + '))'
           for i in range(0, len(records), 500)]
    rows = gp(POINTS + '\n'.join(ops))
    require(len(rows) == len(ops) and all(r[0] == 1 for r in rows), 'exact orders')
    return sum(r[1] for r in rows)


def euler_product(limit, ap):
    # Each n is assigned from its largest prime power and a coprime prefix.
    a = array('i', [0])*(limit+1)
    a[1] = 1
    for p in sorted(ap):
        old, cur, pk = 1, ap[p], p
        while pk <= limit:
            for j in range(1, limit//pk+1):
                if j % p:
                    a[j*pk] = a[j]*cur
            old, cur = cur, ap[p]*cur - (0 if p in BAD else p*old)
            pk *= p
    return a


def array_pin(a):
    out = a[:]
    require(out.itemsize == 4, 'int32')
    if sys.byteorder != 'little':
        out.byteswap()
    require(digest(out.tobytes()) == COEF, 'coefficient seal')


def prime_match(rec, a):
    require(all(a[p] == ap for p, ap, _ in rec), 'GP trace')


def coefficients(data, ctl):
    records = [json.loads(line) for line in gzip.decompress(data['data/pointcounts.jsonl.gz']).splitlines()]
    ps = primes(M)
    good = [p for p in ps if p not in BAD]
    check_records(records, good)
    # Second model uses the translated roots (-48234496,-121,0) as in the comparison.
    iv, iv2, same, values = gp(r'''
E=ellinit([1,-24117218,0,145410048000000,0]);
H=ellinit([1,(48234496+121-1)/4,0,121*48234496/16,0]);
print([E.c4,E.disc,ellglobalred(E)[1]]);print([H.c4,H.disc,ellglobalred(H)[1]]);
u=ellan(E,1997346);print(u==ellan(H,1997346));print(u);
''')
    require(iv == iv2 == [2326560768014641, 2**34*3**4*5**12*7**6*11**4*23**2, N]
            and gcd(*iv[:2]) == 1 and same == 1 and len(values) == M, 'two models')
    a = array('i', [0]); a.extend(values)
    array_pin(a)
    prime_match(records, a)
    bad = dict(zip(BAD, [1,-1,1,-1,-1,1]))
    require(all(a[p] == v for p,v in bad.items()), 'bad factors')
    rebuilt = euler_product(M, {**bad, **{p:v for p,v,_ in records}})
    require(a == rebuilt, 'all Euler coefficients')
    npts = point_checks(records)
    require(npts == 149605, 'point census')
    p, ap, pts = next(r for r in records if r[2])
    tw, x, y, r = pts[0]
    ctl.reject('missing tail', 'prime census', check_records, records[:-1], good)
    ctl.reject('wrong trace', 'GP trace', prime_match, [(p,ap+1,pts)], a)
    ctl.reject('wrong order', 'exact orders', point_checks, [[p,ap,[[tw,x,y,r+1]]]])
    ctl.reject('wrong point', 'exact orders', point_checks, [[p,ap,[[tw,x,(y+1)%p,r]]]])
    rebuilt[13**2] += 13
    ctl.reject('omit good Euler tail', 'coefficient seal', array_pin, rebuilt)
    print('PARI two models, traces, orders, coefficient digest', iv, len(good), npts, COEF, flush=True)
    return a


def jump(prefix, k, t, before, at):
    target = (DEGREE+k-1)//k
    require(t == bisect_left(prefix, target) and t < len(prefix) and
            prefix[t-1] == before < target <= at == prefix[t], 'jump or predecessor')


def good_count(t):
    return sum((-1)**sum(d % p == 0 for p in BAD)*(t//(d*d)) for d in divisors(N))


def inverse_label(i, d):
    require(d == gcd(i, N) and gcd(i//d, N) == 1, 'not good label')


def cap_gate(k, s):
    require(k*s >= DEGREE, 'mass insufficient')


def masses(data, log, a, ctl):
    require((M-1)**3 < N**4 <= M**3, 'ceiling')
    ds = divisors(N)
    names = ('one', 'all', 'good_all', 'good_one')
    sums = {k: array('q', [0]) for k in names}
    nz, counts = [0]*4, [0]*4
    trade = json.loads(data['records/tradeoffs.json'])
    want = {row['t'] for row in trade['windows']} | {55296, N//3, M}
    snapshots = {}
    mult = {d: len(divisors(d)) for d in ds}
    for i in range(1, M+1):
        d = gcd(i, N)
        weights = (1, mult[d], int(gcd(i//d, N) == 1), int(d == 1))
        v = abs(a[i])
        for j, key in enumerate(names):
            w = weights[j]
            counts[j] += w
            nz[j] += w*(v == 0)
            prefix = sums[key]
            prefix.append(prefix[-1]+v*w)
        if i in want:
            snapshots[i] = [(counts[j], sums[k][-1], nz[j], (DEGREE+sums[k][-1]-1)//sums[k][-1])
                            for j,k in enumerate(names)]
    require(snapshots[55296][0] == (55296,2991530,4547,528) and
            snapshots[N//3][1] == (55280,1064133,4377,1485), 'old windows')
    require(snapshots[M][:3] == [(M,622718744,164811,3),(6236290,1205085796,513928,2),
                                (1239519,516804116,102313,4)], 'wide windows')
    for r in trade['windows']:
        t = r['t']
        for j, k in enumerate(names):
            length, total, zeros, cap = snapshots[t][j]
            require((length,total,zeros,cap) == (r.get(k+'_coordinates',t),r[k+'_S'],
                    r[k+'_J'],r[k+'_S_min_K']), 'trade window')
        require(sum(sums['one'][t//d] for d in ds) == sums['all'][t] and
                sum(sums['good_one'][t//d] for d in ds) == sums['good_all'][t] and
                snapshots[t][2][0] == good_count(t), 'independent divisor sums')
    for k, rows in trade['boundaries'].items():
        for r in rows:
            jump(sums[k], r['K'], r['first_t'], r['S_before'], r['S_at'])
    found = []
    for r in log['mass']['boundaries']:
        k,b,t = r['type'],r['K'],r['t']
        jump(sums[k], b, t, r['before'], r['at'])
        require(r['required'] == (DEGREE+b-1)//b and
                r['kappa'] == (None if k == 'one' else str(F(t,N))), 'reported threshold')
        found.append((k,b))
    require(sorted(found) == sorted((k,b) for k in names[:3] for b in (2,3,4,8,16,118,528,1485)
                                    if sums[k][-1]*b >= DEGREE), 'boundary coverage')
    # Comparison row 21: these, not the two wide aggregated totals, are published jumps.
    for k,t,before,at,count in [(118,97119,13383461,13383533,303204),
                                (16,372074,98703303,98703467,1161705),
                                (2,1503534,789626780,789628748,4694459)]:
        jump(sums['all'], k, t, before, at)
        require(sum(t//d for d in ds) == count, 'labels at jump')
    require([good_count(t) for t in [17710,22225,22226]] == [10991,13792,13793], 'good rank')
    require(all(a[d*j*j] for d in ds for j in range(1,isqrt(M//d)+1)), 'square kernel')
    require(a[19] == 0 and sum(M//(19**j)-M//(19**(j+1)) for j in range(1,6,2)) == 99867,
            '19-adic zeros')
    ctl.reject('off by one', 'jump or predecessor', jump, sums['all'],16,372073,98703303,98703467)
    ctl.reject('corrupt lower endpoint', 'jump or predecessor', jump, sums['all'],118,97119,13383533,13383533)
    ctl.reject('bad square retained', 'not good label', inverse_label, 4, 2)
    ctl.reject('mass one', 'mass insufficient', cap_gate, 118, snapshots[55296][0][1])
    ctl.reject('mass all', 'mass insufficient', cap_gate, 118, snapshots[N//3][1][1])
    print('windows', snapshots[M], 'jumps (primary, trade)', len(found),
          sum(map(len, trade['boundaries'].values())), flush=True)


def dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def matrix_product(a, b):
    return [[dot(r,c) for c in zip(*b)] for r in a]


def sig(x):
    return (x > 0)-(x < 0)


def certificate(a, c, t, u, value):
    require(len(u) == len(a) and max(map(abs,u)) <= 1, 'box')
    require(dot(c,u) == 0, 'competitor')
    require(sum(abs(x-t*y) for x,y in zip(a,c)) == value == dot(a,u), 'duality')
    z = sum((sig(x)*t*y-2*max(0,sig(x)*t*y-abs(x)) if x else -abs(t*y))
            for x,y in zip(a,c))
    loss = sum(abs(x)*(1-sig(x)*v) for x,v in zip(a,u))
    require(sum(map(abs,a))-value == loss == z, 'support defect')


def independent_lp(a, c, r, ctl):
    # Quantile with masses |c|; allocate free slack sequentially, not pro rata.
    pairs = sorted((F(x,y),abs(y)) for x,y in zip(a,c) if y)
    total = sum(w for _,w in pairs)
    left = 0
    for t,w in pairs:
        left += w
        if 2*left >= total:
            break
    res = [x-t*y for x,y in zip(a,c)]
    value = sum(map(abs,res))
    u = list(map(sig,res))
    gap = -dot(c,u)
    for j,y in enumerate(c):
        if not res[j] and y:
            u[j] = max(-1,min(1,F(gap,y)))
            gap -= u[j]*y
    certificate(a,c,t,u,value)
    # Also test the archived witnesses verbatim against the independently built forms.
    certificate(a,c,F(r['minimizer']),list(map(F,r['dual'])),F(r['D']))
    s = sum(map(abs,a))
    b = -sum(sig(x)*y for x,y in zip(a,c))
    cap = sum(abs(y) for x,y in zip(a,c) if not x)
    require((value == s) == (abs(b) <= cap) and
            (s,value,s-value,b,cap,a.count(0)) == (r['S'],F(r['D']),F(r['deficit']),
            r['zonotope_target'],r['zonotope_capacity'],r['zeros']), 'LP scalars')
    proj = [x-F(dot(a,c),dot(c,c))*y for x,y in zip(a,c)]
    require(dot(a,proj)/max(map(abs,proj)) == F(r['euclidean_projection_certificate']), 'projection')
    ident = f"{r['target']}/{len(a)}"
    ctl.reject('LP box '+ident, 'box', certificate, a,c,t,[2]+u[1:],value)
    ctl.reject('LP zero '+ident, 'duality', certificate, a,c,t,[0]*len(a),value)
    alt = u[:]; alt[0] = 1 if u[0] != 1 else 0
    ctl.reject('LP competitor '+ident, 'competitor', certificate, a,c,t,alt,value)
    return (s, str(value), str(t), b, cap)


def small_spaces(log, ctl):
    old, forms, signs, curves, iv = gp(r'''
f=mfinit([22,2],1);D=matdiagonal([1,2]);V=mfcoefs(f,12)*D;
rows(A)=vector(2,i,Vec(A[,i]));
w=mfatkininit(f,2); print([mfdim(f),mfdim([22,2],0),rows(V),rows(D^-1*mfheckemat(f,2)*D),rows(D^-1*w[2]*D),w[3]]);
h=mfinit([37,2],0);v=mfeigenbasis(h);fr=mfatkininit(h,37);
print(vector(#v,i,Vec(mfcoefs(v[i],124))));print(vector(#v,i,mfcoef(mfatkin(fr,v[i]),1)));
e=[ellinit([0,0,1,-1,0]),ellinit([0,1,1,-23,-50])];print(vector(2,i,concat([0],ellan(e[i],124))));
print(vector(2,i,[e[i].c4,e[i].disc,ellglobalred(e[i])[1]]));
''')
    g, new, basis, U, W, scale = old
    h = [0]+eta_tail([1,11],[2,2],12)
    require((g,new,scale) == (2,0,1) and basis == [h,[2*h[i//2] if i%2 == 0 else 0 for i in range(13)]],
            'oldbasis')
    require(U == [[-2,-1],[2,0]] and W == [[0,1],[1,0]], 'old matrices')
    WU, UW = matrix_product(W,U), matrix_product(U,W)
    require([r[0] for r in WU] == [basis[1][2],basis[0][2]], 'ordered row')
    ctl.reject('swapped WU','ordered row',require,[r[0] for r in UW] == [basis[1][2],basis[0][2]],'ordered row')
    o = [[2*(i==j)-2*W[i][j]-WU[i][j] for j in range(2)] for i in range(2)]
    require(o == log['geometry']['N22_operator'] == [[0,-2],[0,3]] and
            o == [[(i==j)+UW[i][j] for j in range(2)] for i in range(2)], 'invisible operator')
    require(iv == [[48,37,37],[1120,37**3,37]] and sorted(forms) == curves and
            [v[2] for v in curves] == [-2,0] and sorted(signs) == [-1,1] and
            all(w == -v[37] for w,v in zip(signs,forms)), 'level 37 basis')
    rows = log['LP']['rows']
    require([(r['target'],r['window'],r['M']) for r in rows] ==
            [(i,k,m) for i in range(2) for k,m in [('one',12),('one',124),('all',127)]], 'LP census')
    out = []
    for r in rows:
        i,m = r['target'],r['M']
        a,c = curves[i][1:m+1],curves[1-i][1:m+1]
        if m == 127:
            # Sign-normalize the second block by the target's actual Fricke eigenvalue.
            a,c = a[:3]+a, c[:3]+[-x for x in c]
        out.append(independent_lp(a,c,r,ctl))
    require(F(out[1][1])/F(log['LP']['projection_bound']) == F(17435840,7615003) > 2, 'finite gain')
    print('old operator', o, 'level 37 (S,D,t,b,cap)', out, flush=True)


def genus(ps):
    # Count elliptic fixed points by roots mod p; used only at small primes.
    a = prod(sum((i*i+1)%p == 0 for i in range(p)) for p in ps)
    b = prod(sum((i*i+i+1)%p == 0 for i in range(p)) for p in ps)
    return 1 + F(prod(p+1 for p in ps),12)-F(a,4)-F(b,3)-F(2**len(ps),2)


def level33(ctl):
    # Unlike level 22 this is an old block *with a new elliptic target*.
    g, h, basis, u, w11, w33, t2 = gp(r'''
m=mfinit([33,2],1);D=matdiagonal([1,3,1]);
rows(A)=vector(3,i,Vec(A[,i]));
right(A)=rows(D^-1*A*D);
print(mfdim(m));print(mfdim([33,2],0));print(rows(mfcoefs(m,12)*D));
print(right(mfheckemat(m,3)));print(right(mfatkininit(m,11)[2]));
print(right(mfatkininit(m,33)[2]));print(right(mfheckemat(m,2)));
''')
    b = [0]+eta_tail([1,11],[2,2],12)
    require((g,h)==(3,1) and basis[:2]==[b,[3*b[j//3] if j%3==0 else 0 for j in range(13)]]
            and basis[2][:4]==[0,1,1,-1], 'level 33 basis')
    require(t2==[[-2,0,0],[0,-2,0],[0,0,1]] and w11==[[-1,0,0],[0,-1,0],[0,0,-1]],
            'independent scalar projector')
    wu = matrix_product(w33,u)
    op = [[-3*x+y+z for x,y,z in zip(X,Y,Z)] for X,Y,Z in zip(w11,w33,wu)]
    require(op==[[0,-1,0],[0,4,0],[0,0,3]], 'nonprojector')
    # Allowed rows at kappa=1/11: 11:1, 33:1,2,3. Read a_n directly, not from U_3.
    x,y = matrix_product(w11,basis), matrix_product(w33,basis)
    labels = [[a[1]]+c[1:4] for a,c in zip(x,y)]
    require(labels==[[-1,0,0,-3],[0,-1,2,1],[-1,-1,-1,1]], 'short labels')
    u0 = [-3,1,0,1]
    require([dot(row,u0) for row in labels]==[0,0,3] and sum(divisors(33))//6==8,
            'short response')
    ctl.reject('nonzero row implies projector','old output',require,op[0][1]==0,'old output')
    ctl.reject('altered 33 coordinate','old row',require,dot(labels[0],[-2,1,0,1])==0,'old row')
    print('level 33 short response 3, not a projector:',op,flush=True)


def models(log, ctl):
    dim, iv = gp(r'''
L=divisors(53130);print(vector(#L,i,[L[i],mfdim([L[i],2],1),mfdim([L[i],2],0)]));
A=ellinit([1,(15-x)/4,0,-x,0]);B=ellinit([1,4*x-3,0,-11*x,0]);
print([A.c4==x^2+16*x+256,A.disc==(x*(x+16))^2,B.c4==121+176*x+256*x^2,B.disc==(11*x*(11+16*x))^2]);
''')
    require(iv == [1,1,1,1], 'two Frey polynomial identities')
    for t,ap in log['extra_geometry']['Frey_traces']:
        require(ap == 2-sum((y*y+x*y-x**3-(15-t)//4*x*x+t*x)%2 == 0 for x,y in product(range(2),repeat=2))
                == (1 if t%8 == 3 else -1), 'trace at two')
    ctl.reject('lost P2 multiplier', 'orthogonality', require, -1+F(1,2) == 0, 'orthogonality')
    require([r[0] for r in dim] == divisors(N), 'dimension levels')
    for d,g,new in dim:
        require(g == genus([p for p in BAD if d%p == 0]) ==
                sum(len(divisors(d//m))*h for m,_,h in dim if d%m == 0), 'new decomposition')
    for n,expected in [(2310,(561,39,2475,2296)),(N,(13793,881,71369,55280))]:
        g,h = next((g,h) for d,g,h in dim if d == n)
        algebra = sum(len(divisors(n//d))**2*r for d,_,r in dim if n%d == 0)
        require((g,h,algebra,sum(d//3 for d in divisors(n))) == expected, 'operator dimensions')
    psi = sum(divisors(N))
    require(F(3*sum(divisors(11)),psi) == F(1,4608) and
            [d for d in divisors(N) if gcd(d,N//11)==1] == [1,11], 'old frame')
    require(2*(g-1)*(psi//6)**2 == 21085537959936 and g-1 == 13792, 'coarse bound')
    J = [[0,0,0],[0,-3,1],[0,0,-3]]  # T minus target scalar
    A = [[v+3*(i==j) for j,v in enumerate(row)] for i,row in enumerate(J)]
    require(matrix_product(A,A) == [[9,0,0],[0,0,0],[0,0,0]], 'Jordan projector')
    ctl.reject('drop Jordan multiplicity', 'complement', require, A[1][2]==0, 'complement')
    for r in (1,2,17,101):
        # S=D=1 via primal t=0, dual (1,1/r,0); denominator via u1=r*u2.
        certificate([1,0,0],[1,-r,0],0,[1,F(1,r),0],1)
    for k in range(1,26):
        s,t = 2*k+1,2*k+3
        require(s*(k+1)-t*k == 1 and not any((1-y*t)%s == 0 and abs(1-y*t)<=s*k
                 for y in range(-k,k+1)), 'primitive height')
    for k in [1,2,7]:
        f,c = [k,k,0],[1,0,1]
        minors = [f[i]*c[j]-f[j]*c[i] for i,j in combinations(range(3),2)]
        gram = dot(f,f)*dot(c,c)-dot(f,c)**2
        require(gram == 3*gcd(*minors)**2, 'saturated determinant')
    ctl.reject('unsaturated Gram', 'minors', require, gram==3,'minors')
    print('64 divisor levels; two Frey identities; RR, Jordan, lattice controls', flush=True)


def eta_tail(ds, exponents, length):
    # Multiply the binomial factors in Z[[q]], no division by the q-index.
    coeff = [1]+[0]*(length-1)
    for step in range(1,length):
        e = sum(x for d,x in zip(ds,exponents) if step%d == 0)
        if not e:
            continue
        terms = [(-1)**j*comb(e,j) if e>0 else comb(j-e-1,j)
                 for j in range(1,(length-1)//step+1)]
        for i in range(length-1,step-1,-1):
            coeff[i] += sum(c*coeff[i-j*step] for j,c in enumerate(terms,1) if j*step<=i)
    return coeff


def orders(ps, ds, r):
    # Tensor factors p on agreeing bits and 1 on differing bits.
    return [sum(e*prod(p for p in ps if (c%p==0)==(d%p==0)) for d,e in zip(ds,r))
            for c in ds]


def eta_vector(ps, ds, m, r, H):
    require(len(r) == len(ds) and all(type(x) is int for x in r) and sum(r)==0, 'eta weight')
    require(all(sum(x for d,x in zip(ds,r) if d%p==0)%2 == 0 for p in ps), 'eta parity')
    div = orders(ps,ds,r)
    require(not any(v%24 for v in div) and min(div[:-1]) >= 0, 'other cusp')
    require(1<=m<=H and div[-1] == -24*m, 'pole')
    active = [d for d,x in zip(ds,r) if x]
    require(gcd(*active)==1 and lcm(*active)==prod(ps), 'support')
    return eta_tail(ds,r,m)[::-1]+[0]*(H-m)


def insert(basis, row, p):
    v = [x%p for x in row]
    for j in reversed(range(len(v))):
        if not v[j]:
            continue
        if j not in basis:
            inv = pow(v[j],-1,p)
            basis[j] = [inv*x%p for x in v[:j+1]]
            return
        c = v[j]
        for i,x in enumerate(basis[j]):
            v[i] = (v[i]-c*x)%p


def rank_test(rows, p, expected, H, a):
    basis = {}
    for row in rows:
        insert(basis,row,p)
    require(len(basis)==expected and set(range(H-a,H)) <= set(basis), 'polar pivots')


def walsh(ps,M):
    # t is the bit set of missing primes, t=0 is infinity
    lam={e:prod(p+(-1)**(e>>j&1) for j,p in enumerate(ps)) for e in range(1,8)}
    vs={e:[(-1)**(e&t).bit_count() for t in range(8)] for e in lam}
    # Solve for the seven nonconstant characters in descending cost.
    keys=sorted(lam,key=lam.get,reverse=True)
    pos=[[t for t in range(1,8) if vs[e][t]>0] for e in keys]
    ds=[prod(p for j,p in enumerate(ps) if not (t>>j&1)) for t in range(8)]
    idx=sorted(range(8),key=ds.__getitem__)
    x=[0]*7
    def rec(j,rest,room):
        e=keys[j]; w=lam[e]; ceiling=min(rest,*(room[t] for t in pos[j]))
        if j==6:
            if rest>ceiling or rest%w: return
            x[j]=rest//w
            if sum(x)%2 or any((room[t]-(rest if t in pos[j] else 0))%24 for t in range(1,8)): return
            yield [-sum(z*vs[k][t] for k,z in zip(keys,x))//2 for t in idx];return
        for i in range(ceiling//w,-1,-1):
            x[j]=i; nxt=room[:]
            for t in pos[j]: nxt[t]-=i*w
            yield from rec(j+1,rest-i*w,nxt)
    for m in range(M,0,-1):
        for r in rec(0,48*m,[24*m]*8): yield m,r


def empty_box():
    ps = [23,47,71]
    g = int(genus(ps))
    m = max(2*(prod(p+1 for p in ps)//6),4*g)
    eigen = [prod(p+(-1)**(e>>j&1) for j,p in enumerate(ps)) for e in range(1,8)]
    box = [range(12*m//v+1) for v in eigen]
    require((prod(ps),g,m,m-g,prod(map(len,box))) == (76751,6909,27648,20739,78125), 'Walsh bounds')
    # Even the necessary integrality and sign tests suffice to exclude all candidates.
    for x in product(*box):
        w = dot(x,eigen)
        if not 0<w<=48*m or w%48 or sum(x)%2:
            continue
        div = [-sum(z*lam*(-1)**(t&e).bit_count() for e,(z,lam) in enumerate(zip(x,eigen),1))
               for t in range(1,8)]
        require(min(div)<0 or any(v%48 for v in div), 'unexpected large-level candidate')
    print('76751: full Walsh box 78125, nonconstant hits 0', flush=True)


def eta(data, ctl):
    catalog = json.loads(data['data/eta_witnesses.json'])
    levels = sorted(prod(ps) for ps in combinations(primes(23),3) if prod(ps)<120)
    require([v['N'] for v in catalog] == levels and len(levels)==9, 'eta levels')
    require(all(q%p for q in [1000003,1000000007] for p in range(2,isqrt(q)+1)), 'rank primes')
    count = 0
    for block in catalog:
        n,H = block['N'],block['H']
        ds = divisors(n)
        ps = [p for p in primes(n) if n%p == 0]
        g = int(genus(ps))
        a = block['seed']['pole']
        require(H-a+1 >= 2*g and a>=1 and H-g == len(block['rows']), 'RR interval')
        eta_vector(ps,ds,a,block['seed']['r'],H)
        rows = [eta_vector(ps,ds,v['pole'],v['r'],H) for v in block['rows']]
        for q in (1000003,1000000007):
            rank_test(rows,q,H-g,H,a)
        count += len(rows)
        ctl.reject('duplicate row '+str(n),'polar pivots',rank_test,rows[:-1]+rows[:1],1000003,H-g,H,a)
        w = block['rows'][0]
        ctl.reject('changed pole '+str(n),'pole',eta_vector,ps,ds,w['pole']+1,w['r'],H)
        bad = w['r'][:]; bad[0] += 1
        ctl.reject('weight '+str(n),'eta weight',eta_vector,ps,ds,w['pole'],bad,H)
        # Independent literal W0 test: build fresh exponent vectors, not cuts of the catalog.
        cut = max(2*(sum(ds)//6),4*g)
        require(cut-a+1 >= 2*g and cut+8 == H, 'sharper propagation')
        bases = {}
        for tried,(m,r) in enumerate(walsh(ps,cut),1):
            insert(bases,eta_vector(ps,ds,m,r,cut),1000000007)
            if len(bases)==cut-g:
                break
        require(len(bases)==cut-g,'literal W0 rank')
        print('eta N,g,H,rank,a,M0,eligible,fresh_rank,tried',n,g,H,H-g,a,cut,
              sum(v['pole']<=cut for v in block['rows']),len(bases),tried,flush=True)
    require(count==471 and orders([3,11],[1,3,11,33],[0,12,0,-12]) == [120,360,-120,-360], 'eta total')
    ctl.reject('dilation extra pole','other cusp',eta_vector,[3,11],[1,3,11,33],15,[0,12,0,-12],15)
    empty_box()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path,nargs='?')
    parser.add_argument('--selftest',action='store_true')
    args = parser.parse_args()
    if args.certificate is None:
        files = list(Path.cwd().glob('*.zip'))
        require(len(files)==1, 'supply one pinned ZIP')
        args.certificate = files[0]
    ctl = Controls(args.selftest)
    data,log = custody(args.certificate.read_bytes(),ctl)
    models(log,ctl)
    small_spaces(log,ctl)
    level33(ctl)
    eta(data,ctl)
    masses(data,log,coefficients(data,ctl),ctl)
    require(len(set(ctl.names)) == len(ctl.names) == (66 if args.selftest else 0), 'control census')
    print('independent finite checks PASS; mutations rejected:',len(ctl.names))
    print('Gate C 0/6; no numeric distance, radius or degree recomputation at the large level')


if __name__ == '__main__':
    main()
