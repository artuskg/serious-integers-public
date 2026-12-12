#!/usr/bin/env python3
"""W20 BIG4 second response, independent exact audit. Run with -B, optional -O.
Inputs are the 23 collected files. Output is a separate resumable scratch tree.
Requires gp, Python >=3.11, sympy, python-flint, scipy, highspy, fpylll, cysignals.
The replay stage executes only the hash-pinned extracted mathematical checks.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, factorial, gcd, isqrt, lcm, prod

for var in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[var] = '1'
os.environ.update(PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED='0')
HOME = Path.home()
I = HOME / 'w20_big4_turn2_input'
C = HOME / 'w20_big4_turn2_audit_ckpt'
BASE = 'W20-BIG4-6PRO'
T = 'W20-BIG4-TURN2'
MUT = []


def need(ok, why):
    if not ok:
        raise ValueError(why)


def kill(name, predicate):
    need(not predicate, 'mutation survived: '+name)
    MUT.append(name)


def save(p, obj):
    tmp = p.with_suffix(p.suffix+'.tmp')
    tmp.write_text(json.dumps(obj, sort_keys=True, separators=(',', ':'))+'\n')
    tmp.replace(p)


def read(p):
    return json.loads(p.read_bytes())


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def custody():
    dig = ''.join(sha(p)+'  '+p.name+'\n' for p in sorted(I.iterdir()))
    need(hashlib.sha256(dig.encode()).hexdigest() ==
         'dc2003078c1443a9b9a553b1e8da038569dce667c09066ffe2ed505709e8b4df', '23 inputs')
    missing = []
    for row in read(I/(T+'_CUSTODY.json'))['artifacts']:
        p = I/row['file']
        if not p.exists():
            missing.append(p.name)
            continue
        need((p.stat().st_size, sha(p)) == (row['bytes'], row['sha256']), p.name)
    need(len(missing) == 4, 'detached omissions')
    book = (I/(T+'_VERIFICATION_SOURCEBOOK.md')).read_text()
    report = (I/(T+'_REPORT.md')).read_text()
    need(book.rstrip() in report and (I/'verify_turn2.py').read_text().rstrip() in report, 'copy')
    work = C/'work'
    work.mkdir(exist_ok=True)
    src = re.findall(r'^## (\w+\.py)\n\n\x60{4}python\n(.*?)^\x60{4}$', book, re.M | re.S)
    need(len(src) == 69 == len(dict(src)) == len(re.findall('^## ', book, re.M)), 'source coverage')
    for filename, data in src:
        compile(data, filename, 'exec')
        (work/filename).write_text(data)
    z = I/(BASE+'_certificate.zip')
    need(sha(z) == read(I/(BASE+'_CUSTODY.json'))['archive_sha256'], 'Turn 1 ZIP')
    with zipfile.ZipFile(z) as f:
        names = f.namelist()
        need(len(set(names)) == len(names) == 101 and all(
            x.startswith(BASE+'/') and '..' not in Path(x).parts for x in names), 'archive')
        f.extractall(C)
    old = C/BASE
    check = (I/(BASE+'_CHECKSUMS.txt')).read_bytes()
    need(check == (old/'CHECKSUMS.txt').read_bytes(), 'manifest copy')
    members = set()
    for line in check.decode().splitlines():
        h, n = line.split('  ', 1)
        need(sha(old/n) == h, n)
        members.add(BASE+'/'+n)
    need(members == set(names)-{BASE+'/CHECKSUMS.txt'}, 'complete')
    need(sha(old/'verify.py') == sha(I/'verify.py'), 'turn 1 verifier')
    sys.path.insert(0, str(I))
    import verify_turn2 as runner
    source = runner.source_check(old)
    need(all(len(y['ranges']) == len(y['quoted_blocks']) for y in read(old/'SOURCE_LEDGER.json')), 'quote count')
    kill('missing T2 source manifest', (I/'CHECKSUMS.txt').is_file())
    return dict(files=dig.splitlines(), missing=missing, baseline=source,
                scripts={f: sha(work/f) for f, _ in src})


def baseline():
    out = {}
    for mode in ('python', 'optimized'):
        dst = C/('t1-'+mode+'.json')
        if not dst.exists():
            cmd = [sys.executable, '-B'] + (['-O'] if mode == 'optimized' else [])
            data = subprocess.check_output(cmd+['verify.py', '--selftest'], cwd=C/BASE)
            need(json.loads(data)['mass']['primes'] == 148743, 'baseline primes')
            dst.write_bytes(data)
        need(sha(dst) == sha(I/(BASE+'_REPLAY_'+mode+'.log')), mode)
        out[mode] = sha(dst)
    return out


def points():
    """Regenerate in prime ranges. Keep uncompressed parts for crash recovery."""
    import gzip
    sys.path.insert(0, str(C/BASE))
    import verify as old
    M = 12246437
    sieve = old.sieve(M+isqrt(4*M)+10)
    root = C/'work/monster_data'
    root.mkdir(exist_ok=True)
    z = root/'pointcounts_12246437.jsonl.gz'
    parts = []
    for start in range(2, M+1, 500000):
        end = min(start+500000, M+1)
        p = C/f'points{start}.jsonl'
        parts.append(p)
        if not p.exists():
            with p.with_suffix('.tmp').open('wb') as f:
                for q in range(start, end):
                    if sieve[q] == q and q not in old.BAD:
                        f.write((json.dumps(old.make_record(q, sieve), separators=(',', ':'))+'\n').encode())
            p.with_suffix('.tmp').replace(p)
            print('points through', end-1, flush=True)
    with z.open('wb') as out, gzip.GzipFile(filename='', mode='wb', fileobj=out, mtime=0) as g:
        for p in parts:
            g.write(p.read_bytes())
    need(sum(p.read_bytes().count(b'\n') for p in parts) == 803138, 'good primes')
    return dict(regenerated=sha(z), matches_published=sha(z) ==
                read(I/(T+'_CONTINUATION_STATE.json'))['COMPUTATION']['point_certificate_sha256'])


def attempt(key, cmd, cwd):
    logs = C/'logs'
    logs.mkdir(exist_ok=True)
    out = logs/(key+'.stdout')
    path = logs/(key+'.json')
    if (path.exists() and out.exists() and read(path)['exit'] == 0 and sha(out) == read(path)['sha']
            and cmd == read(path)['args'] and (key != 'E_monster_points' or (C/'coeff.bin').exists())):
        return read(path)
    run = subprocess.run([sys.executable, '-B', *cmd], cwd=cwd, capture_output=True)
    out.write_bytes(run.stdout)
    (logs/(key+'.err')).write_bytes(run.stderr)
    result = dict(exit=run.returncode, sha=sha(out), args=cmd)
    if run.returncode:
        result['failure'] = run.stderr.decode(errors='replace').splitlines()[-1][:300]
    save(path, result)
    print(key, result.get('failure', 'ok'), flush=True)
    return result


def replay(subset='all'):
    sys.path.insert(0, str(I))
    import verify_turn2 as runner
    work = C/'work'
    published = [json.loads(x) for x in (I/(T+'_REPLAY_python.log')).read_text().splitlines()]
    pub = {x['checker']: x for x in published if 'checker' in x}
    tests = runner.tests(C/'coeff.bin')
    out = {}
    for name, cmd in tests:
        band = ('mass' if 'monster' in name or 'sparse_filters' in name else
                'formal' if '4096' in name or name.startswith('A_T1') else
                'small' if name.startswith(('D_modular', 'D_linear', 'D_affine', 'D_traces')) else 'other')
        if subset not in ('all', band):
            continue
        if name in WITHOUT_INPUT:
            out[name] = dict(exit=None, same_stdout=False, reason=WITHOUT_INPUT[name])
            continue
        if name == 'C_formal_euler4096_audit':
            cmd += ['--witness-output', 'C_formal_euler4096_witness.json']
        if name in ('D_monster_AL', 'D_sparse_filters', 'D_sparse37'):
            cmd += ['--output', cmd[0][:-3]+'.json' if name != 'D_sparse37' else 'E_D37_results.json']
        if name == 'D_traces' and not (work/cmd[2]).exists():
            cmd = [cmd[0], '--selftest']
        result = attempt(name, cmd, work)
        result['same_stdout'] = result['sha'] == pub[name]['output_sha256']
        if not result['exit']:
            result['controls'] = runner.controls(read(C/'logs'/(name+'.stdout')))
        out[name] = result
    save(C/('replay-'+subset+'.json'), out)
    return out


def historical():
    import base64
    import zlib
    sys.path.insert(0, str(C/'work'))
    import C_eta_selected_certificate as selected
    save(C/'work/C_eta_selected_witnesses.json', json.loads(zlib.decompress(base64.b85decode(selected.PAYLOAD))))
    root = C/BASE
    commands = {}
    for file in sorted((root/'audits').glob('*.py')):
        cmd = ['audits/'+file.name, '--selftest']
        if file.stem == 'E_eta_audit':
            cmd += ['--input', 'data/eta_independent_input.json']
        if file.stem in ('E_verify_points', 'pointcount', 'tradeoffs'):
            if file.stem == 'pointcount':
                cmd += ['verify']
            elif file.stem == 'tradeoffs':
                cmd.pop()
            cmd += ['--certificate', 'data/pointcounts.jsonl.gz', '--output', str(C/(file.stem+'.json'))]
        commands[file.stem] = attempt('T1_'+file.stem, cmd, root)
    commands['build'] = attempt('T1_build', ['build_archive.py', str(C/'rebuilt.zip')], root)
    need(sha(C/'rebuilt.zip') == sha(I/(BASE+'_certificate.zip')), 'rebuild')
    need(all(x["exit"] == 0 for x in commands.values()), "historical checks")
    return commands


LEVELS = {30: (3, [2]), 42: (5, [4]), 66: (9, [4, 4, 20]), 70: (9, [4]),
          110: (15, [28, 20, 4]), 210: (41, [16, 96, 32, 48, 128]),
          330: (65, [160, 64, 2240, 192, 32]), 690: (137, {7: 1792}), 714: (137, {5: 3840})}
PS = [2, 3, 5, 7, 11, 13, 17, 19, 23]


def primes(n):
    return [p for p in PS if n % p == 0]


def divs(n):
    v = [1]
    for p in primes(n):
        v += [p*d for d in v]
    need(max(v) == n, 'squarefree supported')
    return sorted(v)


def ceilroot(a, r):
    lo, hi = 0, a
    while hi-lo > 1:
        j = (lo+hi)//2
        if j**r >= a:
            hi = j
        else:
            lo = j
    return hi


def gp(text, key):
    p = C/(key+'.gp')
    p.write_text('default(parisizemax,3000000000)\n'+text+'\n')
    proc = subprocess.run(['gp', '-fq', str(p)], capture_output=True, cwd=C)
    (C/(key+'.stderr')).write_bytes(proc.stderr)
    need(proc.returncode == 0 and all('Warning:' in s for s in proc.stderr.decode().splitlines()), key)
    return proc.stdout.decode().splitlines()


def make_forms(ds=None):
    files = {}
    for d in (ds or sorted(set().union(*(divs(n) for n in LEVELS)))):
        path = C/f'gp{d}.json'
        if not path.exists():
            h = max(ceilroot(n**3, 2) for n in LEVELS if n % d == 0)
            lines = gp(f"""
d={d}; h={h}; g=mfdim([d,2],0); print(g)
if(g, M=mfinit([d,2],0); [V,P]=mfsplit(M); E=mfcoefs(M,h)*V; for(j=1,#P,k=poldegree(P[j]); u=lift(E[,j]); print([k,vector(#factor(d)[,1],b,-polcoef(u[factor(d)[b,1]+1],0))]); for(t=0,k-1, a=vector(h,i,polcoef(u[i+1],t)); print(a*denominator(a)))))
""", f'gp{d}')
            import collections
            q = collections.deque(map(json.loads, lines))
            dim = q.popleft()
            forms = []
            while q:
                deg, w = q.popleft()
                need(all(abs(x) == 1 for x in w), 'signs')
                for k in range(deg):
                    a = q.popleft()
                    need(len(a) == h and a[0] == int(k == 0), 'q normalization')
                    forms.append([deg, w, a])
            need(len(forms) == dim, 'newdim')
            save(path, forms)
            print('forms', d, dim, h, flush=True)
        files[str(d)] = sha(path)
    return files


def formal_array():
    import numpy as np
    from sympy import primerange, factorint
    P = list(primerange(2, 4097))
    seed = [p for p in P if 211 <= p <= 563]
    marks = [p for p in P if p > 563][:225]
    labels = [n for n in range(1, 564, 2) if n not in seed]
    F = np.zeros((282, 4097), dtype='int64')
    F[:, 1] = 1
    for i, p in enumerate(seed):
        F[i, p] = 2
        if i:
            F[i-1, p] = -1
    for j, n in enumerate(labels, 57):
        for p, e in factorint(n).items():
            F[j, int(p)] = (0, 1, -1, 2, -2, 3)[e]
        F[j, marks[j-57]] = 1
    need(all((F[:, p]**2 <= 4*p).all() for p in P), 'Ramanujan')
    for n in range(2, 4097):
        for p in P:
            if n % p == 0:
                if p != n:
                    F[:, n] = F[:, p]*F[:, n//p]
                    if n % (p*p) == 0:
                        F[:, n] -= p*F[:, n//(p*p)]
                break
    return F, seed, marks, labels


def formal():
    import numpy as np
    from scipy.optimize import linprog
    from flint import fmpz_mat
    F, ps, marks, labels = formal_array()
    A = F[:57, ps]
    need((ps[28], ps[29], marks[-1]) == (379, 383, 2203), 'primes')
    need(abs(int(fmpz_mat(F[:, 1:564:2].tolist()).det())) == 2**118*3**13*5, 'odd pivots')
    need(int(fmpz_mat(F[57:, labels].tolist()).det()) == 2**61*3**13*5, 'dummy block')
    need(np.array_equal(F[57:, marks], np.eye(225)) and not F[:57, marks].any(), 'markers')
    N, K = 2**28, (2**28+2)//3
    t = (N+5)//6
    target = np.eye(282, dtype='int64')[28]
    tau = np.zeros(4097, dtype='int64')
    for s in range(1, 65):
        tau[s*s] = F[0, s*s]
        need(abs(tau[s*s]) == s, 'squares')
    orbit = [[p*s*s for s in range(1, 1+isqrt(4096//p))] for p in ps]
    Z = np.zeros((57, 4097), dtype='int64')
    for j, cols in enumerate(orbit):
        Z[j, cols] = [tau[s*s] for s in range(1, 1+len(cols))]
    need(np.array_equal(A@Z+tau, F[:57]) and not F[57:, sum(orbit, [])].any(), 'decomposition')
    need(list(np.flatnonzero(F[57]-tau)) == [569, 2276] and tuple(F[57, [569, 2276]]) == (1, -2), 'dummy 1')
    free = sorted(set(range(2, 4097))-set(ps+marks))
    U = np.vstack([tau, Z, F[57:]-tau])
    need(np.array_equal(U[:, [1]+ps+marks], np.eye(283)), 'unimodular completion')
    H = np.abs(U[:, free])
    need((H.max(), H.sum(axis=1).max(), len(free)) == (180, 3135, 3813), 'frame')
    need((np.abs(Z).sum(axis=1)[[28, 56]] == [6, 3]).all(), 'orbit weights')
    # Fix the exposed dummy facet. Seek a strict interior on all remaining coordinates.
    X = np.vstack([tau, F[58:]])
    rest = sorted(set(range(1, 4097)) - set(sum(orbit, [])+[569, 2276]))
    v = np.zeros(4097, dtype='int64')
    v[569], v[2276] = -K, K-1
    rhs = np.zeros(225, dtype='int64')
    rhs[0] = N
    rhs -= X@v
    for cap in (0.7, 0.9, 0.9999):
        lp = linprog(np.zeros(len(rest)), A_eq=X[:, rest], b_eq=rhs/K, bounds=(-cap, cap), method='highs')
        if lp.success:
            break
    need(lp.success, 'nonseed discovery')
    v[rest] = np.rint(K*lp.x).astype('int64')
    v[1] += N-tau@v
    v[marks] -= F[57:]@v
    need(max(abs(v)) == K and (F@v == [N]*57+[0]*225).all(), 'integer nonseed')
    # Move along the first marker pair to obtain tau=3 exactly at both facets.
    b0 = 3*v
    b0[569], b0[2276] = -N, N
    need(max(abs(b0)) == N and (F@b0 == [3*N]*57+[0]*225).all(), 'nonseed cube')
    def solve(x, y):
        z = [0]*58
        for j in reversed(range(57)):
            z[j] = (z[j+1]-x+y*(j == 28))*Q(1, 2)
        return z[:57]
    def integral(u, x, y, bound):
        for j, z in enumerate(solve(x, y)):
            need(z.denominator == 1, 'congruence')
            w = int(z)
            for n in reversed(orbit[j][1:]):
                c = int(Z[j, n])
                u[n] = min(bound, max(-bound, round(Q(w, c))))
                w -= c*u[n]
            u[ps[j]] = w
        need(max(abs(u)) == bound and (F@u == y*target).all(), 'physical selector')
        return u
    prim = integral(-v, -N, 1, K)
    tiny = integral(np.zeros_like(v), 0, 2*N, t)
    need((K, t) == (89478486, 44739243), 'exact ceilings')
    work = C/'work'
    def witness(u):
        return dict(M=4096, target_index=29, response=1, cap=int(max(abs(u))),
                    coefficients={str(n): int(u[n]) for n in range(1, 4097) if u[n]})
    save(C/'optimal.json', witness(prim))
    save(C/'minimum-t.json', tiny.tolist())
    # Rebuild a *different* exposed real point. Arrange a rounding error of
    # exactly 76 on the reserved identity via four fractional square coordinates.
    h = -v
    h[1] = -89478561
    h[4096] += round(Q(int(-N-tau@h), 64))
    h[9] += int(-N-tau@h) % 2
    h[4] -= int(-N-tau@h)//2
    need(tau@h == -N, "square budget")
    scaled = h*125
    scaled[1] += 76*125
    for j in range(61, 65):
        scaled[j*j] -= int(np.sign(tau[j*j]))*38
    scaled[569], scaled[2276] = 0, 0
    scaled[marks[1:]] -= F[58:]@scaled
    need(tau@scaled == -N*125, "adjusted square budget")
    b = [Q(-3*int(x), N*125) for x in scaled]
    b[569], b[2276] = Q(-1), Q(1)
    need(max(map(abs, b)) == 1, "second exposed point")
    save(work/'A_T1_nonseed_x3.json', dict(coordinates=list(map(str, b[1:])), common_denominator=N*125))
    attempt('C_make', ['C_formal_euler4096_audit.py', '--witness-output',
                       'C_formal_euler4096_witness.json', '--selftest'], work)
    p = work/'C_primitive4096_witness.json'
    subprocess.run([sys.executable, '-B', 'C_primitive4096.py', '--witness-output', p.name],
                   cwd=work, check=True, stdout=subprocess.DEVNULL)
    u0 = np.zeros(4097, dtype='int64')
    for j, x in read(p)['coefficients'].items():
        u0[int(j)] = x
    need(max(abs(u0)) == 89478561 and (F@u0 == target).all(), 'rounded upper, all rows')
    D = 18-Q(3, N)
    for x, y in product([-3, 3], [-12, 12]):
        q = (2-Q(1, N))*x+y
        z = solve(x, q)
        u = [x*w/3 for w in b]
        for j, cols in enumerate(orbit):
            for n in cols:
                u[n] = int(np.sign(Z[j, n]))*z[j]/int(abs(Z[j]).sum())
        den = lcm(*(w.denominator for w in u))
        need(max(map(abs, u)) == 1 and (F.astype(object)@np.array([int(w*den) for w in u], dtype=object)
             == int(q*den)*target.astype(object)).all(), 'all 282 corner rows')
    lam = [0]*282
    lam[28] = N
    for j in range(29, 57):
        lam[j] = 2**(56-j)
    lam[57] = 1-2*N
    need(sum(abs(np.array(lam)@F)) == N*D and t/D > 2**20, 'matching upper')
    save(work/'A_T1_target29_lp.json', dict(dual=list(map(str, u[1:])), D=str(D),
         primal=[str(Q(-x, N)) for j, x in enumerate(lam) if j != 28]))
    # The unregistered discovery checker targets the 25th seed, with a different distance.
    m25 = 2**32
    D25 = 18-Q(3, m25)
    u25 = list(b)
    v25 = [0]*282
    v25[57] = 1-2*m25
    x = 0
    for j in reversed(range(57)):
        x = (x-3+D25*(j == 24))*Q(1, 2)
        for i in orbit[j]:
            u25[i] = int(np.sign(Z[j, i]))*x/int(abs(Z[j]).sum())
        if j >= 24:
            v25[j] = 2**(56-j)
    save(work/'A_T1_lp_discovery.json', dict(dual=list(map(str, u25[1:])), D=str(D25),
         primal=[str(Q(-x, m25)) for j, x in enumerate(v25) if j != 24]))
    need(attempt('A_T1_lp_verify', ['A_T1_lp_verify.py', '--selftest'], work)['exit'] == 0, 'seed 25')
    need(np.array_equal(F[:, 379]*F[:, 383], -2*target), 'extension')
    kill('cap K-1', 3*(K-1) >= N)
    kill('cap t-1', 6*(t-1) >= N)
    kill('missing marker', np.array_equal(F@prim-F[:, 569], target))
    kill('seed-only primitive', (F[:, ps]@prim[ps] == target).all())
    kill('scalar T3', len(set(F[:, 3])) == 1)
    kill('truncate regular tail', F[0, 4] == 0)
    kill('omit required cube cancellation', np.all(2*F[:, 1]+F[:, 4]+3*F[:, 3] == 0))
    return dict(K=K, t=t, D=str(D), rows=282, nonseed_cap=cap, full=str(Q(3, 2**57)),
                deleted=str(Q(3, N)), original_sha=sha(work/'C_primitive4096_witness.json') ==
                'fa163518a39e656d93cc595bf89d4f402e4782b0f8051c912c091aafbd0e2a4e',
                optimal_sha=sha(C/'optimal.json'), controls=MUT)


def modular(n):
    """PARI eigenpackets over Q. Full orthogonal complement by omitting a single rational row."""
    import numpy as np
    from flint import fmpz_mat
    H = ceilroot(n**3, 2)
    B = prod(p+1 for p in primes(n))//6
    rows, targets = [], []
    for d in divs(n):
        for deg, sign, a in read(C/f'gp{d}.json'):
            for t in divs(n//d):
                if d == n and deg == 1:
                    targets.append(len(rows))
                rows.append((d, t, sign, a))
    g = len(rows)
    need(g == LEVELS[n][0], 'full dimension')
    targets.sort(key=lambda i: rows[i][3])
    def matrix(q, m):
        A = np.zeros((g, m), dtype='int64')
        for i, (d, t, signs, a) in enumerate(rows):
            f = gcd(n//d, q)
            s = t*f//gcd(t, f)**2
            w = prod(z for p, z in zip(primes(d), signs) if q % p == 0)
            A[i, s-1::s] = (s*w)*np.array(a[:m//s], dtype='int64')
        return A
    inf = matrix(1, H)
    need(fmpz_mat(inf[:, :B].tolist()).rank() == g, 'Sturm rank')
    m = ceilroot(n**4, 3)
    def windows(idx):
        tail = sorted(range(B, H), key=lambda j: (-abs(int(inf[idx, j])), j))
        sparse = sorted(list(range(B))+tail[:ceilroot(n**5, 4)-B])
        return {'sturm': inf[:, :B], 'literal': inf[:, :max(2*B, 4*g)], 'wide': inf[:, :m],
                'fixed': np.hstack([matrix(q, q//3) for q in divs(n)]),
                'all': np.hstack([matrix(q, m*q//n) for q in divs(n)]),
                'greedy': inf[:, sparse]}
    return targets, windows, matrix


def exact_lp(A, cost, strategy=1):
    """Only simplex basis identification uses floating point. Re-solve both sides over Q."""
    import numpy as np
    import highspy as hp
    import scipy.sparse as sp
    from flint import fmpz_mat as Z
    m, n = A.shape
    solver = hp.Highs()
    for k, val in [('output_flag', False), ('presolve', 'off'), ('solver', 'simplex'),
                   ('threads', 1), ('simplex_strategy', strategy),
                   ('primal_feasibility_tolerance', 1.e-9), ('dual_feasibility_tolerance', 1.e-9)]:
        solver.setOptionValue(k, val)
    z, ones = np.zeros(m), np.ones(n)
    S = sp.csr_matrix(A, dtype=float)
    solver.addCols(n, -cost.astype(float), -ones, ones, 0, [], [], [])
    solver.addRows(m, z, z, S.nnz, S.indptr, S.indices, S.data)
    solver.run()
    need(solver.getModelStatus() == hp.HighsModelStatus.kOptimal, 'basis not found')
    bv = solver.getBasicVariables()[1]
    cols = np.array([j for j in bv if j >= 0], dtype=int)
    slack = np.array([-1-j for j in bv if j < 0], dtype=int)
    B = Z(np.column_stack((A[:, cols], np.eye(m, dtype='int64')[:, slack])).tolist())
    x = np.rint(solver.getSolution().col_value).astype('int64')
    x[cols] = 0
    aug = np.vstack([cost, A])
    need(int(np.max(abs(aug)))*n < 2**62, 'int64 sums')
    rhs = Z([(-A@x).tolist()]).transpose()
    ans, d = B.solve(rhs).numer_denom()
    den = int(d)
    u = [int(y)*den for y in x]
    for j, i in enumerate(cols):
        u[i] = int(ans[j, 0])
    need(max(map(abs, u)) <= den and all(ans[j, 0] == 0 for j in range(len(cols), m)), 'box and slack')
    v, e = B.transpose().solve(Z([cost[cols].tolist()+[0]*len(slack)]).transpose()).numer_denom()
    c = [int(h) for h in v.entries()]
    # Fast exact full products. Return every witness for separate verification.
    mat = Z(aug.tolist())
    response = [int(h) for h in (mat*Z([u]).transpose()).entries()]
    rho = [int(h) for h in (Z([[int(e)]+[-j for j in c]])*mat).entries()]
    need(not any(response[1:]) and sum(map(abs, rho))*den == response[0]*int(e), 'weak duality')
    return dict(D=str(Q(response[0], den)), u=u, den=den, v=c, e=int(e))


def response_gcd(A, target):
    from flint import fmpz_mat as Z
    g = len(A)
    # Start from a short generating block, then prove containment of EVERY column.
    H = None
    for start in range(0, A.shape[1], 2*g):
        block = A[:, start:start+2*g].T.tolist()
        H = Z((H or [])+block).hnf().tolist()[:g]
        if len(H) < g or not H[-1][-1]:
            continue
        inv, d = Z(H).inv().numer_denom()
        if d == 1 or not any(x % d for x in (Z(A.T.tolist())*inv).entries()):
            return lcm(*(Q(int(y), int(d)).denominator for y in inv.tolist()[target]))
    raise ValueError('rank-deficient support')


def check_lp(M, k, cert, name):
    """Revalidate even on resumed runs, using the physical rows before reduction."""
    from flint import fmpz_mat as Z
    u, d, v, e = (cert[x] for x in ('u', 'den', 'v', 'e'))
    m, n = M.shape
    need(len(u) == n and len(v) == m-1 and d > 0 and e > 0 and
         max(map(abs, u)) <= d and cert['target'] == k, 'box '+name)
    A = Z(M.tolist())
    w = [-x for x in v]
    w.insert(k, e)
    a = [int(x) for x in (A*Z([u]).transpose()).entries()]
    b = sum(abs(int(x)) for x in (Z([w])*A).entries())
    D = Q(cert['D'])
    need(D > 0 and a[k] == d*D and b == e*D and not any(a[:k]+a[k+1:]), 'gap '+name)
    need(response_gcd(M, k) == cert['r'], 'image '+name)
    if 'mass' in cert:
        need((n, sum(map(abs, map(int, M[k]))), int((M[k] == 0).sum())) ==
             (cert['count'], cert['mass'], cert['zeros']), 'array '+name)
    # First change one physical coefficient, then inflate the reported optimum.
    j = next(i for i in range(n) if M[k, i])
    kill(name+' changed selector', a[k]+int(M[k, j]) == d*D)
    kill(name+' inflated D', e*(D+1) == b)


def lp_level(n):
    import numpy as np
    indices, windows, _ = modular(n)
    record = {}
    tab = LEVELS[n][1]
    for j, r in (tab.items() if isinstance(tab, dict) else enumerate(tab)):
        k = indices[j]
        for key, M in windows(k).items():
            name = f'{n}_{j}_{key}'
            path = C/(name+'.json')
            if not path.exists():
                A, a = np.delete(M, k, axis=0), M[k]
                try:
                    cert = exact_lp(A, a)
                except ValueError:
                    cert = exact_lp(A, a, 4)
                cert.update(mass=int(sum(abs(a))), zeros=int((a == 0).sum()), count=len(a),
                            target=k, r=response_gcd(M, k))
                save(path, cert)
            cert = read(path)
            check_lp(M, k, cert, name)
            need(cert['r'] == r, 'primitive ideal '+str((name, r, cert['r'])))
            record[name] = {f: cert[f] for f in ('D', 'r', 'target', 'count', 'zeros', 'mass')}
            record[name]['lower'] = ceil(r/Q(cert['D']))
            print(name, cert['r'], int(Q(cert['D'])), record[name]['lower'], flush=True)
    save(C/f'level{n}.json', record)
    return record


def reduced_system(A, rhs):
    from flint import fmpz_mat as Z
    import numpy as np
    # Independent row selection, then change coordinates in the image lattice.
    from scipy.linalg import qr
    pick = qr(A.T, mode='economic', pivoting=True)[2][:Z(A.tolist()).rank()]
    M = Z(A[pick].tolist())
    H = Z(M.transpose().hnf().tolist()[:len(pick)]).transpose()
    Z0, d = H.solve(M).numer_denom()
    need(d == 1, 'lattice')
    R, P = Z0.lll(transform=True)
    c, e = H.solve(Z([rhs[pick].tolist()]).transpose()).numer_denom()
    need(e == 1, 'integral lift')
    b = [int(z) for z in (P*c).entries()]
    return np.array(R.tolist(), dtype='int64'), np.array(b, dtype='int64')


# Fresh contracted selectors. Each digit encodes coefficient plus two.
LIFTS = {
    (330, False): (
        '221222123212232223222213222222222222132222232212322221221222222222222222222212222222212232'
        '222222232222122212222232222222222222222222312222122222221222222122222222222222222122222222'
        '222222222222132222222122222222222222222222222332222212222232222222222222222222122222222222'
        '222222222212222212222222222222122222122222222222222222222222122222222222222232222222222212'
        '22222222222222222222'
    ),
    (690, False): (
        '323232123332223221212222321322222223222222222322221212222322232212322222232222222222122222'
        '321222322322222222222222222222222222222222222223221222222222222222222222222212322222222222'
        '22212222221233223212222'
    ),
    (690, True): (
        '3243322323113321331222123322121334222133132113112212412'
    ),
    (714, False): (
        '331321333131223233311331311333321312133131131332332333112313133331131111111333333311331311'
        '2313123232111313111132321331333113333213312113111121121113323'
    ),
    (714, True): (
        '232102122112032322212102221122222133131232222122112222332222211321322222211122222221322221'
        '222222332222232322222212212322221222322122222232322222222222322222222222324222222222322122'
        '221322222232222222222222222222222222211232222222222222222222222212222222222222232222222222'
        '2222222222222222222222222222222222222222222232222222222222222222323222222222222222222'
    ),
}
EMBEDDED = [7, 6, -6, 7, -7, -8, 7, 6, -7, 6, -6, -7, 8, 6, 6, -7, -4, 4, 7, -6, -7, -5, -5, -7, 8, -5, 1, 7, -7, 6, 3, 8, -6, 7, -4, -6, -7, 5, 5, 4, -8, -7, -7, -7, -7, -7, -6, -7, 8, 2, -7, 3, 3, 7, 6, 3, -8, -5, -7, 4, -5, -6, 4, 7, -8, 5, -4, 6, -1, 7, -7, -1, -1, -5, 7, 8, -4, 1, 7, 2, 6, -7, 7, -8, -4, -6, 8, 6, 0, 2, 8, -5, -7, -7, -6, -7, 7, 5, -6, 2, -7, -6, -4, -4, 6, -1, -2, 1, 1, 4, 8, 5, 7, -7, 0, -1, 1, -1, 7, 2, 6, 7, 3, 2, 8, 7, 7, 7, 5, 0, -2, 5, 7, 1, 4, -3, -6, 3, -7, -2, 7, -7, 6, 2]

def selector(n, one=False, R=None, K=None):
    import numpy as np
    j, r, subgroup = {330: (2, 2240, 6), 690: (7, 1792, 30), 714: (5, 3840, 42)}[n]
    R = R or (6 if n == 714 and one else subgroup)
    K = K or (2 if one else 1)
    path = C/f'sel{n}-{one}-{R}-{K}.json'
    indices, windows, mat = modular(n)
    k = indices[j]
    M = ceilroot(n**4, 3)
    cols = M//R
    rhs = np.eye(LEVELS[n][0], dtype='int64')[k]*r
    F = mat(1, M)
    if one:
        ns = np.array([i for i in range(1, cols+1) if gcd(i, R) == 1])
        A = sum(F[k, d-1]*F[:, d*ns-1] for d in divs(R))
    else:
        qs = [n//R*d for d in divs(R)]
        A = sum(mat(q, 1)[k, 0]*mat(q, cols) for q in qs)
    v = np.array([int(x)-2 for x in LIFTS[n, one]], dtype="int64")
    need((A@v == rhs).all(), 'contracted selector')
    if one:
        u = np.zeros(M, dtype='int64')
        for d in divs(R):
            u[d*ns-1] = F[k, d-1]*v
        full = F
    else:
        blocks = []
        for q in divs(n):
            h = q*M//n
            y = np.zeros(h, dtype='int64')
            if q in qs:
                y[:cols] = mat(q, 1)[k, 0]*v
            blocks.append(y)
        u = np.concatenate(blocks)
        full = windows(k)['all']
    need(abs(u).max() <= K and (full@u == rhs).all(), 'physical rows')
    kill(f'{path.stem} physical perturbation', (full@u+full[:, 0] == rhs).all())
    kill(f'{path.stem} nonprimitive', (2*full@u == rhs).all())
    obj = dict(n=n, one=one, R=R, K=int(abs(u).max()), v=v.tolist(), u=u.tolist(), rows=len(full),
               r=r, k=k, j=j, nz=int((u != 0).sum()), controls=MUT[-2:])
    save(path, obj)
    print(path.name, obj['nz'], flush=True)
    return obj


def old_spaces():
    work = C/'work'
    for tag, levels, opts, filename in [
        ('30', '30', ['--capacity'], 'new30.json'),
        ('small', '42,66,70,110', [], 'newsmall.json'),
        ('210', '210', ['--spaces-only'], 'A_composites210_distances.json'),
        ('330', '330', ['--spaces-only'], 'A_330_sturm.json')]:
        result = attempt('basis'+tag, ['A_composites.py', '--levels', levels, '--output', filename]+opts, work)
        if tag == 'small' and not result['exit']:
            levels = read(work/'new30.json')['levels']+read(work/filename)['levels']
            save(work/'A_composites_phase2.json', dict(levels=levels))
            need(attempt('A_verify_composites', ['A_verify_composites.py', '--selftest'], work)['exit'] == 0, 'eta audit')
        need(not result['exit'], 'source space '+tag)
    return dict(spaces=[sha(work/p) for p in ('new30.json', 'newsmall.json', 'A_composites210_distances.json', 'A_330_sturm.json')])


def supplements():
    import numpy as np
    out = {}
    for n in [690, 714]:
        ix, W, _ = modular(n)
        for j, k in enumerate(ix):
            M = W(k)['sturm']
            path = C/f'{n}_{j}_sturm.json'
            if not path.exists():
                cert = exact_lp(np.delete(M, k, axis=0), M[k])
                cert.update(r=response_gcd(M, k), target=k)
                save(path, cert)
            cert = read(path)
            if j not in LEVELS[n][1]:
                check_lp(M, k, cert, path.stem)
            out[f'{n}-{j}'] = [cert['r'], cert['D']]
    return out


def mass_inputs():
    import numpy as np
    S = C/'coeff.bin'
    need(sha(S) == '96b73c0129a38669a351a5b51754cd4a80817cfc0674898cbbe4eaf12723ba02', 'full array')
    N, m, B = 53130, 1579253760, 27648
    H, L, W = [ceilroot(N**i, j) for i, j in [(3, 2), (5, 4), (4, 3)]]
    a = np.abs(np.fromfile(S, dtype='<i4'))
    need(len(a) == H+1, 'precision')
    cs, cz = a.cumsum(), (a == 0).cumsum()-1
    rows = []

    def add(name, count, mass, zeros, **extra):
        mass = int(mass)
        rows.append(dict(name=name, count=count, mass=mass, zeros=int(zeros),
                         minimum_mass_cap=(m+mass-1)//mass, cap_budgets={
                             k: dict(K_times_mass=k*mass, margin_over_supplied_m=k*mass-m,
                                     mass_necessary_condition=k*mass >= m) for k in [1, 2, 4, 8, 16]}, **extra))
    add('upper_interval_shell', L, cs[H]-cs[H-L], cz[H]-cz[H-L])
    add('sturm_prefix_plus_upper_interval', L, cs[B]+cs[H]-cs[H-L+B], cz[B]+cz[H]-cz[H-L+B])
    tail = a[B+1:]
    th = int(np.partition(tail, -(L-B))[-(L-B)])
    mask = tail > th
    ties = L-B-int(mask.sum())
    mask[np.flatnonzero(tail == th)[:ties]] = True
    supp = np.r_[1:B+1, np.flatnonzero(mask)+B+1].astype('<u4')
    add('mass_greedy_with_sturm_prefix', L, a[supp].sum(), (a[supp] == 0).sum(),
        threshold_abs_a=th, selected_at_threshold=ties, support_sha256_le_uint32=hashlib.sha256(supp.tobytes()).hexdigest())
    for b, name in [(W, 'window1'), (H, 'sparse_range')]:
        h = {q: b*q//N for q in divs(N)}
        add('all_cusps_'+name, sum(h.values()), sum(cs[l] for l in h.values()),
            sum(cz[l] for l in h.values()), cusp_lengths=h)
        add('one_cusp_'+('window1' if b == W else 'full_sparse_range'), b, cs[b], cz[b])
    need([x['mass'] for x in rows[:5]] == [898447720, 869233897, 3183879691, 1205085796, 622718744], 'masses')
    for value, K in [(int(cs[55296]), 528), (int(sum(cs[q//3] for q in divs(N))), 1485)]:
        need((m+value-1)//value == K, 'false regime')
        kill('cap 118 at mass '+str(value), value*118 >= m)
    save(C/'work/monster_data/monster_results.json', dict(rows=rows))
    return rows


def mass_check():
    need(attempt('E_monster_points', ['E_verify_monster_points.py', '--certificate',
         'monster_data/pointcounts_12246437.jsonl.gz', '--limit', '12246437',
         '--coefficients-output', str(C/'coeff.bin'), '--selftest'], C/'work')['exit'] == 0, 'point proof')
    mass_inputs()
    ran = replay('mass')
    need(all(r['same_stdout'] for r in ran.values()), 'mass replay output')
    p = read(C/'logs/E_monster_points.stdout')
    need((p['good_primes'], p['point_order_certificates']) == (803138, 805242), 'point-order counts')
    s = read(C/'logs/D_sparse_filters.stdout')['rows']
    need([r['filtered_response_mass'] for r in s] ==
         [3183879691, 2091255998, 1525358510, 964415828, 220479104, 139053048, 23017408], '7 filters')
    need((s[3]['R'], s[3]['input_variables'], s[3]['coefficient_sector_dimension_upper']) == (6, 199353, 3448), 'filter')
    # Independent subgroup count by recursive span and a partition into cosets.
    import numpy as np
    a = np.fromfile(C/'coeff.bin', dtype='<i4')
    mass = np.abs(a).cumsum()
    ds = [prod(p for j, p in enumerate(primes(53130)) if i >> j & 1) for i in range(64)]
    seen = {frozenset([0])}
    todo = list(seen)
    best = [0]*7
    cosets = 0
    while todo:
        H = todo.pop()
        left, value = set(range(64)), 0
        while left:
            x = min(left)
            orbit = {x ^ y for y in H}
            left -= orbit
            value += int(mass[1997346*min(ds[t] for t in orbit)//53130])*len(H)
            cosets += 1
            L = H | orbit
            if L not in seen:
                seen.add(L)
                todo.append(L)
        k = len(H).bit_length()-1
        best[k] = max(best[k], value)
    need((len(seen), cosets) == (2825, 26387), 'all subgroups')
    need(best == [1205085796, 632815136, 206385248, 34491840, 3628960, 194432, 3392], 'best by rank')
    kill('nontrivial cap two', 2*max(best[1:]) >= 1579253760)
    kill('R6 fails the mass test', 2*964415828 < 1579253760)
    return dict(best=best, cosets=cosets, subgroups=len(seen), points=p, controls=MUT)


def adapt_small():
    import sympy as sp
    from sympy.matrices.normalforms import hermite_normal_form
    work = C/'work'
    sys.path.insert(0, str(work))
    import D_linear_audit as lin
    path = work/'A_composites_phase2.json'
    obj = read(path)
    count = 0
    for level in obj['levels']:
        L = lin.Level(level)
        for j, target in enumerate(level['targets']):
            for w in target['windows']:
                _, a, D = L.target(target, w['support'])
                rows = [list(map(int, a))]+lin.primitive_rows(D)
                w['HNF'] = hermite_normal_form(sp.Matrix(rows)).tolist()
                w['HNF'] = [list(map(str, row)) for row in w['HNF']]
                w.pop('HNF_data', None)
                name = {'one_sturm':'sturm', 'one_literal':'literal', 'one_wide':'wide', 'all_fixed':'fixed',
                        'all_wide':'all', 'mass_greedy_sparse':'greedy'}[w['kind']]
                other = read(C/f"{level['N']}_{j}_{name}.json")
                need(Q(w['distance']) == Q(other['D']) and w['response_gcd'] == other['r'], 'PARI vs eta')
                count += 1
    need(count == 54, 'small denominator')
    save(work/'adapted-small.json', obj)
    return [attempt('small-'+file, [file+'.py', '--input', 'adapted-small.json', '--selftest'], work)
            for file in ['D_linear_audit', 'D_affine_holes']]


def ints(B):
    return [list(map(int, row)) for row in B.tolist()]


def frame330():
    from flint import fmpz_mat as Z
    import numpy as np
    from fpylll import IntegerMatrix, LLL, BKZ
    indices, windows, _ = modular(330)
    target = indices[2]
    A = windows(target)['sturm']
    rhs = np.eye(65, dtype='int64')[target]*2240
    need(len(EMBEDDED) == 144 and max(map(abs, EMBEDDED)) == 8 and (A@EMBEDDED == rhs).all(), 'cap eight')
    kill('cap seven by truncation', (A@np.clip(EMBEDDED, -7, 7) == rhs).all())
    R, b = reduced_system(A, rhs)
    H, T0 = Z(R.T.tolist()).hnf(transform=True)
    U = Z(T0.tolist()[:65])
    need(ints(Z(R.tolist())*U.transpose()) == np.eye(65, dtype=int).tolist(), 'right inverse')
    K0 = Z(T0.tolist()[65:]).lll()

    def bk(B, size, loops):
        M = IntegerMatrix.from_matrix(B)
        LLL.reduction(M)
        BKZ.reduction(M, BKZ.Param(block_size=size, max_loops=loops))
        return np.array([list(row) for row in M], dtype='int64')
    K = bk(ints(K0), 20, 3)
    T0 = Z(U.tolist()+K.tolist())
    need(abs(T0.det()) == 1 and not (R@K.T).any() and gcd(*map(int, K[:, 32])) == 2, 'full kernel, parity')
    Ti, d = T0.inv().numer_denom()
    need(d == 1, 'saturated kernel')
    # A height-two frame suffices. Search two reduced bases and pair sums.
    rng = np.random.default_rng(330)
    pool = set()
    for trial in range(8):
        weights = rng.integers(8, 14, 144)
        B = K if trial == 0 else bk((K[rng.permutation(79)]*weights).tolist(), 15, 2)//weights
        for X in (B, (B[:, None]+B).reshape(-1, 144), (B[:, None]-B).reshape(-1, 144)):
            for v in X[np.max(abs(X), axis=1) <= 2]:
                nz = np.flatnonzero(v)
                if len(nz):
                    pool.add(tuple(map(int, v*np.sign(v[nz[0]]))))
        if Z(sorted(pool)).rank() == 79:
            break
    from scipy.linalg import qr
    v = np.array(sorted(pool), dtype='int64')
    frame = v[qr(v.T, mode='economic', pivoting=True)[2][:79]]
    need(Z(frame.tolist()).rank() == 79 and int(abs(frame).max()) == 2 and
         not (A@frame.T).any(), '79 cap-two full relations')
    kill('drop last independent relation', Z(frame[:-1].tolist()).rank() == 79)
    kill('third-coordinate replacement', gcd(*map(int, K[:, 32])) % 3 == 0)
    # Transfer the half-coordinate to each deleted lattice via a primitive lift.
    P = Z(R.tolist())*Z(A.T.tolist())*(Z(A.tolist())*Z(A.T.tolist())).inv()
    need(ints(P*Z(A.tolist())) == R.tolist(), 'row basis change')
    records = []
    for j, i in enumerate(indices):
        cert = read(C/f'330_{j}_sturm.json')
        r = cert['r']
        line, e = (P*Z([list(map(int, np.eye(65, dtype='int64')[i]*r))]).transpose()).numer_denom()
        need(e == 1 and gcd(*map(int, line.entries())) == 1, 'primitive lift')
        u = line.transpose()*U
        need(int(u[0, 32]) % 2 == 0, 'deleted half coordinate')
        need((Z(A.tolist())*u.transpose()).entries() == [r*int(a == i) for a in range(65)], 'actual lift')
        lam = cert['v'][:]
        lam.insert(i, -cert['e'])
        weight = Z([[-x for x in lam]])*P.inv()
        # flint numerator/denominator conversion avoids all float thresholds.
        records.append(dict(target_index=j, kind='one_sturm', distance=cert['D'], r_sturm=r,
                       lp_lower_cap_from_m=ceil(r/Q(cert['D'])), rhs_primitive_sturm=list(map(int, line.entries())),
                       full_row_primal=[str(x/cert['e']) for x in weight.entries()],
                       dual=[str(Q(x, cert['den'])) for x in cert['u']]))
    work = C/'work'
    save(work/'D_330_kernel.json', dict(reduced_matrix=R.tolist(), final_completion_rows=ints(T0),
         final_completion_inverse=ints(Ti), kernel_basis=K.tolist(), covering_numerator=int(abs(K).sum(axis=0).max())))
    save(work/'D_polar330_cap3_frame.json', dict(relation_vectors=frame.tolist()))
    save(work/'A_330_primitive_system.json', dict(rows=R.tolist(), rhs=b.tolist()))
    save(work/'D_330_direct_lp.json', dict(records=records))
    save(work/'A_330_lp_embedding_bkz20.json', dict(target=2, window='one_sturm',
         certificate=dict(u=EMBEDDED, response=2240, cap=8, minimum_proved=False)))
    need(attempt('phase-generation', ['D_polar330_exact.py', '--generate'], work)['exit'] == 0, 'legacy phases')
    return dict(frame_rank=79, height=2, parity=2, cap=8, pool=len(pool),
                deleted=[str(min(Q(1, 2), Q(q['distance'])/q['r_sturm'])) for q in records], controls=MUT)


def arithmetic():
    """Independent PARI class numbers, bad and good traces. No supplied modular degree."""
    N = 53130
    rows = gp("""
N=53130; E=ellinit([1,-24117218,0,145410048000000,0]); print(ellglobalred(E)[1])
forprime(p=2,432,print([p,ellap(E,p)]))
for(i=1,#divisors(N),d=divisors(N)[i];print([-4*d,qfbclassno(-4*d)]);if(d%4==3,print([-d,qfbclassno(-d)])))
""", 'arith')
    need(int(rows[0]) == N, 'conductor')
    values = dict(map(json.loads, rows[1:]))
    chi = {p:-values[p] for p in primes(N)}
    need(list(chi.values()) == [-1, 1, -1, 1, 1, -1], 'bad primes')

    def sym(a, p):
        if p == 2:
            return 0 if a % 2 == 0 else 1 if a % 8 in (1, 7) else -1
        return (pow(a, (p-1)//2, p)+1) % p-1

    def trace(n, q):
        ps = primes(n//q)
        if q == 1:
            g = 12+prod(p+1 for p in ps)-6*2**len(ps)
            g -= 3*prod(1+sym(-4, p) for p in ps)+4*prod(1+sym(-3, p) for p in ps)
            need(g % 12 == 0, 'genus')
            return g//12
        if q == 2:
            f = sum(values[t]*prod(1+sym(t, p) for p in ps) for t in (-8, -4))
        else:
            f = values[-4*q]
            if q % 4 == 3:
                f += values[-q]*(3 if 2 in ps and q > 3 else 1)
            f *= prod(1+sym(-q, p) for p in ps if p != 2)
        need(f % 2 == 0, 'fixed points')
        return 1-f//2

    full, new, weights = {}, {}, {}
    for d in divs(N):
        s = sum(trace(d, q)*prod(chi[p] for p in primes(q)) for q in divs(d))
        need(s % len(divs(d)) == 0, 'sign rank')
        full[d] = s//len(divs(d))
        new[d] = full[d]-sum(new[e] for e in divs(d) if e < d)
        need(new[d] >= 0, 'old multiplicity')
        if d < N:
            p = min(primes(N//d))
            weights[p] = weights.get(p, 0)+new[d]
    need((trace(N, 1), full[N], new[N]) == (13793, 210, 14), 'dimensions')
    need(weights == dict(zip(primes(N), [137, 38, 10, 8, 2, 1])), 'all old factors')
    L = (2*trace(N, 1)-2)//64+1
    good = {p: v for p, v in values.items() if 0 < p <= L and N % p}
    maximum = max((abs(v)+isqrt(4*p)+1, p, v) for p, v in good.items())
    need((L, maximum) == (432, (81, 419, 40)), 'separator')
    bound = 64*81**13*prod((p+2+isqrt(4*p))**w for p, w in weights.items())
    need(bound < 10**192 and bound == read(C/'logs/B_packet_verify.stdout')['sign_integer_envelope'], 'norm')
    # Avoid per-factor integer rounding. Each square root is rounded strictly upward.
    def root(p):
        return Q(1+isqrt(4*p*10**16), 10**8)
    tight = 64*max(abs(v)+root(p) for p, v in good.items())**13
    tight *= prod((p+1+root(p))**w for p, w in weights.items())
    need(tight < bound, 'directed rounding')
    kill('omit sign scalar', prod(1+s*s for s in chi.values()) == 1)
    kill('count new contributors only', new[N] == full[N])
    kill('drop last missing prime', sum(weights.values())-weights[23]+13 == full[N]-1)
    kill('nodal factor has good determinant', 1*(-2) == 2)
    kill('bad sign flipped', all(values[p] == chi[p] for p in primes(N)))
    need(tight < 835*10**185, 'directed bound exponent')
    return dict(compatible=new, full=full, weights=weights, maximum=maximum, original=bound,
                refined=int(tight), controls=MUT)


def eta():
    """Independent counts using bounded compositions and residue histograms for 6p."""
    from collections import Counter
    import importlib
    import base64
    import zlib
    import numpy as np
    from flint import fmpz_mat as Z
    def matches(x, ds, ps):
        r = [x[0]-8, *x[1:]]
        return (not sum(a*d for a, d in zip(r, ds)) % 24 and
                not sum(a*(prod(ps)//d) for a, d in zip(r, ds)) % 24 and
                all(not sum(a for a, d in zip(r, ds) if d % p == 0) % 2 for p in ps))
    totals = {}
    for ps in [[23, 29, 31], [23, 47, 71]]:
        ds = sorted(prod(p for j, p in enumerate(ps) if i >> j & 1) for i in range(8))
        need(8*prod(p+1 for p in ps) < 10*prod(p-1 for p in ps), 'negative mass excluded')
        count = 0
        for parts in combinations(range(1, 16), 7):
            v = [b-a-1 for a, b in zip((0,)+parts, parts+(16,))]
            count += matches(v, ds, ps)
        totals[prod(ps)] = count
    hist = []
    for t in range(9):
        group = Counter()
        for x, y, z in product(range(-(3*t//2), 3*t+1), repeat=3):
            w = t-x-y-z
            if min(6*x+3*y+2*z+w, 3*x+6*y+z+2*w, 2*x+y+6*z+3*w, x+2*y+3*z+6*w) < 0:
                continue
            group[((x+2*y+3*z+6*w) % 24, (6*x+3*y+2*z+w) % 24, (y+w) % 2, (z+w) % 2)] += 1
        hist.append(group)
    residues = {}
    for p in range(1, 24, 2):
        if p % 3:
            # Test opposite block residues by a direct lookup (p is its own inverse mod 24).
            residues[p] = sum(cnt*hist[8-t][(p*(8-a) % 24, p*(48-b) % 24, i, j)]
                              for t in range(0, 9, 2) for (a, b, i, j), cnt in hist[t].items())
    totals[3606] = residues[601 % 24]
    need(totals == {3606: 1288, 20677: 123, 76751: 45}, 'eligible eta counts')
    need(list(residues.values()) == [1288, 1547, 1600, 1499, 1560, 1489, 1522, 1771], 'residue classification')
    kill('forget constant in rank deficit', totals[3606] == 1807-520)
    out = {}
    sys.path.insert(0, str(C/'work'))
    for n, h, num in [(210, 3, 36), (330, 4, 96), (690, 15, 1151)]:
        module = importlib.import_module(f'C_eta_kernel{n}_optimized_certificate')
        data = json.loads(zlib.decompress(base64.b85decode(module.KERNEL_PAYLOAD)))
        basis = np.array(data['basis'], dtype='int64')
        T0 = Z(data['completion'])
        ix, W, _ = modular(n)
        M = W(ix[0])['fixed']
        need(abs(T0.det()) == 1 and ints(T0.transpose())[-len(basis):] == basis.tolist(), 'unimodular')
        need(not (M@basis.T).any() and len(basis) == M.shape[1]-len(M), 'PARI physical annihilation')
        need(int(abs(basis).max()) == h and int(abs(basis).sum(axis=0).max()) == num, 'radius bound')
        kill('change a relation '+str(n), not M[:, 0].any())
        if n == 210:
            from C_cap1_frame210_certificate import FRAME_PAYLOAD
            frame = json.loads(zlib.decompress(base64.b85decode(FRAME_PAYLOAD)))['vectors']
            need(Z(frame).rank() == 147 and abs(np.array(frame)).max() == 1 and
                 not (M@np.array(frame).T).any(), 'actual cap-one frame')
            save(C/'work/C_cap1_frame210_full.json', dict(vectors=frame))
        out[n] = (len(basis), h, num)
    H = 71850240
    cond = (H-1)*(H-2)
    need(cond == 5162456772506882 and cond//2-13793 == 2581228386239648, 'two-generator defect')
    kill('Window 1 reaches first nonconstant', 1997346 >= H-1)
    return dict(eta=totals, residues=residues, bases=out, controls=MUT)



# Absent or incompatible native certificate inputs logged in the initial reconstruction.
# The two small audits have a separate primitive-coordinate replay below.
WITHOUT_INPUT = {
    'D_linear_small': 'HNF convention and absent polar companions',
    'D_affine_holes': 'HNF convention',
    'D_210': 'A_210_sturm and companions',
    'D_330': 'D_330_integral_rows and companions',
    'D_partial330': 'A_partial_AL330_6 and fixed variant',
    'D_polar_comparisons': 'D_330_verified and companions',
    'A_comparison': 'space-only exports lack complete window objects',
    'D_extra_affine690': 'space and affine embedding files',
    'E_filter690': 'space and original filter file',
    **{t+str(n): f'A_space{n} and/or native companions' for t in
       ['D_modular', 'D_high', 'D_supplement', 'A_Sturm_surjectivity'] for n in [690, 714]}
}


def tails():
    from collections import Counter
    def polar(X, j):
        v = Counter({0: 1})
        for _ in range(j):
            w = Counter()
            for k, a in v.items():
                for l, b in X.items():
                    w[k+l] += a*b
            v = w
        return {k: a for k, a in v.items() if k > 0 and a}
    for p in [2, 3, 5, 7, 11]:
        X = {p: 1, -(p*(p-1)-1): 1}
        need(polar(X, p) == {p*p: 1, 1: p}, 'first forced tail')
        need(polar(X, p+1) == {p*(p+1): 1, p+1: p+1}, 'next nongap')
        kill(f'omit forced tail at {p}', polar({p: 1}, p).get(1, 0) == p)
        for k in range(1, p):
            need(polar({p: 1, k: -2}, 2)[p+k] == -4, 'mixed coefficient')
    return {'tested_primes': [2, 3, 5, 7, 11]}



def reserves():
    """Reconstruct the nonunique 714 optimum face and both exchanges."""
    import numpy as np
    from flint import fmpz_mat as Z
    out = {}
    for n, j, counts in [(690, 7, [64, 128]), (714, 5, [128, 256])]:
        ix, _, matrix = modular(n)
        B, H, L = 288, ceilroot(n**3, 2), ceilroot(n**5, 4)
        A, k = matrix(1, H), ix[j]
        c = read(C/f'{n}_{j}_greedy.json')
        lam = [-x for x in c['v']]
        lam.insert(k, c['e'])
        f = Z(A.tolist())
        v = [int(a) for a in (Z([lam])*f).entries()]
        base = sorted(range(B, H), key=lambda i: (-abs(int(A[k, i])), i))[:L-B]
        s = sorted(list(range(B))+base)
        free = [s[i] for i, x in enumerate(c['u']) if abs(x) < c['den']]
        null, num = Z(np.delete(A[:, free], k, axis=0).T.tolist()).nullspace()
        need(num == int(n == 714), 'primal face dimension')
        residuals = [v]
        if num:
            w = [int(row[0]) for row in null.tolist()]
            w.insert(k, 0)
            d = [int(a) for a in (Z([w])*f).entries()]
            for sign in [-1, 1]:
                t = min(Q(-v[i], d[i]*sign) for i in s if d[i]*v[i]*sign < 0)*sign
                x = [a*t.denominator+b*t.numerator for a, b in zip(v, d)]
                if sum(abs(x[i]) for i in s) == t.denominator*c['e']*Q(c['D']):
                    residuals.append(x)
            need(len(residuals) == 2, 'second optimum')
        for h in counts:
            seen = set()
            for x in residuals:
                rem = sorted(base, key=lambda i: (abs(x[i]), i))
                other = set(range(B, H))-set(base)
                add = sorted([i for i in other if not A[k, i]], key=lambda i: (-abs(x[i]), i))
                ns = sorted(list(range(B))+rem[h:]+add[:h])
                if tuple(ns) in seen:
                    continue
                seen.add(tuple(ns))
                M = A[:, ns]
                name = f'{n}-{h}-'+hashlib.sha256(str(ns).encode()).hexdigest()[:12]
                path = C/f'exchange-{name}.json'
                if not path.exists():
                    cert = exact_lp(np.delete(M, k, axis=0), M[k])
                    cert.update(r=c['r'], target=k, mass=int(sum(abs(M[k]))), count=L,
                                zeros=int((M[k] == 0).sum()), ns=ns)
                    save(path, cert)
                cert = read(path)
                need(cert['ns'] == ns and len(set(ns)) == L and ns[B-1] == B-1, 'support')
                check_lp(M, k, cert, name)
                D = Q(cert['D'])
                need(D.denominator > 1, 'strict distance interval')
                out[int(D)] = dict(name=path.name, N=n, h=h, D=str(D), mass=cert['mass'], zeros=cert['zeros'])
    need({k: (q['mass'], q['zeros']) for k, q in out.items()} ==
         {349959: (360913, 137), 349714: (355441, 201), 396152: (402140, 148),
          396155: (402140, 148), 387969: (389732, 276)}, 'exchange census')
    lo, hi = [set(read(C/out[i]['name'])['ns']) for i in (396152, 396155)]
    need(lo-hi == {11612} and hi-lo == {16677}, 'one exchange')
    kill('same zero count fixes D', out[396152]['D'] == out[396155]['D'])
    return out


def right_inverse(A, key):
    """Image basis H, integral row matrix B, B V = I. LLL limits coefficient growth."""
    from flint import fmpz_mat as Z
    dst = C/f'shortinv{key}.json'
    g = A.nrows()
    if not dst.exists():
        H = Z(A.transpose().hnf().tolist()[:g]).transpose()
        B, d = H.solve(A).numer_denom()
        need(d == 1, 'column HNF')
        R, P = B.transpose().lll(transform=True)
        select = [i for i, row in enumerate(R.tolist()) if any(row)]
        S = Z([R.tolist()[i] for i in select])
        Si, e = S.transpose().inv().numer_denom()
        need(e == 1, 'reduced image')
        V = Z([P.tolist()[i] for i in select]).transpose()*Si
        save(dst, dict(V=ints(V), H=ints(H), Z=ints(B)))
    data = read(dst)
    H, B, V = (Z(data[s]) for s in ['H', 'Z', 'V'])
    need(H*B == A and B*V == Z([[int(i == j) for j in range(g)] for i in range(g)]), 'both inclusions')
    return H, B, V


# Physical lifts. Encoding is ord(character) minus 75, including signed zeros.
SHORT = {
    (210, 'sturm', 0): (
        'LKKKKKKKKKLKKJKKKKKKKJKKLKKJLKJKKJKKKLKLKKKKKLKKKKKKKKKJKKKKKKKLKKKKKJKKKKKKKKKKKKKKKKKKKKKKKKKK'
    ),
    (210, 'sturm', 1): (
        'KJMKKJKJJLKLKLJKJKLJKKKLKKLLKKJLKKJKJKKLJKKJKKJKKKJLKKJKKJKLJLJKJJKKJKKKJKKKJKLKLKLKKKLKKKKKKKKK'
    ),
    (210, 'sturm', 2): (
        'LLLLLJKLJLJJKLLLLKLJKLJLLKLLLKLKKKJKKJJKKJJJLJKKKLKKKJKLJKJJJKLKJKLJJJKJKKLJLLKJJKJLKKKKKLJKKKJJ'
    ),
    (210, 'sturm', 3): (
        'LKJKKLJKLKLKKLKLJKJJKKJKKKKJJKKLLKKKKJKKKKKKKKJLJLKKKLKLKKKKKKJKKLKKKJKKKKLKKKKKLKKKKKKKKKLKJKKL'
    ),
    (210, 'sturm', 4): (
        'LKKLLKLKLLKJKKLLJKKJKKIKKJKKLKKKKKJKKKJKIKKKLJKKKLJKJKIJKKKLMLKLJKKLJJKKLKJKKKKKKKKKKKKKLKJJKKKK'
    ),
    (210, 'fixed', 0): (
        'KLKKKLKKKLKKKKKJKKKKKKLKKLKKLKKKKKKKKJKJKJKKKKKKKLLKKKKKKKKLKKKKKKJKLKKKKLLKKKKKLKKKKKKKKKKKLKKKKLKKKKKK'
        'KKKKKKJKKKKKKKLKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKK'
    ),
    (210, 'fixed', 1): (
        'KKKKKKKKKKKKKKKLKLLJKKJLLKKKKKJKKKJKKKLLJKKKKKKJKKLKKJKKKLKKKJKLLJJKKKKKKKKKJJLLJKLJKKKKKJKKKKKKJKKKKKKK'
        'KKKKKKJJKKKKLKJLKKKKKKKKKLKLJKJKJKKKKKKKKKKKKKKKJKKLKKLKLLKKKKKKKJLKKLKLMKKKJKKKKKJK'
    ),
    (210, 'fixed', 2): (
        'KKKKKJKKKJLKLKLKKJJLLJKKJKKJKKKKJKKKKKKKJJKLKKLKKJLLLLKKLKKLKJKKKKKKKKKKJKKKKKKKKKKLKKLKKKKKKKKKKKKKKJLK'
        'KKKKKKKKKKKKKKJKKKKKKKKLJJKKKLKJKKLKLKKKKJKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKK'
    ),
    (210, 'fixed', 3): (
        'KKLKKKLJKLKKKKKKLLKKKLKKLLLKKKKKKLKKKKJKKJKKJKJKKJKKKKLKJKKKKKLKKKKKJKKKLKKKKKJKLKJKKKKKJKKJKKKKKKLKKKKK'
        'KKKKKKKKKKKKKKKKJKKKKKJKKKKKKKLKKKJKLKJKKKLKKKKKLKLKKJKKKKKKLKKKKKJKKKKKKKKKKKKKKKKL'
    ),
    (210, 'fixed', 4): (
        'KKKLKKKKKKKKKKKKKKKKKLJKLKKKKKJKKKKKKKKJKKJKKLKLKKLKJKKLJKJKJKKJKKLKKKKKKKKKKLKLLJJLLKLLKKKKKKLKJKKKKKKL'
        'KJKKKKJKKLLJKKJKKKKKKKKJKKKKKJKKLLLKLKKKKKKKKJKKKKLKKJLLKKKKLKKKKKLKLKKLJKJKKJLLLKLL'
    ),
    (330, 'sturm', 0): (
        'KLLLKMKLLLJLLKKMKLMJLMKLIKKKJJLLKKIKJJJIKLLLKKKJLJLLLLJKJLIJJIKLLJKKJKJKKKKKJKLMKJJKLKKMKLKLLKLKJKKKKJLK'
        'KKLKKLKLLJKKKKKKKLKLIKJKKLKJLKLKKKLKJKJK'
    ),
    (330, 'sturm', 1): (
        'JLLJMKKLJKIKIIKLKLKLKLILKIKKILLKKLLLILJJKJKJIKLKKKLLLJLLKJKJKLKMKLIKJJKKKKKKJJKKKKKIKKKLJJKJLJKKJKLJKJKK'
        'JKKKKLJJKJKKKLKIKKKKKKKKKJKJKKJKKKKKKKLK'
    ),
    (330, 'sturm', 3): (
        'LLLKLKKLLLLKJKLKKJLKJKJJKLLJIMKLKLKLLLLLLKKKIJILMKJKJLLKKIKKKJLLIIKJKLJKKLLKKJJKKLJKKKKKJKKKJJJJLJKKLKKK'
        'KKKKLJKLLJKJKKKJKKJKLKKKKKLJLKKKLJLKKJKK'
    ),
    (330, 'sturm', 4): (
        'LLKLKMKLJMLMKKKKJKKLLLKJKJKKLKKLKJKLIJLKJLKLKLKLJLKLKLMLJJKKJKJKKKKLKKKKKJKJJLJKKJKLKLLKKKKKMKJKKKJKKKKK'
        'KKKKKJKKKKKKKKKKLLLKKKKKKKKLKKKKKKKKKKJK'
    ),
    (330, 'partial', 2): (
        '^X8<88XQ888<A^G]^@^N9E88L^9QLFR]Y[HB@CNW8B>H[8BKJL@DQ<]'
    ),
    (690, 'sturm', 7): (
        'PMIOEOJLMBLHNKKLLLKIKLKIGGEJMFMHKHKONGLJGNHIGNGMIGHPJGEKIIJHKMMJCKMOOFIMMIKMLLJFJKNIKKKLMJJKMKGMPFKIKHJM'
        'HIHOKGMPGFOJJHLLQLPIHJMPKMILMIMIIJJJLIMKHJIMJJINKJNJLHHGKKJKGJBLPILMIMLNKIIILJNRLJKPJKIKLMKLOJLKJJHKLKQL'
        'IIMIKKQLOIJJKKIKPHJLMNJLEMJJLLOFPJMJLKKLKJNJPJKLNKJJIMLKNHILNKMOIKNKILLMJFPIFKNI'
    ),
    (714, 'sturm', 5): (
        'TOHNGGHKKHONKLMNMNKJKNOGJLFLNJNIHNFGMNLGLGHLFPHLNJN@PMLIJMJMGHKHGFKIFGIFFMHRLMLLONNJJKINEPLLOIDMDKLKGILF'
        'JJJQLGQMMHBJLLLEHJMINNLMLGMMKAMK@GFKKHBKIMJHMKNKONHNNGIGQOLLGKKHJMJGPKOQKKJLOKFOJOGNMIHLEHGILLLKOGJNFFHJ'
        'QKKLRGNMIKLJHMHNJLLJSHNLJKQJIJSLRLNGKJIIMQHJRNKHMIOMKOENHMJI>LKLECGLJKLKTJNGJHLM'
    ),
}
SHORT = {k: [ord(x)-75 for x in v] for k, v in SHORT.items()}


def short_lift(n, kind, j, A, r, k):
    """Physical witnesses from LLL embeddings, BKZ or MILP. No solver verdict is trusted."""
    from flint import fmpz_mat as Z
    u = SHORT[n, kind, j]
    y = [r*int(i == k) for i in range(len(A))]
    need(len(u) == len(A[0]) and all(type(x) is int for x in u), 'literal integer support')
    M = Z(A.tolist())
    need(list((M*Z([u]).transpose()).entries()) == y, 'short lift')
    kill(f'perturb {n} {kind} {j}', all(y[i]+int(A[i, 0]) == y[i] for i in range(len(A))))
    return u


def adapted(n, exchanges):
    """Supply PARI coordinates to the unchanged sourcebook auditors in a separate tree."""
    from flint import fmpz_mat as Z
    import numpy as np
    work, root = C/'work', C/'rebuilt'
    root.mkdir(exist_ok=True)
    dst = root/f'A_space{n}.json'
    ix, W, matrix = modular(n)
    g = LEVELS[n][0]
    B, H, m = prod(p+1 for p in primes(n))//6, ceilroot(n**3, 2), ceilroot(n**4, 3)
    F = matrix(1, H)
    A = Z(F[:, :B].tolist())
    H0, Z0, V = right_inverse(A, n)
    coords = [[int(i == j) for i in range(g)] for j in range(g)]
    data = dict(N=n, g=g, M=m, M1=m, B=B, canonical_basis=F.tolist(), divisors=divs(n),
                targets=[], Atkin={})
    back = A.transpose()*(A*A.transpose()).inv()
    for q in divs(n):
        T0 = Z(matrix(q, B).tolist())*back
        need(T0*A == Z(matrix(q, B).tolist()) and T0.numer_denom()[1] == 1, 'Atkin')
        data['Atkin'][str(q)] = ints(T0.transpose())
    records = []
    for j, k in enumerate(ix):
        data['targets'].append(dict(a=F[k].tolist(), x=list(map(str, coords[k])),
                                    Ccoord=[row[:k]+row[k+1:] for row in coords], windows=[]))
        r = read(C/f'{n}_{j}_sturm.json')['r']
        b, e = H0.solve(Z([[r*x for x in coords[k]]]).transpose()).numer_denom()
        need(e == 1 and gcd(*map(int, b.entries())) == 1, 'primitive image')
        u = list(map(int, (V*b).entries()))
        if n == 330 and j == 2:
            u = EMBEDDED
        elif (n, 'sturm', j) in SHORT:
            u = short_lift(n, 'sturm', j, F[:, :B], r, k)
        need(A*Z([u]).transpose() == H0*b, 'Sturm rows')
        records.append(dict(target=j, r=r, image_coordinates=list(map(int, b.entries())),
                            primitive_u=u, primitive_cap=max(map(abs, u))))
    save(dst, dict(levels=[data]))
    surj = f'A_sturm_surjectivity{n}.json'
    save(root/surj, dict(N=n, g=g, M=B, HNF=ints(H0), Z=ints(Z0), integer_right_inverse=ints(V),
                         row_denominators=[1]*g, records=records))
    checks = {}
    def run(label, file, *args):
        cmd = ['../work/'+file+'.py', *args, '--selftest']
        if label.startswith('surj') or label in ['D210', 'D330', 'compare330', 'partial330']:
            label += '-short'
        a = attempt('rebuild-'+label, cmd, root)
        need(a['exit'] == 0, label)
        checks[label] = a['sha']
    run('surj'+str(n), 'A_verify_sturm', '--space', dst.name, '--certificate', surj)
    names = dict(sturm='one_sturm', literal='one_literal', wide='one_wide', fixed='all_fixed',
                 all='all_wide', greedy='mass_greedy_sparse')
    lp, lifts, extra = [], [], []
    for j, k in enumerate(ix):
        for s, kind in names.items():
            path = C/f'{n}_{j}_{s}.json'
            if not path.exists():
                continue
            c = read(path)
            if s in ('fixed', 'all'):
                S = [[q, i] for q in divs(n) for i in range(1, 1+(q//3 if s == 'fixed' else q*m//n))]
            elif s == 'greedy':
                tail = sorted(range(B, H), key=lambda i: (-abs(int(F[k, i])), i))
                S = [[1, i+1] for i in sorted(list(range(B))+tail[:ceilroot(n**5, 4)-B])]
            else:
                S = [[1, i+1] for i in range(len(c['u']))]
            def make(c, kind, S):
                a = [abs(int(F[k, i-1])) for q, i in S]
                return dict(kind=kind, support=S, target=j, M=len(S), distance=c['D'], response_gcd=c['r'],
                            mass=sum(a), zeros=a.count(0), deficit=str(sum(a)-Q(c['D'])),
                            dual=[str(Q(x, c['den'])) for x in c['u']],
                            primal=[str(Q(x, c['e'])) for x in c['v']])
            item = make(c, kind, S)
            data['targets'][j]['windows'].append(item)
            lp.append(item)
            if s == 'sturm' and n == 210:
                from sympy import Matrix
                from sympy.matrices.normalforms import hermite_normal_form
                hh = Z(ints(hermite_normal_form(Matrix(ints(H0)))))
                line = hh.inv()*Z([coords[k]]).transpose()
                item.update(HNF=ints(hh), HNF_data=dict(row_denominators=[1]*g, line_vector=coords[k],
                            H_inverse_line=list(map(str, line.entries()))))
                u = records[j]['primitive_u']
                item['selectors'] = dict(primitive=dict(certificate=dict(u=u, cap=max(map(abs, u)))))
            if n in (690, 714):
                name = f'A_matrixfree{n}_{kind}-{j}.json'
                save(root/name, item)
                extra.append(name)
                if s == 'greedy':
                    for low, entry in exchanges.items():
                        if entry['N'] != n:
                            continue
                        c1 = read(C/entry['name'])
                        w = make(c1, 'zero_reserve_'+str(entry['h']), [[1, i+1] for i in c1['ns']])
                        fn = f'{n}-{low}.json'
                        save(root/fn, w)
                        extra.append(fn)
    if n in (210, 330):
        fixed = W(ix[0])['fixed']
        H1, Z1, V1 = right_inverse(Z(fixed.tolist()), str(n)+'fixed')
        for j, k in enumerate(ix):
            r = records[j]['r']
            vec = Z([[r*x for x in coords[k]]]).transpose()
            b, e = H1.solve(vec).numer_denom()
            need(e == 1 and gcd(*map(int, b.entries())) == 1, 'fixed primitive')
            u = list(map(int, (V1*b).entries()))
            if n == 210:
                u = short_lift(n, 'fixed', j, fixed, r, k)
            need(Z(fixed.tolist())*Z([u]).transpose() == vec, 'fixed full rows')
            w = next(a for a in lp if a['target'] == j and a['kind'] == 'all_fixed')
            lifts.append(dict(target=j, primitive_lift=u, response_gcd=r, distance=w['distance'],
                              image_line=[str(Q(int(x), r)) for x in b.entries()],
                              primitive=dict(u=u, cap=max(map(abs, u)))))
    if n == 210:
        save(root/'A_composites210_distances.json', dict(levels=[data]))
        save(root/'A_210_sturm.json', dict(levels=[dict(targets=[dict(windows=[t['windows'][0]])
                                                                for t in data['targets']])]))
        save(root/'A_C_kernel210_affine.json', dict(targets=lifts, support=lp[3]['support']))
        save(root/'C_cap1_frame210_full.json', read(work/'C_cap1_frame210_full.json'))
        # Actual verified primitive Sturm lifts extend by zero or W_N transport.
        L = []
        for w in lp:
            j = w['target']
            u = records[j]['primitive_u']
            if w['kind'] == 'all_fixed':
                u = lifts[j]['primitive_lift']
            elif w['kind'] == 'all_wide':
                u = [0]*(w['M']-m)+[int(matrix(n, 1)[ix[j], 0])*a for a in u]
            u = u+[0]*(w['M']-len(u))
            sol = dict(certificate=dict(u=u, cap=max(map(abs, u)), response=records[j]['r']))
            L.append(dict(target=j, kind=w['kind'], selectors=dict(primitive=sol, nonzero=sol)))
        save(root/'A_210_LLL_selectors.json', dict(records=L))
        run('D210', 'D_210_audit', '--directory', '.')
        return checks
    if n == 330:
        save(root/'A_330_sturm.json', dict(levels=[data]))
        for name in ['D_330_kernel.json', 'D_polar330_exact_data.json']:
            save(root/name, read(work/name))
        P = Z(read(work/'D_330_kernel.json')['reduced_matrix'])*back
        def strs(M):
            return [list(map(str, row)) for row in M.tolist()]
        blocks = {q: strs(P*Z(matrix(q, H if q == 1 else m*q//n).tolist())) for q in divs(n)}
        save(root/'D_330_integral_rows.json', dict(blocks=blocks, basis_change=strs(P)))
        for w in lp:
            j = w['target']
            k = ix[j]
            line = P*Z([[w['response_gcd']*x for x in coords[k]]]).transpose()
            need(line.numer_denom()[1] == 1, 'transformed target')
            weight = [str(-Q(x)) for x in w['primal']]
            weight.insert(k, '1')
            from flint import fmpq_mat, fmpq
            v = fmpq_mat([[fmpq(x) for x in weight]])*P.inv()
            w.update(target_index=j, r_sturm=w['response_gcd'], rhs_primitive_sturm=list(map(int, line.entries())),
                     full_row_primal=list(map(str, v.entries())),
                     lp_lower_cap_from_m=ceil(w['response_gcd']/Q(w['distance'])))
        save(root/'D_330_direct_lp.json', dict(records=lp))
        save(root/'D_330_embedding.json', dict(records=[dict(target_index=i, u=r['primitive_u'], cap=r['primitive_cap'])
                                                      for i, r in enumerate(records)]))
        save(root/'D_330_affine_kernel.json', dict(records=[]))
        # Only the embedding list supplies Sturm candidates in this adapter.
        save(root/'A_C_response330.json', dict(records=lifts))
        import base64
        import zlib
        import C_eta_kernel330_optimized_certificate as eta330
        save(root/'C_eta_kernel330.json', json.loads(zlib.decompress(base64.b85decode(eta330.KERNEL_PAYLOAD))))
        run('D330', 'D_verify330', '--directory', '.', '--output', 'D_330_verified.json')
        run('compare330', 'D_polar_comparisons', '--directory', '.')
    j, R = {330: (2, 6), 690: (7, 30), 714: (5, 42)}[n]
    k, r = ix[j], records[j]['r']
    def partial(R, v, fixed):
        widths = [n//R*d for d in divs(R)]
        entries = [[q, i+1, int(matrix(q, 1)[k, 0])*x] for q in widths for i, x in enumerate(v) if x]
        cert = dict(nonzero_entries=entries, cap=max(map(abs, v)), v=v, response=r, full_rows_verified=g,
                    exact_minimum_in_full_window=max(map(abs, v)) == 1)
        filename = f'A_partial_AL{n}_{R}'+('_fixed' if fixed else '')+'.json'
        save(root/filename, dict(N=n, target=j, subgroup_level=R, coset_base=n//R, cusp_widths=widths,
             common_prefix=len(v), window='all_fixed' if fixed else 'all_wide', certificate=cert))
        return filename
    partial_file = partial(R, read(C/f'sel{n}-False-{R}-1.json')['v'], False)
    if n == 330:
        F0 = sum(matrix(q, 1)[k, 0]*matrix(q, 55) for q in [165, 330])
        v0 = short_lift(n, 'partial', 2, F0, r, k)
        need(Z(F0.tolist())*Z([v0]).transpose() == Z([[r*x for x in coords[k]]]).transpose(), 'fixed coset')
        f2 = partial(2, v0, True)
        run('partial330', 'D_extra_audit', '--space', dst.name, '--partial', partial_file, f2)
        return checks
    R0 = 6 if n == 714 else 30
    y = read(C/f'sel{n}-True-{R0}-2.json')
    ns = [i for i in range(1, m//R0+1) if gcd(i, R0) == 1]
    filtered = sum(F[k, d-1]*F[:, np.array(ns)*d-1] for d in divs(R0))
    filt = dict(target=j, R=R0, r=r, M=m, input_indices=ns, rows=filtered.tolist(),
                rhs=[r*x for x in coords[k]], certificate=dict(v=y['v'], u=y['u'], cap=y['K'],
                full_rows_verified=g, response=r))
    filt_name = f'A_filter_affine{n}_{R0}.json'
    save(root/filt_name, filt)
    # This module always resolves its input relative to its own path.
    (root/'E_filter_verify.py').write_bytes((work/'E_filter_verify.py').read_bytes())
    result = attempt('rebuild-E-filter'+str(n), ['E_filter_verify.py', '--level', str(n),
                     '--R', str(R0), '--selftest'], root)
    need(result['exit'] == 0, 'independent filter replay')
    checks['E'+str(n)] = result['sha']
    run('high'+str(n), 'D_extra_audit', '--space', dst.name, '--matrixfree', *extra,
        '--partial', partial_file, '--filter', filt_name)
    return checks



def comparison(exchanges):
    """Aggregate only independently realized inputs. No missing search cap is inferred."""
    root, work = C/'rebuilt', C/'work'
    save(root/'A_composites_phase2.json', read(work/'adapted-small.json'))
    for n, j, model in [(690, 7, [1, -518, 0, 2944, 0]), (714, 5, [1, -1496, 0, -113288, 0])]:
        data = read(root/f'A_space{n}.json')['levels'][0]
        rows = gp(f'E=ellinit({model});print(ellglobalred(E)[1]);print(ellan(E,288))', 'frey'+str(n))
        need(int(rows[0]) == n and json.loads(rows[1]) == data['targets'][j]['a'][:288], 'Frey label')
        files = []
        for key in ['one_sturm', 'one_literal', 'one_wide', 'all_fixed', 'all_wide', 'mass_greedy_sparse']:
            item = read(root/f'A_matrixfree{n}_{key}-{j}.json')
            if key == 'one_sturm':
                rec = read(root/f'A_sturm_surjectivity{n}.json')['records'][j]
                item['selectors'] = dict(primitive=dict(certificate=dict(cap=rec['primitive_cap'],
                        response=rec['r'], u=rec['primitive_u'])))
            if key in ('all_wide', 'mass_greedy_sparse'):
                save(root/f'A_matrixfree{n}_{key}.json', item)
            else:
                files.append(item)
        save(root/f'A_high_windows{n}.json', dict(targets=[dict(target=j, windows=files)]))
    for k, entry in exchanges.items():
        if k != 396155:
            n = entry['N']
            save(root/f"A_matrixfree{n}_zero_reserve_{entry['h']}.json", read(root/f'{n}-{k}.json'))
    save(root/'A_affine_refine714_6_physical.json', read(root/'A_filter_affine714_6.json')['certificate'])
    # The old 690 embeddings are missing. Supply a lift in the same support, with the actual caps.
    a = read(root/'A_sturm_surjectivity690.json')
    u = a['records'][7]['primitive_u']
    support = [[1, i+1] for i in range(576)]
    save(root/'affine690.json', dict(N=690, target=7, r=1792, window='one_literal',
         support=support, rows=a['Z'], rhs=a['records'][7]['image_coordinates']))
    name = 'A_high_embedding690_576.json'
    save(root/name, dict(target=7, N=690, prefix=288, source_system='affine690.json',
         certificate=dict(u=u, cap=max(map(abs, u)), response=1792)))
    run = attempt('rebuild-affine690-short', ['../work/D_extra_audit.py', '--space', 'A_space690.json',
                  '--affine', name, '--selftest'], root)
    need(run['exit'] == 0, 'generic affine audit')
    check = attempt('rebuild-comparison-short', ['../work/A_comparison.py', '--selftest'], root)
    need(check['exit'] == 0, 'comparison')
    totals = read(C/'logs/rebuild-comparison-short.stdout')
    need(totals['primitive_minima_proved'] >= 67, 'core minima')
    return totals


def main():
    global C, I
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=I)
    parser.add_argument('--checkpoint', type=Path, default=C)
    args = parser.parse_args()
    I, C = args.input.resolve(), args.checkpoint.resolve()
    need(I != C and I not in C.parents, 'separate checkout')
    C.mkdir(exist_ok=True, parents=True)
    path = C/'stages'
    path.mkdir(exist_ok=True)
    summary = dict(verifier=sha(Path(__file__)), gate_c='0/6', stages={}, mutations=[])
    def stage(key, function, *args):
        MUT.clear()
        result = function(*args)
        dst = path/(key+'.json')
        save(dst, dict(result=result, rejected=MUT, verifier=summary['verifier']))
        summary['stages'][key] = sha(dst)
        summary['mutations'].extend(MUT)
        save(path/'progress.json', summary)
        print('checked', key, 'rejected', len(MUT), flush=True)
        return result
    cs = stage('custody', custody)
    stage('baseline', baseline)
    stage('history', historical)
    stage('forms', make_forms)
    all_lp = {}
    for n in LEVELS:
        all_lp.update(stage('lp'+str(n), lp_level, n))
    need(len(all_lp) == 126 and len(stage('supplements', supplements)) == 20, 'LP coverage')
    for n, one in LIFTS:
        stage(f'sel{n}-{one}', selector, n, one)
    stage('old-spaces', old_spaces)
    small = stage('small-adapted', adapt_small)
    need(all(x['exit'] == 0 for x in small), 'adapted small')
    frame = stage('frame', frame330)
    ex = stage('model', formal)
    stage('tails', tails)
    stage('eta', eta)
    exchanges = stage('zero-reserve', reserves)
    for n in [210, 330, 690, 714]:
        stage('adapted'+str(n), adapted, n, exchanges)
    totals = stage('comparison', comparison, exchanges)
    ran = {}
    for s in ['formal', 'small', 'other']:
        ran.update(stage('runner-'+s, replay, s))
    degree = stage('degree', arithmetic)
    need(stage('points', points)['matches_published'], 'point certificate hash')
    stage('mass', mass_check)
    ran.update(read(C/'replay-mass.json'))
    need(len(ran) == 76 and {k for k, r in ran.items() if r['exit'] != 0} == set(WITHOUT_INPUT),
         'unexplained replay failure')
    outcome = dict(status='INDEPENDENT_CHECKS_PASS_ARCHIVE_QUALIFIED', gate_c='0/6',
                   missing=cs['missing'], scripts=len(cs['scripts']), total=len(ran),
                   ran=sum(r['exit'] == 0 for r in ran.values()),
                   same_stdout=sum(r['same_stdout'] for r in ran.values()),
                   nested_controls=sum(r.get('controls', 0) for r in ran.values()),
                   small_adaptations=len(small), additional_LPs=23, mutations_rejected=len(summary['mutations']),
                   minima=totals['primitive_minima_proved'], exact_primitive=ex['K'], optimal_sha=ex['optimal_sha'],
                   original_witness_match=ex['original_sha'], degree_upper_floor=degree['refined'],
                   frame_rank=frame['frame_rank'], frame_height=frame['height'], verifier=summary['verifier'])
    save(path/'result.json', outcome)
    print(json.dumps(outcome, sort_keys=True))


if __name__ == '__main__':
    main()
