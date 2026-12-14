"""CP-W2-105. Reconstruct the 1762 field's class digits by exact witnesses.
PARI/GP proposes elements. No class-group computation or factorization output
by PARI is trusted by the Python checker. Run python3 -B -O with gp on PATH.
"""
from hashlib import sha256
from math import isqrt
from pathlib import Path
from subprocess import run

DIGEST = '4334bffcf32c51d6693c11ad0b719cea4d2eec84d5015440314139705711fc45'
G = [-4, 12, 1, -11, -1]
S = [-39042, -38178, -10332, -33, 301, 33]
D = 168939
BAD = (2, 881)


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def primes(N):
    return [p for p in range(2, N+1) if all(p % k for k in range(2, isqrt(p)+1))]


def value(f, x):
    return sum(c*x**i for i, c in enumerate(f))


def mul(a, b, f, p=0):
    d = len(f)
    c = [0]*(2*d-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for k in range(2*d-2, d-1, -1):
        for j in range(d):
            c[k-d+j] -= c[k]*f[j]
    return [v % p if p else v for v in c[:d]]


def kind(p):
    if p in BAD:
        return 0, 0
    x = [0, 1, 0, 0, 0]
    one = [1, 0, 0, 0, 0]
    orbit = [x]
    for d in range(1, 6):
        a, z, k = one, orbit[-1], p
        while k:
            if k & 1:
                a = mul(a, z, G, p)
            z = mul(z, z, G, p)
            k //= 2
        if a == x:
            break
        orbit.append(a)
    check(a == x and d in (1, 2, 3, 5), ('order', p))
    if d != 5:
        return d, 0
    v = one
    for i in range(5):
        for j in range(i):
            v = mul(v, [x-y for x, y in zip(orbit[j], orbit[i])], G, p)
    check(v[1:] == [0]*4 and (v[0]**2 - 7048**2) % p == 0, ('orientation', p))
    return 5, 1 if v[0] == 7048 % p else -1


def propose(wanted):
    gp = r"""
s=x^6+33*x^5+301*x^4-33*x^3-10332*x^2-38178*x-39042;
b=bnfinit(s,1);
l=idealhnf(b,31,x-27);
l2=idealmul(b,l,l);
v=INPUT;
{for(i=1,#v,
p=v[i];
w=idealprimedec(b,p);
P=w[1];
for(j=2,#w,if(w[j].f<P.f,P=w[j]));
e=if(bnfisprincipal(b,P,0)==[0]~,1,-1);
if(e==-1,P=idealmul(b,P,l2));
z=bnfisprincipal(b,P,3);
r=lift(nfbasistoalg(b,z[2]))*168939;
print(p," ",e," ",strjoin(vector(6,k,Str(polcoef(r,k-1)))," "));
)}
"""
    res = run(['gp', '-fq', '-s', '64000000'], input=gp.replace('INPUT', str(wanted)),
              text=True, capture_output=True, check=True)
    if '***' in res.stderr:
        raise RuntimeError(res.stderr[:400])
    rows = [list(map(int, line.split())) for line in res.stdout.splitlines()]
    check([r[0] for r in rows] == wanted, 'element list')
    return {p: (e, a) for p, e, *a in rows}


def norm(a, p):
    # Characteristic polynomial via Newton identities on multiplication by a(t).
    check(len(a) == 6, ('shape', p))
    b = [1, 0, 0, 0, 0, 0]
    c = [1]
    traces = [0]
    for k in range(1, 7):
        b = mul(b, a, S)
        u = b
        tr = 0
        for j in range(6):
            tr += u[j]
            u = [-u[-1]*S[i] + (u[i-1] if i else 0) for i in range(6)]
        traces.append(tr)
        q, r = divmod(-sum(c[k-i]*traces[i] for i in range(1, k+1)), k)
        check(r == 0 and q % D**k == 0, ('algebraic integer', p, k))
        c.append(q)
    return c[-1] // D**6


def certify(p, d, o, w, r31):
    if d == 0:
        return 9
    if d == 2:
        return 0
    e, a = w
    check(e in (1, -1), ('sign', p))
    if e == -1:
        check(value(a, r31) % 961 == 0, ('reference square', p))
    f = 3 if d == 3 else 1
    check(abs(norm(a, p)) == p**f * (961 if e == -1 else 1), ('norm', p))
    return {1: 1, 3: 3, 5: 5}[d] + (2 if d == 5 else 1)*(e == -1) + (o == -1)


def verify():
    P = primes(14000)
    K = {p: kind(p) for p in P}
    W = propose([p for p in P if K[p][0] in (1,3,5)])
    roots = [r for r in range(27, 961, 31) if value(S+[1], r) % 961 == 0]
    check(K[31] == (2, 0) and len(roots) == 1 and D % 31, 'reference prime')
    r = roots[0]
    codes = ''.join(str(certify(p, *K[p], W.get(p), r)) for p in P)
    check(sha256(codes.encode()).hexdigest() == DIGEST, 'complete class table digest')
    print('digits 0..9', [codes.count(str(j)) for j in range(10)], 'root', r)
    print('SHA-256', DIGEST)
    return K, W, r


def reject(label, thunk):
    try:
        thunk()
    except AssertionError as err:
        print('Detected', label, 'by', err.args[0])
        return
    raise RuntimeError(('undetected', label))


if __name__ == '__main__':
    K, W, r = verify()
    e, a = W[5]
    check(e == -1 and W[11][0] == 1 and K[5] == (5, -1), 'split/lift controls')
    reject('forget auxiliary ideal', lambda: certify(5, *K[5], (1, a), r))
    reject('wrong root', lambda: certify(5, *K[5], (e, a), r+31))
    reject('nonintegral unit scaling', lambda: norm([1]+[0]*5, 5))
    reject('wrong norm', lambda: certify(11, *K[11], (1, [D]+[0]*5), r))
    print('PASS CP-W2-105 exact witness replay')
