"""Replay the two-against-two cut, the integral pullback and the phase axes."""
from itertools import combinations, permutations, product
from math import gcd, prod
from common_r11 import Audit, F, commitment, det, dot, eye, kron, mm, require, scale, smith, tr

BITS = list(product(range(2), repeat=4))
SUPPORT = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 1, 1, 1), (1, 0, 1, 1))
SIGN = (1, -1, -1, 1)


def cut(A, n):
    M = [[0]*(n*n) for _ in range(n*n)]
    for (i, j, k, h), w in A.items():
        M[n*i+k][n*j+h] = w
    return M


def marginal(A, n, slot):
    axes = list(range(4))
    axes.pop(slot)
    v = [[0]*(n**3) for _ in range(n)]
    for word, w in A.items():
        i, j, k = [word[h] for h in axes]
        v[word[slot]][n*n*i+n*j+k] = w
    return mm(v, tr(v))


def balanced(A, n):
    norm = sum(z*z for z in A.values())
    return norm > 0 and norm % n == 0 and all(
        marginal(A, n, j) == eye(n, norm//n) for j in range(4))


def combine(T, Q):
    return {tuple(2*x+y for x, y in zip(r, s)): w*z
            for r, w in T.items() for s, z in Q.items()}


def eval_form(T, inputs):
    return sum(w*prod(inputs[j][bit] for j, bit in enumerate(word)) for word, w in T.items())


def phase(bits):
    return int(prod((1j*s)**b for b, s in zip(bits, SIGN)).real)


def outer(F, A):
    # The only complex values here are Gaussian integers well below 2^53.
    return {v: sum(w*prod(F[j][v[j]][u[j]] for j in range(4)) for u, w in A.items())
            for v in BITS}


def span(vectors):
    s = {0}
    for v in vectors:
        s |= {w ^ v for w in s}
    return frozenset(s)


def spaces(n):
    out = []
    for codim in range(n):
        retained = {}
        for basis in combinations(range(1, 1 << n), n-codim):
            sub = span(basis)
            if len(sub) == 1 << (n-codim):
                retained.setdefault(sub, basis)
        out.append(list(retained.values()))
    return out


def obstruction(a, A, n):
    """Exhaust all possible annihilator tuples of total codimension n-1 over F2."""
    sub = spaces(n)
    terms = [tuple(1 << v for v in x) for x, w in A.items() if w % 2]
    counts = {}
    for codims in product(range(n), repeat=4):
        if sum(codims) != n-1:
            continue
        key = ''.join(map(str, sorted(codims, reverse=True)))
        for box in product(*(sub[d] for d in codims)):
            found = False
            for u, v, w, z in product(*box):
                found = sum(1 for h, i, j, k in terms if h & u and i & v and j & w and k & z) % 2
                if found:
                    break
            a.check('slice obstruction F2 dimension '+str(n), found)
            counts[key] = counts.get(key, 0)+1
    return counts


def heights(a, n):
    """Integer upper block triangular tests for the nonzero exterior minor."""
    q = n//2
    keep = [n*i+j for i, j in product(range(n), repeat=2) if i % 2 == j % 2]
    ncases = 0
    for prime, left, right in product((2, 3, 5, 7), range(4), range(4)):
        def lift(t):
            return [[(prime**((i+t) % 3)) if i == j else
                     (0 if i % 2 > j % 2 else int(i % 2 < j % 2)*(i-j+t))
                     for j in range(n)] for i in range(n)]
        G, H = lift(left), lift(right)
        M = kron(G, H)
        volume = det([[M[i][j] for j in keep] for i in keep])
        a.check('adapted exterior minor', volume == (det(G)*det(H))**q)
        if q != 1 and volume > 1:
            a.reject('missing exponent q', volume == det(G)*det(H))
        ncases += 1
    return ncases


def channels(a, M, h):
    H = [[h, 1], [h, -1]]
    K = kron(H, H)
    result = mm(mm(tr(K), M), K)
    d = [h*h, h, h, 1]
    C = [[F(result[i][j], 2*d[i]*d[j]) for j in range(4)] for i in range(4)]
    a.check('integral Hadamard', set(sum(C, [])) == {-1, 1} and mm(C, tr(C)) == eye(4, 4))
    expected = [2, 4*h*h, 4*h*h, 8*h**4]
    a.check('Smith factors', smith(result) == expected)
    a.check('exact norm', sum(x*x for x in sum(result, [])) == 4*(h*h+1)**4)
    a.reject('divide a second time', all(x % 4 == 0 for x in sum(result, [])))
    return expected


def raw_pullback(a, M, rows, h):
    P, F5, S = rows[1], rows[0], rows[3]
    a.check('class labels', P == [-2, 2] and F5 == [-2, 2-2*h])
    sections = [[-1, -1, 0, 0], [3, 4, 0, 1]] if h == 4 else [[-1, 1, 0, 8], [0, 0, 0, 1]]
    a.check('sections', mm(sections, rows) == [[h, h], [1, -1]]
            and max(abs(k) for k in sum(sections, [])) <= 8
            and max(sum(k != 0 for k in z) for z in sections) <= 3)
    a.check('index on corrected labels', smith(rows) == [1, 2*h])
    a.reject('ignore square label', smith(rows[:3]) == [1, 2*h])
    for i, j, step in product(range(2), range(4), (-1, 1)):
        v = [u[:] for u in sections]
        v[i][j] += step
        a.reject('one coefficient of section', mm(v, rows) == [[h, h], [1, -1]])
    raw = kron(rows, rows)
    C = mm(mm(raw, M), tr(raw))
    a.check('content before scalar', gcd(*sum(C, [])) == 2)
    gram = mm(tr(rows), rows)
    predicted = sum(x*y for x, y in zip(sum(M, []), sum(mm(mm(kron(gram, gram), M), kron(gram, gram)), [])))
    a.check('raw quotient norm', predicted == sum(v*v for v in sum(C, [])))
    Ginv = scale(F(1, det(gram)), [[gram[1][1], -gram[0][1]], [-gram[1][0], gram[0][0]]])
    right = mm(rows, Ginv)
    a.check('minimum metric', mm(tr(rows), right) == eye(2) and mm(tr(right), right) == Ginv)
    a.reject('forget metric', Ginv == eye(2))
    if h == 4:
        a.check('ordinary square', S == [15, 9])
        T = [[4, 1], [28, -7]]
        MK = kron(T, T)
        wrong = smith(mm(mm(tr(MK), M), MK))
        a.check('uncorrected marked Smith', wrong == [14, 448, 21952, 702464])
        a.reject('lose marked index', wrong == [2, 64, 64, 2048])
    return [8*predicted, det(gram)]


def run(group):
    a = Audit()
    data = group['results']
    Q = {r: phase(r) for r in BITS if phase(r)}
    delta = {(0,)*4: 1, (1,)*4: 1}
    a.check('axes and rank', len(Q) == 8 and balanced(Q, 2) and smith(cut(Q, 2)) == [1, 1])
    G = mm(cut(Q, 2), tr(cut(Q, 2)))
    a.check('axis squared singular values', mm(G, G) == scale(4, G) and sum(G[i][i] for i in range(4)) == 8)
    matrices = [[[1, 1], [s*1j, -s*1j]] for s in SIGN]
    adj = [[[-s*1j, -1], [-s*1j, 1]] for s in SIGN]
    a.check('Gaussian integral inverse', all(x == 2*phase(k) for k, x in outer(matrices, delta).items())
            and all(x == 8*delta.get(k, 0) for k, x in outer(adj, Q).items()))
    for j in range(4):
        bad = adj[:]
        bad[j] = tr(adj[j])
        a.reject('wrong adjugate transpose', all(x == 8*delta.get(k, 0) for k, x in outer(bad, Q).items()))
    for v in BITS:
        z = [1j**bit for bit in v]
        a.check('phase conjugation', eval_form(Q, [(x.real, x.imag) for x in z]) ==
                (z[0]*z[1].conjugate()*z[2].conjugate()*z[3]).real)
    for i, j in permutations(range(4), 2):
        if SIGN[i] != SIGN[j]:
            r = tuple(int(k in (i, j)) for k in range(4))
            a.reject('no conjugation at opposite legs', Q[r] == -1)
    walsh, lifted, cuts, smith_data, signed = [], [], {}, {}, []
    for e, d in product((1, -1), repeat=2):
        w = [1, e, d, -e*d]
        walsh.append(w)
        T = dict(zip(SUPPORT, w))
        M = cut(T, 2)
        A, W = combine(T, Q), combine(T, delta)
        a.check('singleton balances', balanced(T, 2) and balanced(W, 4) and balanced(A, 4))
        a.check('permutation channel cut', mm(M, tr(M)) == eye(4))
        a.check('diagonal parity', sum(T.values()) % 2 == 0)
        V = cut(W, 4)
        E = mm(V, tr(V))
        a.check('flat integral phase cut', mm(E, E) == E and sum(E[j][j] for j in range(16)) == 8)
        U = cut(A, 4)
        gram = mm(U, tr(U))
        a.check('flat full cut', mm(gram, gram) == scale(4, gram) and sum(gram[j][j] for j in range(16)) == 32)
        if (e, d) == (1, 1):
            cuts['2'] = obstruction(a, delta, 2)
            cuts['4'] = obstruction(a, W, 4)
        table = []
        for _, (b, r, _, _, y) in data['packets']:
            reading = eval_form(T, [(b, r)]*4)
            table.append(reading)
            a.check('signed diagonal', reading == (2*y if e == 1 else 2*d*r**3*b))
            if r*b != 0:
                bad = dict(T)
                bad[SUPPORT[-1]] *= -1
                a.reject('flip fourth sign', eval_form(bad, [(b, r)]*4) == reading)
            for label in SUPPORT:
                raw = prod((b, 7*r)[x] for x in label)
                a.check('unmark before adding', raw == prod((b, r)[x] for x in label)*7**sum(label))
                if r*b and sum(label) == 3:
                    a.reject('only one factor of seven', raw == prod((b, r)[x] for x in label)*7)
        signed.append(table)
        for h in (1, 2, 3, 4, 5, 7, 8, 11, 16, 29, 32):
            smith_data[str(h)] = channels(a, M, h)
        lifted.append([raw_pullback(a, M, data['columns'][name], h)
                       for name, h in [('ordinary', 4), ('binary', 8)]])
    a.check('Walsh decomposition', mm(walsh, tr(walsh)) == eye(4, 4)
            and smith(walsh) == [1, 2, 2, 4] and list(map(sum, tr(walsh))) == [4, 0, 0, 0])
    a.reject('denominator two on independent inputs', list(map(sum, tr(walsh))) == [2, 0, 0, 0])
    a.reject('single unrestricted coordinate is balanced', balanced({SUPPORT[0]: 1}, 2))
    # Exhaust signed permutation tensors on the channel cut. Count all diagonal multiples.
    counts = {}
    for perm in permutations(range(4)):
        for signs in product((1, -1), repeat=4):
            T = {(i//2, j//2, i % 2, j % 2): z for i, (j, z) in enumerate(zip(perm, signs))}
            a.check('all signed permutations', balanced(T, 2))
            c = [sum(z for u, z in T.items() if sum(u) == k) for k in range(5)]
            if not any(c[0:1]+c[2:]):
                key = str(c[1])
                counts[key] = counts.get(key, 0)+1
                a.check('even equal-input multiple', c[1] % 2 == 0)
    a.check('sharp parity obstruction', '2' in counts and '1' not in counts)
    return a.receipt(dict(marked_smith=[14, 448, 21952, 702464], raw=lifted, walsh=walsh,
                          signed=signed, smith=smith_data, slice_F2=cuts, parity_histogram=counts,
                          exterior_tests=[heights(a, n) for n in (2, 4)], phase_digest=commitment(cut(Q, 2))))
