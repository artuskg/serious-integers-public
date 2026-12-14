"""CP-W2-109. Robust Hankel lower bound for total net pole order.
Optional --jets PATH consumes the exact compact JSON from CP108 --emit PATH.
Without it the adjacent pinned verifiers regenerate that input on the worker.
"""
from hashlib import sha256
from pathlib import Path
import sys
import json

JET_SHA = 'dde1f4c8aab1a308ea1f98421aba33d23bdb21b88994b51b709d4e90a8db10d1'
SRC_SHA = '2693c5e7ccb346c38e6dbaed9873ca442d49abe04bf920ea7ff1fabf5dea56d7'

def check(ok, why):
    if not ok:
        raise AssertionError(why)


P = 480
S = 1 << P


def matrix(data,n):
    d = [(abs(data[2*i][0]).bit_length()-P)//2 for i in range(n)]
    check(min(d)>0, 'dyadic exponents')
    m = [[data[i+j][0] >> (d[i]+d[j]) for j in range(n)] for i in range(n)]
    e = [[1-(-data[i+j][1] >> (d[i]+d[j])) for j in range(n)] for i in range(n)]
    return m,e


def propose(matrix):
    n = len(matrix)
    M = [row+[S*int(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        k = max(range(j,n),key=lambda i:abs(M[i][j]))
        M[j],M[k] = M[k],M[j]
        u = M[j][j]
        check(u!=0, 'pivot')
        M[j] = [(x<<P)//u for x in M[j]]
        for i in range(n):
            if i!=j:
                t = M[i][j]
                M[i] = [x-(t*y >> P) for x,y in zip(M[i],M[j])]
    return [r[n:] for r in M]


def residual(M,E,R):
    n = len(M)
    check(len(E)==len(R)==n and all(len(row)==n for row in M+E+R), 'square')
    check(min(map(min,E)) >= 0, 'nonnegative radii')
    v = []
    for i,row in enumerate(R):
        exact = sum(abs(sum(a*b for a,b in zip(row,col)) - (S*S if i==j else 0))
                    for j,col in enumerate(zip(*M)))
        rad = sum(abs(a)*sum(e) for a,e in zip(row,E))
        v.append(exact+rad)
    return max(v)


def load():
    if '--jets' in sys.argv:
        raw = Path(sys.argv[sys.argv.index('--jets')+1]).read_bytes()
    else:
        base = Path(__file__).with_name('verify_cp_w2_108.py')
        check(sha256(base.read_bytes()).hexdigest()==SRC_SHA,'CP108 source')
        import verify_cp_w2_108 as cp
        raw = cp.encode(cp.jets())
    check(sha256(raw).hexdigest()==JET_SHA,'jet digest')
    data = json.loads(raw)
    check(len(data)==79 and all(type(x)==type(e)==int and e>0 for x,e in data),'jet schema')
    print('input SHA-256',JET_SHA)
    return data


def verify(data):
    M,E = matrix(data,40)
    R = propose(M)
    upper = residual(M,E,R)
    check(upper << 135 < S*S,'worst-case residual')
    print('normalized residual < 2^-135, bit length before normalization',upper.bit_length())
    print('exact residual numerator',upper)
    print('integer matrix digest',sha256(json.dumps([M,E,R],separators=(',',':')).encode()).hexdigest())
    return M,E,R


def controls(M,E,R):
    # Preserve the proposed inverse and remove a column of the tested matrix.
    Z = [[0]+row[1:] for row in M]
    check(residual(Z,E,R) >= S*S, 'singular column passes')
    # These radii admit an entirely zero matrix and cannot certify a positive rank.
    F = [[abs(a)+b for a,b in zip(m,e)] for m,e in zip(M,E)]
    check(residual(M,F,R) >= S*S, 'radii containing zero pass')
    T = R[:]
    T[0] = [-v for v in R[0]]
    check(residual(M,E,T) >= S*S, 'inverse sign passes')
    check(residual([[2*S]],[[1]],[[S//2]])==S//2, 'scalar normalization')
    check(residual([[S,0],[0,S]],[[3,5],[2,0]],[[S,0],[0,S]])==8*S, 'row sum norm')


if __name__ == '__main__':
    controls(*verify(load()))
    print('PASS CP-W2-109 certified minor of size 40')
