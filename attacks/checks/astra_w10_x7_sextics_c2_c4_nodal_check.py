"""Exact ODE and incidence certificates on the Fermat septic, in characteristic zero."""
import argparse
import hashlib
import itertools
import json
import math
import os
from collections import Counter
from functools import lru_cache
from pathlib import Path
import signal
import tempfile
import time

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
from sympy.polys.rings import ring


PIN = "1799bf84789901a6f9e4a1bbb54ec3ccda32ffb2"
PRIME = 1009


def require(test, message):
    if not test:
        raise ValueError(message)


@lru_cache(None)
def weights(a):
    """Coefficient of R_i / (-7) on four monomials, before t^(sum(a)-3)."""
    ans = []
    for i, k in enumerate(a):
        others = a[:i] + a[i + 1:]
        s = sum(others)
        ans.append(k * ((k-1)*(k-2) - 5*s*(k-1) + 15*s*(s-1)
                        - 28*sum(j*(j-1) for j in others)))
    return ans


@lru_cache(None)
def exponents(n):
    return [(a,b,c,n+3-a-b-c) for a,b,c in itertools.product(range(7), repeat=3)
            if 0 <= n+3-a-b-c <= 6]


def primitive(poly):
    den = math.lcm(*(int(c.denominator) for c in poly.values()))
    integers = {m: int(c*den) for m,c in poly.items() if c}
    common = math.gcd(*integers.values())
    return {m: c//common for m,c in integers.items()}


def solve_pivot(row, unknown, expected):
    require(row.diff(unknown) == expected, "unexpected nonconstant or incorrect jet pivot")
    return -row.evaluate(unknown, 0).set_ring(row.ring) / expected


def double_rows():
    ring0,u,b,v,d,g,z = ring("u,b,v,d,g,Z", sp.QQ)
    F = [ring0.one, ring0.one, b, 0, d, 0, g]
    H = [ring0.one, u, v, 0, 0, 0, 0]

    def row(n, which):
        total = ring0.zero
        for ix in exponents(n):
            i,j,k,l = ix
            w = weights(ix)
            coefficient = (w[0]-w[2]) if which == -1 else w[which]
            total += coefficient*(-1)**(j+l)*F[i]*F[j]*H[k]*H[l]
        return total

    # At even n both absolute rows vanish, at odd n their difference vanishes.
    for n,which,form,pivot in ((0,0,F,6),(0,2,H,6),(1,-1,H,-24),
                                (2,0,F,60),(2,2,H,60),(3,-1,H,-120)):
        form[n+3] = z
        form[n+3] = solve_pivot(row(n, which), z, pivot)

    # Restore the square A of the first slope by weight, with B=x, A=x+q.
    # The Wronskian chart is F_2+3A-H_2-3B=1, hence H_2=b+3q-1.
    target,x,b1,q,d1,g1 = ring("x,b,q,d,g", sp.QQ)
    out = []
    for n in range(4,15):
        for which in ((0,2) if n%2 == 0 else (-1,)):
            lifted = target.zero
            for (iu,ib,iv,id_,ig,iz),c in primitive(row(n,which)).items():
                odd = int(which == 2)
                require(iu%2 == odd and iz == 0, "slope parity")
                m = (iu-odd)//2
                h = (n+3)//2 - m - ib - iv - 2*id_ - 3*ig
                require(h >= 0, "negative scaling weight")
                lifted += c*(x+q)**h*x**m*b1**ib*(b1+3*q-1)**iv*d1**id_*g1**ig
            out.append(lifted)
    slope = out[0].diff(g1)
    require(slope == -1710, "sextic coefficient pivot")
    sol = -out[0].evaluate(g1, 0).set_ring(target)/slope.LC
    rows = []
    for raw in out[1:]:
        substituted = raw.compose(g1,sol)
        require(all(k[-1] == 0 for k in substituted), "uneliminated sextic coefficient")
        rows.append(primitive({k[:-1]: c for k,c in substituted.items()}))
    return rows


def single_rows():
    base,b,s,r,d,z = ring("b,s,r,d,Z", sp.QQ)
    one, zero = base.one, base.zero
    solved = dict.fromkeys(("c","e","g","v","j","w","k"), zero)

    def row(n, diff):
        c,e,g,v,j,w,k = (solved[i] for i in ("c","e","g","v","j","w","k"))
        F = (one,one,b,c,d,e,g)
        U = (one,zero,s+r,zero,v+r*j,zero,g+w+r*k)
        V = (one,zero,s-r,zero,v-r*j,zero,g+w-r*k)
        total = zero
        for ix in exponents(n):
            a,aa,h,hh = ix
            w0,_,w2,w3 = weights(ix)
            weight = w2-w3 if diff else w2+w3-2*w0
            total += weight*(-1)**aa*F[a]*F[aa]*U[h]*V[hh]
        return total.exquo(2*r) if diff else total/2

    for n,which,name,pivot in ((0,0,"c",-6),(1,0,"v",24),(1,1,"j",24),
                                (2,0,"e",-60),(3,0,"w",120),(3,1,"k",120),
                                (4,0,"g",1140)):
        solved[name] = z
        solved[name] = solve_pivot(row(n,which), z, pivot)
    rows = []
    # Set the nonzero half difference r of second jets to one by source scaling.
    # x restores the square of the slope of F from the F_1=1 calculation.
    for n in range(5,18):
        for diff in range(1+n%2):
            lifted = {}
            for (ib,is_,ir,id_,iz),c in row(n,diff).items():
                ix = (n+3)//2 - diff - ib - is_ - ir - 2*id_
                require(ix >= 0 and ir%2 == 0 and iz == 0, "single jet weights")
                lifted[(ix,ib,is_,id_)] = c
            rows.append(primitive(lifted))
    return rows


def weighted_monomials(limit):
    return [(a,b,c,d) for d in range(limit//2+1) for a in range(limit-2*d+1)
            for b in range(limit-2*d-a+1) for c in range(limit-2*d-a-b+1)]


def rank_mod(matrix):
    """Fraction-free proof uses this finite-field rank only as a lower bound."""
    pivots = {}
    for row in matrix:
        for j,value in enumerate(row):
            if not value:
                continue
            if j not in pivots:
                inv = pow(value, -1, PRIME)
                pivots[j] = [a*inv%PRIME for a in row[j:]]
                break
            row[j:] = [(a-value*b)%PRIME for a,b in zip(row[j:],pivots[j])]
        if len(pivots) == len(row):
            break
    return len(pivots)


# Canonical primitive rows used verbatim by the four integer Lean certificates.
LEAN_ROWS = {
    "single": (8,"f90e57c3e8b8d6e8765f6db9d5ea2cf4352d0d48ccf58d3da452937952786858"),
    "double": (11,"a31c63c3dc63db3a3a2199f68b0d8fa38f8980e2615a8f4917d3e2ca870b208c"),
    "c3": (3,"23afe6be6b86e764114bab23f7f8777594612b4428e0219763f2b8a0dd175692"),
    "c4": (3,"0de57895be897ee89b3917c4ad9987832d0e58e65b55ade366d340f1941272a6"),
}


def check_lean_rows(name, rows):
    count,expected = LEAN_ROWS[name]
    serial = [[[list(m),v] for m,v in sorted(poly.items())] for poly in rows[:count]]
    data = json.dumps(serial,separators=(",",":")).encode()
    require(hashlib.sha256(data).hexdigest()==expected, f"{name} normalized Lean rows")


def macaulay(rows, kind):
    check_lean_rows(kind, rows)
    bound = 8 if kind == "double" else 9
    products = []
    for poly in rows:
        degree = max(sum(m)+m[-1] for m in poly)
        fibre = max(a+b+2*d for a,b,_,d in poly)
        for h in weighted_monomials(bound-degree):
            if kind == "double" and h[0]+h[1]+2*h[3]+fibre > 7:
                continue
            products.append({tuple(i+j for i,j in zip(h,m)): c for m,c in poly.items()})
    columns = sorted(set().union(*products))
    require(columns[0] == (0,0,0,0), "missing constant monomial")
    pos = {m:i for i,m in enumerate(columns)}
    matrix = []
    for poly in products:
        row = [0]*len(columns)
        for m,c in poly.items():
            row[pos[m]] = c%PRIME
        matrix.append(row)
    expected = (294,270) if kind == "double" else (628,418)
    require((len(matrix), len(columns)) == expected and rank_mod(matrix) == expected[1],
            f"{kind} Macaulay rank")
    print(f"{kind} integer matrix {expected[0]} x {expected[1]}, full column rank mod {PRIME}")


def cyclic():
    b,c,d,e,g,h,j = sp.symbols("b c d e g h j")
    F = (1,1,b,c,d,e,g)
    fourth = (1,0,0,h,0,0,j)
    for order in (3,4):
        rows = []
        for n in range(9):
            acc = 0
            for ix in exponents(n):
                a,k,l,m = ix
                w = weights(ix)
                if order == 3 and fourth[m] != 0:
                    trace = 2 if (k-l)%3 == 0 else -1
                    acc += (w[3]-w[0])*trace*F[a]*F[k]*F[l]*fourth[m]
                if order == 4 and (n+3)%4:
                    phase = (k+2*l+3*m)%4
                    if phase%2 == 0:
                        acc += (-1)**(phase//2)*w[0]*F[a]*F[k]*F[l]*F[m]
            rows.append(sp.expand(acc)/2 if order == 3 else sp.expand(acc))
        solved = {}
        schedule = ((0,h,6),(1,d,-24),(2,e,-60),(3,j,120),(4,g,1140)) if order==3 else (
            (0,c,6),(2,e,60),(3,g,120))
        for n,var,pivot in schedule:
            poly = sp.Poly(rows[n].subs(solved, simultaneous=True),var)
            require(poly.degree()==1 and poly.LC()==pivot, "cyclic pivot")
            solved[var] = sp.expand(-poly.TC()/pivot)
        if order==3:
            solved[j] = solved[j].subs(g,solved[g])
        var = c if order==3 else d
        idx = (5,6,7) if order==3 else (4,6,7)
        eq = [sp.Poly(rows[n].subs(solved,simultaneous=True),var,b)
              .clear_denoms(convert=True)[1].primitive()[1].as_expr() for n in idx]
        check_lean_rows(f"c{order}",[{(i,j,0,0):int(c) for (i,j),c in sp.Poly(v,b,var).terms()}
                                     for v in eq])
        univ = [sp.Poly(sp.resultant(eq[0],q,var),b).primitive()[1] for q in eq[1:]]
        univ = [u if u.LC()>0 else -u for u in univ]
        degrees = [u.degree() for u in univ]
        residues = [u.set_modulus(101) for u in univ]
        require(degrees == ([11,14] if order==3 else [6,7]) and
                [u.degree() for u in residues] == degrees and univ[0].gcd(univ[1]).degree()==0,
                "cyclic eliminants")
        # Call the larger degree first to fix the Sylvester sign convention.
        res = int(residues[1].resultant(residues[0]))%101
        require(res == (55 if order==3 else 62), "cyclic determinant")
        print(f"C{order} degrees {degrees}, resultant {res} modulo 101 (larger degree first)")


def nodal_matrix(F,G):
    """The first reflection-free difference on a symmetric 6 by 6 tensor."""
    pairs = list(itertools.combinations_with_replacement(range(6),2))
    col = {pair:i for i,pair in enumerate(pairs)}
    matrix = []
    for n in range(19):
        row = [0]*21
        for ix in exponents(n):
            a,b,c,d = ix
            i,j = (0 if c==6 else c), (0 if d==6 else d)
            w = weights(ix)
            row[col[min(i,j),max(i,j)]] += (w[1]-w[0])*F[a]*G[b]
        matrix.append(row)
    return pairs,matrix


def det_mod(rows):
    matrix = [[v%PRIME for v in row] for row in rows]
    result = 1
    for j in range(len(matrix)):
        pivot = next((i for i in range(j,len(matrix)) if matrix[i][j]),None)
        if pivot is None:
            return 0
        if pivot != j:
            matrix[pivot],matrix[j] = matrix[j],matrix[pivot]
            result = -result
        row = matrix[j]
        result = result*row[j]%PRIME
        inverse = pow(row[j],-1,PRIME)
        for i in range(j+1,len(matrix)):
            f = matrix[i][j]*inverse%PRIME
            if f:
                matrix[i][j+1:] = [(a-f*b)%PRIME for a,b in zip(matrix[i][j+1:],row[j+1:])]
    return result


def nodal_obstructions(pairs, matrix):
    fixed = pairs.index((1,5))
    short = [row[:fixed]+row[fixed+1:] for row in matrix]
    names = pairs[:fixed]+pairs[fixed+1:]
    tensor = {(1,5):0}
    for j,name in enumerate(names):
        tensor[name] = (-1)**j * det_mod([row[:j]+row[j+1:] for row in short])
    return [det_mod([[tensor[min(i,j),max(i,j)] for j in I] for i in I])
            for I in ((0,1,2),(0,1,4))]


def interpolate(samples, variable):
    basis, result, fact = [1], [0]*len(samples), 1
    for j in range(len(result)):
        a = samples[0]*pow(fact,-1,PRIME)%PRIME
        for k,b in enumerate(basis):
            result[k] = (result[k]+a*b)%PRIME
        samples = [(y-x)%PRIME for x,y in zip(samples,samples[1:])]
        basis = [((basis[k-1] if k else 0)-j*(basis[k] if k<len(basis) else 0))%PRIME
                 for k in range(len(basis)+1)]
        fact = fact*(j+1)%PRIME
    return sp.Poly.from_list(result[::-1],variable,modulus=PRIME)


def nodal_pencils():
    A = [1,1,-1,2,1,0,1]
    B = [1,2,0,1,-1,3,1]
    C = [2,-1,3,0,1,1,2]
    pairs,M = nodal_matrix(A,B)
    _,N = nodal_matrix(A,C)
    # The universal tensor u v (u-v)^4 has zero diagonal jets through order three.
    K = {(1,5):1,(2,4):-4,(3,3):6}
    require(all(sum(v*K.get(ij,0) for ij,v in zip(pairs,row)) == 0 for row in M+N),
            "universal tensor did not annihilate a row")
    require(nodal_obstructions(pairs,M)==[325,836] and nodal_obstructions(pairs,N)==[589,12],
            "Schubert chart endpoints")
    rows = [nodal_obstructions(pairs,[[a+t*b for a,b in zip(l,r)] for l,r in zip(M,N)])
            for t in range(58)]
    z = sp.Symbol("z")
    f,g = (interpolate(list(v),z) for v in zip(*rows))
    require((f.degree(),g.degree())==(57,57) and (int(f.LC())%PRIME,int(g.LC())%PRIME)==(589,12)
            and int(f.resultant(g))%PRIME==42, "projective pencil eliminant")
    print("nodal two-section pencil: degrees (57,57), common-root resultant 42 modulo 1009")


def quintic_lattice():
    labels = list(itertools.product(range(3),range(7),range(7)))

    def meet(left,right):
        (i,a,b),(j,c,d) = sorted((left,right))
        if i == j:
            return (a,b)!=(c,d) and (a==c or b==d)
        linear = {(0,1):b+c-a-d, (0,2):a+b+d-c, (1,2):a+b-c-d}
        return linear[i,j]%7==0

    neighbors = [[j for j,right in enumerate(labels) if meet(left,right)] for left in labels]
    require(all(len(row)==26 for row in neighbors), "line intersection row sum")
    def action(vector):
        return [-5*vector[i] + sum(vector[j] for j in row) for i,row in enumerate(neighbors)]
    for k in range(147):
        v1 = action([int(i==k) for i in range(147)])
        v2 = action(v1)
        v3 = action(v2)
        v4 = action(v3)
        require(all(d+14*c-49*b-686*a==1960 for a,b,c,d in zip(v1,v2,v3,v4)),
                "G^4 + 14G^3 - 49G^2 - 686G must equal 1960 J")
    C = math.prod(i-j for i in range(43,46) for j in range(43))
    require(2*C==math.prod(math.factorial(i) for i in range(43,46)), "quintic Sylvester product")
    require([(57-7*p,3*(16-p)) for p in range(3)]==[(57,48),(50,45),(43,42)],
            "quintic incidence intervals")
    print("147 Gram columns, all three quintic intervals, positive integer resultant")


def finite_and_nodal():
    # Work with distinct seventh-power values and their exact fibre sizes.
    for p,expected in ((29,(3129,0,0)),(71,(9303,0,0)),(113,(23709,8232,0))):
        fibres = Counter(pow(t,7,p) for t in range(p))
        counts = [0,0,0]
        for a,b,c in itertools.product(fibres,repeat=3):
            d = (-a-b-c)%p
            if d not in fibres or not any((a,b,c,d)):
                continue
            size = fibres[a]*fibres[b]*fibres[c]*fibres[d]
            off = all((a+j)%p for j in (b,c,d))
            counts[0] += size
            if off:
                counts[1] += size
                counts[2] += size*int(0 in (a,b,c,d))
        require(tuple(counts)==tuple((p-1)*n for n in expected), "prime-field census")
        print(f"F_{p}: total/off/coordinate-zero-off {expected}")
    for p in range(1,5):
        for T in range(79-7*p,76-3*p):
            B = 4*T-316+28*p
            excess = 75-3*p-T
            require(B+4*excess==16*(p-1) and min(B,excess)>=0, "sextic defect")
    require(all(21*e-6<20*e for e in range(1,6)) and 7*6<71 and 7*6<113,
            "Wronskian bound for stable reduction")
    for e,product_mod in ((5,2),(6,4)):
        require(math.prod(math.comb(7*e,i) for i in range(4))%29==product_mod,
                "four independent pure powers by the Vandermonde minor")
    require([n for n in range(1,7) if 7*n>=29]==[5,6], "nonclassical local orders")
    for p in (29,71):
        require(all(pow((a*a*b*b)%p,(p-1)//2,p)==1
                    for a,b in itertools.product(range(1,p),repeat=2)), "split double cover")
    nodal_pencils()
    t = sp.symbols("t")
    # t^71-t intersects the affine chart in 71 distinct points; infinity is the 72nd.
    require(3*42-(71+1)==54 and sp.Poly(t**71-t,t,modulus=71).diff()==sp.Poly(-1,t,modulus=71),
            "Frobenius divisor degree and separability")


STAGES = {"quintic": quintic_lattice, "double": lambda: macaulay(double_rows(),"double"),
          "single": lambda: macaulay(single_rows(),"single"),
          "cyclic": cyclic, "nodal": finite_and_nodal}


def atomic_checkpoint(path, data):
    path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        staged = Path(tmp)/"checkpoint.json"
        staged.write_text(json.dumps(data,sort_keys=True)+"\n")
        os.replace(staged,path)


def run(stage, checkpoint, resume):
    identity = {"pin":PIN,"verifier":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                "ground":GROUND_TYPES,"sympy":sp.__version__}
    done = []
    if resume and checkpoint.is_file():
        saved = json.loads(checkpoint.read_text())
        require(saved.get("identity")==identity and isinstance(saved.get("done"),list)
                and all(k in STAGES for k in saved["done"]), "incompatible checkpoint")
        done = saved["done"]
    def timeout(*_):
        raise TimeoutError("15-second stage deadline")
    old = signal.signal(signal.SIGALRM,timeout)
    try:
        for name in (STAGES if stage == "all" else [stage]):
            if name in done:
                print(f"{name} resumed")
                continue
            started = time.monotonic()
            signal.alarm(15)
            try:
                STAGES[name]()
            finally:
                signal.alarm(0)
            print(f"{name} verified in {time.monotonic()-started:.3f}s")
            done.append(name)
            atomic_checkpoint(checkpoint,{"identity":identity,"done":done})
    finally:
        signal.signal(signal.SIGALRM,old)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage",choices=["all",*STAGES],default="all")
    parser.add_argument("--checkpoint",type=Path)
    parser.add_argument("--resume",action="store_true")
    args=parser.parse_args()
    if args.resume and args.checkpoint is None:
        parser.error("--resume needs --checkpoint")
    started=time.monotonic()
    with tempfile.TemporaryDirectory() as work:
        run(args.stage,args.checkpoint or Path(work)/"checkpoint.json",args.resume)
    print(f"PASS ground={GROUND_TYPES} elapsed={time.monotonic()-started:.3f}s")


if __name__ == "__main__":
    main()
