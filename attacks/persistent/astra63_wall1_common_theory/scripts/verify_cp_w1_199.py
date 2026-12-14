"""Finite models for the three-site height proof, using exact integer arithmetic."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from sympy import Matrix, Poly, symbols, zeros, eye, kronecker_product


def check(value, data):
    if not value:
        raise ArithmeticError(data)


def profile(rows, t):
    return min(len(rows)-len(sub)+t*len(set().union(*(rows[i] for i in sub)))
               for n in range(len(rows)+1) for sub in combinations(range(len(rows)),n))


def matching(rows, e, f):
    # A blowup of a graph tensor has independent variables on every allowed edge.
    hit = {}
    def augment(vertex,seen):
        for nb in rows[vertex//f]:
            for out in range(nb*e,(nb+1)*e):
                if out in seen:
                    continue
                seen.add(out)
                if out not in hit or augment(hit[out],seen):
                    hit[out] = vertex
                    return True
        return False
    for i in range(len(rows)*f):
        augment(i,set())
    return len(hit)


def rectangle_tests():
    for mask in range(1,2**9):
        rows = [{j for j in range(3) if mask & (1 << (3*i+j))} for i in range(3)]
        n = sum(bool(row) for row in rows)
        m = len(set().union(*rows))
        cut = [row - {i} for i,row in enumerate(rows)]
        for t in (Q(1,11),Q(2,5),Q(3,4),Q(1),Q(8,7),Q(5,2),Q(19)):
            e = min(n,max(1,-(-t.numerator//t.denominator)))
            f = min(m,max(1,-(-t.denominator//t.numerator)))
            b = matching(rows,e,f)
            small = matching(cut,e,f)
            check(e*f <= b == f*profile(rows,Q(e,f)), (mask,t,"capacity"))
            check(small*profile(rows,t) <= 4*b*profile(cut,t), (mask,t,"tails"))
    # Without endpoint clipping the rectangle can be larger than the retained rank.
    sparse = [{1},set(),set()]
    e = 3
    check(matching(sparse,e,1)<e, "survived dropping support clipping")


def formal(slices,e,f):
    variables = symbols("x:"+str(len(slices)*e*f))
    blocks = [Matrix(e,f,variables[i*e*f:(i+1)*e*f]) for i in range(len(slices))]
    matrix = sum((kronecker_product(S,X) for S,X in zip(slices,blocks)),
                 zeros(slices[0].rows*e,slices[0].cols*f))
    return matrix,variables


def test_minor(slices,rest,e,f):
    matrix,x = formal(slices,e,f)
    approx,_ = formal(rest,e,f)
    cols = matrix.rref()[1]
    rows = matrix[:,cols].T.rref()[1]
    selected = matrix.extract(rows,cols)
    b = len(cols)
    q = min(b,approx.rank())
    z = int(Poly(selected.det(),*x).LC())
    err = [a-h for a,h in zip(slices,rest)]
    norm2 = lambda data: sum(int(c)**2 for S in data for c in S)
    # Independent two-point phases integrate the squared matrix norm exactly.
    total = 0
    for signs in product((1,-1),repeat=len(x)):
        total += norm2([matrix.xreplace(dict(zip(x,signs)))])
    check(total == 2**len(x)*e*f*norm2(slices), ("moment",e,f))
    check(z*z*q**q*(b-q)**(b-q) <= (e*f)**b*norm2(slices)**q*norm2(err)**(b-q),
          ("archimedean split",z,b,q))
    for p in (2,3,5):
        def ordp(w):
            v = 0
            while w%p==0:
                v += 1
                w //= p
            return v
        g = min(ordp(int(a)) for S in err for a in S if a)
        check(ordp(z) >= g*(b-q), ("finite",p,z,b,q,g))
    return b


def examples():
    skew = []
    for i,j in combinations(range(3),2):
        S = zeros(3)
        S[i,j],S[j,i] = 1,-1
        skew.append(S)
    b = test_minor(skew,[skew[0],zeros(3),zeros(3)],1,1)
    # A rank-full specialization of the doubled pencil rules out equality
    # with the unamplified scalar rank.
    two = (eye(2),Matrix.diag(1,0),Matrix([[0,1],[1,0]]))
    doubled = sum((kronecker_product(x,y) for x,y in zip(skew,two)),zeros(6))
    check(doubled.rank()>2*b, "survived equality of scalar and profile ranks")
    for p in (2,3,5):
        a = Matrix([[1,2,3],[1,2,3]])
        c = Matrix([[2,3,4],[2,3,4]])
        x = a+p*Matrix([[0,1,0],[0,0,1]])
        y = c+p*Matrix([[1,0,1],[2,0,1]])
        for e,f in ((1,1),(2,1),(1,2)):
            test_minor([x,y],[a,c],e,f)
    # The linear polynomial has all roots on the unit circle after fixing
    # the phase of y. Hence its square has Mahler measure equal to its LC.
    mat,var = formal([eye(2),eye(2)],1,1)
    poly = Poly(mat.det(),*var)
    check(max(map(abs,poly.coeffs()))>abs(poly.LC()), "survived nonvertex coefficient")
    for p,q in ((2,3),(3,7),(5,11)):
        D = Matrix.diag(p,q)
        corrections = [Matrix.diag(p,0),Matrix.diag(0,q)]
        check(all((D-a).rank()<D.rank() for a in corrections) and
              sum(x*x for x in D)<prod([p,q])**2, ("one-power obstruction",p,q))


if __name__=="__main__":
    rectangle_tests()
    examples()
    print("PASS: graph profiles and clamped rectangles, alternating pencils, phase moments, local minor bounds")
