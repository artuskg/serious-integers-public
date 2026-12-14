#!/usr/bin/env python3
"""CP-W2-101. Exact SL(2,5) trace computations in Z[phi] for genuine and Adams labels."""
from itertools import product
from pathlib import Path


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def mm(A,B):
    a,b,c,d=A
    x,y,z,t=B
    return tuple(v%5 for v in (a*x+b*z,a*y+b*t,c*x+d*z,c*y+d*t))


def neg(A):
    return tuple(-x%5 for x in A)


def inv(A):
    a,b,c,d=A
    return d,-b%5,-c%5,a


def times(A,B):
    a,b=A
    c,d=B
    return a*c+b*d,a*d+b*c+b*d


def minus(A,B):
    return A[0]-B[0],A[1]-B[1]


def verify():
    group=[(a,b,c,d) for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5==1]
    check(len(group)==120,'order')
    one=(1,0,0,1)
    small={1:2,2:-2,3:-1,4:0,6:1}
    class10={mm(mm(g,(4,4,0,4)),inv(g)) for g in group}
    check(len(class10)==12,'order ten class')
    def power(A,n):
        v=one
        for _ in range(n):
            v=mm(v,A)
        return v
    def trace(A):
        j=next(k for k in range(1,11) if power(A,k)==one)
        if j in small:
            return small[j],0
        if j==5:
            x,y=trace(neg(A))
            return -x,-y
        check(j==10,'allowed orders')
        return (1,-1) if A in class10 else (0,1)
    data=[]
    mismatches=0
    for g in group:
        t=trace(g)
        twin=t[0]+t[1],-t[1]
        V=trace(power(g,5))
        sym=[(1,0),t]
        for j in range(2,6):
            sym.append(minus(times(t,sym[-1]),sym[-2]))
        check(V==minus(sym[5],sym[3]),'Adams versus symmetric powers')
        check(V[1]==0,'integral virtual label')
        mismatches+=int(t!=V)
        data.append([t,twin,V,minus(t,V),minus(t,twin)])
    check(mismatches==48,'visible projective orders')
    gram=[]
    for j in range(5):
        row=[]
        for k in range(5):
            vals=[times(t[j],t[k]) for t in data]
            check(sum(v[1] for v in vals)==0,'rational mean')
            row.append(sum(v[0] for v in vals))
        gram.append(row)
    target=[[1,0,0,1,1],[0,1,0,0,-1],[0,0,2,-2,0],[1,0,-2,3,1],[1,-1,0,1,2]]
    check(gram==[[120*x for x in row] for row in target],'contrast Gram')
    return 'exact binary icosahedral trace Gram and order-five separation'


# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == '__main__':
    print('Verified',verify())
    mutations('verify',[
        ('merge conjugate traces','twin=t[0]+t[1],-t[1]','twin=t'),
        ('third Adams image','V=trace(power(g,5))','V=trace(power(g,3))'),
        ('wrong spin term','minus(sym[5],sym[3])','minus(sym[5],sym[2])'),
        ('erase class split','if A in class10 else','if True else'),
        ('opposite contrast','minus(t,V)','minus(V,t)'),
    ])
    print('PASS CP-W2-101 finite controls')
