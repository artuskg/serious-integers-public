"""CP-W2-107. Exact finite models of quotient orders, reflection and rank."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def rank(m):
    a = [list(map(F,row)) for row in m]
    r = 0
    for j in range(len(a[0])):
        k = next((i for i in range(r,len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[k],a[r] = a[r],a[k]
        for i in range(r+1,len(a)):
            t = a[i][j]/a[r][j]
            a[i] = [x-t*y for x,y in zip(a[i],a[r])]
        r += 1
    return r


def order(pair):
    num,den = pair
    return max(0,den-2*num)


def reflected(locals_):
    poles = {}
    for z,(num,den) in locals_.items():
        h = order((num,den))
        if h:
            check(z or h%2 == 0, 'central parity')
            poles[z] = {k:(-1)**k*(k+1) for k in range(1,h+1) if z or k%2==0}
            if z:
                poles[-z] = {k:(-1)**k*c for k,c in poles[z].items()}
    return poles


def jet(poles,n):
    return sum(c*F(factorial(n),factorial(n+1-k))*z**(n+1-k)/factorial(k-1)
               for z,poly in poles.items() for k,c in poly.items() if k<=n+1)


def verify():
    cases = [
        ({1:(1,2), 3:(2,3)},0),
        ({0:(0,2)},1),
        ({0:(1,6), 1:(0,1), 4:(3,6)},3),
        ({F(1,4):(2,6), F(1,3):(0,3), 0:(0,4)},7),
        ({1:(0,3),2:(1,4),4:(4,9),0:(2,4)},6)]
    for loc,expected in cases:
        p = reflected(loc)
        check(sum(max(poly) for poly in p.values()) == 2*expected, 'net order')
        v = [jet(p,n) for n in range(4*expected+15)]
        check(all(x==0 for x in v[::2]), 'odd discrepancy')
        for offset in (1,3):
            size = expected+offset
            h = [[v[2*(i+j)+1] for i in range(size)] for j in range(size)]
            check(rank(h)==expected, 'compressed Hankel rank')
            a = [[v[i+j] for i in range(2*size)] for j in range(2*size)]
            check(rank(a)==2*expected, 'full Hankel rank')
        if expected:
            h = [[v[2*(i+j)+1] for i in range(expected)] for j in range(expected)]
            check(rank(h)==expected, 'first maximal minor')
    check(jet({0:{4:6}},3) == 6, 'residue normalization')
    # A single pole pair in a signed virtual quotient need not violate any genuine bound.
    a,b,c,d = 0,0,1,0
    check(order((d,c+d)) == 1 and a+b >= 0 and min(a,b,c,d)>=0, 'scope witness')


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
    verify()
    mutations('verify', [
        ('discard common multiplicities', 'den-2*num','den-num'),
        ('wrong reflection', '(-1)**k*c for k,c in poles[z].items()', 'c for k,c in poles[z].items()'),
        ('miss central power', 'if z or k%2==0','if z or k%2==1'),
        ('lost factorial', '/factorial(k-1)', '/factorial(k)')])
    print('PASS CP-W2-107 exact local and rank models')
