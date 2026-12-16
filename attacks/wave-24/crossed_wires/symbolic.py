"""E5R7. Exact Laurent identities in u,v,lambda with i^2=-1, lambda^2 sigma=4.
Python standard library only. No manuscript, CAS, data files or verifier imports.
"""
from collections import defaultdict
from itertools import product


class Poly:
    # basis u^j v^k lambda^h i^e (negative j,k allowed)
    def __init__(self, data):
        if isinstance(data, int):
            data = {(0, 0, 0, 0): data}
        self.c = {m: x for m, x in data.items() if x}

    def __add__(self, other):
        d = defaultdict(int, self.c)
        for m, x in cast(other).c.items():
            d[m] += x
        return Poly(d)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -x for m, x in self.c.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        d = defaultdict(int)
        for (j,k,h,e), x in self.c.items():
            for (a,b,l,f), y in cast(other).c.items():
                d[j+a,k+b,h+l,e^f] += x*y*(-1 if e and f else 1)
        return Poly(d)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            raise ValueError(n)
        return self**(n-1)*self if n else Poly(1)


def cast(a):
    return a if isinstance(a, Poly) else Poly(a)


def term(j=0, k=0, h=0, e=0):
    return Poly({(j,k,h,e): 1})


u, ui, v, vi = term(1), term(-1), term(k=1), term(k=-1)
L, I = term(h=1), term(e=1)
sig = u*u+ui*ui+v*v+vi*vi


def reduce(p):
    # Multiply by sig^m first, then replace each pair of L by 4/sig.
    m = max((h//2 for j,k,h,e in p.c), default=0)
    out = Poly(0)
    for (j,k,h,e), coef in p.c.items():
        out += term(j,k,h%2,e)*coef*4**(h//2)*sig**(m-h//2)
    return out.c


def check(p, name):
    r = reduce(p)
    if r:
        raise ArithmeticError((name, r))


def run():
    A, C, B, D = u+ui, v+vi, u-ui, v-vi
    a, b = [L*A,-L*C,A,C], [I*L*D,-I*L*B,B,D]
    s = [x*x-2 for x in a]
    den = C*B
    # den times rho^D
    R = [den, A*D, I*L**2*D*C, -I*L**2*A*B]
    check(sig*u*u*v*v-(u*u+v*v)*(u*u*v*v+1), 'sigma')
    check((s[2]-s[3])*u*u*v*v-(u*u-v*v)*(u*u*v*v-1), 'diff23')
    for j,k,z in [(0,2,(L*L-1)*A*A),(1,3,(L*L-1)*C*C),
                  (0,3,-(L*L+1)*D*D),(1,2,-(L*L+1)*B*B),
                  (0,1,L*L*(s[2]-s[3]))]:
        check(s[j]-s[k]-z, ('diff',j,k))
    # T is twice the node, using the stated Walsh signs.
    T = [(-1)**((x>>2)&1)*a[x%4]+(-1)**((x&12).bit_count())*b[x%4] for x in range(16)]
    for x,t in enumerate(T):
        c = x%4
        check(a[c]**2-b[c]**2-4, ('quad',c))
        check(t+T[x^4], ('neg',x))
        check(t*T[x^8]-4, ('inv',x))
        check(t*t+T[x^8]**2-4*s[c], ('orbit',x))
        check(t*t-T[x^8]**2-4*(-1)**(x>>3)*a[c]*b[c], ('ab',x))
    E = s[2]-s[3]
    # manuscript RHS multiplied by den^2, formed independently of R
    rows = [(1,[Poly(1)]*4,
             [(2,I*L**2*(L*L-1)*A*A*D*C*den),(3,I*L**2*(L*L+1)*A*D*D*B*den)]),
            (2,a,[(1,-L**4*E*A*A*D*C*den),(3,I*L**3*(L*L+1)*A*A*D*D*den**2)]),
            (3,b,[(1,L**4*E*A*D*D*B*den),(2,-L**3*(L*L-1)*A*A*D*D*den**2)])]
    for shift,f,pairs in rows:
        F = [r*z for r,z in zip(R,f)]
        def P(j,k):
            return F[j]*F[k]*(s[j]-s[k])
        for j,k in product(range(4),repeat=2):
            check(P(j,k)+P(j^shift,k^shift), ('Pluecker',shift,j,k))
        for k,value in pairs:
            check(P(0,k)-value, ('table',shift,k))
            check(P(shift,k^shift)+value, ('mate',shift,k))
            if not reduce(P(0,k)+value):
                raise ArithmeticError('sign control accepted')
        # Validate both character projections as identities on the complete
        # 4-point group. The first row of each constraint is nonzero
        # because s_0 != s_shift and both F entries are nonzero.
        for sign in (-1,1):
            alpha = F[0]*s[0]-sign*F[shift]*s[shift]
            beta = -F[0]+sign*F[shift]
            vals = [F[j]*(alpha+beta*s[j]) for j in range(4)]
            for y in range(4):
                if (-1)**((shift&y).bit_count()) != sign:
                    check(sum((-1)**((x&y).bit_count())*vals[x] for x in range(4)), ('support',shift,y))
    print('symbolic PASS: orbits, differences, table, both parity projections, flipped signs rejected')


if __name__ == '__main__':
    run()
