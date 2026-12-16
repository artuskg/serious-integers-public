"""Independent Q(i) reconstruction by inverse Walsh support, all-index contraction.
Run with python3 -B -O jets.py. Uses only Python standard library, no external data.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import defaultdict, Counter


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


class Q:
    __slots__ = ('r','i')

    def __init__(self,r=0,i=0):
        self.r, self.i = F(r), F(i)

    def __repr__(self):
        return f'({self.r},{self.i})'

    def __bool__(self):
        return bool(self.r or self.i)

    def __eq__(self, other):
        z = q(other)
        return (self.r,self.i)==(z.r,z.i)

    def __hash__(self):
        return hash((self.r,self.i)) if self.i else hash(self.r)

    def __add__(self,other):
        z = q(other)
        return Q(self.r+z.r,self.i+z.i)
    __radd__ = __add__

    def __neg__(self):
        return Q(-self.r,-self.i)

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return other+(-self)

    def __mul__(self,other):
        if not isinstance(other,Q):
            return Q(self.r*other,self.i*other)
        return Q(self.r*other.r-self.i*other.i,self.i*other.r+self.r*other.i)
    __rmul__ = __mul__

    def conj(self):
        return Q(self.r,-self.i)

    def inv(self):
        d = self.r**2+self.i**2
        return Q(self.r/d,-self.i/d)

    def __truediv__(self,other):
        return self*q(other).inv()

    def __rtruediv__(self,other):
        return other*self.inv()

    def __pow__(self,n):
        if n<0:
            return self.inv()**(-n)
        if n==0:
            return Q(1)
        w = (self*self)**(n//2)
        return w*self if n%2 else w


def q(z):
    return z if isinstance(z,Q) else Q(z)


def chi(x,y):
    return (-1)**((x&y).bit_count())


def rref(matrix):
    a = [list(map(q,row)) for row in matrix]
    pivots = []
    for j in range(len(a[0])):
        i = len(pivots)
        p = next((r for r in range(i,len(a)) if a[r][j]),None)
        if p is None:
            continue
        a[p],a[i] = a[i],a[p]
        z = a[i][j].inv()
        a[i] = [c*z for c in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]:
                z = a[k][j]
                a[k] = [c-z*d for c,d in zip(a[k],a[i])]
        pivots.append(j)
    return pivots,a


def evalpoly(c,z):
    result = Q()
    for a in reversed(c):
        result = result*z+a
    return result


def reconstruct(u,v,kappa,t0):
    u,v,kappa,t0 = map(q,(u,v,kappa,t0))
    I = Q(0,1)
    require(u*v and u**4!=1 and v**4!=1 and u*u!=v*v and (u*v)**2!=1,'collision')
    sigma = u**2+u**-2+v**2+v**-2
    require(sigma not in (0,4,-4) and kappa**2==sigma,'bad square')
    L = 2/kappa
    A,B,C,D = u+1/u,u-1/u,v+1/v,v-1/v
    a,b = [L*A,-L*C,A,C], [I*L*D,-I*L*B,B,D]
    R = [Q(1),A*D/(C*B),I*L*L*D/B,-I*L*L*A/C]
    X = range(16)
    t = [(chi(x,4)*a[x%4]+chi(x,12)*b[x%4])/2 for x in X]
    require(all(t) and len(set(t))==16 and t0 not in t,'node check')
    require(len({z*z-2 for z in a})==4 and all(a+b+R),'quartet')
    require(all(t[x^4]==-t[x] and t[x^8]*t[x]==1 for x in X),'symmetry')
    if (u,v)==(F(4,7),F(3,5)):
        require(R==[1,F(520,561),Q(0,F(7024640,12664619)),Q(0,F(-12285000,19572593))],'printed R')
        require(t[:4]==[Q(975,-448)/1073,Q(-952,495)/1073,u,v],'printed t')
    rho = [R[x%4]/t[x]**3 for x in X]
    classes = [(0,2),(1,3),(4,5),(6,7),(12,15),(13,14),(8,9,10,11)]
    require(sorted(sum(classes,()))==list(X),'partition')
    # Solve for the degree <= 6 polynomial, imposing zero Fourier
    # coefficients OUTSIDE the desired class on the full group.
    row = [[rho[x]*t[x]**k for k in range(7)] for x in X]
    W = [[sum(chi(x,y)*row[x][k] for x in X)/16 for k in range(7)] for y in X]
    polys,columns = [],[]
    for cl in classes:
        piv,rr = rref([W[y] for y in X if y not in cl])
        require(len(piv)==6,'unexpected nullity')
        j, = set(range(7))-set(piv)
        h = [Q(1)]*7
        for i,k in enumerate(piv):
            h[k] = -rr[i][j]
        h0 = evalpoly(h,t0)
        require(h0,'zero at pivot')
        h = [z/h0 for z in h]
        polys.append(h)
        coeff = [sum(c*z for c,z in zip(w,h)) for w in W]
        require({y for y in X if coeff[y]}==set(cl),'wrong support')
        col = {y:coeff[y] for y in cl}
        require(all(sum(chi(x,y)*z for y,z in col.items())==rho[x]*evalpoly(h,t[x]) for x in X),'Fourier reconstruction')
        columns.append(col)
    require(len(rref(polys)[0])==7,'basis')
    tau = [1/(z-t0) for z in t]
    w = [tau[x]**6/(rho[x]*prod(tau[x]-tau[y] for y in X if y!=x)) for x in X]
    require(len(set(tau))==16 and all(tau) and all(w),'weight')
    return columns, [(10,{x:(tau[x],w[x]) for x in X})]


def moments(cols,clusters,rank=False):
    for m,cl in clusters:
        rows = []
        for col in cols:
            g = {x:sum(z*chi(x,y) for y,z in col.items()) for x in cl}
            for k in range(m):
                row = [g[x]*cl[x][0]**k for x in cl]
                rows.append(row)
                require(sum(z*w for z,(_,w) in zip(row,cl.values()))==int(k==m-1),('moment',k))
        if rank:
            require(len(rref(rows)[0])==len(cl),'moment rank')


def maps(cols,clusters,reverse=True,shift=0):
    # leg -> source letter -> list of (output letter, Laurent power, scalar)
    a,b,c,d = [dict() for _ in range(4)]
    start = 0
    for m,cl in clusters:
        for x,(t,w) in cl.items():
            a[x] = [(start+k,k,t**k) for k in range(m)]
            c[x] = [(start+(m-1-h if reverse else h),h+1-m+shift,w*t**h) for h in range(m)]
        start += m
    for j,col in enumerate(cols):
        for y,z in col.items():
            b[y] = [(j,0,1)]
            d[y] = [(j,0,z)]
    return (a,b,c,d),start,len(cols)


def cluster_sign(x,y,n):
    # independent Kronecker construction
    return prod(((1,1),(1,-1))[(x>>t)&1][(y>>t)&1] for t in range(n))


def contract(n,mp,flip=None):
    a,b,c,d = mp
    coeff = defaultdict(int)
    for x,y in product(range(2**n),repeat=2):
        sign = cluster_sign(x,y,n)*(-1 if flip==(x,y) else 1)
        for (i,p,u),(j,h,v),(k,r,w),(l,s,z) in product(a.get(x,()),b.get(y,()),c.get(x,()),d.get(y,())):
            coeff[i,j,k,l,p+h+r+s] += sign*u*v*w*z
    return {key:z for key,z in coeff.items() if z}


def compare(data,A,B):
    # Compare every index, including off-class structural zeros.
    for (i,j,k,l,p),z in data.items():
        if p<0 or not (0<=i<A and 0<=j<B and 0<=k<A and 0<=l<B):
            return False
    for i,j,k,l in product(range(A),range(B),range(A),range(B)):
        if data.get((i,j,k,l,0),0)!=int(i==k and j==l):
            return False
    return True


def verify(n,cols,clusters,rank=False):
    moments(cols,clusters,rank)
    mp,A,B = maps(cols,clusters)
    data = contract(n,mp)
    require(compare(data,A,B),'tensor mismatch')
    require(all(p==i-k and j==l for i,j,k,l,p in data),'degree vs index')
    print((A,B),'PASS nonzero coefficients by order',dict(sorted(Counter(key[-1] for key in data).items())))
    return data


def controls(cols,clusters,original):
    from copy import deepcopy
    mp,A,B = maps(cols,clusters)
    for label in ['source sign','row weight','one node','point exchange','one d sign','reverse','pole','d letter']:
        bad = deepcopy(mp)
        if label=='row weight':
            for h,(k,p,z) in enumerate(bad[2][0]):
                bad[2][0][h] = (k,p,2*z)
        if label=='one node':
            tmp = deepcopy(clusters)
            t,w = tmp[0][1][0]
            tmp[0][1][0] = (t.conj(),w)
            bad = maps(cols,tmp)[0]
        if label=='point exchange':
            for leg in (1,3):
                bad[leg][0],bad[leg][1] = bad[leg][1],bad[leg][0]
        if label in ('one d sign','d letter'):
            j,p,z = bad[3][0][0]
            bad[3][0][0] = (j,p,-z) if label=='one d sign' else (j+1,p,z)
        if label=='reverse':
            bad = maps(cols,clusters,False)[0]
        if label=='pole':
            bad = maps(cols,clusters,shift=-1)[0]
        data = contract(4,bad,(1,1) if label=='source sign' else None)
        require(not compare(data,A,B),label)
        print('rejected',label,'lowest order',min(key[-1] for key in data))
    conjugate = tuple({x:[(j,p,q(z).conj()) for j,p,z in arr] for x,arr in leg.items()} for leg in mp)
    good = contract(4,conjugate)
    require(compare(good,A,B) and good=={k:z.conj() for k,z in original.items()},'full conjugate')
    print('conjugation PASS')


def first():
    return reconstruct(F(4,7),F(3,5),F(1073,420),2)


if __name__=='__main__':
    C,P = first()
    data = verify(4,C,P,True)
    require(max(key[-1] for key in data)==9,'top degree')
    controls(C,P,data)
    verify(4,*reconstruct(F(2,5),F(11,24),F(4453,1320),3),True)
    for args in [(1,2,3,2),(2,2,1,3),(2,F(1,2),1,3),(F(4,7),F(3,5),1,2),
                 (F(4,7),F(3,5),F(1073,420),F(4,7)),(F(4,7),F(3,5),F(1073,420),1)]:
        try:
            reconstruct(*args)
        except ArithmeticError as e:
            print('rejected invalid parameter',args, e)
        else:
            raise ArithmeticError('invalid member admitted')
