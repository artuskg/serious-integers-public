"""Independent small restrictions, two-cluster jets, controls, counterexamples
and exhaustive finite spread obstruction. No outside data files.
"""
from itertools import product, combinations
from fractions import Fraction as F
from math import prod
from jets import chi, require, verify, moments


def transform(f,N):
    return [sum(v*chi(x,y) for y,v in f.items()) for x in range(N)]


def mono(n,rows,cols):
    def indexes(side):
        return [x for cl in side for x in cl]
    for side in (rows,cols):
        ix = indexes(side)
        require(len(ix)==len(set(ix)) and all(0<=x<2**n for x in ix),'overlap')
    require(all(sum(u*v*chi(x,y) for x,u in r.items() for y,v in c.items())==1
                for r,c in product(rows,cols)),'restriction')
    print('exact',n,len(rows),len(cols),'PASS')


def small():
    mono(1,[{0:1},{1:1}],[{0:1}])
    for n in (2,3):
        N = 2**n
        g = [1]*(N-2)+[0,2-N]
        z = transform(dict(enumerate(g)),N)
        require(z[0]==0,'mean')
        rows = [{i:1} for i in range(N-2)]+[{N-2:F(N-1,N-2),N-1:-F(1,N-2)}]
        mono(n,rows,[{0:1},{y:F(v,N) for y,v in enumerate(z) if v}])
    mono(3,[{0:1},{4:1},{1:-1,3:-1,6:-1},{2:1,5:-1,7:1}],
         [{1:1},{3:1},{0:1,4:-1,5:1},{2:1,6:1,7:-1}])
    cols = [{0:F(2,3),5:F(1,3)},{1:F(-1,2),2:F(3,2)},{3:2,7:1},{4:F(1,4),6:F(-3,4)}]
    cl = [(3,{0:(-1,F(1,12)),2:(-7,F(1,168)),4:(7,F(1,28)),6:(1,F(1,8)),7:(0,F(-1,7))}),
          (2,{1:(F(1,5),F(-5,3)),3:(F(-1,4),F(-4,3)),5:(1,F(1))})]
    verify(3,cols,cl)
    for n in (2,3,4):
        N = 2**n
        unit = {2**j:3**j for j in range(n)}
        s = sum(a*a for a in unit.values())
        cols = [{0:1},unit,{i+j:F(2*unit[i]*unit[j],1-s) for i,j in combinations(unit,2)}]
        nodes = [F(1,x-1) for x in transform(unit,N)]
        rows = {x:(t,t**2/prod(t-r for r in nodes if t!=r)) for x,t in enumerate(nodes)}
        require(len(set(nodes))==N,'X collision')
        verify(n,cols,[(N-2,rows)])
    # Newton-parabola case is not being extrapolated to general n by tests.


def address(d,table):
    # Rebuild each row/column fiber by direct summation over the last/first
    # d bits. Here each word has at most one guard on each side.
    N = 2**d
    def faces(fixed,guard,other,swap):
        blocks = {}
        for x in range(N):
            s = format(x,'0'+str(d)+'b')
            key = ''.join(v for k,v in enumerate(s,1) if k!=guard)
            w = (-1)**sum(int(b)*int(c) for b,c in zip(s,other))
            letter = int((s+fixed if swap else fixed+s),2)
            blocks.setdefault(key,{})[letter] = F(w,2 if guard else 1)
        return list(blocks.values())
    R,C = [],[]
    for beta,gamma,l,k in table:
        R.append(faces(beta,k,gamma,False))
        C.append(faces(gamma,l,beta,True))
    for side in [R,C]:
        letters = [x for block in side for f in block for x in f]
        require(len(letters)==len(set(letters)),'address collision')
    for i,r in enumerate(R):
        for j,c in enumerate(C):
            if i<=j:
                for f,g in product(r,c):
                    require(sum(u*v*chi(x,y) for x,u in f.items() for y,v in g.items())==int(i==j),'triangle')
    sizes = [len(r)*len(c) for r,c in zip(R,C)]
    print('triangular address',sizes,'PASS')
    return sizes


def boundary():
    # N=B+1 with all points used. Pair {0,1} plus fourteen singletons.
    # w annihilates every Fourier column, then normalize each first moment.
    N=16
    raw = [{0:2,1:-1}]+[{y:1} for y in range(2,N)]
    row = {x:(2**x,1+2*chi(x,1)) for x in range(N)}
    cols = []
    for cl in raw:
        m = sum(t*w*v*chi(x,y) for x,(t,w) in row.items() for y,v in cl.items())
        cols.append({y:F(v,m) for y,v in cl.items()})
    verify(4,cols,[(2,row)])
    # B=N. GRS with rho=1 in the original X parameter. Every Walsh
    # character is a polynomial by interpolation. Pivot outside all roots.
    N=8
    X = transform({1:1,2:3,4:9},N)
    require(len(set(X))==8,'X')
    u = [F(1,x-20) for x in X]
    w = [t**7/prod(t-r for r in u if t!=r) for t in u]
    vals = transform(dict(enumerate(w)),N)
    require(all(vals),'bad pivot')
    verify(3,[{y:1/z} for y,z in enumerate(vals)],[(1,{x:(u[x],w[x]) for x in range(N)})])
    # B=2, combine the two singleton rows of the exact 3x2 example into
    # one size-two, defect-zero cluster with distinct nodes and nonzero weights.
    g = transform(dict(enumerate([1,1,0,-2])),4)
    verify(2,[{0:1},{i:F(v,4) for i,v in enumerate(g) if v}],
           [(2,{0:(0,-1),1:(1,1)}),(1,{2:(0,F(3,2)),3:(1,F(-1,2))})])


def spreads():
    W = [(1,2,3),(4,8,12),(5,10,15),(7,9,14),(6,11,13)]
    # Enumerate partitions using restricted growth strings. Refinements
    # of the point set use bit masks, pruning once too fine.
    def partition(prefix):
        if len(prefix)==4:
            if max(prefix)>0:
                yield prefix
            return
        for j in range(max(prefix)+2):
            yield from partition(prefix+(j,))
    parts = list(partition((0,)))
    require(len(parts)==14,'partitions')
    def masks(i,part):
        a,b,c = W[i]
        require(a^b==c,'bad plane')
        sets = [0]*(max(part)+1)
        for y in range(16):
            sets[part[2*(chi(a,y)==1)+(chi(b,y)==1)]] |= 1<<y
        return sets
    options = [[masks(i,p) for p in parts] for i in range(5)]
    def search(i,atoms,skip,B):
        if i==5:
            if len(atoms)!=B:
                return 0
            Q = [[y for y in range(16) if (a>>y)&1] for a in atoms]
            def point(x):
                return tuple(F(sum(chi(x,y) for y in cl),len(cl)) for cl in Q)
            def viable(triple):
                # distinct projective points, none equal to [e]
                pts = [point(x) for x in (0,)+triple]
                def proportional(p,r):
                    return all(p[i]*r[j]==p[j]*r[i] for i,j in combinations(range(B),2))
                return not any(proportional(p,r) for p,r in combinations(pts,2))
            require(any(not viable(w) for j,w in enumerate(W) if j!=skip),'spread survivor')
            return 1
        count=0
        for sets in options[i]:
            if i==skip and len(sets)!=4:
                continue
            new = [a&s for a in atoms for s in sets if a&s]
            if len(new)<=B:
                count += search(i+1,new,skip,B)
        return count
    counts=[search(0,[65535],j,6 if j is None else 8) for j in [None,0,1,2,3,4]]
    print('spread candidates, all fail:',counts)
    require(counts[0]==16 and sum(counts[1:])==15,'spread counts')


if __name__=='__main__':
    small()
    require(address(1,[('0','0',0,0),('1','1',1,0)])==[4,2],'B1')
    require(sorted(address(3,[('111','000',0,2),('010','010',0,3),('101','011',0,1),('110','111',0,0),
                          ('001','001',1,1),('100','100',2,0),('000','101',1,0),('011','110',3,0)]))
            ==[16]+[32]*6+[64],'C1')
    boundary()
    spreads()
