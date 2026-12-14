"""Signed-sector, trace metric, quotient lattice and exact frame tests."""
import json
from math import isqrt, gcd
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from flint import arb, ctx, fmpq, fmpq_mat as M, fmpz_mat as Z
from sector_r10 import source, run as sector
from verify_r3 import ck, load

ROOT = Path(__file__).resolve().parents[1]
POS = [-1,1,1,9,0,7,-17,17,1,17,-26,2,1,-24,1,-7,1,25,14]
# A fitted exact maximizing simplex for the worst relative slack.
FIT = [0,1,3,4,5,6,10,13,16,19,25,26,27,29,52,53,55,58,61]


def eye(n):
    return M([[int(i==j) for j in range(n)] for i in range(n)])


def cols(A, J):
    return M([[r[i] for i in J] for r in A.tolist()])


def diag(A):
    return [A[i,i] for i in range(min(A.nrows(),A.ncols()))]


def sq(g,u):
    return (u.transpose()*g*u)[0,0]


def tr(g):
    return sum(diag(g))


def zz(A):
    u,den = A.numer_denom()
    ck(den==1,'integral map')
    return u


def smith(A):
    return [abs(int(x)) for x in diag(zz(A).snf()) if x]


def primitive(u):
    # Complete a primitive column to a unimodular matrix.
    H,R = zz(u).hnf(transform=True)
    n = u.nrows()
    ck(H[0,0]==1 and abs(R.det())==1,'primitive column')
    W = M(R).inv()
    ck(cols(W,[0])==u,'completion')
    return cols(W,range(1,n))


def schur(g,u,V):
    a = V.transpose()*g*u
    return V.transpose()*g*V-(a*a.transpose())/sq(g,u)


def shortest(g):
    # LLL proposes a unimodular basis. Exhaustively enumerate by rational LDL.
    A,d = g.numer_denom()
    B,T = A.lll(transform=True,rep='gram',gram='exact')
    ck(abs(T.det())==1 and B==T*A*T.transpose(),'unimodular reduction')
    n = B.nrows()
    U = M(B)
    for i in range(n):
        ck(U[i,i]>0,'positive pivot')
        for j in range(i+1,n):
            for k in range(j,n):
                U[j,k] -= U[i,j]*U[i,k]/U[i,i]
    D = diag(U)
    for i in range(n):
        for j in range(i+1,n):
            U[i,j] /= D[i]
    # Sum D_i * (x_i + sum_{j>i} U_ij x_j)^2.
    x = [0]*n
    limit = min(diag(B))
    best = fmpq(limit)
    sol = []
    count = 0

    def step(i,score):
        nonlocal best,sol,count
        count += 1
        if i<0:
            if score and score<=best:
                if score < best:
                    best,sol = score,[]
                sol.append(tuple(int(q) for q in (Z([x])*T).entries()))
            return
        c = sum((U[i,j]*x[j] for j in range(i+1,n)),fmpq(0))
        p,q = int(c.p),int(c.q)
        r = (limit-score)/D[i]
        h = isqrt(int(r.p)*q*q//int(r.q))
        for a in range(-((h+p)//q),(h-p)//q+1):
            x[i] = a
            step(i-1,score+D[i]*(a+c)**2)
    step(n-1,fmpq(0))
    ck(sol and len(sol)%2==0,'attainment')
    u = M([list(min(sol))]).transpose()
    ck(sq(g,u)==best/d,'minimum')
    return [str(best/d),len(sol),list(min(sol)),count]


def enclosure(x, places=13):
    w=x*10**places
    a,b=int(w.lower().floor().unique_fmpz()),int(w.upper().ceil().unique_fmpz())
    ck(0<=b-a<=1,'directed interval')
    return [a,b]


def roots(Q):
    # Exact simple real characteristic polynomial. Disjoint isolators and
    # exact opposite signs at rational endpoints, even after rounding.
    p = Q.charpoly()
    values = p.complex_roots()
    ck(all(t==1 and w.imag.contains(0) and w.real>0 for w,t in values),'real positive')
    vals = sorted([v.real for v,t in values],key=lambda x:float(x))
    ck(len(vals)==Q.nrows() and all(a<b for a,b in zip(vals,vals[1:])), 'separation')
    intervals = []
    for v in vals:
        a,b = enclosure(v)
        ck(a<b and p(fmpq(a,10**13))*p(fmpq(b,10**13))<0,'sign isolator')
        intervals.append([a,b])
    return p,vals,intervals


def projectmass(poly,small,eigs,r):
    # Cramer's rule, spectral weight of the removed line.
    def at(P,x):
        a = arb(0)
        for y in reversed(P.coeffs()):
            a = a*x+arb(y)
        return a
    masses=[at(small,x)/at(poly.derivative(),x) for x in eigs]
    ck(sum(masses).contains(1) and all(a>0 for a in masses),'spectral resolution')
    return sum(masses[:r],arb(0))


def spectrum(A,g,norm):
    d,N = A.nrows(),A.ncols()
    Q = M(d,d)
    L = []
    for j in range(N):
        u=cols(A,[j])
        t=sq(g,u) if norm else fmpq(1)
        Q+=(u*u.transpose()*g)/t
        L.append(t)
    ck(A.rank()==d and Q.transpose()*g==g*Q,'rank and symmetry')
    t = tr(Q)
    ck(not norm or t==N,'trace')
    eta = d*tr(Q*Q)/t**2-1
    k = next(i for i in range(1,d) if eta < fmpq(i,d-i))
    s = 1-(arb(eta)*(d-k)/k).sqrt()
    floor = (arb(Q.det())*((d-k)*s/(d-k*s))**(d-k)).root(d)
    p,ev,iso = roots(Q)
    ck(floor>0 and (d==2 or floor<ev[k-1]),'floor')
    return Q,p,ev,dict(d=d,n=N,trace=str(t),eta=str(eta),det=str(Q.det()),k=k,
                       bs=enclosure(floor),eigen=iso)


def testline(G,Q,p,eigs,k,U,T):
    V = primitive(U)
    X = V-U*(U.transpose()*G*V)/sq(G,U)
    g = X.transpose()*G*X
    ck(g==schur(G,U,V) and U.transpose()*G*X==M(1,V.ncols()),'orthogonal')
    projected = X.transpose()*G*Q*X
    small,pev,iso=roots(g.inv()*projected)
    mass=projectmass(p,small,eigs,k-1)
    deg=180/arb.pi()
    ang = mass.sqrt().acos()*deg
    mm = sq(G,T)-(T.transpose()*G*U)[0,0]**2/sq(G,U)
    names=['trace','compress','forward','inverse']
    forms=[g,projected,schur(G*Q,U,V),schur(G*Q.inv(),U,V)]
    return dict(cos2=enclosure(mass),deg=enclosure(ang),mark_trace=str(mm),
                compressed=iso, min2={s:shortest(g0) for s,g0 in zip(names,forms)})


def testmark(G,Q,p,eigs,k,T):
    d = G.nrows()
    m = T/13440
    ck(sq(G,m)==1 and gcd(*map(int,zz(G*m).entries()))==1,'unit marked functional')
    # Build the integral kernel by the row relations of G*m.
    H,J = zz(G*m).hnf(transform=True)
    V = cols(M(J.transpose()),range(1,d))
    ck(V.transpose()*G*m==M(d-1,1) and H[0,0]==1,'inactive kernel')
    ck(abs(zz(M([*V.transpose().tolist(),T.entries()])).det())==13440,
       'mark index')
    P = (V.transpose()*G*V).inv()*V.transpose()*G*Q*V
    mass=projectmass(p,P.charpoly(),eigs,k-1)
    deg=180/arb.pi()
    ang = mass.sqrt().asin()*deg
    a,b = sq(G*Q,m),sq(G*Q.inv(),m)
    return dict(zeros=k-2,sin2=enclosure(mass),deg=enclosure(ang),
                projected=str(a), forward=str(1/b), inverse=str(1/a),
                lift2=str(sq(G*Q.inv(),T)))


def base(d):
    src,L,c = source()
    ck(d['source']==sha256(src.encode()).hexdigest() and L==d['L'] and c==d['c'],'sector binding')
    ck(d['cup']==430080 and d['d']==19 and d['cyclic']==1,'level')
    G,V = M(d['gram']),M(d['coords'])
    n=G.nrows()
    ck(n==V.nrows()==19 and len(L)==V.ncols()==99 and G==G.transpose(),'source')
    ck(smith(cols(V,range(42)))==[1]*19,'prefix')
    ck(all(M([row[:i] for row in G.tolist()[:i]]).det()>0 for i in range(1,n+1)), 'positive trace')
    J = [i for i,t in enumerate(c) if t]
    A = M([[c[i]*r[i] for i in J] for r in V.tolist()])
    T = A*M([[1]]*A.ncols())
    tail = T-cols(A,[0,1,2])*M([[1]]*3)
    U=M([*cols(A,[0,1,2]).transpose().tolist(),tail.entries()]).transpose()
    old=load('frame_r9.json')
    ck([L[i] for i in J]==old['indices'] and smith(T)==[1] and smith(tail)==[1],'integral lines')
    ck(list(zip(*old['terms']))==[tuple(c[i]*d[m][i] for i in J) for m in ['k','l']], 'both projections')
    ck((T.transpose()*G*V/13440).entries()==d['k'] and sq(G,T)==13440**2,'marked row')
    ck(smith(A)==[1]*19 and smith(U)==[1]*4 and smith(cols(A,range(3,66)))==[1]*19,'saturation')
    return G,V,A,U,T,tail


def rigidity(d,A,T):
    w = M([POS])*A
    ck(min(w.entries())==1 and max(w.entries())==2579 and sum(w.entries())==33588,'positive exposing functional')
    labels = []
    for j,(i,c) in enumerate((i,c) for i,c in zip(d['L'],d['c']) if c):
        for mask in range(32):
            labels.append((i,mask,c*(-1)**((mask>>1)&1)))
    ck(len(labels)==len(set((i,h) for i,h,c in labels))==2112 and max(abs(t) for i,h,t in labels)==1,'authenticity')
    for j in range(66):
        q=labels[32*j:32*(j+1)]
        ck([sum(c*(-1)**((h&a).bit_count()) for i,h,c in q) for a in range(32)]==
           [32*int(a==2)*q[0][2] for a in range(32)],'Walsh support')
    prices=[]
    for i in range(66):
        s=smith(cols(A,[j for j in range(66) if j!=i]))
        ck(s==[1]*19,'single deletion index')
        prices.append(str(F(33588,33588-int(w[0,i]))))
    J=cols(A,FIT)
    b=J.inv()*T
    h=M([[1]*19])*J.inv()
    ck(min(b.entries())>0 and min((h*A).entries())==1 and
       (h*T)[0,0]==sum(b.entries()),'sharp positive split')
    return dict(dual=POS,weight=list(map(int,w.entries())),sharp=FIT,slack=str((h*T)[0,0]),
                erasures=prices,labels=sha256(str(labels).encode()).hexdigest())


def run(d):
    ctx.prec=420
    G,V,A,U,T,tail=base(d)
    out=dict(gramdet=str(G.det()),mark=list(map(int,T.entries())),tail=list(map(int,tail.entries())),
             exposure=rigidity(d,A,T),scale=10**13)
    old=load('frame_r9.json')
    for norm in (False,True):
        Q,p,ev,sp=spectrum(A,G,norm)
        sp['tail']=testline(G,Q,p,ev,sp['k'],tail,T)
        sp['mark']=testmark(G,Q,p,ev,sp['k'],T)
        out['unit' if norm else 'raw']=sp
    for name,A0,g,norm in [('packet4',eye(4),U.transpose()*G*U,True),
                        ('pair66',M(old['terms']).transpose(),eye(2),True),
                        ('pair4',M(old['result']['blocks']).transpose(),eye(2),True)]:
        out[name]=spectrum(A0,g,norm)[-1]
    return out


if __name__=='__main__':
    data=json.loads((ROOT/'sector_r10.json').read_text())
    obj=run(data)
    for s in ['unit','raw','packet4','pair66','pair4']:
        b=obj[s]
        print(s,b['k'],b['bs'],b['eigen'][0],b['eigen'][-1])
        if 'tail' in b:
            print(b['tail']['deg'],b['mark']['deg'],b['tail']['min2'])
    (ROOT/'frame_r10.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
