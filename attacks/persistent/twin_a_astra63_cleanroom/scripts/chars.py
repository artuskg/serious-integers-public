"""Exact trace, inertia, and induced-character certificate for 2.A5 and its quotient."""
from groups import group,census
from sympy import Matrix,Rational as R,sqrt,simplify,eye,expand
from itertools import combinations
from collections import Counter
T,Z,o=group(); G=range(len(T)); inv=[T[i].index(0) for i in G]
cl=[]
for i in G:
    if any(i in C for C in cl):continue
    cl.append({T[T[j][i]][inv[j]] for j in G})
cl.sort(key=lambda C:o[min(C)]); cls=[min(C) for C in cl];idx={x:i for i,C in enumerate(cl) for x in C}
assert sorted(map(len,cl))==[1,1,12,12,12,12,20,20,30]
q=(1+sqrt(5))/2;w=1-q
# choose a primitive order ten class to have trace q, its square has trace -w
s={1:2,2:-2,3:-1,4:0,6:1}
a=next(i for i in cls if o[i]==10); b=T[a][a]
def tr(i):
    if o[i] in s:return s[o[i]]
    if idx[i]==idx[a]:return q
    if idx[i]==idx[b]:return -w
    if idx[i]==idx[T[Z][a]]:return -q
    if idx[i]==idx[T[Z][b]]:return w
    raise AssertionError

def row(i):
    t=tr(i);u=t.xreplace({sqrt(5):-sqrt(5)}) if not isinstance(t,int) else t
    return list(map(expand,[1,t*t-1,u*u-1,t*u,t**4-3*t*t+1,t,u,t**3-2*t,t**5-4*t**3+3*t]))
M=Matrix([row(i) for i in cls]); col=Matrix.diag(*map(len,cl));assert (M.T*col*M-120*eye(9)).applyfunc(expand).is_zero_matrix
print('columns 1,3,3p,4,5,2,2p,4s,6; rows by order')
for i,g in enumerate(cls):
    sq=sum(T[h][h]==T[Z][g] for h in G)
    assert expand(sum(M.row(i)))==sq
    print(o[g],len(cl[i]),list(M.row(i)),sq)
assert [expand(sum(row(T[g][g])[i] for g in G)/120) for i in range(9)]==[1]*5+[-1]*4
# Realize order-three conductor and verify pairing-unambiguous subspace
C=next(g for g in cls if o[g]==3);R3=Matrix([row(g) for g in [0,C,T[C][C]]]);
cond=[R3[0,i]-sum(R3.col(i))/3 for i in range(9)]
assert cond==[0,2,2,2,4,2,2,2,4];print('conductor powers',cond)
# Verify selected inductions by Frobenius reciprocity on explicit subgroups.
def cyclic(g):
    a=[0];b=g
    while b:a.append(b);b=T[b][g]
    return a

def induced(H,real):
    z=Matrix([row(g) for g in H]);v=(Matrix([real(g) for g in H]).T*z/len(H)).applyfunc(expand)
    assert all(t.is_Integer and t>=0 for t in v);return tuple(map(int,v))
def normal(U):return [g for g in G if T[T[g][U[1]]][inv[g]] in U]
C10=cyclic(a);C6=cyclic(next(g for g in cls if o[g]==6));L10=normal(C10);L6=normal(C6)
assert len(L10)==20 and len(L6)==12
def expected(**kw):return tuple(kw.get(i,0) for i in ['triv','A','B','C','D','X','Xp','Y','Z'])
for H,U,desc,goal in [(L10,C10,'U',expected(A=1,B=1)),(L6,C6,'V',expected(A=1,B=1,C=1))]:
    assert induced(H,lambda g:1 if g in U else -1)==goal
    spin=induced(H,lambda g:(-1)**U.index(g) if g in U else 0)
    assert spin==(expected(Z=1) if H==L10 else expected(Y=1,Z=1));print(desc,goal,'spin',spin)
cos2=[2,q,-w,w,-q,-2,-q,w,-w,q]
for k in (1,2,3,4):
    z=induced(C10,lambda g:cos2[k*C10.index(g)%10]/R(2));print('C10',k,z)
    assert z=={1:expected(X=1,Y=1,Z=1),2:expected(A=1,C=1,D=1),3:expected(Xp=1,Y=1,Z=1),4:expected(B=1,C=1,D=1)}[k]
# binary tetrahedral normalizer of a quaternion subgroup
Q=next([g for g in G if o[g] in (1,2,4) and (T[g][i] in (T[i][g],T[Z][T[i][g]]))] for i in G if o[i]==4)
assert len(Q)==8
B24=[g for g in G if all(T[T[g][u]][inv[g]] in Q for u in Q)];assert len(B24)==24
D=induced(B24,lambda g:1 if g in Q else -R(1,2));J=induced(B24,tr)
assert D==expected(D=1) and J==expected(X=1,Xp=1,Z=1);print('2T',D,J)
# Direct verification all fixed dimension profiles; no need to assume positivity of J.
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):subs,V,_=census(T,Z,o)
for H in subs:
    m1,m2,m3,m4,m5,m6=V[H];assert induced(sorted(H),lambda g:1)==(1,m1,m1,m2,m3,m4,m4,m5,m6)
assert all(tuple(expand(x) for x in M.row(i))==tuple(expand(x) for x in M.row(idx[T[Z][g]])[:5])+tuple(expand(-x) for x in M.row(idx[T[Z][g]])[5:]) for i,g in enumerate(cls))
print('all subgroup dimensions and central parities checked')
