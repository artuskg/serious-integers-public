"""Trace-pencil obstruction and exact CM anchor selection."""
from itertools import combinations,permutations,product
from sympy import symbols,Matrix,factor,discriminant,eye
from anchors import A,transform
u,v,X=symbols('u v X')

def j4(S):
    j=set()
    for a,b,c,d in permutations(S):
        t=transform(a,b,c,d);j.add(256*(1-t+t*t)**3/(t*t*(1-t)**2))
    assert len(j)==1;return j.pop()

def inclpart(n,k):
    # possible ramification defects at one branch of D pencil if C pencil has prime degree k
    return sorted({k*m-m for m in range(1,n//k+1)})

def check():
    J=Matrix(4,4,lambda i,j: int(int(i)<int(j))-int(int(i)>int(j)));assert J.det()==1
    twists=[eye(4)+2*eye(4)[:,i]*J[i,:] for i in range(4)]
    assert all(T.T*J*T==J for T in twists)
    assert Matrix.vstack(*[T-eye(4) for T in twists]).rank()==4
    print('star intersection det, common invariant dimension',J.det(),0)
    for n,k in [(3,2),(4,3),(4,2)]:
        budget=(2+2*k)//(k-1);needed=2+2*n;cost=inclpart(n,k)
        profiles=[t for t in product(range(budget+1),repeat=len(cost)) if sum(t)<=budget and sum(a*b for a,b in zip(t,cost))==needed]
        print('n,k,C budget,D required,allowed positive defects,solutions',n,k,budget,needed,cost,profiles)
        assert profiles==([(0,5),(2,4)] if (n,k)==(4,2) else [])
    js={i:j4(tuple(t for t in A if t!=i)) for i in A};print('elliptic j by omitted anchor',js)
    assert [p for p in combinations(A,2) if all(js[t]==1728 for t in p)]==[(0,3)]
    x=3*u**2/(u**2-1); f=3*(u**2-1)*(2*u**2+1)*(u**2+2)
    for t,r in [(x-1,u),(x-2,1)]:
        assert (f*r**2/(u**2-1)**4-(t**3-t)).cancel()==0
        print('pullback form coefficient over du/v',factor(t.diff(u)*(u**2-1)**2/(2*r)))
    print('fixed CM sextic disc',factor(discriminant(f,u)))
    assert factor((X-1)**3-(X-1))==X*(X-2)*(X-1)
    print('CM factor separation via roots, squares of primitive coords',factor(f))
if __name__=='__main__':check()
