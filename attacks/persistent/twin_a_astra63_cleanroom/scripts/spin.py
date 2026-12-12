"""Directed ideal-imbalance certificate; exact witnesses, not a pole realization."""
from itertools import product
from sympy import Matrix
# u=F+, v=F-, g=G, h=H; columns X,X',Y,Z
A=Matrix([[1,0,1,1],[0,1,1,1],[0,0,1,1],[0,0,0,1]])
R=Matrix([[1,-1,0,0],[-1,1,0,0],[1,-1,-1,2],[-1,1,-1,2],[-1,-1,3,-1]])
B=R*A;print('directed rows',B.tolist())
assert B.tolist()==[[1,-1,0,0],[-1,1,0,0],[1,-1,-1,1],[-1,1,-1,1],[-1,-1,1,0]]
assert (A*Matrix([2,2,4,6]))==Matrix([12,12,10,6]);assert A*Matrix([2,2,2,4])==Matrix([8,8,6,4])
rows=B.tolist();n=m=0;fails={}
for t in product(range(-6,8),repeat=4):
    x,xp,y,z=t
    if min(z,y+z,x+y+z,xp+y+z)<0:continue
    n+=1
    bad=[i for i,row in enumerate(rows) if sum(a*b for a,b in zip(t,row))>1]
    if not bad:assert min(t)>=0;m+=1
    if len(bad)==1 and min(t)<0:
        i=bad[0]
        if i not in fails or sum(map(abs,t))<sum(map(abs,fails[i])):fails[i]=t
print('box monomial-admissible,all-tests,one-row-deletion countermodels',n,m,sorted(fails.items()))
assert set(fails)==set(range(5))
for t in [(1,1,0,1),(0,0,1,0),(1,0,0,0),(0,0,0,1),(23,23,22,23)]:assert max(B*Matrix(t))<=1
