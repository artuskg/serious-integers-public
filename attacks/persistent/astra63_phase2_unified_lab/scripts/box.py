#!/usr/bin/env python3
"""Generate exact signed-sector box certificates. Floating searches never certify a bound."""
from census import ROOT,gp
import json, numpy as np, sympy as sy, math
from scipy.optimize import linprog, milp, LinearConstraint,Bounds
from functools import reduce
from fractions import Fraction as F
NAMES=['1290h','2130n','1938b','2310o','2534e','930f','1218h','2310s','210e','222e','2310g','2310r']

def kernel(A):
    z=';'.join(','.join(map(str,v)) for v in A)
    return gp('K=matkerint(['+z+']);print(vector(matsize(K)[1],i,Vec(K[i,])))\n')
def one(z):
    name,e,d,q,a,u,steps,h,R=z
    K=kernel(R);X=np.array(K,dtype=float);b,k=X.shape;y=np.array(u,dtype=float)
    A=np.vstack((X,-X));rhs=np.r_[-y,y];ret=linprog(np.r_[np.zeros(k),1],np.column_stack((A,-np.ones(2*b))),rhs,bounds=(None,None),method='highs')
    if not ret.success:raise ValueError('LP search')
    # Oriented active dual, solve exact linear dependence on its support.
    yy=-ret.ineqlin.marginals;support=np.flatnonzero(yy>1e-9);dual=[0]*b
    Z=sy.Matrix([[int(t) for t in A[i]] for i in support]).T.nullspace()
    if len(Z)!=1:raise ValueError('degenerate')
    v=Z[0];den=math.lcm(*[int(i.q) for i in v]);
    for i,t in zip(support,v):dual[i%b]+=int(t*den)*(1 if i<b else -1)
    if sum(d*t for d,t in zip(dual,u))<0:dual=[-t for t in dual]
    num=sum(d*t for d,t in zip(dual,u));dl=sum(map(abs,dual));exact=F(num,dl);floor=math.ceil(exact)
    # Output an integer row combination in R, so lower proof needs no kernel completeness.
    vv=sy.Matrix(R).T.gauss_jordan_solve(sy.Matrix(dual))[0];den=math.lcm(*[int(i.q) for i in vv]);cert=[int(i*den) for i in vv]
    def cv(t):return [int(c)+sum(w*int(round(x)) for x,w in zip(t,r)) for c,r in zip(u,K)]
    best=min([u,cv(ret.x[:-1])],key=lambda z:max(map(abs,z)))
    for H in range(floor,min(floor+4,max(map(abs,best)))):
        t=milp(np.zeros(k),integrality=np.ones(k),bounds=Bounds(-np.inf,np.inf),constraints=LinearConstraint(X,-H-y,H-y),options={'time_limit':3,'node_limit':30000})
        if t.x is not None:
            cand=cv(t.x)
            if max(map(abs,cand))<=H:best=cand;break
    if not all(sum(t*c for t,c in zip(row,best))==w for row,w in zip(R,h)) or sum(t*c for t,c in zip(a,best))!=q:raise ValueError('integer lift')
    print(name,exact,floor,max(map(abs,best)),flush=True)
    return [name,cert,best]
if __name__=='__main__':
    Q={z[0]:z for n,b,l in json.loads((ROOT/'sectors.json').read_text()) for z in l}
    a=[]
    for name in NAMES:
        p=ROOT/'partial'/('box'+name+'.json')
        if not p.exists():p.write_text(json.dumps(one(Q[name]))+'\n')
        a.append(json.loads(p.read_text()))
    (ROOT/'boxes.json').write_text(json.dumps(a,separators=(',',':'))+'\n')
