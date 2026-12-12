#!/usr/bin/env python3
"""Search only. Wide-column real pursuit; exact inhomogeneous rescue by a short integer kernel."""
from wide import ROOT, CACHE, make, extra, TARGETS, gp, vecs
import numpy as np, math,json,sys
from concurrent.futures import ProcessPoolExecutor

def cert(V,aa,nm,h,d,s,sol):
    if not all(sum(V[i][j]*c for i,c in sol.items())==w for j,w in enumerate(h)):raise ValueError('residual')
    if sum(aa[i]*c for i,c in sol.items())!=d:raise ValueError('response')
    print('candidate',nm,len(sol),s,max(map(abs,sol.values())),max(sol),flush=True)

def solve_end(A,h):
    B=[[*map(int,r),-int(q)] for r,q in zip(A.T,h)];n=len(A)
    mtx=';'.join(','.join(map(str,r)) for r in B)
    code=r'''go(X)={my(K=matkerint(X),r=matsize(K)[1],s=matsize(K)[2],I,u,F,R,W,E);
    if(content(K[r,])!=1,return([]));I=mathnf(Mat(K[r,]),1)[2];u=K*I[,s];u*=u[r];
    F=K*vecextract(I,Str("1..",s-1));F=F*qflll(F,1);u-=F*round(matsolve(F~*F,F~*u));
    return([Vec(u),vector(s-1,i,Vec(F[,i]))]);}
'''+f'print(go([{mtx}]))\n'
    return gp(code)

def reduce_end(u,K,rng):
    B=np.array(K,dtype=np.int64)[:,:-1];x=np.array(u[:-1],dtype=np.int64);base=x.copy()
    # Small-basis rounded starts, min-congestion descent incl. pairs.
    best=x.copy();quality=lambda a:(max(abs(a)),sum(np.maximum(abs(a)-1,0)),sum(abs(a)))
    if not np.any(abs(x)>1):return x
    for i in range(40):
        if i:
            weights=np.linalg.lstsq(B.T,base,rcond=None)[0]
            x=base-np.floor(weights+rng.random(len(weights))).astype(np.int64)@B
        for k in range(100):
            C=np.vstack([B,-B]);P=x+C;loss=lambda a:((np.maximum(abs(a)-1,0)**2)*20+a*a).sum(axis=-1)
            l=loss(P);j=np.argmin(l)
            if l[j]<loss(x):x=P[j]
            else:
                jx=np.argsort(l)[:25];q=P[jx,None,:]+C;w=loss(q);j=np.unravel_index(w.argmin(),w.shape)
                if w[j]>=loss(x):break
                x=q[j]
            if quality(x)<quality(best):best=x.copy()
            if max(abs(best))<=1:return best
        if i==0 and max(abs(best))>6: break
    return best

def balance(V,h,b):
    A=[V[i] for i in range(1,b+1) if i in V];txt=";".join(",".join(map(str,r)) for r in A)
    L=gp(f"A=[{txt}];T=qflll(A,1);print(vector(matsize(T)[2],i,Vec(T[,i])))\n")
    def cv(v):return tuple(sum(c*t for c,t in zip(row,v)) for row in L)
    return {i:cv(v) for i,v in V.items()},cv(h)

def pursuit(V,h,b,mode=0):
    # whiten per logarithmic unit and minimize remaining quadratic energy, not a proof.
    I=np.array(list(V));A=np.array(list(V.values()),dtype=np.int64)
    W=np.linalg.qr(A/(I[:,None]**(0.5 if mode==0 else 0.0)),mode='r');G=np.linalg.inv(W);Y=A@G;norm=np.sum(Y*Y,axis=1);norm[I<=b]=np.inf
    sol={};x=np.array(h,dtype=np.int64)
    for i in range(3000):
        dots=Y@(x@G);gain=2*abs(dots)-norm;j=np.argmax(gain)
        if gain[j]<=1e-17:break
        v=1 if dots[j]>0 else -1;sol[int(I[j])]=v;x-=v*A[j];norm[j]=np.inf
    return sol,x

def search(nm,bound=0,passes=1):
    z=make(nm);e,d,q,ap,h,R,ps,mm=z;V,aa,s=vecs(nm,z,extra(nm,bound) if bound else None)
    V,h=balance(V,h,len(ap))
    rng=np.random.default_rng(183);best=None
    for b in [5*d,7*d,9*d,12*d]:
        for mode in range(passes):
            sol,x=pursuit(V,h,b,mode);base=sorted(i for i in V if i<=b)
            print(nm,b,'greedy',len(sol),s,'rem',max(abs(x)),len(base),flush=True)
            if len(sol)>s:continue
            ret=solve_end(np.array([V[i] for i in base]),x)
            if not ret:continue
            y=reduce_end(*ret,rng);sol.update({int(i):int(c) for i,c in zip(base,y) if c});cert(V,aa,nm,h,q,s,sol)
            if len(sol)>s:continue
            if best is None or (max(map(abs,sol.values())),len(sol))<(max(map(abs,best.values())),len(best)):
                best=sol;(CACHE/(nm+'s'+str(bound)+'.json')).write_text(json.dumps(sorted(best.items()))+'\n')
            if max(map(abs,sol.values()))<=1:return
if __name__=='__main__':
    with ProcessPoolExecutor(4) as ex:
        jobs=[ex.submit(search,n,int(sys.argv[1])) for n in (sys.argv[2:] or TARGETS)]
        for j in jobs:j.result()
