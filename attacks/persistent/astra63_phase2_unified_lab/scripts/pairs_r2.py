#!/usr/bin/env python3
"""Half-orbit and mixed two-coset lifts over a sign flag. Search; see verify_r2.py for replay."""
from select_r2 import *
from wide import EXTRA,level
SIB={'222e':0,'1110c':15,'1218h':0,'1290h':0,'2130n':0}
GP=EXTRA.replace('if(matsize(L)[2]>1,L=L*matker((A[p]-a[p])*L));','').replace('if(matsize(L)[2]<1||(A[p]-a[p])*L!=0,error("target"));','').replace('if(matsize(L)[2]!=1,error("multiplicity"));','')
GP=GP[:GP.index(' ff=matinverseimage')]+r'''
 DD=denominator(V);H=mathnf(V*DD);ZH=H^-1*DD;R=ZH*V;
 if(denominator(R)!=1||mathnf(R)!=matid(d),error("hnf"));
'''+GP[GP.index(' my(pp='):]
GP=GP.replace('es=vector(#P,j,-ellap(E,P[j]))','es=vector(#P,j,(-1)^bittest(SIB,j-1))').replace('return([idx0,Vec(good),Vec(PE),Vec(Hx)]);','return([[es,d,0,Vec(a),vector(d),vector(d,i,Vec(R[i,])),pp,mm],[idx0,Vec(good),Vec(PE),Vec(Hx)]]);')
def sibling(nm,k,cache=True):
    f=CACHE/(nm+'sib'+str(k)+'.json');N=level(nm)
    if cache and f.exists():return json.loads(f.read_text())
    z=gp(GP+f'SIB={k};MAXP=127;make("{nm}1",{N})\n');f.write_text(json.dumps(z)+'\n');return z

def pairdata(nm):
    k=SIB[nm];z=make(nm);z1,x1=sibling(nm,k);e,d,q,ap,h,R,ps,mm=z;N=level(nm)
    V,aa,s=vecs(nm,z,extra(nm,127));V1,_,_=vecs(nm,z1,x1)
    m=next(t[2] for n,g,l in json.loads((ROOT/'cups.json').read_text()) if n==N for t in l if t[0]==nm)
    t=2*m//(q*2**len(e));U={i:V[i]+V1[i] for i in V}
    H=[t*y for y in h]+[0]*z1[1];return U,aa,2*s,H,t*q,d

def half(nm):
    U,aa,s,h,q,cut=pairdata(nm);d=len(h);N=level(nm);seed=np.random.default_rng(182)
    prefix=len(make(nm)[3]);A=[U[i] for i in range(1,2*prefix+1) if i in U];txt=';'.join(','.join(map(str,r)) for r in A)
    idx=gp(f'A=[{txt}];H=mathnf(A~);print(denominator(H^-1*{h}~))\n');print(nm,'half-only divisor',idx,flush=True)
    if idx!=1:return
    V,x0=balance(U,h,min(2*prefix,126));best=None
    for b in [5*d,7*d,9*d]:
        sol,x=pursuit(V,x0,b);base=sorted(i for i in V if i<=b);ret=solve_end(np.array([V[i] for i in base]),x)
        if not ret:continue
        y=reduce_end(*ret,seed);sol.update({int(i):int(c) for i,c in zip(base,y) if c});cert(U,aa,nm,h,q,s,sol)
        if len(sol)>s:continue
        if best is None or max(map(abs,sol.values()))<max(map(abs,best.values())):
            best=sol;(CACHE/(nm+'half.json')).write_text(json.dumps(sorted(sol.items()))+'\n')
        if max(map(abs,sol.values()))==1:return

def split222():
    nm='222e';U,a,s,h,q,d=pairdata(nm);rows=json.loads((CACHE/(nm+'s127.json')).read_text());k=SIB[nm]
    if len(U[1])!=d+1:raise ValueError('1D sibling')
    vals=[U[i][-1]*x for i,x in rows]
    for u in range(1,1<<(len(rows)-1)):
        if sum(t*(1-2*((u>>j)&1)) for j,t in enumerate(vals))==0:
            out=[[i,t,(u>>j)&1] for j,(i,t) in enumerate(rows)];(CACHE/(nm+'split.json')).write_text(json.dumps(out)+'\n');print(nm,'split',u,len(rows),flush=True);return
    print('222e failed disjoint',vals)
if __name__=='__main__':
    with ProcessPoolExecutor(4) as ex:
        jobs=[ex.submit(half,n) for n in (sys.argv[1:] or TARGETS)]
        for j in jobs:
            if j.exception():print(j.exception())
    split222()

def repair2130():
    # Vary the reserved initial band. Allow small high-precision columns in pursuit down to a cutoff.
    nm='2130n';U,aa,s,h,q,cut=pairdata(nm);V,x0=balance(U,h,2*len(make(nm)[3]));d=len(h)
    for b in [94,120,145,162,80,180,206,230,255,282,355,401,495]:
        for mode in [0,1]:
            sol,x=pursuit(V,x0,b,mode);base=sorted(i for i in V if i<=b);ret=solve_end(np.array([V[i] for i in base]),x)
            if not ret: continue
            y=reduce_end(*ret,np.random.default_rng(b));sol.update({int(i):int(c) for i,c in zip(base,y) if c});cert(U,aa,nm,h,q,s,sol)
            print(b,mode,'excess',sum(max(0,abs(t)-1) for t in sol.values()),flush=True)
            if max(map(abs,sol.values()))==1 and len(sol)<=s:
                (CACHE/(nm+'half1.json')).write_text(json.dumps(sorted(sol.items()))+'\n');return

def ternary2130():
    nm='2130n';U,aa,s,h,q,cut=pairdata(nm);V,x0=balance(U,h,2*len(make(nm)[3]));d=len(h)
    orig=np.random.default_rng(914);b=162;sol,x=pursuit(V,x0,b);base=sorted(i for i in V if i<=b);A=np.array([V[i] for i in base]);ret=solve_end(A,x);y=reduce_end(*ret,np.random.default_rng(b))
    if sum(max(abs(t)-1,0) for t in y)!=1:raise ValueError('base seed drift')
    # Column trades: embed each of a batch of new singletons into the old inhomogeneous solution.
    old=np.array(y,dtype=np.int64);k=np.argmax(abs(old));inds=sorted(i for i in V if i>b and i not in sol)
    for run in range(18):
        use=orig.choice(inds[:800+run*120],95,replace=False);js=base+list(map(int,use));B=np.array([V[i] for i in js]);
        txt=';'.join(','.join(map(str,r)) for r in B.T)
        K=gp(f'K=matkerint([{txt}]);print(vector(matsize(K)[2],j,Vec(K[,j])))\n');K=np.array(K,dtype=np.int64);K=np.vstack([K,-K]);y0=np.r_[old,np.zeros(len(use),dtype=np.int64)]
        def score(Y):return np.sum(np.maximum(abs(Y)-1,0),axis=1)
        visited=set();queue=[y0]
        for j in range(750):
            if not queue:break
            Y=queue.pop()+K;L=score(Y);v=L.argmin()
            if not L[v]:
                sol.update({int(i):int(c) for i,c in zip(js,Y[v]) if c});cert(U,aa,nm,h,q,s,sol)
                if len(sol)>s:raise ValueError('size')
                (CACHE/(nm+'half1.json')).write_text(json.dumps(sorted(sol.items()))+'\n');return
            for i in orig.permutation(np.flatnonzero(L==1)):
                t=Y[i].tobytes()
                if t not in visited:visited.add(t);queue.append(Y[i])
        print('trade',run,len(visited),flush=True)

def alternative2130():
    nm='2130n';U,aa,s,h,q,cut=pairdata(nm);V,x0=balance(U,h,2*len(make(nm)[3]));d=len(h)
    from scipy.optimize import milp,LinearConstraint,Bounds
    rng=np.random.default_rng(219);b=162;sol,x=pursuit(V,x0,b);base=sorted(i for i in V if i<=b);A=np.array([V[i] for i in base]);ret=solve_end(A,x);y=reduce_end(*ret,np.random.default_rng(b))
    for count in [400,220,630,290]:
        reserve=sorted(i for i in V if i not in sol)[:count]; P=np.array([V[i] for i in reserve]);B=LinearConstraint(P.T,x,x)
        res=milp(np.zeros(count),integrality=np.ones(count),constraints=B,bounds=Bounds(-1,1),options={'time_limit':22,'node_limit':6000})
        if res.x is not None:
            C={int(i):int(round(c)) for i,c in zip(reserve,res.x) if round(c)};t=sol|C;cert(U,aa,nm,h,q,s,t)
            if max(map(abs,t.values()))==1 and len(t)<=s:
                (CACHE/(nm+'half1.json')).write_text(json.dumps(sorted(t.items()))+'\n');return
        print('milp',count,res.message,flush=True)
    for n in range(350):
        # Vary triangular support and the exact lattice basis.
        base2=base+list(map(int,rng.choice(sorted(i for i in V if b<i<420 and i not in sol),rng.integers(0,50),replace=False)))
        rng.shuffle(base2);A=np.array([V[i] for i in base2]);ret=solve_end(A,x)
        if not ret:continue
        ans=reduce_end(*ret,rng);ex=sum(max(0,abs(t)-1) for t in ans)
        if not n%15:print('trial',n,ex,flush=True)
        if not ex:
            t=sol|{int(i):int(c) for i,c in zip(base2,ans) if c};cert(U,aa,nm,h,q,s,t)
            if len(t)<=s:(CACHE/(nm+'half1.json')).write_text(json.dumps(sorted(t.items()))+'\n');return

def split2130():
    # The whole response is held fixed on chi. Repair a single overcrowded coefficient via psi alone.
    nm='2130n';U,aa,s,h,q,cut=pairdata(nm);V,x0=balance(U,h,2*len(make(nm)[3]));b=162;sol,x=pursuit(V,x0,b);base=sorted(i for i in V if i<=b);A=np.array([V[i] for i in base]);ret=solve_end(A,x);y=reduce_end(*ret,np.random.default_rng(b));sol.update({i:int(c) for i,c in zip(base,y) if c});cert(U,aa,nm,h,q,s,sol)
    bad=[i for i in sol if abs(sol[i])>1];print('overfull',bad)
    if len(bad)!=1:raise ValueError('seed changed')
    j=bad[0];c=sol[j]//2;rhs=-c*np.array(U[j][cut:]);rng=np.random.default_rng(2191)
    for l in [115,156,186,240,275,315,385]:
        js=sorted(i for i in U if i<=l and i not in sol)
        ret=solve_end(np.array([U[i][cut:] for i in js]),rhs)
        if not ret:continue
        w=reduce_end(*ret,rng);print(l,max(abs(w)),sum(abs(w)),flush=True)
        if max(abs(w))>1:continue
        other={i:int(v) for i,v in zip(js,w) if v}|{j:c}
        first={i:sol.get(i,0)-other.get(i,0) for i in set(sol)|set(other)}
        for k in range(cut,len(h)):
            if sum(U[i][k]*t for i,t in other.items())!=0:raise ValueError('psi')
        out=[[i,t,r] for r,w in enumerate([first,other]) for i,t in sorted(w.items()) if t];print('split',len(first),len(other),len(out),max(abs(t) for i,t,r in out))
        (CACHE/(nm+'split.json')).write_text(json.dumps(out)+'\n');return

def pack():
    data=[]
    for nm in TARGETS:
        def read(key):return json.loads((CACHE/(nm+key+'.json')).read_text())
        n=level(nm);z=make(nm);ix=sum((v<0)<<i for i,v in enumerate(z[0]));j=SIB[nm];m=next(t[2] for k,g,l in json.loads((ROOT/'cups.json').read_text()) if k==n for t in l if t[0]==nm)
        u=read('s127');v=read('half');rows={'sym':[[i,c,0] for i,c in u]+[[i,c,1] for i,c in u],'half':[[i,c,0] for i,c in v]}
        if nm in ('222e','2130n'):rows['split']=read('split')
        if nm=='2130n':rows['sum']=[[i,c,0] for i,c in sorted({i:sum(t for j,t,r in rows['split'] if j==i) for i,_,_ in rows['split']}.items()) if c]
        data.append(dict(name=nm,N=n,chi=ix,psi=j,m=m,d=z[2],rows=rows));print(nm,ix,j,m,z[2],[(k,len(w),max(abs(t) for i,t,r in w),max(i for i,t,r in w)) for k,w in rows.items()])
    (ROOT/'selectors_r2.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
