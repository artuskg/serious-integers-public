"""Marked primitive selectors and integral pivot flags. Generation uses smooth labels."""
import json,math
from fractions import Fraction as F
from verify_r3 import ROOT,gp,load,ck,dump,sha
import wide,select_r2,flags_r5 as fl
from core_r4 import args
C=ROOT/'r6partial';C.mkdir(exist_ok=True)
NEW={'2370i':(79**2,320),'4830bi':(1,4*81*80)}
def level(nm):return int(''.join(c for c in nm if c.isdigit()))
def configure():
    wide.CACHE=select_r2.CACHE=C
    wide.gp=select_r2.gp=gp;wide.level=level

def search(nm):
    configure();z=wide.make(nm)
    print(nm,'chart',sha(C/(nm+'.json')),z[:3],len(z[3]),flush=True)
    if not (C/(nm+'s0.json')).exists():select_r2.search(nm,passes=2)
if __name__=='__main__':
    for nm in NEW:search(nm)

PIV=r'''
piv(R,h)={my(d=matsize(R)[1],n=matsize(R)[2],J=Vec(matindexrank(R)[2]),B=vecextract(R,[1..d],J),D=abs(matdet(B)),A=mathnf(B),q=abs(matdet(mathnf(R))),z=List(),u,w,x,y,Z,v,t);
 if(#J!=d,error("rank"));
 for(i=1,n,if(!setsearch(J,i),w=denominator(A^-1*R[,i]);if(w>1,listput(z,[i,w]);A=mathnf(concat(A,R[,i])))));
 if(D!=q*prod(i=1,#z,z[i][2]),error("index"));
 if(#h,x=B^-1*h~;v=denominator(x);y=vecmax(abs(x));if(q!=1||content(h)!=1||content(v*x)!=1,error("axis"));t=[v,v*y],[t]=[[]]);
 return([J,D/q,Vec(z),t]);}
'''
def mat(V):return '['+';'.join(','.join(map(str,r)) for r in zip(*V))+']'
def small(n):
    return gp(PIV+fl.INIT+'s=lcm(denominator(X),denominator(A));return(piv(s*X,[]));}\nprint(run('+str(n)+'))\n')

LP=r'''
check(V,h,u,J)={
 my(m=#u,d=#h,W=V*Col(u),B=concat(vecextract(V,[1..d],J),W),R=B^-1,x=R*h~,y=R[d,],t=x[d],v=y*V);
 if(#J!=d-1||t<=0||vecmax(abs(x))!=t||y*h~!=t||sum(i=1,m,abs(v[i]))!=1,error("duality"));
 for(i=1,m,if((setsearch(J,i)&&u[i])||(!setsearch(J,i)&&abs(u[i])!=1)||v[i]*u[i]!=abs(v[i]),error("face")));
 return([numerator(t),denominator(t)]);}
'''
def lpcert(V,h,proposal=None):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import eye,vstack,hstack
    m=len(V);d=len(h);A=np.array(V,dtype=float).T
    if proposal is None:
        E=eye(m);H=hstack((vstack((E,-E)),-np.ones((2*m,1))))
        z=linprog([0]*m+[1],H,np.zeros(2*m),np.column_stack((A,np.zeros(d))),h,bounds=(None,None),method='highs-ds',options={'threads':1})
        ck(z.success,'LP search');r=z.x[:-1]/z.x[-1];u=np.sign(r).astype(int)
        y=z.eqlin.marginals;v=y@A
        idx=sorted(range(m),key=lambda i:(abs(r[i])>1-1e-7,abs(v[i])))
        L=[]
        for i in idx:
            if np.linalg.matrix_rank(A[:,L+[i]])==len(L)+1:L.append(i)
            if len(L)==d-1:break
        u[L]=0;proposal=[u.tolist(),sorted(i+1 for i in L)]
    u,L=proposal;ck(len(u)==m and len(L)==len(set(L))==d-1 and L==sorted(L) and 1<=L[0] and L[-1]<=m,'base')
    t=gp(LP+f'print(check({mat(V)},{list(h)},{u},{L}))\n')
    return [t,proposal]

def raw(nm,rebuild=False):
    configure()
    if nm in NEW:
        path=C/(nm+'.json')
        z=wide.make(nm,cache=not rebuild)
    else:
        path=ROOT/('r3partial' if nm=='2730k' else 'r4partial')/(nm+'.json')
        if not path.exists() or rebuild:z=wide.make(nm,cache=False);path=C/(nm+'.json')
        else:z=load(path)
        ck(sha(path)==fl.CA[nm],'old order')
    return z,sha(path)

def one(nm,rec=None,rebuild=False):
    z,digest=raw(nm,rebuild);sign,d,q,a,h,R,ps,mm=z;B=len(a)
    V,aa,budget=wide.vecs(nm,z);n=level(nm)
    if nm in NEW:
        row=rec['row'] if rec else load(C/(nm+'s0.json'))
        L=sorted(set(range(1,B+1))|set(dict(row)))
    else:
        row=load('cores_r4.json')[nm]['row'];L=args(nm,row)[0][4]
    T=2**len(sign);bound=math.isqrt(math.isqrt(n**5-1))+1
    ck(0<len(row)==len(dict(row)) and row==sorted(row) and T*len(L)<=bound and all(i in V and abs(c)==1 and i**2<=n**3+2*math.isqrt(n**3)+1 for i,c in row),'labels')
    ck(all(sum(V[i][k]*c for i,c in row)==v for k,v in enumerate(h)) and sum(aa[i]*c for i,c in row)==q,'marked')
    J,delta,orders,axis=gp(PIV+f'print(piv({mat([V[i] for i in L[:B]])},{h}))\n')
    W,b=select_r2.balance(V,h,B);results=[]
    for i,m in enumerate([B,len(L)]):
        results.append(lpcert([W[t] for t in L[:m]],b,rec['lp'][i][1] if rec else None))
    ck(F(*results[1][0])<=min(1,F(*results[0][0])),'marked widths')
    val={'sha':digest,'shape':[n,d,q,T,B,len(L),len(row),max(L),bound],'sign':sign,'row':row,'pivot':[J,delta,orders,axis],'lp':results}
    print(nm,val['shape'],delta,orders,axis,[str(F(*r[0])) for r in results],flush=True)
    return val

def operator(nm,rec):
    from verify_r3 import MOD
    n,d,q,T,B=rec['shape'][:5];r=rec['row'];L=sorted(set(dict(r))|set(range(1,B+1)))
    sg=sum(2**j for j,e in enumerate(rec['sign']) if e<0)
    a=[n,nm+'1',sg,[],L,[dict(r).get(i,0) for i in L],[],q,0]
    code=MOD.replace('if(runCore,dat=shortcore(cc,B,d))','')
    u,v,w,y=gp(code+'run('+','.join(json.dumps(j) for j in a)+')\n')
    ck([u,v,w[0],w[2],y]==[T*q,B,d,[],[]],'symbol')
    return [u,v,w[0],w[1],sg]

if __name__=='__main__':
    for nm in NEW:
        v=one(nm);dump(C/(nm+'lp.json'),v);r=operator(nm,v);dump(C/(nm+'op.json'),r);print(nm,r,flush=True)

def catalogue():
    return {'pivots':{str(n):load(C/('piv%d.json'%n)) for n in [110,330,690]},
        'marks':{nm:load(C/(nm+'lp.json')) for nm in [*fl.CA,*NEW]},
        'cups':{nm:load(C/(nm+'op.json')) for nm in NEW}}
