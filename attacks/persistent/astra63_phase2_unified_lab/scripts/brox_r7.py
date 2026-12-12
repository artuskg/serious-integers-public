"""Paired displacements and joint integral translation numbers. Use -B -O."""
from pathlib import Path
from math import prod,gcd
import subprocess,json
from flint import arb as A, acb, ctx
from sympy import primerange
from pencils_r5 import inputs
from grid_r6 import data
from cusp_r5 import scales
from verify_r3 import ck,load
HERE=Path(__file__).resolve().parent.parent
PRIMES=list(primerange(3,202))
def factors(v):
    code='one(x)={my(t=factor(abs(x)));vector(matsize(t)[1],i,[t[i,1],t[i,2],isprime(t[i,1])])};\n'
    out=subprocess.run(['gp','-fq'],input=code+'print(apply(one,'+str(v)+'))\n',text=True,capture_output=True,check=True)
    ck(out.stderr=='','gp factor')
    return json.loads(out.stdout)
def verifyfac(v,fac):
    ck(len(v)==len(fac),'count')
    for a,row in zip(v,fac):
        ck(prod(l**e for l,e,w in row)==abs(a) and all(e>=1 and w==1 for l,e,w in row)
           and [l for l,e,w in row]==sorted(set(l for l,e,w in row)),'factorization')
    return [prod(l**(e-1) for l,e,w in row) for row in fac]
def ball(p,j,k,N,J):
    U,V,u=data(p,j,k)
    a,b,z=sorted([0,U,U+V]);H=z-a
    ck(gcd(U,V)==1 and V%32==0,'semistable')
    ck((u*(u-U))%N==0 and (u*(u-U-V))%N==0 and (u-U)*(u-U-V)%N==0,'odd nodes')
    ck((u-U-V)%8==0,'even node')
    t=A(b-a)/H
    K=acb(t).elliptic_k().real;Kp=acb(1-t).elliptic_k().real;E=acb(t).elliptic_e().real
    w=A.pi()/(4*K*Kp); f=1-E/K+w
    ck(f>w and 1-f>w and (K-(A.pi()/2/A(1).agm((1-t).sqrt()))).contains(0),'Legendre')
    x=(H*f+a-u)/(4*N)
    m=int((x+A(1)/2).floor().unique_fmpz()); e=x-m
    ck(abs(e)<A(1)/2,'nearest')
    return [N,m,scales(e),scales(4*N*abs(e)/(H*w)),scales(x*p/J)],x*p/J
def row(p,j,fac=None):
    C,F,G,D,_,a,b,_,_=inputs(p,j)
    values=[C,F,G,D,a+2*b,a-4*b]
    ck(all(gcd(u,v)==1 for i,u in enumerate([p]+values) for v in ([p]+values)[:i]),'coprime')
    if fac is None:fac=factors(values)
    Z=verifyfac(values,fac);J8=Z[0]*Z[1];J=J8*Z[2]*Z[3]
    marks=[J8,J*Z[4],J*Z[5]]
    ns=[p*abs(prod(values[:2]))//J8]+[p*abs(prod(values[:4])*t)//v for t,v in zip(values[-2:],marks[1:])]
    R,Y=zip(*(ball(p,j,k,n,c) for k,n,c in zip([0,2,-4],ns,marks)))
    delta=Y[2]-2*Y[1]
    h=Z[4]*R[2][1]-2*Z[5]*R[1][1]
    l=A(p).log()
    b0=(A(16)/27).log();b2=b0-j*8*A(2).log();b4=b0-j*4*A(2).log()
    d=8>>j; c=A(1)/(2<<j)
    main=c*(b2-2*b4)/((d*l+b4)*(2*d*l+b2))
    ck(main>0 and (b2-2*b4+b0).contains(0),'curvature')
    return [p,j,fac,Z,list(R),h,scales(delta),scales(delta*l*l),scales(delta-main),J8**3*min(marks[1:])]
def run(resume=False):
    ctx.prec=480
    rows=[]
    for p in PRIMES:
        for j in (0,1):
            out=HERE/'partial'/('grid%d_%d.json'%(p,j))
            f=json.loads(out.read_text())[2] if resume and out.exists() else None
            v=row(p,j,f)
            if resume and f is None:
                out.parent.mkdir(exist_ok=True)
                out.write_text(json.dumps(v)+'\n')
            rows.append(v)
    old=load('grid_r6.json')['starts']
    for (p,j,ls),v in zip(old,rows):
        ck([p,j]==v[:2] and all(z[2]==w[0] and z[4]==w[1] and w[3][0]//1000==z[8][0] for z,w in zip(ls,v[4])),'legacy')
    return {'end':201,'scale':10**18,'rows':rows}
def describe(z):
    for j in range(2):
        r=[x for x in z['rows'] if x[1]==j]
        print('orientation',j,'tested',len(r),'unconfirmed positive curvature',[x[0] for x in r if x[6][0]<=0],
              'resonance count',sum(x[5]==0 for x in r),'joint negative',sum(all(t[3][1]<10**18 for t in x[4][1:]) for x in r))
        for v in [r[0],r[-1],min(r,key=lambda x:max(w[3][1] for w in x[4][1:])),max(r,key=lambda x:A(x[-1])/x[0]**4)]:
            print(v[:2],v[3],[(x[1],x[3],x[4]) for x in v[4]],v[5:])
if __name__=='__main__':
    z=run(True);(HERE/'brox_r7.json').write_text(json.dumps(z,separators=(',',':'))+'\n');describe(z)
