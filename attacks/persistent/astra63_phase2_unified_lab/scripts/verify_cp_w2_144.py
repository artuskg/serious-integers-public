"""CP-W2-144. Interval centers of conductor-scaled residue sums.
Uses the pinned CP105 verifier. Optionally reads a digest-checked CP108
digit cache. Includes no zero or polar-order computations.
"""
import sys, json
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, factorial
from pathlib import Path


def check(v,why):
    if not v:
        raise AssertionError(why)


source=Path(__file__).with_name('verify_cp_w2_105.py')
check(sha256(source.read_bytes()).hexdigest()=='a813193288f4f48c4feaf3e0f449e9a4b691a20c106c4527a6885b1b8dc7e96e','CP105 source')
import verify_cp_w2_105 as core

PIN='cd9a1d8c9a326d89c9f8df700bd6d6d55386a430f72acfd354080aeede5b01ba'
B=224
S=1<<B
H=21
R=16
N=180000
D=12000
MS=tuple(range(5,26,2))
TABLE=((0,0),(2,0),(-2,0),(-1,0),(1,0),(-1,1),(0,-1),(1,-1),(0,1),(0,0))


def digits(P):
    if '--codes' in sys.argv:
        data=Path(sys.argv[sys.argv.index('--codes')+1]).read_bytes()
    else:
        parts=[]
        for start in range(0,len(P),1000):
            ps=P[start:start+1000]
            k={p:core.kind(p) for p in ps}
            w=core.propose([p for p in ps if k[p][0] in (1,3,5)])
            parts.append(bytes(48+core.certify(p,*k[p],w.get(p),337) for p in ps))
        data=b''.join(parts)
    check(len(data)==len(P)==16342 and sha256(data).hexdigest()==PIN,'CP108 class digits')
    return {p:b-48 for p,b in zip(P,data)}


def traces3(p):
    if p==229:
        return 1,0
    x=[0,1,0]
    v=x
    for d in range(1,4):
        z,w,k=[1,0,0],v,p
        while k:
            if k&1:
                z=core.mul(z,w,[-1,-4,0],p)
            k//=2
            w=core.mul(w,w,[-1,-4,0],p)
        if z==x:
            return {1:(2,1),2:(0,-1),3:(-1,1)}[d]
        v=z
    raise AssertionError('cubic Frobenius')


def coefficients():
    P=core.primes(N)
    digits0=digits(P)
    least=[0]*(N+1)
    for p in P:
        for n in range(p,N+1,p):
            least[n]=p
    def array(bound,mode,cut=N):
        a=[(0,0),(1,0)]
        for n in range(2,bound+1):
            p=least[n]
            m=n//p
            if mode=='S':
                v,t=s3[p]
                w=0
            elif p in core.BAD:
                a.append((0,0))
                continue
            else:
                t=1
                c=digits0[p]
                v,w=TABLE[c]
                if mode=='V' and c in (5,6,7,8):
                    v,w=(2 if c<=6 else -2),0
                if p>cut:
                    v,w=0,0
            x,y=a[m]
            z,u=a[m//p] if m%p==0 else (0,0)
            a.append((v*x+w*y-t*z,w*x+(v+w)*y-t*u))
        return a
    s3={p:traces3(p) for p in P if p<=D}
    A=array(N,'A')
    V=array(N,'V')
    Z={k:array(N,'A',k) for k in (13,17,29)}
    C=array(D,'S')
    check(A[5]==(0,1) and A[7]==(1,-1) and A[11]==(0,-1) and A[25]==(0,1),
          'orientation and determinant')
    check(V[5]==(-2,0) and V[25]==(3,0) and A[2]==A[881]==(0,0),'virtual and bad')
    check(Z[13][17]==(0,0) and Z[13][17**2]==(-1,0) and Z[17][17]==(-1,0),
          'trace-zero determinant')
    check(C[9]==(0,0) and C[4]==(1,0) and C[229]==(1,0),'dihedral recurrence')
    return A,V,Z,C


def atan(q):
    t=sum(((-1)**k)*(S//((2*k+1)*q**(2*k+1))) for k in range(80))
    check(q**161>S,'atan tail')
    return t-81,t+81


def pi():
    a,b=atan(5)
    c,d=atan(239)
    l,h=16*a-4*d,16*b-4*c
    check(31415926*S<10**7*l<10**7*h<31415927*S,'pi range')
    return l,h


def expminus(a,b):
    check(0<=a<=b,'positive exponent')
    k=max(0,b.bit_length()-B+3)
    a,b=a>>k,-(-b>>k)
    check(8*b<=S and factorial(57)*8**57>S,'series remainder')
    lo=hi=S
    for j in range(56,0,-1):
        lo,hi=S+((-b*hi>>B)//j),S-((a*lo>>B)//j)
    lo-=1
    for _ in range(k):
        left,right=lo*lo,hi*hi
        lo,hi=(lo*lo)>>B,-((-hi*hi)>>B)
        check(lo*S<=left<(lo+1)*S,'lower square floor')
        check((hi-1)*S<right<=hi*S,'upper square ceiling')
    check(0<=lo<=hi<=S and hi>0,'exponential')
    return lo,hi


def mesh():
    a,b=expminus(S//H,-(-S//H))
    l=h=S
    for i in range(R*H+1):
        check(l>0,'mesh reciprocal')
        yield (l+S*S//h)//2,-((-h+(-S*S//l))//2)
        left,right=l*a,h*b
        l,h=(l*a)>>B,-((-h*b)>>B)
        check(l*S<=left<(l+1)*S and (h-1)*S<right<=h*S,'mesh step')


def argument(m,cubic,x,y):
    l,h=pi()
    if cubic:
        q=isqrt(229*S*S)
        return (2*l*x*S//(m*y*(q+1)), -(-2*h*x*S//(m*y*q)))
    return (2*l*x//(m*y*1762), -(-2*h*x//(m*y*1762)))


def mesh_base(l,h,c,d):
    v,w=l*c>>B,-((-h*d)>>B)
    check(v*S<=l*c<(v+1)*S and (w-1)*S<h*d<=w*S,'mesh argument')
    a,b=expminus(v,w)
    check(0<c<=d and b-a<2**80,'mesh coefficient enclosure')
    return a,b


def kernel(m,cubic,x,y):
    l,h=argument(m,cubic,x,y)
    length=D if cubic else N
    check(8500*l>S and length*l>18*S and l<=h,'tail region')
    k=[0]*(length+1)
    step=1 if cubic else 2
    for i,(c,d) in enumerate(mesh()):
        a,b=mesh_base(l,h,c,d)
        weight=1 if i==0 else 2
        jump=a if cubic else a*a>>B
        power=a
        for n in range(1,length+1,step):
            if not power:
                break
            k[n]+=weight*power
            power=(power*jump)>>B
    return k


def group(m,k,A):
    z=[[0,0] for _ in range(m)]
    for n in range(1,len(k)):
        if k[n]:
            x,y=A[n]
            z[n%m][0]+=x*k[n]
            z[n%m][1]+=y*k[n]
    return z


def validate_parameters():
    e=F(2718,1000)
    check(e**R/17000>400 and 0<D<=N,'outer mesh')
    alias=400/(e**(6*H)-1)
    check(alias<F(1,2**100),'alias')
    power=F(N*(2**80+3),S)
    check(power<F(1,2**126),'iteration precision')
    mass=2*N*(isqrt(N-1)+1)
    width=F(2*R*H+1,2*H)
    check(mass*(width*power+alias+e**(-400)/400)<F(1,2**60),
          'aggregate finite error')


def underflow():
    l,h=argument(25,False,5,6)
    nodes=list(mesh())
    check(len(nodes)==337,'last quadrature node')
    c,d=nodes[336]
    check(528*S*S<l*c<=h*d<529*S*S,'last exponent')
    check(mesh_base(l,h,c,d)==(0,1),'positive subgrid exponential')


def run():
    validate_parameters()
    A,V,Z,C=coefficients()
    print('certified input',PIN,flush=True)
    out={}
    for m in MS:
        z=Z[29 if m==5 else 17 if m==7 else 13]
        row={}
        for x,y in [(6,5),(5,6)]:
            k=kernel(m,False,x,y)
            c=kernel(m,True,x,y)
            row[str(x)]=[group(m,k,T) for T in (A,V,z)]+[group(m,c,C)]
        out[m]=row
        print('enclosed residues',m,flush=True)
    data=(json.dumps(out,separators=(',',':'))+'\n').encode()
    print('residue SHA-256',sha256(data).hexdigest(),flush=True)
    if '--emit' in sys.argv:
        dest=Path(sys.argv[sys.argv.index('--emit')+1])
        if dest.exists():
            check(dest.read_bytes()==data,'earlier residue file')
        else:
            with dest.open('xb') as f:
                f.write(data)
    return data

def controls():
    underflow()
    for name,value in [('H',12),('R',14),('N',4000000)]:
        old=globals()[name]
        globals()[name]=value
        try:
            validate_parameters()
        except AssertionError as exc:
            print('Detected',name,exc.args[0])
        else:
            raise RuntimeError(('parameter not detected',name))
        finally:
            globals()[name]=old
    # A directed-rounding test away from zero using the functional equation
    # exp(-1)=exp(-1/3)^3, with independent rescaling depths.
    a,b=expminus(S,S)
    c,d=expminus(S//3,-(-S//3))
    check(a*S*S<=d**3 and c**3<=b*S*S,'exponential multiplication')
    check(group(3,[0,5,11,13],[(0,0),(2,1),(0,-1),(1,0)])
          ==[[13,0],[10,5],[0,-11]],'residue grouping')


if __name__=='__main__':
    controls()
    run()
    print('PASS CP-W2-144 arithmetic residue enclosures')
