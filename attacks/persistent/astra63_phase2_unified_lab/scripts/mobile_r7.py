"""Short lift census and exact moving-base Fermat quotients."""
from math import prod,gcd
import json,subprocess
from flint import arb as A, ctx
from sympy import primerange,nthroot_mod,isprime
from brox_r7 import HERE,factors,verifyfac,scales
from verify_r3 import ck

def scan():
    exe=HERE/'partial'/'short'
    exe.parent.mkdir(exist_ok=True)
    subprocess.run(['g++','-std=c++17','-O3',str(HERE/'scripts/lifts_r7.cc'),'-o',str(exe)],check=True)
    out=subprocess.run([str(exe)],text=True,capture_output=True,check=True)
    lines=[list(map(int,l.split())) for l in out.stdout.splitlines()]
    return {'counts':lines[-1][1:],'roots':lines[:-1]}

def factors_of(r):
    return [r**16+16,r**4-2,r**4+2,r**4+2*r*r+2,r**4-2*r*r+2]
def fquot(a,l):return (pow(a,l-1,l*l)-1)//l
def isorder(r,l):
    t=r**4*pow(2,-1,l)%l
    return next((i for i in (1,2,4,8) if pow(t,i,l)==1),0)
def lifts(l):
    A0=nthroot_mod(-16,16,l,all_roots=True)
    return [[int(r),int(((r**16+16)//l)*r*pow(256,-1,l)%l)] for r in A0]
def check_events(r,fac):
    W=factors_of(r)
    ck(prod(W)==r**32-256 and all(gcd(u,t)==1 for i,t in enumerate(W) for u in W[:i]),'split')
    verifyfac(W,fac)
    tall=[];loss=[1,1,1]
    for i,row in enumerate(fac):
        for l,e,w in row:
            ck(isprime(l) and (not i or e<=3 or l<=r),'prime or cap')
            m=isorder(r,l);ck(m==(8,1,2,4,4)[i],'branch')
            th=pow(l,e+1)
            q=(pow(r,4*(l-1),th)-pow(2,l-1,th))%th
            ck(q%l**e==0 and q>0 and ((4*fquot(r,l)-fquot(2,l))%l==0)==(e>=2),'order')
            if l>r and e>=2:tall.append([l,m,e,q//l**e])
            if not i:loss[0]*=l**((7*e-8+gcd(8,e))//8)
            else:loss[(i+1)//2]*=l**(e//2)
    return tall,loss
def examples():
    table={}
    for r in (67121,43,47,305,107):
        f=factors(factors_of(r))
        e,h=check_events(r,f)
        table[str(r)]=[f,e,h]
    return table
def run():
    ctx.prec=320
    z=scan(); short=z['roots']
    ck(z['counts']==[720006,360211,len(short)],'census')
    ck(short==[[17,14],[1873,1770],[463297,67121]],'short')
    z['table']=examples()
    l,r=short[-1];c=r**16+16
    ck(isprime(r) and isprime(l) and r%2 and l%16==1,'prime start')
    z['digits']=[lifts(a) for a,b in short]
    for (p,t),s in zip(short,z['digits']):
        ck(len(s)==16 and [t]==[x for x,y in s if y==0] and all(((x+y*p)**16+16)%(p*p)==0 for x,y in s),'digits')
    z['witness']=[r,l,fquot(r,l),fquot(2,l),c//l**2%l,(r**4*pow(2,-1,l*l))%(l*l),2*r*(r**32-256)//l]
    ck(z['table'][str(r)][2]==[l,1,1] and l**128>c**9 and l**8>r**9 and z['witness'][-1]<r**32,'price')
    z['exponent']=scales(A(l).log()/A(c).log())
    census=[0]*5
    for p in primerange(3,2000):
        bins={}
        for t in range(1,p,2):
            m=isorder(t,p)
            if not m:continue
            k=next(i for i in range(1,33) if (t**32-256)%p**(i+1))
            ck((t**32-256)%p**k==0 and ((4*fquot(t,p)-fquot(2,p))%p==0)==(k>=2),'direct')
            census[m.bit_length()]+=1
            if k>1:
                tag=t**4*pow(2,-1,p*p)%(p*p)
                ck(tag not in bins,'parity uniqueness')
                bins[tag]=t;census[0]+=1
        if p<1000:
            ck([t for t in range(1,p) if (t**16+16)%p**2==0]==[b for a,b in short if a==p],'brute')
    z['tiny']=census
    return z

if __name__=='__main__':
    v=run();(HERE/'mobile_r7.json').write_text(json.dumps(v,separators=(',',':'))+'\n')
    print(v)
