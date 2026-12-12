"""Round 7. In a writable scratch copy of the lab run
python3 -B -O -u scripts/verify_r7.py --selftest. Rebuilds the native censuses.
The frozen round-four generator is invoked only if its prime file is absent.
"""
import argparse,json
from copy import deepcopy
from fractions import Fraction as F
from math import comb,prod
from pathlib import Path
from hashlib import sha256
from sympy import primerange,isprime
import rank_r7 as rank
import brox_r7 as brox
import spectral_r7 as spec
import mobile_r7 as mob
import window_r7 as window
from verify_r3 import ck

HERE=Path(__file__).resolve().parent.parent
def read(name):
    return json.loads((HERE/(name+'_r7.json')).read_text())
def rankcheck(v):
    ck(v['components']==[241000,2000,40] and rank.analyze(v['samples'])==(v['cut'],v['slack']),'envelope')
    ck(v['new'][1][1]<v['old'][1][0]<333*10**24//400,'threshold')
    for lo,hi in [*v['new'],*v['old'],*v['charge']]:ck(hi==lo+1,'rounding')
    ck(v['charge'][0][1]<5*10**23<v['charge'][1][0],'inversion')
    for j,(a,b) in enumerate((v['new'],v['old'])):
        ck(10*b[0]<=9*10**24-a[1]<10*b[1],'complement')
    for e,t in enumerate(v['cut'],30):
        ck(t**50000<1<<(e*33851)<(t+1)**50000,'power comparison')
    ck(v['slack']==[-48524,1371235] and all(F(z)>0 for z in v['margins']),'slack')
def signcheck(v):
    D=v['scale']
    ck(D==10**18 and [(p,j) for p in primerange(3,202) for j in range(2)]==[tuple(t[:2]) for t in v['rows']],'domain')
    for p,j,fs,Z,Y,h,delta,curv,rem,cost in v['rows']:
        C,f,g,d,_,a,b,_,_=brox.inputs(p,j)
        ck(brox.verifyfac([C,f,g,d,a+2*b,a-4*b],fs)==Z,'factor repeats')
        t=prod(Z[:2]);u=prod(Z[:4]);r,s=Z[4:]
        ck(h==r*Y[2][1]-2*s*Y[1][1] and cost==t**3*u*min(r,s),'cross')
        ck(Y[2][4][0]-2*Y[1][4][1]<=delta[0]<delta[1]<=Y[2][4][1]-2*Y[1][4][0],'subtraction')
        ck((delta[0]>0)==((p,j)!=(3,1)) and delta[1]-delta[0]==1,'sign')
        ck(u*r*s*delta[0]<=p*D*h+p*(r*Y[2][2][1]-2*s*Y[1][2][0]),'det lo')
        ck(u*r*s*delta[1]>=p*D*h+p*(r*Y[2][2][0]-2*s*Y[1][2][1]),'det hi')
        for z,(N,m,e,sz,w) in zip([t,u*r,u*s],Y):
            ck(-D//2<e[0]<e[1]<D//2 and sz[0]>0,'round')
            ck(z*w[0]<=p*(D*m+e[1]) and z*w[1]>=p*(D*m+e[0]),'normalization')
        for pair in [delta,curv,rem]+[i for y in Y for i in y[2:]]:ck(pair[1]==pair[0]+1,'endpoints')
    for j in (0,1):
        S=v['rows'][j::2]
        ck(sum(x[5]==0 for x in S)==[36,30][j] and sum(all(i[3][1]<D for i in x[4][1:]) for x in S)==[7,6][j],'census')
def mobcheck(v):
    l=463297;r=67121
    ck(v['roots']==[[17,14],[1873,1770],[l,r]] and v['counts']==[720006,360211,3],'short witnesses')
    for (p,a),digits in zip(v['roots'],v['digits']):
        ck(isprime(p) and len(set(x for x,y in digits))==len(digits)==16,'completeness')
        ck(all(0<x<p and 0<=y<p and ((x+p*y)**16+16)%p**2==0 for x,y in digits) and [a]==[x for x,y in digits if y==0],'digits')
    for arg,(f,tall,loss) in v['table'].items():
        ck(mob.check_events(int(arg),f)==(tall,loss),'quotient table')
    c=r**16+16
    R,L,Q,B,E,W,T=v['witness']
    ck((R,L)==(r,l) and isprime(r) and E==c//l**2%l==425597 and W==r**4*pow(2,-1,l*l)%(l*l),'lift')
    ck((4*Q-B)%l==0 and Q==mob.fquot(r,l) and B==mob.fquot(2,l),'Fermat')
    ck(T==2*r*prod(p for f in v['table'][str(r)][0] for p,e,w in f)<r**32,'radical')
    ck(l**128>c**9 and v['exponent'][0]>73363705193065265,'power')
def speccheck(v):
    D=v['scale']
    ck(v['terms']==[148932,149235] and D==10**18 and v['prime_sha']==spec.ALL,'series')
    a,b,c,d=v['poisson']
    ck(d[0]<=a[1]-F(b[0],4)-F(c[0],200) and d[1]>=a[0]-F(b[1],4)-F(c[1],200),'difference')
    ck(19096*D<1000*d[0]<1000*d[1]<19097*D and c[0]*10000>339418*D,'weight')
    ck(v['boxes'][:2]==['9','77031'] and all(F(x)>F(55,100) for x in v['boxes'][2:]),'cover')
    ck(34*55+60>1910 and F(1)+F(1)+F(1,2)>F(241,100),'count and exponential gap')
    for j,w in enumerate(v['joint']):
        ck(len(w)==16 and all(a<b for a,b in w),'series boxes')
        ck(all((a>0 if k%2==0 else b<0) for k,(a,b) in enumerate(w[:8+j])),'prefix')
        ck(w[8+j][0]<0<w[8+j][1],'unresolved')
    ck(0<v['tails'][0][1]<10**14 and 0<v['tails'][1][1]<10**12,'tail')
def windowcheck(v):
    ck(v['offsets']==[-3,65] and v['degrees']==[3,66,69],'filter')
    for (n,tests),j in zip(v['window'],(4,29,95)):
        ck(n==j and tests[0]==['2/25','2/25','0'] and tests[2]==['7/100','7/100','7/150'],'fixtures')
        l,h,t=map(F,tests[1])
        ck(window.LOW<=l==h<=window.HIGH and t>0,'double pair')
def synthetic():
    # F_a=(1-v)^-2, F_b=1-v, F_theta=(1-v)^-1, H=1-v.
    # Reconstruct from w via v=-2w/(1-w), including a genuine pole.
    n=50
    def product(x,y):
        return [sum(x[k]*y[i-k] for k in range(i+1)) for i in range(n+1)]
    def recover(b):
        return [b[0]]+[F(sum((-1)**k*comb(i-1,k-1)*b[k] for k in range(1,i+1)),2**i) for i in range(1,n+1)]
    w=[1]+[2*(-1)**i for i in range(1,n+1)]
    a=recover(product(w,w));b=recover([1]+[2]*n);t=recover(w)
    ck(a==list(range(1,n+2)) and t==[1]*(n+1) and b==[1,-1]+[0]*(n-1),'signed recovery')
    ck(product(b,product(a,b))==[1]+[0]*n and product(b,product(t,t))==t,'compensation')
class Mismatch(ValueError):pass
def verify_record(fn,v,fresh):
    fn(v)
    if v!=fresh:raise Mismatch('disagrees with regenerated values')
def controls(name,fn,expected,paths):
    local=0
    for path in paths:
        key=(name,tuple(path))
        ck(key not in labels,'duplicate')
        m=deepcopy(expected);obj=m
        for i in path[:-1]:obj=obj[i]
        x=obj[path[-1]]
        obj[path[-1]]=x+1 if type(x)==int else str(F(x)+1) if '/' in x or x.isdigit() else '0'+x
        ck(m!=expected,'vacuous mutation')
        try:verify_record(fn,m,expected)
        except Mismatch:pass
        except ValueError:local+=1
        else:raise ValueError('survived '+str(key))
        labels.add(key)
    print(name,'distinct rejected',len(paths),'by direct invariants',local,'by full regeneration',len(paths)-local)
labels=set()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--selftest',action='store_true');a=parser.parse_args()
    synthetic()
    tests=[
        ('rank',rank,rankcheck,[[k,i,j] for k in ('new','old','charge') for i in range(2) for j in range(2)]+
         [['samples',i,k] for i in range(8) for k in (2,3)]+[['components',i] for i in range(3)]+[['cut',i] for i in range(3)]),
        ('spectral',spec,speccheck,[['poisson',i,j] for i in range(4) for j in range(2)]+
         [['joint',i,j,j%2] for i in range(2) for j in range(16)]+[['boxes',i] for i in range(4)]+[['terms',0],['tails',0,0],['prime_sha']]),
        ('window',window,windowcheck,[['window',i,1,j,k] for i in range(3) for j in range(3) for k in range(3)]+
         [['offsets',0],['offsets',1]]+[['degrees',j] for j in range(3)]),
        ('brox',brox,signcheck,[['rows',i,k] for i in (0,1,10,11,18,19,88,89) for k in (5,9)]+
         [['rows',i,4,k,1] for i in (0,1,10,11,14,15,88,89) for k in range(3)]+
         [['rows',i,6,0] for i in (0,1,10,11,14,15,88,89)]+[['rows',i,3,4] for i in (15,16,70,71)]),
        ('mobile',mob,mobcheck,[['digits',2,i,1] for i in range(16)]+[['witness',i] for i in range(7)]+
         [['counts',i] for i in range(3)]+[['table','67121',2,i] for i in range(3)]+[['roots',i,1] for i in range(3)]+[['tiny',i] for i in range(5)])]
    for name,mod,fn,paths in tests:
        print('regenerating',name)
        fresh=mod.run()
        file=HERE/(name+'_r7.json');v=read(name)
        verify_record(fn,v,fresh)
        print(name,sha256(file.read_bytes()).hexdigest())
        if name=='rank':print('endpoint e24',v['new'],'actual fiber slack',v['slack'])
        if name=='spectral':print('Poisson e18',v['poisson'],'terms',v['terms'],'fixed block',33)
        if name=='window':print('minimax product offsets',v['offsets'],'test starts',[w[0] for w in v['window']])
        if name=='brox':print('rows',len(v['rows']),'vanishing determinant by orientation',[sum(t[5]==0 for t in v['rows'][j::2]) for j in (0,1)])
        if name=='mobile':print('lifts',v['counts'],v['roots'],'charge e18',v['exponent'])
        if a.selftest:controls(name,fn,fresh,paths)
    if a.selftest:
        ck(len(labels)==202,'coverage')
        print('rejected',len(labels),'of',len(labels),'distinct negative controls')
    print('PASS Round 7 finite checks. Gate C 0/6.')
if __name__=='__main__':main()
