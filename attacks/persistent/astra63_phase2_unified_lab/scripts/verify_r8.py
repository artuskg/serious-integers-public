"""Round 8 replay. Use a writable scratch copy with the earlier lab scripts and
the authenticated prime chart. Run python3 -B -O -u scripts/verify_r8.py --selftest.
The optional --fresh-segments repeats every segment instead of using its source-keyed file.
"""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from math import prod,gcd,comb
from pathlib import Path
import json
import sympy as sp
import products_r8 as pr
import rank_r8 as rk
import strips_r8 as st
import split_r8 as spl
import segments_r8 as sg
import density_r8 as de
from verify_r3 import ck

ROOT=Path(__file__).resolve().parents[1]
OLD=json.loads(st.INPUT.read_text())['rows']
def segments(v):
    rows=v['segments']
    ck(v['source']==sha256(sg.SRC.read_bytes()).hexdigest() and len(rows)==42,'source or count')
    ck(all(a==j*10**8 and b-a==10**8 and 0<d<c<(b-a)//16 and
           (h,i)==((3,1) if not j else (0,0)) for j,(a,b,c,d,h,i) in enumerate(rows)),'parts')
    ck(v['totals']==[sum(r[i] for r in rows) for i in range(2,6)]==[24873591,12435525,3,1],'totals')
    ck(rows[0][2:]==[720006,360211,3,1] and v['lifts']==[[17,14],[1873,1770],[463297,67121]],'overlap')
    for p,r in v['lifts']:
        ck(sp.isprime(p) and 0<r<p and (pow(r,16,p*p)+16)%(p*p)==0,'square')
        ck((4*((pow(r,p-1,p*p)-1)//p)-(pow(2,p-1,p*p)-1)//p)%p==0,'Fermat')
        ck(pow(r**4*pow(2,-1,p),4,p)==p-1,'branch')
def strips(v):
    ck(v['degrees']==[[64,64],[64,64],[32,32]] and v['scale']==10**18 and
       v['input_sha']==sha256(st.INPUT.read_bytes()).hexdigest(),'inputs')
    ck(len(v['rows'])==90 and v['depth']==1 and v['codes']==[[36,0,8,1],[30,1,14,0]],'census')
    hist=[[0]*4 for i in range(2)]
    for row,old in zip(v['rows'],OLD):
        p,j,J8,J,r,s,n,q,t,k,h,rec,ball=row
        Z=old[3]
        ck(row[:6]==old[:2]+[prod(Z[:2]),prod(Z[:4]),*Z[4:]],'marked repeats')
        ck(gcd(r,2*s)==gcd(p,J*r*s)==1 and 2*n*r-r<=2*q[0]<2*n*r+r,'primitive phase')
        for mark,o in zip((q,t),old[4][1:]):
            ck(mark[0]==o[1] and -5*10**17<mark[2]<=o[2][0]<o[2][1]<=mark[3]<5*10**17,'enclosure')
        ck([q[1],t[1]]==[int(j==1 and p==3),int(j==1 and p<=7)],'series')
        ck(h==r*t[0]-2*s*q[0]==old[5] and k==int(q[0]!=n*r)+2*int(t[0]!=2*n*s)
           and (k==0)==(h==0),'strips')
        hist[j][k]+=1
        B=2*p*q[0]+3*J*r;C=p*t[0]+3*J*s
        if B*C:
            y=F(J*r,2**j*B)-F(J*s,2**j*C)
            ck(rec==[B,C,y.numerator,y.denominator] and F(J*p*h,2**j*B*C)==y,'reduced')
            if p>3:ck(y.numerator%p==0 and y.denominator%p and h%gcd(B,C)==0,'moving prime')
        else:ck(not rec and (p,j)==(3,0),'singular')
        ck(ball[0]<ball[1],'log interval')
    ck(hist==v['codes'],'histogram')
def products(v):
    ck(v['cut']==2000000 and v['scale']==10**18 and v['prime_sha']==pr.ALL,'germ')
    a,b,c=map(F,v['charges'])
    ck(min(a,b)>F(55,100) and c>F(6,10) and 34*min(a,b)+c>F(191,10),'locations')
    ck(len(v['orders'])==88,'orders')
    for g,h,k,q,u,w,e,sign,y,z in v['orders']:
        ck(g in (1,3,5) and min(u,w,q)>=0 and u+w+1==q+2*g and
           (h,k)==(u-g,w-g) and u%2==w%2==0,'cone')
        ck(e==10-2*min(g,u,w) and sign==(1 if h*k>0 else -1),'degree')
        for n,t in ((100,y),(500,z)):
            def term(i):return comb(n+10-i,n) if i<=10 else 0
            ck(t==5*term(2*g)-term(2*u)-4*term(2*w)+4*term(u+w) and t*sign>0,'test polynomial')
    for (n,f),nn in zip(v['fits'],(9,34,91)):
        ck(n==nn and len(f)==4,'fixtures')
        for i,(a,b) in enumerate(f):
            ck(F(a[-1])==0 and (F(b[-1])>0)==(i>0) and
               all(F(7,100)<=F(r[0])<=F(r[1])<=F(9,100) for r in (a,b)),'joint fit')
        ck(f[1][1][-1]=='7/750' and f[3][0][:2]==['2/25','2/25'],'contact')
    signs=['+-+-+----??????????','+++++++?-??????????','++++++++++++???????','+'*19]
    for k,sig in zip(('pair','difference','entire','centre'),signs):
        row=v['jets'][k]
        ck(all(l<h for l,h in row) and ''.join('+' if l>0 else '-' if h<0 else '?' for l,h in row)==sig,'signs')
def ranks(v):
    w=v['rank']
    ck(w['generator']==2 and w['primes']==list(sp.primerange(2,83)) and
       [pow(2,t,83) for t in w['logs']]==w['primes'],'prime rows')
    ck(w['hist']==[len(w['logs'])//2]*2==[11,11] and sum(t%2 for t in w['logs'])==11,'fibres')
    ck(w['support']==[[i,i//11] for i in range(22)] and w['ranks']==[22,22] and
       w['masks']==[40,40,41],'rank')
    for (l,a,g,b,n,f),ell,t in zip(v['local'],(3,13,17,23),(-1,1,0,0)):
        ck((l,a)==(ell,t) and sp.n_order(g,l)==l-1 and b[:2]==[1,a]
           and all(x+y==a*z for x,z,y in zip(b,b[1:],b[2:])),'Euler')
        ck(len(b)==9 and n==82*4*9 and f==82*4*sum(x!=0 for x in b[:-2]),'counts')
    for c,a,b in v['cut']:
        ck(a[1]==a[0]+1 and b[1]==b[0]+1 and 10*b[0]<=9*10**24-a[1]<10*b[1],'endpoint')
    ck(all(F(s)>0 for s in v['margins']) and
       v['cut'][1][2][1]<8321*10**20<v['cut'][0][2][0],'slack')
def density(v):
    ck(v['discriminant']==2**124 and v['spacing']==[4,4,8,2**20] and v['signs']==[1,7],'field')
    ck(v['split']==[int(p) for p in sp.primerange(17,25000)
                    if p%16==1 and pow(-16,(p-1)//16,p)==1] and len(v['split'])==165,'split')
    for (r,s,y,R,h),t in zip(v['cofactors'],range(3,102,2)):
        ck(t==r and s*y*y==r**16+16 and s%16==1 and s>=17 and y%8 in (1,7),'Pell')
        ck(0<h<=R and y<=R and (r**16+16)%(R*h)==0 and (y==1)==(R==1),'extraction')
    for row in v['regimes']:
        a,b,c,u,w=map(F,row)
        ck(0<a and b==c==1-a and b>=2*a and u+a==F(9,8) and w+4*a==F(69,16),'sieve')
    r,p,s=v['witness']
    ck((r,p)==(67121,463297) and s*p*p==r**16+16 and p**128>(s*p*p)**9,'witness')
def split(v):
    ck(len(v['split'])==8 and [q for q,w in v['split']]==[1381,1489,1571,1709,2837,4483,6521,6607]
       and all(w==4*q for q,w in v['split']),'fourth power sign')
    for n,t,s in v['cycl']:
        ck(t==sp.totient(n)//2 and 0<s<n*t,'inertia count')
    for i,(lo,hi) in enumerate(v['thresholds']):
        a=rk.endpoints()[0][i][1]
        ck(hi==lo+1 and 6*lo<=5*10**24-a[1]<=5*10**24-a[0]<=6*hi,'sixth')
    ck(v['margins']==['1/100000','1/200000','1241/40000','1/400000'],'edges')
    ck(len(v['cone'])==91 and all(0<k<=min(g,b) and u==g-k and w==g+b and w>=2*k
       and h==b-k and j==-2*k for k,g,b,u,w,h,j in v['cone']),'B type')
def mutations():
    return {
    'split':[['split',i,1] for i in range(8)]+[['margins',i] for i in range(4)]+
        [['thresholds',i,j] for i in range(2) for j in (0,1)]+[['cycl',i,1] for i in range(0,38,3)]+
        [['cone',i,j] for i in range(0,91,5) for j in (4,5,6)],
    'segments':[['segments',i,j] for i in range(42) for j in (2,3)]+[['lifts',i,j] for i in range(3) for j in (0,1)]+[['source']],
    'strips':[['rows',i,j] for i in range(90) for j in (9,10)]+
        [['rows',i,j,t] for i in (0,1,3,5,15,72,89) for j in (7,8) for t in (0,1)]+
        [['rows',i,11,j] for i in (1,3,15,88) for j in (0,2,3)],
    'products':[['orders',i,j] for i in range(0,88,4) for j in (3,6,7)]+
        [['fits',i,1,j,1,2] for i in range(3) for j in range(4)]+
        [['jets',k,i,i%2] for k in ('difference','pair','entire','centre') for i in range(0,19,2)]+
        [['charges',i] for i in range(3)],
    'rank':[['rank','logs',i] for i in range(22)]+[['rank','ranks',i] for i in range(2)]+
        [['rank','masks',i] for i in range(3)]+[['local',i,3,j] for i in range(4) for j in (0,1,3,6)]+
        [['cut',i,j,k] for i in (0,1) for j in (1,2) for k in (0,1)],
    'density':[['split',i] for i in range(0,165,11)]+[['cofactors',i,j] for i in (0,20,46,49) for j in (1,2)]+
        [['regimes',i,j] for i in range(3) for j in (0,3,4)]+[['witness',j] for j in range(3)]}
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--selftest',action='store_true')
    parser.add_argument('--fresh-segments',action='store_true')
    args=parser.parse_args()
    seen=set();nr=na=0
    for name,check,run in (('segments',segments,lambda:sg.generate(args.fresh_segments)),
                           ('strips',strips,st.run),('rank',ranks,rk.run),
                           ('products',products,pr.run),('density',density,de.run),('split',split,spl.run)):
        path=ROOT/(name+'_r8.json')
        row=json.loads(path.read_text());check(row)
        new=run()
        ck(row==new,'regeneration '+name)
        print(name,'regenerated',sha256(path.read_bytes()).hexdigest())
        if not args.selftest:continue
        paths=mutations()[name];direct=0
        for edit in paths:
            key=(name,*edit);ck(key not in seen,'duplicate');seen.add(key)
            obj=deepcopy(row);t=obj
            for i in edit[:-1]:t=t[i]
            k=edit[-1];value=t[k]
            t[k]=value+1 if type(value)==int else 'x'+value if k=='source' else str(F(value)+1)
            ck(obj!=row,'no change')
            try:check(obj)
            except ValueError:direct+=1
            else:ck(obj!=new,'survived regeneration')
        print(name,'rejected',len(paths),'direct',direct,'regeneration',len(paths)-direct)
        nr+=len(paths);na+=direct
    print('PASS',nr,'distinct mutations rejected,',na,'direct,',nr-na,'by regeneration')
    print('No analytic, modular or asymptotic inference follows from mutation counts.')
if __name__=='__main__':main()
