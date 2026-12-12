"""Round 6 exact replay. Run with -B -O --selftest. Optional --rebuild repeats
the modular-symbol, raw sign and native moment stages even with sealed caches.
No dependence on assertion statements. See the report for scope and proof inputs.
"""
from copy import deepcopy
from fractions import Fraction as F
from math import prod,comb,gcd,isqrt
import argparse
from verify_r3 import ROOT,ck,gp,sha,load,FAILS,reject
import marks_r6 as marks
import grid_r6 as grid
import facts_r6 as facts
import cusp_r6 as cusp

def same(a,b):ck(a==b,'regeneration')
def change(r,path):
    m=deepcopy(r);a=m
    for k in path[:-1]:a=a[k]
    v=a[path[-1]]
    a[path[-1]]=v+1 if type(v)==int else ('0' if v[0]!='0' else '1')+v[1:]
    return m

def inputs():
    for path,digest in [
        ('scripts/ray_r4.py','58b9a9bef2735b184f57b632f59c9b89a5ea02e59ec60e2417b5bbcdb814ea88'),
        ('pencils_r5.json','147cd926651b6b76a23ffe68291c7521909bcd94d8dfe264a20a67c90c893f2f'),
        ('cubic_r5.json','108f418695c5324943eb5f852ade3209527c9b2f2af93c97fbf6bab671f4b4fd'),
        ('scripts/contacts_r5.py','c86a0fbdc774f8c2974c8c1e7f91fc01a27d2a286c689892fdb24ba7b45fb76d')]:
        ck(sha(path)==digest,'input seal')
    names=gp('id(U,V)={my(s=if(U%4==3,1,-1));return(ellidentify(ellinit([1,(s*(V-U)-1)/4,0,-U*V/16,0]))[1][1]);}\nprint([id(1,4*81*80),id(79^2,320)])\n')
    same(names,['4830bi3','2370i3'])

def signcheck(nm,a):
    n,d,q,T,B,m,l,H,s=a['shape'];piv,delta,seq,axis=a['pivot'];h,w=axis
    ck(n==marks.level(nm) and d==len(piv) and T==2**len(a['sign']) and all(abs(t)==1 for t in a['sign']),'sign')
    ck(l==len(dict(a['row']))==len(a['row']) and all(abs(x)==1 and i>=1 for i,x in a['row']) and H==max(dict(a['row'])),'row')
    ck(T*m<=s==isqrt(isqrt(n**5-1))+1 and H<=isqrt(n**3-1)+1,'range')
    ck(all(0<i<=B for i in piv) and delta==prod(z for j,z in seq) and delta%h==0,'index')
    t,u=[F(*v[0]) for v in a['lp']];ck(w>=t*h>h and 0<u<=1,'prices')
    for price,(c,L),k in [(a['lp'][0][0],a['lp'][0][1],B),(a['lp'][1][0],a['lp'][1][1],m)]:
        ck(len(c)==k and [i+1 for i,x in enumerate(c) if x==0]==L and len(L)==d-1,'face')
        ck(gcd(*price)==1 and all(abs(x)<=1 for x in c),'primitive')

def modular(r,rebuild):
    for n in [110,330,690]:
        path=marks.C/('piv%d.json'%n)
        w=marks.small(n) if rebuild or not path.exists() else load(path)
        same(w,r['pivots'][str(n)]);ck(w[0]==list(range(1,len(w[0])+1)) and w[1]==prod(i for j,i in w[2]),'Wronskian')
        print('Wronskian',n,len(w[0]),w[1],w[2])
    for nm in [*marks.fl.CA,*marks.NEW]:
        a=r['marks'][nm];signcheck(nm,a)
        same(marks.one(nm,a,rebuild),a)
        if nm in marks.NEW:
            path=marks.C/(nm+'op.json')
            v=marks.operator(nm,a) if rebuild or not path.exists() else load(path)
            same(v,r['cups'][nm])
            n,d,q,T,B=a['shape'][:5]
            ck(v[0:3]==[T*q,B,d] and v[-1]==sum(1<<i for i,t in enumerate(a['sign']) if t<0),'cup')
            print('cup',nm,v)
    # Confirm the only skipped early column on the sign prefixes.
    z,_=marks.raw('2730k')
    same(gp('X='+marks.mat(list(zip(*z[5]))[:18])+';print(matrank(X))\n'),17)

def gridcheck(r):
    ck(r['scale']==10**15 and len(r['starts'])==20,'grid')
    for row in [v for p,j,T in r['starts'] for v in T]+list(r['gaps'].values()):
        L,R,N,u,a,j,D,de,e,ds=row
        ck(j*(L+R)==D*(u+4*N*a) and j%grid.dn(L)==0 and (D-j)%grid.dn(R)==0,'nearest')
        ck(0<de[0]<de[1]<=r['scale']//2 and min(e[0],ds[0])>0,'area')
    ck([sum(z[k][8][1]<10**15 for p,j,z in r['starts']) for k in range(3)]==[4,7,8],'negative sizes')
    print('grid',len(r['starts'])*3,len(r['gaps']),[v[:4] for v in r['polys']])

def arithmetic(v):
    c=v['constants'];m,d,b,k=c['degree']
    ck(k==8*m and b+897==d and F(*c['lower'])*16*d==b+F(*c['paid']),'paid')
    ck(F(*c['lower'])-F(11434759,183070848)==F(*c['improvement'])>0,'exponent')
    for l,t,der,r,w in v['large']:
        ck(0<der<l and t<l**9 and 0<w<l and (r**16+16-16*l**8*w)%l**9==0,'actual contact')
    for x in range(1,4097):
        f=x**16+16
        if x%2:
            for p in (17,97,113,193,241,257):
                if f%p==0:ck(p%16==1 and pow(x,15,p)!=0,'split')
    # Exhaust small valuation vectors in the intermediate square-divisor step.
    for u in range(1,7):
        for v0 in range(1,8):
            for w in range(1,6):
                K=2**u*3**v0*5**w;R=K//30;D=2**(u//2)*3**(v0//2)*5**(w//2)
                ck(D*D>=R,'square root')
                if R>=100:
                    a=1
                    for p in (2,3,5):
                        while D%(a*p)==0 and a<10:a*=p
                    ck(10<=a<=50,'intermediate')
    for z in (F(1,100),F(1,5)):ck(4*z<=1-z and z<1-2*z,'Pell slice')
    ck((F(64964,60164))**14*F(22500,60164)>1,'quartet')
    print('facts',c,'large roots',v['large'],'tensor',v['tensor'])

def raycheck(r):
    ck(r['ledger'][0]==cusp.X and r['ledger'][1]>50_000_000 and r['order']==24 and len(r['major_e40'])==25,'ledger')
    ck(all(0<a<=b for a,b in r['major_e40']) and r['scale']==10**18,'major')
    for i,row in enumerate(r['series']):
        ck(set(row)==set(map(str,cusp.FILTERS)) and all(len(t)==25 and all(a<b for a,b in t) for t in row.values()),'filter')
        ck(all(a>0 or b<0 for a,b in row['0'][:12]),'sign')
        # A filtered result must intersect the independently widened raw boxes.
        for name,w in row.items():
            h=int(name)
            for j,(a,b) in enumerate(w):
                c=[(-2)**l*comb(h,l) for l in range(min(h,j)+1)]
                lo=sum(t*row['0'][j-l][int(t<0)] for l,t in enumerate(c))
                hi=sum(t*row['0'][j-l][int(t>=0)] for l,t in enumerate(c))
                ck(b>=lo and a<=hi,'interval convolution')
    for i,row in enumerate(r["series"]):
        z=row["4"]
        ck(all(a>0 or b<0 for a,b in z[:18]) and all(a>0 or b<0 for a,b in row["6"][:20]),"filtered signs")
        for n in (11,12):
            x,y,t=z[n:n+3];pr=[a*b for a in x for b in t]
            lo=min(pr)-max(a*a for a in y);hi=max(pr)-(0 if y[0]<=0<=y[1] else min(a*a for a in y))
            ck(lo>0 if i==2 else hi<0,"minor sign")
            print("minor e36",i,n,lo,hi)
    print('u11',[z['0'][11] for z in r['series']])

def mutate(a,g,v,r):
    def flip(t,base,fields):
        for path in fields:
            reject(t+' '+str(path),same,change(base,path),base)
    for nm,row in a['marks'].items():
        for path in [['sign',0],['shape',6],['row',0,1],['pivot',1],['lp',1,1,1,0]]:
            bad=change(row,path)
            if path[0]=='lp':bad['lp'][1][1][1][0]=0
            reject(nm+str(path),signcheck,nm,bad)
        flip(nm,row,[['lp',0,0,0],['lp',1,0,1],['sha'],['pivot',3,1]])
    for nm,row in a['cups'].items():flip(nm,row,[[0],[3],[4]])
    for k in range(3):
        for j in (0,1):
            for i in (3,4,5):
                reject(f'grid {j} {k} {i}',gridcheck,change(g,['starts',j,2,k,i]))
    flip('pair',g,[['gaps',n,k,0] for n in g['gaps'] for k in (7,8)])
    for path in [['constants','degree',0],['constants','paid',0],['constants','lower',0],['constants','improvement',0],['large',0,3],['large',1,4]]:
        reject('charge '+str(path),arithmetic,change(v,path))
    flip('polynomials',v,[['hermite',1,4],['hermite',3,3],['relation',1,5],['relation',2],['relation',3,0,2],['tensor',3],['tensor',4],['constants','beta',0],['constants','I_e18',1]])
    flip('analytic',r,[['ledger',i] for i in range(5)]+[['major_e40',j,1] for j in (0,8,24)]+[['series',i,str(h),11+h,0] for i in range(3) for h in cusp.FILTERS])
    for j in range(3):
        bad=deepcopy(r);bad['series'][j]['0'][11]=[-1,1]
        reject('unresolved '+str(j),raycheck,bad)
    ck(len(set(FAILS))==len(FAILS)>=60,'distinct mutations')
    print('rejected',len(FAILS),'of',len(set(FAILS)),'distinct negative controls')

def main():
    p=argparse.ArgumentParser();p.add_argument('--selftest',action='store_true');p.add_argument('--rebuild',action='store_true');opt=p.parse_args()
    inputs()
    a,g,v,r=[load(k+'_r6.json') for k in ('marks','grid','facts','cusp')]
    modular(a,opt.rebuild)
    G=grid.run();same(G,g);gridcheck(G)
    V=facts.run();same(V,v);arithmetic(V)
    ck(sha("cusp_r6.json")=="2cdd1d4007e68c595896ab52b33d439da428149fb6ccf9c3ef4db1dcaedfb530","jet seal")
    R=cusp.run(r['ledger'],opt.rebuild);same(R,r);raycheck(R)
    if opt.selftest:mutate(a,G,V,R)
    print('PASS Round 6 finite scope. Gate C 0/6.')
if __name__=='__main__':main()
