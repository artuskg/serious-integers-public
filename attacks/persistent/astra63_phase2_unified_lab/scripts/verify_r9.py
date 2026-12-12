#!/usr/bin/env python3
"""Replay from a writable lab copy with the earlier scripts and certified prime ledger.
Use python3 -B -O -u scripts/verify_r9.py --selftest. All tests use explicit failures.
"""
import json,argparse
from pathlib import Path
from copy import deepcopy
from fractions import Fraction as F
from math import gcd
from hashlib import sha256
import sympy as S
from verify_r3 import ck,load
import centre_r9 as ce
import arithmetic_r9 as ar
import frame_r9 as fr
import packet_r9 as pk
ROOT=Path(__file__).resolve().parents[1]
def centre(t):
    ck(t['cut']==t['stamp'][0]==1206000000 and t['stamp'][1]==60741361 and
       t['powers']==4011 and t['scale']==10**18,'cut')
    ck(t['stamp'][2]=='97afcc3e052fe2738a5c4e873f5383e07998c941ff53a2045eb0e7e3fe2b9ce3'
       and t['stamp'][-2]==sha256((ROOT/'scripts/gcells_r9.cc').read_bytes()).hexdigest()
       and t['stamp'][-1]=='4a7a3737e36ed1efa60c8495181ee4c7a3c9f71af0d611a319dff2860177df52','seals')
    ck(0<t['err55'][0]<t['err55'][1]<3*10**15,'bin error')
    for k,l in [('common',32),('alternative',30),('centre',32),('anti',12)]:
        v=t[k]
        ck(len(v)==49 and all(x<y for x,y in v),'intervals')
        ck(ce.signs(v)==('+'*l if k!='anti' else '+'*7+'-'*5)+'?'*(49-l),'horizon')
    ck(189*10**24<t['centre'][31][0] and t['centre'][31][1]<3775*10**24,'order 31')
    ck(all(x in (a,b) for x,a,b in zip(t['centre'],t['common'],t['alternative'])),'envelope')
def frame(t):
    ck(t['seal']=='4876983cebd8ef7c0f37e90d0c27e20e0860c05d656adf0342cb1a2041b40e73'
       and t['meta']==[42,66,2112,141151,19734,142641] and t['signs']==[1,-1,1,1,1],'word')
    ck(t['indices']==[a for a,_,_ in load('selectors_r3.json')['2730k']['row']],'indices')
    ck(fr.ratio(t['terms'],t['walsh'])==32,'single scalar')
    r=t['result']
    ck(r['smith']==[[1,10],[32,320],[1,13440],[32,430080]],'Smith')
    ck(fr.calc(t)==r,'image')
    ck(4*r['eta'][0]>r['eta'][1] and r['inverse'][0]>21*10**12,'inverse')
def arithmetic(t):
    ck(len(t['fields'])==11 and len(t['swaps'])==6,'count')
    for i,(c,n,hist) in enumerate(t['fields']):
        x=S.Symbol('x')
        v=S.Poly(sum(v*x**(4*k) for k,v in enumerate(c[::-1])),x)
        ck(v.is_irreducible and n==int(v.count_roots(-S.oo,S.oo)) and n==([2,2,4,4,4]*2+[0])[i],'field')
        ck(all(a in (2,4) and 0<=b<=4 and a*b<=v.degree() and
               (i<10 or a*b in (0,16)) and k>0
               for m,k in hist.items() for a,b in [json.loads(m)]),'roots')
    used=set()
    for p,j,l,b,w,u,n,r in t['swaps']:
        ck(l not in used and S.isprime(p) and j in (0,1) and l**64>p**69 and
           ar.FF(b,j)%l**2==0 and u==ar.FF(b,j)//l**2%l!=0 and w*w%l**3==l**3-1,'exact depth')
        ck(n==16 and r==64 and ar.swap(p,j,l)==[p,j,l,b,w,u,n,r],'orbit')
        used.add(l)
    ck(t['prices']==ar.cutoffs(),'entropy')
def packet(t):
    ck(t['alias'][:4]==[8300,41,200,8200] and t['alias'][4][0]>270*10**9,'alias')
    for i,(j,N,ns,sg,h,c) in enumerate(t['kernels']):
        ck(j==10+2*i and N==41959**(j//2-2)*83**(j//2) and h==[-125,-141][i] and sg==1,'conductor')
        ck(len(ns)==len(c)==6 and all(y==((N*(8+k)//7)//83)*83+1 for k,y in enumerate(ns)),'cells')
        ck(all(x*y<0 for x,y in zip(c,c[1:])),'signed coefficients')
    ck([a[1] for a in t['mellin']]==[6,12,6,12] and all(0<d<m==1000003 for b,r,m,d in t['mellin']),'rank')
    u=t['norm'];a=u['depth']
    ck(len(a)==41 and a==[int(i%5!=0)*(1+i%3) for i in range(41)] and
       u['rank']==[sum(k>0 for k in a),sum(a)]==[32,63],'support')
    ck(all(g==k+j%2 and b==k+int(j%4==0) and g+b==v>=2*k
           for j,(k,g,b,v) in enumerate(zip(a,u['g'],u['partner'],u['companion'],strict=True))),'pole')
    for m,v,z in u['powers']:ck(v==m%2 and z==(-1)**(m//2),'collapse')
    for l,h,z,e,s,r,i in u['helpers']:
        ck(l in [17,23] and z==1 and h==int(S.discrete_log(83,l,2))%41 and e>0 and s>0,'unit')
    for j,n,k,v,d in t['mesh']:
        ck(j in (10,12) and n==3*j and 4*n<=F(k)<4*n+1 and gcd(v,d)==1 and 1<=F(v,d)<=3**(4*n+1),'mesh')
    for row in t['prices']:
        beta,a,H,G,V,g,v=map(F,row)
        ck(H==1+a-max(F(1,2)+3*(1-beta),6*(1-beta)) and H>0 and
           2*g==G==10*(1-beta)-1-a and 2*v==V==12*(1-beta)-1-a and V>=G>=0,'budget')
def paths(name):
    if name=='centre':
        return [('cut',),('powers',),('scale',)]+[('stamp',k) for k in range(7)]+[
            (key,i,j) for key in ['centre','alternative','common','anti'] for i in [0,6,7,11,12,18,19,29,30,31,32,48] for j in [0,1]]
    if name=='frame':
        return [('terms',i,i%2) for i in range(66)]+[('walsh',i,1-i%2) for i in range(66)]+[
            ('indices',i) for i in range(5)]+[('result',k,j) for k in ['eta','inverse','cut_upper','spread','x'] for j in range(2)]+[
            ('result','smith',i,j) for i in range(4) for j in range(2)]
    if name=='arithmetic':
        return [('fields',i,1) for i in range(11)]+[('fields',i,0,0) for i in range(11)]+[
            ('prices',i) for i in range(3)]+[('prices',3,i,k) for i in range(3) for k in [3,4,5]]+[
            ('swaps',i,k) for i in range(6) for k in [3,4,5,6,7]]
    return [('norm',k,i) for k in ['depth','companion','partner','g'] for i in range(41)]+[
        ('kernels',i,k) for i in range(2) for k in [0,1,3,4]]+[
        ('kernels',i,k,j) for i in range(2) for k in (2,5) for j in range(6)]+[
        ('norm','helpers',i,k) for i in range(2) for k in range(7)]+[
        ('norm','powers',i,1) for i in range(10)]+[('prices',i,k) for i in range(4) for k in range(7)]+[
        ('mellin',i,3) for i in range(4)]+[('mesh',i,k) for i in range(4) for k in (1,3,4)]+[
        ('alias',i) for i in range(4)]
def main():
    p=argparse.ArgumentParser();p.add_argument('--selftest',action='store_true')
    args=p.parse_args()
    seen=set();total=0
    for name,check,rebuild in [('centre',centre,ce.run),('frame',frame,fr.run),
                               ('arithmetic',arithmetic,ar.run),('packet',packet,pk.run)]:
        v=json.loads((ROOT/(name+'_r9.json')).read_text())
        check(v);new=rebuild();ck(new==v,'regeneration '+name)
        print(name,'regenerated and matched')
        if not args.selftest:continue
        count=0
        def attempt(obj):
            nonlocal count
            try:check(obj)
            except ValueError:count+=1
            else:ck(obj!=new,'undetected')
        edits=paths(name)
        for path in edits:
            ck((name,*path) not in seen,'duplicate')
            seen.add((name,*path));z=deepcopy(v);a=z
            for k in path[:-1]:a=a[k]
            j=path[-1];x=a[j]
            a[j]=x+1 if type(x)==int else ('x'+x if path[0]=='stamp' else str(F(x)+1))
            ck(z!=v,'no edit')
            attempt(z)
        if name=='frame':
            w=deepcopy(v);w['walsh'][3]=[33*x for x in w['terms'][3]]
            ck(w!=v,'nonzero block');attempt(w);seen.add(('frame','unequal scalars'))
        n=len(edits)+int(name=='frame')
        print(name,'rejected',n,'direct',count,'regeneration',n-count);total+=count
        if name=='centre':print('T',ce.signs(v['centre']),'D',ce.signs(v['anti']))
        if name=='frame':print('image',v['result']['smith'],'inverse',v['result']['inverse'])
        if name=='packet':print('polar fixture',v['norm']['rank'],'log10 determinants',[x[4] for x in v['kernels']])
    print('PASS',len(seen),'distinct mutations rejected,',total,'direct,',len(seen)-total,'by regeneration')
    print('The finite tests do not verify the asymptotic, complex analytic or arithmetic proofs.')
if __name__=='__main__':main()
