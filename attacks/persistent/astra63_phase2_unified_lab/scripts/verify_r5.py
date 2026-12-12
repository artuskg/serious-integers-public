#!/usr/bin/env python3
"""Round 5 finite replay. Python 3.12, python-flint 0.9.0, SymPy, NumPy, GP/elldata,
C++17/GMP. Use -B -O --selftest. --rebuild also clears reliance on sealed symbol
and native prime-moment intermediates. No proof of an unbounded analytic estimate.
"""
import argparse,contextlib,io
from copy import deepcopy
from math import comb,prod,gcd,factorial
from fractions import Fraction as F
from verify_r3 import ck,reject,FAILS,ROOT,sha,load
import flags_r5 as flags
import pencils_r5 as penc
import contacts_r5 as cont
import cubic_r5 as cubic
import cusp_r5 as cusp


def same(a,b):ck(a==b,'receipt')
def alter(x,path,d=1):
    a=deepcopy(x);v=a
    for t in path[:-1]:v=v[t]
    v[path[-1]]+=d;return a

def price(T):
    ck(len(T)==4,'price rows')
    for (a,b),(j,k) in zip(T,[(0,64),(1,64),(0,22),(1,22)]):
        ck(F(a,b)>0 and 1+k*F(a,a+b)==F(77-8*j,64),'sharp threshold')
    ck(3*8+64==4*22,'two prices')
    for k in range(1,2049):
        a=31*k-32+gcd(32,k);b=20*k-(20 if k%2 else 8 if k%4 else 0);g=8*(k//2)
        ck(0<=max(a,b)<=32*(k-1) and g<=8*(k-1),'slope')
    ck(1+24*F(1,192)==F(9,8) and 1+16*F(1,128)==F(9,8),'split price')

def wedge():
    # Exhaust the elementary normalized wedge bound in low dimensions;
    # the general proof uses contraction, not this enumeration.
    from itertools import combinations,product
    import sympy as s
    trials=0
    for n in [4,5]:
        for v in product([1,-2,3],repeat=n-1):
            Y=s.Matrix([[1,*v]])
            for k in [1,2]:
                A=Y.col_join(s.Matrix([[int(j==i)+2*int(j==n-1) for j in range(n)] for i in range(k)]))
                def data(M):
                    u=[abs(int(M[:,q].det())) for q in combinations(range(n),M.rows)];return sum(u),sum(a*a for a in u)
                b,h=data(Y);c,r=data(A);ck(r>0 and b*b*r<=comb(k+1,k)*c*c*h,'contraction');trials+=1
    ck(trials==216,'trials')

def full(r):
    g,m,d,h,I,K,Q,T=r;ck(len(T)==2 and g+2<=m,'coordinate cuts')
    for k,(j,q,p,t) in enumerate(T,1):
        ck(len(set(j))==k and 0<min(j)<=max(j)<=m and q in [1,2] and 0<=F(*p)<1<=F(*t),'cube')
        ck(F(*t)<=(1+(m-k)*F(*p)**2)**k,'Hadamard')

def geometry(a):
    u=a['steps'][-1][2];d=113*u
    ck(len(a['steps'])==7 and a['critical'][:2]==[1000000007,u-1-7*1680] and 0<a['critical'][2]<1000000007,'critical')
    for j,(n,b,t,e,h,l) in enumerate(a['steps'],1):
        ck(j==n and b==128*j-15 and t==1+1808*j and e==4*j+sum(j//2**k for k in range(1,4)),'Hermite')
        ck(l%2==1 and h>0,'dyadic')
    ck(a['total_degree']==d and F(*a['loss'])==F(112*u+11760,16*d) and F(903,14464)<F(*a['loss'])<F(1,16),'loss')

def locallifts():
    # Independent modular point tests at the roots of the simple cofactor.
    A=[F(prod(16*i+1 for i in range(j)),16**j*factorial(j)) for j in range(8)]
    for p in [241,257,353,977,1153]:
        m=p**9
        def f(x):return x.numerator*pow(x.denominator,-1,m)%m
        a=list(map(f,A));i16=pow(16,-1,m);c=113*a[-1]%m
        def q(t):return (1+pow(t,16,m)*i16)%m
        def R(t):return t*sum(t0*pow(q(t),i,m) for i,t0 in enumerate(a))%m
        t=next(x for x in range(1,p) if q(x)%p and not q(R(x))%p)
        if not q(R(t))%(p*p):t+=p
        G=q(R(t))*pow(q(t),-8,m)%m;ck(G%p==0 and G%(p*p)!=0,'root')
        # Direct substitution into the requested order-seven inverse rather than expanding T.
        target=R(t)*sum(t0*pow(q(R(t)),i,m) for i,t0 in enumerate(a))%m;v=t
        for i in range(4):v=(v-(R(v)-target)*pow(c*pow(q(v),7,m),-1,m))%m
        ck((v-t)%p==0 and (R(v)-target)%p**8==0 and q(R(v))%p**8==0,'point lift')
        ck(p%16==1 and pow(R(v),16,p**8)==p**8-16,'quartic contact')

def analytic(a):
    ck(a['cut']==86000000 and a['bins']==cusp.DIG and a['marks']==[33554593,67109131],'horizon')
    ck(a['scale']==10**18 and a['thin']['scale']==10**30 and len(a['series'])==3,'normalization')
    ck(all(0<x<=y for x,y in a['major_e40']) and a['major_e40'][0][1]<2*10**31,'translated tail')
    for j,c in enumerate(a['series']):
        for name in ['b','u']:
            r=c[name];v=c[name+'_center'];ck(len(r)==len(v)==15,'length')
            for h,((l,u),(a0,b0)) in enumerate(zip(r,v)):
                ck(l<=a0<=b0<=u and b0-a0<1000,'interval')
                if h<=6 or name=='u' and h<=10:ck(l*u>0,'sign')
            if name=='u':
                for n in range(1,15):
                    L=R=0
                    for j0 in range(1,n+1):
                        z=(-1)**j0*comb(n-1,j0-1);p,q=c['b'][j0];L+=min(z*p,z*q);R+=max(z*p,z*q)
                    ck(L<=2**n*r[n][1] and R>=2**n*r[n][0],'binomial interval')
        ck(c['u'][6][0]*(1 if j==2 else -1)>0 and c['b'][6][0]*(1 if j==2 else -1)>0,'virtual split')
    for j,c in enumerate(a['thin']['changes']):
        for name in ['u','b']:
            for n,(l,r) in enumerate(c[name]):
                if j==0 and name=='b' and n==14:continue
                v=(2*j-1)*((-1)**n if name=='b' else 1)
                ck(l<=r and min(v*l,v*r)>0,'thin signs')

def controls(T,P,G,C,R):
    for j in range(4):reject('threshold'+str(j),price,alter(T,[j,1]))
    for i,path in enumerate([[2,0],[2,1],[2,2],[2,3],[2,4],[2,5],[2,6],[3,0],[3,1],[3,2],[3,3],[4,0,0,1],[4,2,0,0],[5,0],[5,1],[6,0],[6,1],[7],[8],[9,0,1],[9,1,0]]):
        reject('pencil'+str(i),penc.test,alter(P[i%len(P)],path))
    for i,path in enumerate([['steps',6,1],['steps',6,2],['steps',6,3],['steps',6,5],['total_degree'],['critical',1],['loss',0],['loss',1]]):
        reject('contact'+str(i),geometry,alter(G,path))
    for i,(path,d) in enumerate([(['cut'],1),(['marks',1],-1),(['scale'],1),(['thin','scale'],1),(['major_e40',0,1],10**32),(['series',1,'b',1,0],10**19),(['series',0,'u',6,1],10**18),(['series',2,'b',6,0],-10**18),(['thin','changes',0,'u',6,1],10**32),(['thin','changes',1,'b',5,1],10**32)]):
        reject('cusp'+str(i),analytic,alter(C,path,d))
    for i,(name,rows) in enumerate(R['charts'].items()):
        x,y=rows[-1];reject('q1-'+name,flags.evaluate,alter(x,[6,0]));reject('q2-'+name,flags.evaluate,alter(x,[6,1]))
        reject('width-'+name,full,alter(x,[7,1,2,0],x[7][1][2][1]));reject('polygon-'+name,same,flags.evaluate(x),alter(y,[1,1,4,0]))
    for n,(names,v,r) in R['marked'].items():
        reject('frame-'+n,flags.checkpair,alter(r[1][0],[3]));reject('minor-'+n,flags.checkpair,alter(r[0][1],[2]))
    ck(len(set(FAILS))==len(FAILS)>=30,'mutation count')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--rebuild',action='store_true');ap.add_argument('--selftest',action='store_true');opt=ap.parse_args()
    T=penc.identities();price(T);print('thresholds single then joint',T)
    P=load('pencils_r5.json');ck([(r[0],r[1]) for r in P]==penc.PAIRS,'starts')
    for p in P:penc.test(p)
    A=load("cubic_r5.json");cubic.check(A,P);same(A["low"],[[21,45,57],448,56]);same(cubic.run(P),A)
    print("compressed",A["cuts"],"degree sieve",A["low"],"40 more conductors")
    if opt.selftest:
        for i in range(4):reject("cubic-slope"+str(i),cubic.check,alter(A,["cuts",i,1]),P)
        for i in range(4):reject("cubic-rad"+str(i),cubic.check,alter(A,["rows",15,2+i]),P)
    G=load('contacts_r5.json');geometry(G);locallifts();print('contacts',G['loss'],G['total_degree'],G['critical'],'five extra prime roots')
    C=load('cusp_r5.json');analytic(C);print('actual split b0..6 and central u0..10 signs resolved; thin b0..13 and u0..14 differences')
    R=load('flags_r5.json');wedge();print('216 normalized small wedge tests')
    for n,(names,v,r) in R['marked'].items():
        for u in r:
            for a in u:flags.checkpair(a)
    ck(R['marked']['53130'][2][1][0][4]==[146752,1] and R['marked']['53130'][2][1][1][4]==[141120,1],'matched')
    for n,r in R['charts'].items():
        for v,a in r:full(v);same(flags.evaluate(v),a)
        x,y=[q[0][2] for q in r];ck(x==y*{'110':1600,'330':2**24*3**15*5**9*11**3,'690':2**50*3**33*5**21*23**3}.get(n,1),'old index')
        print(n,'full q and chart q',[[[a[1] for a in t[0][-1]],t[0][-2]] for t in r])
    if opt.selftest:controls(T,P,G,C,R);print('rejected',len(FAILS),'distinct controls:',', '.join(FAILS))
    with contextlib.redirect_stdout(io.StringIO()):
        same(penc.generate(),P);same(cont.run(),G);same(cusp.solve(opt.rebuild),C)
    print('regenerated 20 prime starts, all four curves per start, divided Taylor, bulk, Euler error and thin changes')
    with contextlib.redirect_stdout(io.StringIO()):same(flags.generate(opt.rebuild),R)
    for f in ['contacts','cusp','flags','pencils']:print(f,sha(f+'_r5.json'))
    print('PASS exact finite Round 5 replay; not a proof of infinite estimates')
if __name__=='__main__':main()
