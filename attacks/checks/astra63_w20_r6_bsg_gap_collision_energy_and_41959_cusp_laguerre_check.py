#!/usr/bin/env python3
"""Independent finite certificates. Run unoptimized with python-flint, numpy,
and g++ in a writable scratch directory. Inputs: authenticated prime CSV,
class-shard directory, and fixed-point moment file. No project code imported. See accompanying report.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb, isqrt, gcd
from pathlib import Path
import subprocess
import numpy as np
from flint import arb as A, acb as C, ctx

if not __debug__:
    raise SystemExit('assertions required')
ctx.prec = 260
P, N = 41959, 86_000_000
BASE = 'beca45dd368dd77b10d94d55427ec30c6ff6b5f7e42c27df91c727f56a8ed10b'
EXT = '65089972d4415a0eef5ae7e1d0ecd447caa13758170b3338e50bd6e21c327547'
PHI = (1+A(5).sqrt())/2
NEG = []

def reject(name, condition):
    assert name not in NEG, name
    assert not condition, name
    NEG.append(name)


def integer(z):
    t = z.floor().unique_fmpz()
    assert t is not None
    return int(t)


def ledger(base, root):
    assert sha256(base.read_bytes()).hexdigest() == BASE
    p, o, t, x, y = np.loadtxt(base, delimiter=',', dtype='i8').T
    c = np.where(y==0, x, np.where(x==0, y*3, -y*4))
    assert (p[o==0].tolist(),c[p==2].tolist()) == ([P],[4])
    assert np.array_equal(t, (abs(c)==3).astype(int)-(abs(c)==4))
    p, c = p[p!=P], c[p!=P]
    pieces = [np.c_[p,c]]
    dig = sha256()
    for lo, hi in [(1990000,2000000)]+[(i+1,i+2000000) for i in range(2000000,N,2000000)]:
        path = root / f'classes_{lo}_{hi}.csv'
        dig.update(path.read_bytes())
        tab = np.loadtxt(path, delimiter=',', dtype='i8')
        if lo<2000000:
            assert tab.shape==(714,2) and np.array_equal(tab,pieces[0][-714:])
        else:
            pieces.append(tab)
    assert dig.hexdigest()==EXT
    p,c = np.vstack(pieces).T
    good = np.ones(N+1,dtype='?');good[:2]=False
    for i in range(2,isqrt(N)+1):
        if good[i]:good[i*i::i]=False
    good[P]=False
    assert np.array_equal(p,np.flatnonzero(good)) and np.all(abs(c)<=4)
    assert (len(p),p[-1])==(4998469,85999937)
    print('ledger',len(p),p[-1],dig.hexdigest())
    return p,c


def marked(p,c):
    changes=np.zeros(len(c),dtype='i1')
    for k in range(12,27):
        start,stop=np.searchsorted(p,[1<<k,2<<k]); ids=np.arange(start,stop)
        e=(-(A(k)**(A(2)/3))).exp()
        n=integer(e*(1<<k));thin=integer(e*A(1<<k).sqrt())
        chosen=ids[c[ids]==3][:n];assert len(chosen)==n>=thin
        changes[chosen]=1;changes[chosen[:thin]]=2
        pending=None;cnt=gap=0
        for i in ids[(c[ids]==-3)|(c[ids]==4)]:
            if pending is not None and c[pending]!=c[i]:
                changes[pending]=changes[i]=3;gap+=p[i]-p[pending];pending=None;cnt+=1
                if cnt==n:break
            else: pending=i
        assert cnt==n and gap<=1<<k
    print('marks',np.bincount(changes).tolist(),p[changes==2].tolist())
    assert np.bincount(changes)[1:].tolist()==[28004,2,56012]
    return changes

# Exact SL(2) recurrence in Z[phi]. All coordinates bounded by the two
# divisor bounds and checked before narrowing. Accumulate signed bin moments
# with floor after each rescaling. The interval wrapper pays for every floor.
BIN = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using I=__int128_t;
const int N=86000000,P=41959,J=39;
struct Cell {int16_t x,y,w;};
string decimal(I n){if(n<0)return "-"+decimal(-n); if(n<10)return string(1,char(48+n));return decimal(n/10)+char(48+n%10);}
int main(){
 vector<int8_t> tr(N+1), mark(N+1);
 cin.read((char*)tr.data(),N+1); cin.read((char*)mark.data(),N+1); assert(cin);
 vector<uint16_t> sp(N+1);
 for(int i=2;i*i<=N;i++)if(!sp[i])for(int j=i*i;j<=N;j+=i)if(!sp[j])sp[j]=i;
 vector<Cell> a(N+1),b(N+1);
 for(int v=0;v<4;v++){
   auto &f=v?b:a; f[1]={1,0,1};
   for(int n=2;n<=N;n++){
      int p=sp[n]?sp[n]:n, m=n/p, t=tr[p];
      if(p==P){f[n]={0,0,0};continue;}
      if((v==1&&(mark[p]==1||mark[p]==2))||(v==2&&mark[p]==2))t=4;
      if(v==3&&mark[p]==3)t=-t;
      int u=abs(t),sg=(t>0)-(t<0),x=(u==3?0:(u==4?sg:t)),y=(u==3?sg:(u==4?-sg:0));
      int w=(u>=3?-2*sg:t); auto l=f[m],h=f[(m%p?0:m/p)];
      int r=x*l.x+y*l.y-h.x,s=x*l.y+y*(l.x+l.y)-h.y,d=w*l.w-h.w;
      assert(max({abs(r),abs(s),abs(d)})<32000); f[n]={(int16_t)r,(int16_t)s,(int16_t)d};
   }
   assert(f[P].x==0&&f[2].x==1&&f[2].y==-1&&f[2].w==-2&&f[4].x==1&&f[4].y==-1&&f[4].w==3);
   for(int L=1;L<=N;){
      int k=max(0,28-__builtin_clz((unsigned)L)),B=1<<k,H=L+B/2,R=min(L+B,N+1);
      I val[3][J]={};long long mass[3]={};
      for(int n=L;n<R;n++){
         auto z=f[n],g=(v?a[n]:Cell{});int r=z.x-g.x,s=z.y-g.y,d=z.w-g.w;
         if(!(r||s||d))continue;
         mass[0]+=abs(r);mass[1]+=abs(s);mass[2]+=abs(d);
         I t=I(1)<<88;
         for(int j=0;j<J;j++){
            I h=(n<H&&(j&1))?-t:t;val[0][j]+=h*r;val[1][j]+=h*s;val[2][j]+=h*d;
            t=(t*abs(n-H))>>k;
         }
      }
      for(int i=0;i<3;i++)if(mass[i]){
          cout<<v<<' '<<i<<' '<<H<<' '<<B<<' '<<mass[i];
          for(auto x:val[i])cout<<' '<<decimal(x);cout<<'\n';
      }
      L=R;
   }
 }
}
'''

def binned(p,c,changes):
    t=np.zeros(N+1,dtype='i1');t[p]=c
    m=np.zeros(N+1,dtype='i1');m[p]=changes
    path=Path('moments.cc');path.write_text(BIN)
    subprocess.run(['g++','-std=c++17','-O3','-o','moments',str(path)],check=True)
    out=subprocess.run(['./moments'],input=t.tobytes()+m.tobytes(),stdout=subprocess.PIPE,check=True).stdout
    assert sha256(out).hexdigest()=='fb2b36b29dcf5b34e09319184fb90a4a2c094fae79b26fcf949553c62f83842b'
    print('fixed point digest',sha256(out).hexdigest())
    bins={};Q=1<<88
    for ln in out.splitlines():
        v,i,h,b,mass,*r=map(int,ln.split());assert len(r)==39 and mass>0
        assert b==1 or h>=8*b
        assert not (v in (1,2) and i==2)
        assert abs(r[0])<=Q*mass and r[0]%Q==0
        a=[A(y,0 if j<=1 else 2*mass)/Q for j,y in enumerate(r)]
        bins.setdefault((h,b),[]).append((3*v+i,a))
    return sorted(bins.items())


def traces(x,bins):
    r=(-x).exp();acc=[A(0)]*12
    for (n,b),layers in bins:
        if 2*r*(n-b//2)>72: break
        z=2*n*r;v=A(b)/n;k0=z.bessel_k(0)
        if b==1:
            for i,a in layers:acc[i]+=a[0]*k0*n
            continue
        f=[k0,-z*z.bessel_k(1)*v];u=(z*v)**2
        for j in range(37):
            f.append((u*(f[j]+(v*f[j-1] if j else 0))-(j+1)**2*v*f[j+1])/((j+1)*(j+2)))
        g=[k0*n]+[(f[j]+v*f[j-1])*n for j in range(1,39)]
        for i,a in layers:acc[i]+=sum(y*d for y,d in zip(a,g,strict=True))
    fac=4*r*r.sqrt();vs=[]
    for j in range(0,12,3):
        d,e,w=acc[j:j+3];vs.extend([fac*(d+e*PHI),fac*(d+e*(1-PHI)),fac*w])
    # W=pi^(3/2) T.  Return three base, two thick changes, two thin changes,
    # then three sign changes.  Here and below all changes are against base.
    cut=min(N,integer(A(36)/r));t=(-2*r).exp()
    tail=4*A.pi().sqrt()*r*t**(cut+1)*((cut+1)/(1-t)+t/(1-t)**2)
    assert tail<A('1e-13')
    values=vs[:5]+vs[6:8]+vs[9:]
    return [a+A(0,(1 if j<3 else 2)*tail+A('1e-21')) for j,a in enumerate(values)]


def energies(bins):
    roots=[A.legendre_p_root(40,k,weight=True) for k in range(40)]
    s=[A(0)]*17
    for i in range(30):
        for z,w in roots:
            x=(z+2*i+1)/4
            a,b,c,d,e,f,g,h,j,k=traces(x,bins)
            v=[a,b,c,a+d,b+e,a+f,b+g,a+h,b+j,c+k,d,e,f,g,h,j,k]
            s=[u+(x*w/4)*t*t for u,t in zip(s,v,strict=True)]
        if i in (17,23,27,29):
            y=[a+A(0,'1e-26') for a in s]
            print('integral',(i+1)/2,*y)
    return y

ROWS = [
    (1220947172656171, 2633688705572204, 3098704123393568, 3602549973408088, 3942304005066300, 4024070564664242, 3851268529808922, 3483451645247048, 2998458922011818, 2469317755499584, 1952893028290249, 1486981177681163, 1091750885534638, 773483054522510, 528797311010527, 348618311120374, 221325885927370, 135014274536810, 78884567615943, 43939847325309, 23178621165078, 11463756753172, 5232637338936, 2143064964828, 742707171520, 182022217590, 0, -35322179475, -26402254546, -12861368328, -4111424981, -784262356, 222088600),
    (671933818336905, 1440619126355456, 1483649093874400, 1514277622893200, 1510898358092084, 1468297921367183, 1388526734682119, 1283623569929985, 1167842246129435, 1044980116782604, 920939923255511, 800720049152013, 687150537238270, 581144236382072, 483880859421440, 396377930870544, 318921805237233, 251566648423725, 194248520832446, 146622927745702, 107999423524424, 77455319115122, 53959640607937, 36458488740491, 23806515130323, 14954546556036, 8990484610549, 5157101435229, 2787864164114, 1386754150796, 629548608464, 247790970207, 77818515839),
    (879999509857916, 1889833605921696, 2062017888606176, 2239126013243182, 2343706054931340, 2339420353684714, 2229086981395945, 2039449116148900, 1803027937839551, 1545367687575845, 1289621517744110, 1051573419237749, 840028469997180, 658710974442472, 507928787394795, 385632392485546, 288464386380919, 212629814625166, 154390988698147, 110349404184379, 77540063235616, 53465813996411, 36081022372431, 23772879932155, 15240987640725, 9464751879252, 5653081246046, 3237861298586, 1760888606461, 885638818658, 406783248207, 164358536902, 54948150091),
    (663553465814624, 1430331591622448, 1472046131124474, 1501164828316500, 1495226358927628, 1452104547042871, 1373467978728670, 1269785604485759, 1155847892928207, 1035226072969342, 913309345708497, 794881365622818, 682825206364316, 578072176244942, 481862033411561, 395146564358044, 318257176183131, 251328686344952, 194314869824528, 146878340188375, 108348382801668, 77846271856426, 54346828534242, 36806377600385, 24095925073794, 15182170282736, 9161512271683, 5278814283320, 2866870179294, 1434071147100, 657718497854, 261130645317, 82840121738),
    (-10377568559640214, -19470945745000572, -16446330042813924, -12605527107102962, -8887934574519824, -5830629999671172, -3592209061084412, -2095860953139228, -1170129641231375, -644451182564563, -369000667925371, -233151684481525, -166010997588226, -127632332643960, -98068406948711, -69994757167868, -43001774669170, -19050451554849, 0, 13249723722290, 20765535031965, 23406448462233, 22496806617225, 19487959860937, 15538381636178, 11501967728031, 7925826182913, 5113887020504, 3059728691456, 1656341205340, 808098771527, 339917724303, 113760974386),
    (-4184539791604978, -8023559126535797, -7352900849374346, -6443437764036051, -5461298130395561, -4508798943569069, -3642750131973940, -2881793995935867, -2223115196595495, -1667886893924692, -1210298015740305, -841659734062274, -552762499463850, -334722838356065, -177042716514559, -68883943215090, 0, 39215362416525, 57304850140570, 61392882962160, 57054174372881, 48431740623793, 38369974356863, 28703898113609, 20350896153993, 13681885854690, 8711423136462, 5252058379178, 2961267976614, 1527291559627, 719073117309, 291174352333, 93361448433),
    (-77497172477118, 32600486316681, 406195357300913, 849013555560250, 1223662187684584, 1455217510471220, 1535913907416464, 1493514238428000, 1366593769727368, 1191905413493333, 1001555660680072, 816959871919509, 650931943582423, 509849656563851, 394761982052637, 303682244426617, 233128571523971, 179225057881108, 138175998095486, 106800656372751, 82626093438395, 63780232152461, 48926404319850, 37148410427070, 27817200878493, 20461907149737, 14737485665641, 10363340229144, 7093476223827, 4709901296135, 3023423084433, 1870721231133, 1107398677894, 623919537784, 332308794431, 163602132355, 72477935017, 28095737617, 9023203157),
    (221856418928510, 504802652155100, 569039120118706, 646584332020321, 714850608600299, 757354473715644, 772543311583677, 764104344736478, 736146885182056, 692203898262590, 637906764963605, 577098877031608, 512925622256544, 448431434235153, 385744854733767, 326498142048836, 271900334914573, 222789787044411, 179537063934142, 142234720124773, 110745762373452, 84700146754651, 63585933165653, 46822384292852, 33796830889808, 23883521269772, 16504822657313, 11138669099734, 7328201179275, 4688215193223, 2908659352443, 1745471930382, 1006055199400, 554316492358, 290154679346, 141188381742, 62186081463, 24167741015, 7939555727),
]
SCALE=10**14
SUPPLEMENT='aad78c63bd2404b647ba891bf9f954253256385b1bc055dd39dff32207c8ac2e'


def poly(i,j):
    return [sum((-1)**k*comb(8,k)*comb(7,h)*(i+4+b-k)**(7-h)
                for b in (j,-j) for k in range(9) if i+4+b>=k) for h in range(8)]


def power(c,j):
    if c==0:return 10*(-1)**(j//2) if j%2==0 else 0
    if abs(c)==1:return (-c)**j*(10 if j%3==0 else 1)
    if abs(c)==2:return 10*(c//2)**j
    return 10*(-1 if c>0 else 1)**j if j%5==0 else 0


def moments(p,c,path):
    # Independently reconstruct every first-prime bin below exp(18), including
    # the scale and the unusual order-three sign. Import only the last six.
    tab=[[A(0) for _ in range(8)] for i in range(42)]
    count=0
    for u,v in zip(p,c,strict=True):
        if u>65659969:break
        b=power(int(v),1)
        if not b:continue
        u=int(u);z=A(u).log();i=integer(2*z);assert i<36
        w=2*z-i;g=z*b/A(u).sqrt();count+=1
        for h in range(8):tab[i][h]+=g;g*=w
    print('direct first powers',count)
    assert integer(A(18).exp())==65659969
    data=path.read_bytes();assert sha256(data).hexdigest()==SUPPLEMENT
    num,*lines=data.splitlines();assert int(num)==23143860 and len(lines)==42
    for i,l in enumerate(lines):
        k,*vals=map(int,l.split());assert len(vals)==8
        for j,val in enumerate(vals):
            g=A(val,4400*k)/(1<<60)
            if i<36:assert g.contains(tab[i][j])
            else:tab[i][j]=g
    extra=0
    for u,v in [(P,None)]+[(int(u),int(v)) for u,v in zip(p[:5000],c[:5000],strict=True) if u<P]:
        j=1 if u==P else 2
        while (n:=u**j)<=1320000000:
            b=4*(-1)**j if u==P else power(v,j);j+=1
            if not b:continue
            z=2*A(n).log();i=integer(z)
            if i>=42:continue
            g=A(u).log()*b/A(n).sqrt();extra+=1
            for h in range(8):tab[i][h]+=g;g*=z-i
    assert extra==2484 and p[4999]>P and A(21).exp()<1320000000
    # Archimedean part, independently by exact radial Legendre quadrature
    # on each spline half interval. Analytic error bounded in the report.
    arch=[[A(0) for h in range(8)] for i in range(64)]
    for k in range(28):
        z,w=A.legendre_p_root(28,k,weight=True);v=(1+z)/2
        for i in range(64):
            t=(v+i)/2;u=w/4*(-3*t/2).exp()/(1-(-2*t).exp())
            for h in range(8):arch[i][h]+=u;u*=v
    ans=[];pi=A.pi()
    for j in range(39):
        t=[poly(i,j) for i in range(42)];a=t[0][0];assert t[0][1]==0
        prime=sum(g*y for m,r in zip(tab,t,strict=True) for g,y in zip(m,r,strict=True))
        integral=sum(a*m[0]-sum(g*y for g,y in zip(m,t[i],strict=True)) if i<42 else a*m[0] for i,m in enumerate(arch))
        s=2*((3*A(P).log()+5*((A(3)/4).digamma()-pi.log()))*a+10*integral-prime)/5040
        ans.append(s+A(0,'1e-14'))
    assert max(v.rad() for v in ans)<A('1e-5')
    return ans


def hs(z,indices):
    if z==0:return [A(sum(ROWS[i]))/SCALE for i in indices]
    q=(z/4).exp();r=1/q;v=(q*q+r*r)/2
    base=(2*(q-r)/z)**8
    seq=[base,base*v];g=v*2
    for j in range(2,max(len(ROWS[i]) for i in indices)):seq.append(g*seq[-1]-seq[-2])
    seq=[h.real for h in seq]
    return [sum(t*m for t,m in zip(ROWS[i],seq))/SCALE for i in indices]


def boundary(x,y,u,v,ids,box=False):
    # coordinates in thousandths; outward second-difference interpolation
    assert (x==u)^(y==v)
    den,B=(500,300000) if y>=12000 else (1600,410000000)
    n=((abs(u-x)+abs(v-y))*den+999)//1000
    assert n>=1
    step=C(u-x,v-y)/(1000*n);a=C(x,y)/1000
    window=[];mx=[A(-10**10) for _ in ids]
    for j in range(-1,n+2):
        z=a+j*step;h=hs(z,ids)
        if not box:
            error=(6/(9-4*z*z)).real/25
            h=[t-error for t in h]
        window.append(h)
        if len(window)<4:continue
        for i,(d,e,f,g) in enumerate(zip(*window)):
            y2=abs(d-2*e+f).max(abs(e-2*f+g))+5*A(B)/(24*den**4)
            mx[i]=mx[i].max(e.max(f)+y2/8)
        window.pop(0)
    if not box:
        assert max(mx)<0,(x,y,u,v,ids,mx)
    return mx


def prove_poles(obs):
    for row in ROWS:
        assert sum(abs(x)*((A(j)/4).cosh()) for j,x in enumerate(row))<1501*SCALE
        assert sum(map(abs,row))<825*SCALE
    assert 2*1501*4**8*25*(1+65**2)<65**8
    assert 1501*(A(19)/1600).exp()*21**4*(A('0.501')/4).cosh()**8+24<410000000
    assert 24*5**4*1501*A('3.8').exp()*(4*A('.176').cosh()/A('11.79'))**8+24<300000
    full=list(range(8));edges=[]
    for H,b,T,ids in [(560,320,820,[0,2,4]),(400,350,760,[6])]:
        for narrow in [0,1]:
            g=[j+narrow for j in ids];w=b if narrow else 500
            edges.extend(boundary(0,H,w,H,g))
            edges.extend(boundary(w,H,w,T,g))
            if narrow:edges.extend(boundary(b,T,500,T,g))
        if H==400:edges.extend(boundary(500,T,500,820,[6,7]))
        corners=[(b,H),(500,H),(500,T),(b,T),(b,H)]
        costs=[boundary(x,y,u,v,ids,True) for (x,y),(u,v) in zip(corners,corners[1:])]
        if H==560:cap={}
        for j,row in zip(ids,zip(*costs),strict=True):cap[j]=max(row)
    edges.extend(boundary(500,820,500,12000,full))
    edges.extend(boundary(500,12000,500,65000,full))
    print('exterior minimum slack',-max(edges))
    totals=[sum(a*b for a,b in zip(r,obs))/SCALE for r in ROWS]
    print('moments',totals)
    val=hs(C(0),full);Y=[hs(C(0,t)/10**8,full) for t in (27981644,40669760,51884976)]
    for m,ids in [(3,[0,2,4]),(1,[6])]:
        margins=[]
        for p in product(range(3),repeat=m):
            r=[]
            for i in range(len(ROWS)):
                loss=A(33)/25+sum(2*v for v in p)*sum(map(abs,ROWS[i]))*21/(SCALE*A(10**6))
                r.append(totals[i]-val[i]-sum(2*v*y[i] for v,y in zip(p,Y))-loss)
            # First prove that there is no orbit in the charged box.
            # Then apply the smaller exterior to the remaining zeros.
            margins.append((max(r[i]-4*cap[i] for i in ids),max(r[i+1] for i in ids)))
        low=[min(v) for v in zip(*margins)]
        print('slots',m,'minima',low)
        assert min(low)>1
    return totals,cap


def sparse_tests():
    # Exponents for the rough-divisor window, conjugate Gram test and descent.
    assert A(7)/8-A('1.05')*A(2).log()>A('.14')
    for j in (4,8,15,40):
        gap=F(1,10**j);theta=F(1,3)+gap/5; x=1-gap/40
        low=F(1,3)-gap;high=F(1,3)+gap
        assert 3*low<2*x-1 and 4*theta-high<2*x-1
        assert 10*(F(2,15)+gap/60)-1<theta and low+gap/4<F(1,3)-gap/2
        assert 3*theta>2*x-1
    reject('rank beyond orbit bound',4*(F(1,3)+gap/4)-high<2*x-1)
    reject('unfiltered fourth moment',3*theta<2*x-1)
    # Actual growing-rank box at a divisor-free prime, plus smaller boxes.
    for m in (2**16,2**24,1000000006):
        h=integer(A(m).log().sqrt());L=1
        while (L+1)**(3*h)<=m:L+=1
        S=[sum(t*L**(2*i) for i,t in enumerate(d)) for d in product(range(L),repeat=h)]
        assert len(S)==L**h and L**(2*h)<m
        sums=Counter((a+b)%m for a in S for b in S)
        assert len(sums)==(2*L-1)**h and sum(v*v for v in sums.values())==((2*L**3+L)//3)**h
        assert len({(a+L*b)%m for a in S for b in S})==len(S)**2
        reject('ordinary sum injective '+str(m),len(sums)==len(S)**2)
        print('digits',m,h,L,len(S),len(sums),sum(v*v for v in sums.values()))
    # The projection onto a row on a safe prime with a large factor:
    # invariance at all cyclotomic conjugates deletes every partial orbit.
    modulus=106; units=[a for a in range(1,modulus) if gcd(a,modulus)==1]
    for S in [{0,53,1,7,8},{0,53,2,4,10}]:
        orbits=[{k*a%modulus for a in units} for k in S]
        assert sorted(map(len,orbits))==[1,1,52,52,52]
        assert {k for k in S if all(k*a%modulus in S for a in units)}=={0,53}
        reject('invariance without orbit closure '+str(sorted(S)),all(h<=S for h in orbits))
        # The sample 1..102 omits four units modulo 107. Every union with
        # a conjugate has Gram off-diagonal row sum at most 7*4/102.
        assert max(len(S|{k*a%modulus for k in S}) for a in units)==8
        assert 7*4<102 and 2*53==modulus
    # Sampling a hidden row off a full subgroup really can destroy rank.
    assert {pow(n,53,107) for n in range(1,107)}=={1,106}
    residues={pow(n,2,107) for n in range(1,107)}
    reject('rank on squares',len({pow(n,53,107) for n in residues})==2)
    reject('short block counted as long', 2*F(23,5)/7>=F(4,3))
    reject('fourth moment excess',4*F(3,7)>=2)
    # A safe cyclic group. The model does not sample actual residues.
    q=1000000007;m=q-1
    assert all(q%k and (m//2)%k for k in range(2,isqrt(q)+1))
    assert not any(m%k==0 for k in range(500,2001))
    K,h=64,15;s=h*(K-1);n=2*s+1
    f=[1]
    for j in range(h):f=np.convolve(np.array(f,dtype=object),np.array([K-abs(t) for t in range(1-K,K)],dtype=object)).tolist()
    assert sum(f)==K**(2*h) and len(f)==n
    E=sum((n-abs(i))**2 for i in range(1-n,n))
    assert E==(2*n**3+n)//3 and 4*s<m
    mu=A(f[s])/sum(f);r=A(q)**(A(13)/15)
    u=(2*r-1-r*r/q)/m
    # Actual q^(2rho-1) (1 - q/(q-1)(1-q^-rho)^2)
    assert abs(u-r*r/q*(1-A(q)/m*(1-1/r)**2))<A('1e-50')
    a=u/mu-1;assert a>1
    for t in range(1,n):assert 1+(-1)**t*a!=0
    assert abs((1+a)*mu-u)<A('1e-50')
    reject('AP subgroup equality',E==n**3)
    reject('off-by-one energy', E==2*n**3//3)
    reject('missing mean correction',mu==u)
    reject('missing determinant',abs(u-(2*r-r*r/q)/m)<A('1e-15'))
    reject('arc at identity',abs(1+a)<A('1e-20'))
    reject('unconvolved frequency',len(f)==2*K-1)
    print('safe AP',q,n,E,'mean',mu,'bump coefficient',a)
    # Galois rank test for an actual sample set. Leading principal radicals
    # have the indicated valuation classes independently at the row prime.
    for q in (101,103,107,109,113):
        g=next(t for t in range(2,q) if len({pow(t,k,q) for k in range(q-1)})==q-1)
        B=[pow(g,i,q) for i in range(5)]
        assert len(set(B))==5 and all((u-v)%q for i,u in enumerate(B) for v in B[:i])
        for e in (13,26-15):assert e%15!=0
        assert all((a-1)%q for a in (101,103,107,109,113))
    reject('ramified pivot order',all(n%101 for n in (100,202)))
    reject('Vandermonde repeated sample',len(set(B[:-1]+B[:1]))==len(B))


def collision(p,c):
    # Finite test on genuine coefficients of G, mollified by the reciprocal
    # through 7.  A residue, its principal centering and its multiplicative
    # autocorrelation are each recomputed via a different finite formula.
    L=2048;a=[0]*(L+1);a[1]=1
    for u,v in zip(p,c,strict=True):
        if u>L:break
        u=int(u);v=int(v);b=[1];t=1
        while t*u<=L:
            t*=u;j=len(b);w=sum(power(v,k)*b[j-k] for k in range(1,j+1));assert not w%j
            b.append(w//j)
            for m in range(1,L//t+1):
                if m%u:a[t*m]=b[-1]*a[m]
    inv=[0,1]
    for i in range(2,8):inv.append(-sum(inv[d]*a[i//d] for d in range(1,i) if i%d==0))
    b=[0]+[sum(inv[d]*a[n//d] for d in range(1,8) if n%d==0) for n in range(1,L+1)]
    assert b[1:8]==[1]+[0]*6;b[1]=0
    # Integral weights deliberately retained so every direction is exact.
    for q in (17,23,47):
        M=q-1;gen=next(t for t in range(2,q) if len({pow(t,k,q) for k in range(M)})==M)
        residues=[pow(gen,k,q) for k in range(M)]
        v=[sum(b[r::q]) for r in residues]
        U=sum(v);J=[M*sum(v[(i+j)%M]*v[i] for i in range(M))-U*U for j in range(M)]
        assert sum(J)==0 and J[0]>0
        assert J[0]==M*(sum(b[n]**2 for n in range(L+1) if n%q)+2*sum(b[n]*sum(b[n+q::q]) for n in range(L+1) if n%q))-U**2
        # Direct modular products of the two independent indices.
        P2=[0]*q
        for i,r in enumerate(residues):
            for j,t in enumerate(residues):P2[r*t%q]+=v[i]*v[j]
        assert sum(h*h for h in J)==M*(M*sum(t*t for t in P2)-U**4)
        roots=[C(0,2*A.pi()*k/M).exp() for k in range(M)]
        D=[abs(sum(v[i]*roots[i*k%M] for i in range(M)))**2 if k else A(0) for k in range(M)]
        R=[sum(D[k]*D[(k+j)%M] for k in range(M)) for j in range(M)]
        val=sum(t**4 for t in J)//M
        assert abs(sum(r*r for r in R)-val)<A('1e-32')
        for j in range(M):assert abs(sum(D[k]*roots[(-j*k)%M] for k in range(M))-J[j])<A('1e-45')
        print('modular collisions q, K(1), E',q,J[0],val)
        reject(f'principal unremoved {q}',sum((t+U*U)**4 for t in J)==M*val)
        reject(f'wrong fourth normalization {q}',sum(t**4 for t in J)==val)
        reject(f'drop shifts {q}',J[0]==M*sum(b[n]**2 for n in range(L+1) if n%q)-U**2)
        reject(f'product diagonal only {q}',sum(t*t for t in P2)==sum(t*t for t in v)**2)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('prime_csv',type=Path);ap.add_argument('shards',type=Path);ap.add_argument('moment_file',type=Path)
    ap.add_argument('--selftest',action='store_true');args=ap.parse_args()
    assert 40*N*F(14,13)*F(1,14**39)*4*4*(isqrt(N)+1)*N<F(1,10**21)
    assert 2*15*16*(2*10**8)**2*F(4,3*4**80)<F(1,10**26)
    assert 20*64*10**7*F(5,14)**56*F(14,9)<F(9,10**15)
    sparse_tests();p,c=ledger(args.prime_csv,args.shards);collision(p,c)
    changes=marked(p,c)
    totals,cap=prove_poles(moments(p,c,args.moment_file))
    assert len(ROWS)==8 and [len(t) for t in ROWS]==[33]*6+[39]*2
    needed=totals[6]-hs(C(0),[6])[0]-4*hs(C(0,27981644)/10**8,[6])[0]-A(33)/25
    assert needed-4*cap[6]>7
    reject('charge pair instead of quartet',needed-2*cap[6]>0)
    reject('positive-only charge',needed>0)
    reject('local order three positive lift',power(1,3)==10)
    reject('order four odd square sign',power(0,2)==10)
    reject('fifth-power omission',power(3,5)==0)
    reject('supplement tamper',sha256(args.moment_file.read_bytes()+b'0').hexdigest()==SUPPLEMENT)
    reject('overlap ledger omitted',sha256(args.prime_csv.read_bytes()[:-1]).hexdigest()==BASE)
    reject('thin below two million',np.any((p<=2000000)&(changes==2)))
    bins=binned(p,c,changes);assert len(bins)==193
    midpoint=[2*t/(A.pi()*A.pi().sqrt()) for t in traces((A(P)/A.pi()).log(),bins)]
    print('Fricke center',midpoint)
    assert max(map(abs,midpoint[:2]))<A('1e-16') and abs(midpoint[2])>A('.38')
    reject('virtual Fricke equality',midpoint[2].contains(0))
    at=traces(A(15),bins);print('endpoint',at)
    assert at[5]<A('-1.6e-11') and at[6]>A('1.6e-11')
    reject('thin vanishes identically',at[5].contains(0))
    reject('balanced Adams unchanged',at[9].contains(0))
    e=energies(bins)
    assert 6<e[0]<7 and 124<e[1]<125 and 48<e[2]<49
    assert e[3]>23 and e[4]>1900 and e[7]>155 and e[8]>3800
    assert 0<e[12]<A('1e-20') and 0<e[13]<A('1e-20')
    reject('both genuine below Adams',e[0]<e[2] and e[1]<e[2])
    reject('both genuine above Adams',e[0]>e[2] and e[1]>e[2])
    reject('balanced W exact identity',e[16].contains(0))
    reject('thin comparable to thick',e[12]>e[10]/1000)
    if args.selftest:
        assert len(NEG)==len(set(NEG))>=20
        print('rejected',len(NEG),NEG)
    print('PASS')

if __name__=='__main__':main()
