#!/usr/bin/env python3
"""Independent Wave 20 paper-audit controls. Run with Python 3.10+, SymPy and g++.
No theorem prover, network access or repository writes. Work files go in --work.
"""
import argparse
import hashlib
import io
import itertools as it
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import re
import subprocess
import tarfile

# Seven-by-seven contact census. A normalized matrix has two contacts in
# row and column 0, three in all others. Enumerate all triples WITH repeats.
# Columns of the interpolation matrix are the six full-row multipliers.
GRID = r"""
#include <algorithm>
#include <array>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using A = array<int,7>;
using T = array<int,3>;
constexpr int p=1009;
int z[7], invp[p], cube[84][4], block[7][84][8], need[7][84], images[7][84][2];
int jets[7][84][7][3];
int choose3[4][4]={{1},{1,1},{1,2,1},{1,3,3,1}};
int pw(int x,int k){int v=1;while(k-->0)v=v*x%p;return v;}
int mod(int x){return (x%p+p)%p;}
A col={2,3,3,3,3,3,3}, row;
vector<T> triples;
long long tested=0, weak=0, leftn=0, mass=0;
int rr[12][6];
bool dependent(int n){
 for(int j=0;j<6;j++){
  int k=j;
  while(k<n&&!rr[k][j])k++;
  if(k==n)return true;
  for(int l=j;l<6;l++)swap(rr[j][l],rr[k][l]);
  int w=invp[rr[j][j]];
  for(int i=j+1;i<n;i++){
   int v=rr[i][j]*w%p;
   for(int l=j+1;l<6;l++)rr[i][l]=mod(rr[i][l]-v*rr[j][l]);
  }
 }
 return false;
}
void test(){
 tested++;
 int ties=0;
 for(int i=1;i<=6;i++)for(int a:images[i][row[i]])ties+=(a==row[1]);
 if(!ties || 27720%ties)abort();
 mass+=27720/ties;
 for(int j=1;j<=6;j++)for(int k=0;k<8;k++)rr[k][j-1]=block[j][row[j]][k];
 if(!dependent(8))return;
 weak++;
 int n=8;
 for(int j=1;j<=6;j++)for(int k=0;k<8;k++)rr[k][j-1]=block[j][row[j]][k];
 for(int a=0;a<7;a++)for(int k=0;k<col[a];k++){
  for(int j=1;j<=6;j++)rr[n][j-1]=z[j]*jets[j][row[j]][a][k]%p;
  n++;
 }
 if(n!=10)abort();
 if(!dependent(n))return;
 leftn++;
 for(int j=1;j<=6;j++)cout<<row[j]<<" ";
 cout<<"\n";
}
void rec(int i){
 if(i==7){test();return;}
 for(int t=0;t<84;t++){
  if(i==1?t>need[i][t]:row[1]>need[i][t])continue;
  T a=triples[t];
  if(--col[a[0]]>=0){
   if(--col[a[1]]>=0){
    if(--col[a[2]]>=0){row[i]=t;rec(i+1);}
    col[a[2]]++;
   }
   col[a[1]]++;
  }
  col[a[0]]++;
 }
}
int main(int argc,char **argv){
 if(argc!=3)return 2;
 for(int i=1;i<p;i++)invp[i]=pw(i,p-2);
 for(int i=0;i<7;i++)z[i]=pw(105,i);
 if(z[1]==1 || pw(z[1],7)!=1)return 3;
 for(int a=0;a<7;a++)for(int b=a;b<7;b++)for(int c=b;c<7;c++)triples.push_back({a,b,c});
 for(int t=0;t<84;t++){
  int a=z[triples[t][0]],b=z[triples[t][1]],c=z[triples[t][2]];
  int *f=cube[t];
  f[3]=1;f[2]=mod(-a-b-c);f[1]=mod(a*b+a*c+b*c);f[0]=mod(-a*b*c);
  for(int i=1;i<=6;i++){
   int x=z[i], d=mod(x-x*x);
   for(int j=0;j<4;j++){block[i][t][j]=d*f[j]%p;block[i][t][4+j]=d*x%p*f[j]%p;}
   for(int k=0;k<7;k++)for(int r=0;r<3;r++){
    int w=0;
    for(int j=r;j<4;j++)w=mod(w+choose3[j][r]*f[j]*pw(z[k],j-r));
    jets[i][t][k][r]=w;
   }
   need[i][t]=84;
   for(int u=1;u<=6;u++)if(u*i%7==1||u*i%7==6){
    T b=triples[t];for(int &v:b)v=v*u%7;
    sort(b.begin(),b.end());
    int r=lower_bound(triples.begin(),triples.end(),b)-triples.begin();
    images[i][t][u*i%7==1]=r;
    need[i][t]=min(need[i][t],r);
   }
  }
 }
 int a=atoi(argv[1]),b=atoi(argv[2]);
 for(int t=0;t<84;t++)if(t<a||t>=b)need[1][t]=-1;
 rec(1);
 cout<<"# "<<tested<<" "<<weak<<" "<<leftn<<" "<<mass<<"\n";
}
"""

import functools
from collections import Counter
import sympy as sp

def require(ok, label):
    if not ok:
        raise ValueError(label)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()

def grid_replay(work):
    """Only successful shards are reusable. Preserve interrupted attempts."""
    work = work.resolve() / sha(GRID.encode())[:20]
    work.mkdir(exist_ok=True, parents=True)
    exe = work / 'enumerate'
    built = False
    rows, stats, resume = [], [0]*4, 0
    for start in range(0, 84, 7):
        prefix = f'row-{start:02d}'
        records = sorted(work.glob(prefix+'-*.json'))
        if records:
            record = records[-1]
            content = record.read_bytes()
            require(sha(content) == record.stem.split('-')[-1], 'shard seal')
            out = json.loads(content)
            resume += 1
        else:
            if not built:
                subprocess.run(['g++','-std=c++17','-O3','-pipe','-x','c++','-','-o',str(exe)],
                               check=True, input=GRID.encode())
                built = True
            data = subprocess.check_output([str(exe),str(start),str(start+7)], text=True)
            lines = data.splitlines()
            require(lines[-1].startswith('# '), 'completed')
            out = {'start':start, 'grid':sha(GRID.encode()),
                   'stats':list(map(int,lines[-1][2:].split())),
                   'rows':[list(map(int,l.split())) for l in lines[:-1]]}
            content = canonical(out)
            attempt = work / f'{prefix}-{len(list(work.glob(prefix+"-*.part")))}.part'
            with attempt.open('xb') as f:
                f.write(content)
            attempt.rename(work / f'{prefix}-{sha(content)}.json')
        require(out['start']==start and out['grid']==sha(GRID.encode()) and
                len(out['stats'])==4 and out['stats'][2]==len(out['rows']) and
                all(len(v)==6 and start<=v[0]<start+7 for v in out['rows']), 'shard identity')
        stats = [a+b for a,b in zip(stats,out['stats'])]
        rows.extend(out['rows'])
        print('grid', start, out['stats'], flush=True)
    print('reused',resume,'of 12 shards',flush=True)
    return rows, stats

P0, Z0 = 1009, 105
tr = list(it.combinations_with_replacement(range(7), 3))

@functools.lru_cache(None)
def grid_count(c):
    if sum(c)==2:
        return 1
    total=0
    for t in tr:
        below=tuple(sorted(v-t.count(j) for j,v in enumerate(c)))
        if min(below)>=0:
            total+=grid_count(below)
    return total

def pivots(A,p=P0):
    A=[list(r) for r in A]
    piv=[]
    for j in range(len(A[0])):
        k=len(piv)
        i=next((i for i in range(k,len(A)) if A[i][j]%p),None)
        if i is None:
            continue
        A[i],A[k]=A[k],A[i]
        inv=pow(A[k][j],-1,p)
        A[k]=[v*inv%p for v in A[k]]
        for i in range(len(A)):
            if i!=k:
                A[i]=[(v-A[i][j]*w)%p for v,w in zip(A[i],A[k])]
        piv.append(j)
    return piv,A

def grid_end(rows):
    """Second method, full monomials, binary cubic discriminant, exact F_p."""
    x,y=sp.symbols('x y')
    answers=[]
    for indices in rows:
        a=[tr[t] for t in indices]
        rem=[(2 if j==0 else 3)-sum(row.count(j) for row in a) for j in range(7)]
        require(min(rem)>=0 and sum(rem)==2,'capacities')
        m=[tuple(j for j,v in enumerate(rem) for _ in range(v))]+a
        d=max(sum(row.count((s*i+b)%7) for i,row in enumerate(m))
              for s in (1,-1) for b in range(7))
        if d>=7:
            answers.append(['factor',d])
            continue
        require(all(len(set(r))==len(r) for r in m),'simple contacts')
        A=[[pow(Z0,i*u+j*v,P0) for u in range(4) for v in range(4)]
           for i,row in enumerate(m) for j in row]
        piv,R=pivots(A)
        require(len(piv)==15,'full interpolation')
        c=next(j for j in range(16) if j not in piv)
        h=[1 if j==c else -R[piv.index(j)][c]%P0 for j in range(16)]
        require(all(sum(a*b for a,b in zip(r,h))%P0==0 for r in A),'null vector')
        f=[sum(h[4*i+j]*x**i for i in range(4)) for j in range(4)]
        d,c,b,a=f
        D=sp.Poly(b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d,x,modulus=P0)
        check=sp.Poly(sp.discriminant(sum(t*y**j for j,t in enumerate(f)),y),x,modulus=P0)
        require(D==check and D.degree()==12 and D.gcd(D.diff()).degree()==0,'smooth projection')
        answers.append(['smooth',h])
    return answers

def pair_test():
    counts=Counter()
    for q in it.permutations(range(1,7)):
        if q[0]>q[-1]:
            continue
        xs=[pow(Z0,j,P0) for j in (0,)+q]
        mat=[[1,x+y,x*y,x*x+y*y,x*y*(x+y),x*x*y*y] for x,y in zip(xs,xs[1:]+xs[:1])]
        k=len(pivots(mat)[0])
        require(k==6 or (k==5 and q==tuple(q[0]*i%7 for i in range(1,7))), 'heptagon')
        counts[k]+=1
    return [counts[6],counts[5]]

SI='0a1340aebaabcfeb1466a8d176eadafa6ffeb104'
OAI='0a7d702ba75db81ba09de7600adeefcd637588c1'
TREE='8c3d5478ea29beb686fda26c93088e09b2f1e045'
TAR='fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
MAP='03481efabd4a3f2fe11e41379dd0c6108d621cb3e2c10ea93e5da7c33a3b8bc0'
EXTERNAL={
 'preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex':
 'b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a',
 'preprints/The-abc-conjecture-December-11-2026/build/main.tex':
 '107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7',
 'lean/ComparatorChallenges/MinimalFourTermException.lean':
 '68a3673755704ca3de4a75974bc3e280611e449dc0d38e986a3a938ab15e50d4',
 'lean/ComparatorChallenges/EffectiveVojta.lean':
 'f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e',
 'lean/ComparatorChallenges/EffectiveABC.lean':
 '6a2d2b454bceeb687029a981fb7bbbaa9acbdcc2249794799e371364b87cdc87'}
TEN='''ClassFormExists ClassFormCount SignThresholdEffective PositivityStableOrOscillating PositivityTame
PositivitySimpleDominant PositivityOrderFive simpleListDominant positivitySimple ultimatePositivitySimple'''.split()
LITERAL={
 'SkolemPositivity':[(22,'(2 * d) ^ (d + 1)'),(37,'(torsionBound N.factorial).factorial'),
 (68,'coeff 0 ≠ 0'),(73,'∀ m,'),(97,'∀ x : ℝ, X ≤ x → ∀ m : ℕ'),(103,'0 < |B| ∧ |B| < c * A'),
 (104,'∀ (x : ℝ) (m : ℕ)'),(108,'dominantCount β Q = 7'),(109,'¬IsCriticalClass 7'),
 (113,'∀ r < skolemPeriod k'),(129,'0 < (u'),(139,'N k H ≤ m ∧ m ≤ N\' k H'),
 (140,'∀ M, ∃ m, M ≤ m'),(171,'a.length ≤ 5')],
 'SkolemProblem':[(21,'s (Fin.rev i)'),(31,'getD i 0'),(37,'progression.1 ≤ k'),(70,'B < k'),
 (97,'(M + 1) ^ P'),(126,'N k H ≤ m'),(130,'m ≤ N k H'),(166,'^[7]')],
 'FourTermEquation':[(23,'logHeight c⁻¹'),(26,'7 ≤ N → N ≠ 8'),(27,'i ≠ j')],
 'PolynomialValues':[(20,'Real.sqrt (Real.log N)'),(22,'BddBelow'),(54,'FewValues ∧ Sectors')],
 'AbcInequalityRationals':[(18,'a.Coprime b'),(40,'tower 3 (12 * n + 90)')],
 'EffectiveMordellSharp':[(101,'^ 2 ^ 55'),(105,'^ 2 ^ 420')],
 'MordellPlaneCurves':[(61,'2 * 10 ^ 9'),(63,'4 * 10 ^ 16')],
 'SerreUniformityQuestion':[(103,'ContainsSpecialLinear W p'),(106,'2 ^ 2 ^ 2 ^ 20')],
 'TorsionConjecture':[(68,'∃ y, ∀ e'),(71,'IsCM x → s x = x')]}

def literal(files):
    for name,items in LITERAL.items():
        lines=files[name].decode().splitlines()
        for l,sub in items:
            require(sub in lines[l-1],f'{name}:{l}')
    c=files['SkolemPositivity'].decode().splitlines()[201:211]
    require(c==['  Arithmetic.Roth.Positivity.'+s+(' ∧' if j<9 else '') for j,s in enumerate(TEN)],'ten')

def git_hash(kind,v):
    return hashlib.sha1(kind+b' '+str(len(v)).encode()+b'\0'+v).digest()

def custody(root,external):
    buf=(root/'attacks/wave-15r/statements_only.tar').read_bytes()
    require(sha(buf)==TAR and len(buf)==346624,'tar')
    files={}
    with tarfile.open(fileobj=io.BytesIO(buf)) as arc:
        require(len(arc.getmembers())==42 and arc.getmember('statements_only').isdir(),'directory')
        for m in arc:
            if m.isdir():
                continue
            require(m.isfile() and re.fullmatch('statements_only/[A-Za-z0-9]+[.]lean',m.name),'member')
            b=arc.extractfile(m).read()
            require(b==(root/'statements_only'/m.name).read_bytes(),m.name)
            files[Path(m.name).stem]=b
    names=sorted((a+'.lean',v) for a,v in files.items())
    tree=b''.join(b'100644 '+k.encode()+b'\0'+git_hash(b'blob',v) for k,v in names)
    require(len(names)==41 and git_hash(b'tree',tree).hex()==TREE,'pinned tree')
    require([sum(map(len,files.values())),sum(b.count(b'\n') for b in files.values())]==[314896,7424],'bytes')
    literal(files)
    report=root/'attacks/wave-20/astra63_w20_41file_archive_closure_map_and_standalone.md'
    require(sha(report.read_bytes())==MAP,'audited map')
    if external:
        for path,digest in EXTERNAL.items():
            data=subprocess.check_output(['git','-C',str(external),'show',OAI+':'+path])
            require(sha(data)==digest,path)
    print('custody',SI,TREE,len(names),'external',len(EXTERNAL) if external else 'skipped')
    return files

def ord_a(poly,t):
    return min(k[0] for k,b in sp.Poly(poly,t).terms() if b)

def discrepancy(t,s,orders):
    return sum(orders[s:])-1+int(s>0)

def geometry():
    x,z,u,v=sp.symbols('x z u v')
    cusp=[]
    rays=[(1,1,0,1),(1,2,0,1),(2,3,1,2)]
    for a,b,c,d in rays:
        X,Z=u**a*v**c,u**b*v**d
        J=sp.Matrix([X,Z]).jacobian([u,v]).det()
        f=Z**2-X**3
        A=ord_a(J,u)
        L=ord_a(f,u)
        require(A==a+b-1 and L==min(3*a,2*b) and ord_a(f**4,u)==4*L,'chart')
        cusp.append([a,b,A,A-a+1,L])
    # Blow up the non-stratal boundary tangency x=z^n through n charts.
    tests=0
    for n in range(2,9):
        for j in range(1,n+1):
            X,Z=v*u**j,u
            J=sp.Matrix([X,Z]).jacobian([u,v]).det()
            require(ord_a(J,u)-ord_a(X,u)+1==1 and ord_a(X-Z**n,u)==j,'tangent')
            tests+=1
    nflags=0
    for t in range(2,7):
        for s in range(t):
            for o in it.product(range(1,5),repeat=t):
                require(discrepancy(t,s,o)>=t-s-1+(s>0)>0,'centre')
                nflags+=1
    # Stratally bad x+z at the origin of both axes vs good Newton faces.
    require(discrepancy(2,2,(1,1))==0 and ord_a(u+u*v,u)==1,'unrefined')
    faces=set()
    for i,j in it.product(range(-7,8),repeat=2):
        seq={(0,0):1,(0,1):-2,(0,2):1,(3,0):-1}
        low=min(i*a+j*b for a,b in seq)
        faces.add(tuple(t for t in seq if i*t[0]+j*t[1]==low))
    require(len(faces)==7,'Newton faces')
    # Translation stabilizers from exponent differences for irreducible examples.
    mats=[[[2,0,0],[0,2,0]],[[1,-1,0]],[[0,0,1]],[[1,0,-2],[0,1,-1]]]
    dims=[3-sp.Matrix(m).rank() for m in mats]
    require(dims==[1,2,2,1] and sp.Matrix(mats[0])[:,:2].det()==4,'stabilizers')
    q=sp.symbols('q')
    R=sp.cancel((2*q/(1+q**2))/(3*q**2/(1+q**3)))
    require(sp.diff(R,q)!=0,'Gauss ratio')
    require(sp.expand(((1+q**3)-1)**2-((1+q**2)-1)**3)==0,'interior cusp')
    # Projective local terms at rational x=2^m/3^m and y=m.
    hit=0
    for m in range(1,44):
        values=[Q(1),Q(m),Q(m*m),Q(2,3)**(3*m)]
        F=values[2]-2*values[1]+values[0]-values[3]
        den=math.lcm(*(r.denominator for r in values))
        vec=[int(v*den) for v in values]
        require(math.gcd(*vec)==1 and F!=0,'primitive')
        h=int(abs(F)*den)
        require(Q(max(vec),h)*h==max(vec),'local sum')
        for p in sp.primerange(2,113):
            loss=0
            a=h
            while a%p==0:
                loss+=1
                a//=p
            contact=(vec[2]-2*vec[1]+vec[0]-vec[3])%p==0
            require(loss>=int(contact) and bool(loss)==contact,'finite place')
            hit+=int(contact)
    # X-(Y-1)^n and x^2+y^2+1 illustrate the coefficient and radical budgets.
    for A,N0,eps,N1,M in it.product(range(6),range(5),range(6),range(7),range(6)):
        if A>N0+eps:
            continue
        strict=N0+N1+eps-A
        require(strict+M*A-N1<=(M+1)*(N0+eps),'dual budget')
    for m in range(1,35):
        for i,b in it.product(range(-3,4),range(-4,5)):
            value=Q(2)**(i*m)*Q(m)**b
            require(max(value.numerator,value.denominator)*m**abs(b)>=2**(abs(i)*m),'character')
    return dict(cusp=cusp,flags=nflags,tangencies=tests,hits=hit,faces=len(faces))

def real_power(n):
    a,b=1,0
    for _ in range(n):
        a,b=3*a-4*b,4*a+3*b
    return a,b

def run_list(a,w,k,reverse=False):
    w=list(w)
    if reverse:
        w=(w+[0]*len(a))[:len(a)]
    out=[]
    for _ in range(k):
        out.append(w[0] if w else 0)
        w=w[1:]+[sum(x*y for x,y in zip(a,w[::-1] if reverse else w))]
    return out

def recurrences():
    t=sp.symbols('t')
    # Repeated positive and nonreal roots, all normal-form signs, smaller tail.
    h=sp.Poly((t-5)**2*(t*t-6*t+25)**2*(t+2),t)
    coeff=[-int(h.nth(j)) for j in range(7)]
    checked=0
    for B,E in it.product((-8,-7,-2,0,1,6,7,8),(-2,0,2)):
        v=[]
        for n in range(50):
            a,b=real_power(n)
            v.append((n+3)*(5**n-a)+B*b+E*5**n+(-2)**n)
            require(a*a+b*b==25**n,'unit phase')
            if a!=-(5**n):
                z=Q(b,5**n+a)
                require(Q(v[-1]-(-2)**n,5**n)==E+2*z*((n+3)*z+B)/(1+z*z),'normal form')
            checked+=1
        require(run_list(coeff,v[:7],50)==run_list(coeff[::-1],v[:7],50,True)==v,'list order')
    require(run_list([2,0],[17,1,4],7,True)==[17,1,2,4,8,16,32],'transient')
    require(run_list([0,0],[2],5,True)==[2,0,0,0,0],'padding')
    require(run_list([],[],6)==[0]*6,'order 0')
    # Square of t^2-4. Restrict to any even positive step.
    w=[(n+1)*(2**n+(-2)**n) for n in range(31)]
    require(run_list([-16,0,8,0],w[:4],31)==w and not any(w[1::2]),'empty residues')
    periods=0
    for k in range(1,6):
        d=math.factorial(k)
        J=(2*d)**(d+1)
        require(4*d*d<=J,'phase bound')
        for j in range(1,2*d*d+1):
            require(2*int(sp.totient(j))**2>=j and 2*j<=J,'totient')
            periods+=1
    # Rational grid perturbations with both signs and strict neighbors at coincidences.
    gaps=0
    for n in range(3,35):
        for p in range(1,n):
            if math.gcd(p,n)>1:
                continue
            for sign in (-1,1):
                ang=Q(p,n)+sign*Q(99,100*n*n)
                a=sorted((i*ang)%1 for i in range(n))
                require(max(y-x for x,y in zip(a,a[1:]+[a[0]+1]))<Q(2,n),'strict gap')
                gaps+=1
    for a,e,B in it.product(range(1,9),range(-2,3),range(-58,59)):
        if e==0 and abs(B)>=7*a:
            require(2*Q(22,7)*a<abs(B),'endpoint 7')
        if e>0:
            # Minimum over the unit circle, compare squares.
            m=B*B+1
            require((a*m+e)**2>(a*m)**2+B**2,'stability')
    # Quantifier order: for one sequence the first negative must be found again.
    N=max(3,24)
    first=next(m for m in range(N,N+100) if m%13==1)
    return dict(terms=checked,totients=periods,gaps=gaps,N=N,witness=first)

def wcost(t):
    a=[v for v in t if v]
    if not a:
        return 0
    if len(a)==1:
        return max(0,a[0]-2)
    require(len(a)==2,'at most two positive')
    return sum(a)-3+int(a[0]==a[1])

def septic():
    minima={}
    sig=0
    for r in range(7):
        for a in it.product(range(7),repeat=4):
            b=tuple((r-x)%7 for x in a)
            if not(1<=sum(x>0 for x in a)<=2 and 1<=sum(x>0 for x in b)<=2):
                continue
            sig+=1
            cost=wcost(a)+wcost(b)
            j=sum(a+b)//7 if r==0 else 0
            q=next(q for q in range(10) if 3*(7*q+r)-6>=cost+5*(4*q-j))
            key=r if r else (7 if sum(x>0 for x in a)==1 else 8 if len(set(a))>2 else 9)
            minima[key]=min(q,minima.get(key,q))
    require(sig==276 and [minima[j] for j in range(1,10)]==[3,4,5,6,7,8,4,4,6],'signatures')
    # Equality test on the full numerical price region, with no existence assumption.
    count=0
    for m in range(1,113):
        for g in range(4):
            for b in range(9):
                for r in range(b,4*m+1):
                    if not (7*r-6*b<=4*m):
                        continue
                    count+=1
                    t=14*g-14+6*b
                    box=4*m-7*(r+2*g-2)
                    require(box==4*m-7*r+6*b-t,'identity')
                    if t<=0:
                        require(box>=0 and (box>0 or (g,b,4*m)==(1,0,7*r)),'endpoint')
    # (x-y)^2,(x+y)^2,-2x^2,-2y^2 on the quotient line.
    x,y=sp.symbols('x y')
    sec=[(x-y)**2,(x+y)**2,-2*x*x,-2*y*y]
    require(not sp.expand(sum(sec)) and all(sp.expand(a+b)!=0 for a,b in it.combinations(sec,2)),'conic')
    require(sp.Matrix([[sp.Poly(f,x,y).coeff_monomial(t) for t in (x*x,x*y,y*y)] for f in sec]).rank()==3,'conic degree')
    require(len(pivots([[2,0,0],[0,2,0],[0,0,2],[-2,-2,-2]],7)[0])==3,'conic inertia')
    # The audited conic is different. Use t^2 as unit on the finite chart.
    sec=[x*x,y*y,x*y,-x*x-x*y-y*y]
    orders=[[2,1,0],[-2,-1,-2],[0,0,1],[0,0,1]]
    require(not sp.expand(sum(sec)) and all(sp.expand(a+b)!=0 for a,b in it.combinations(sec,2)),'pinned conic')
    require(sp.discriminant(x*x+x+1,x)==-3 and len(pivots(orders,7)[0])==2,'Kummer rank')
    return [sig,count,1+7**len(pivots(orders,7)[0])*(-14+24)//14]

def sieve():
    x,y,a,t=sp.symbols('x y a t')
    g=x*x+2
    G=4*g*t*t+4*x*t+1-2*g
    require(sp.expand(sp.discriminant(G-4*a,t)-32*(g**2+2*a*g-1))==0,'discriminant')
    require(sp.rem(G.subs(t,1)-4*a,g,x)==4*x+1-4*a,'simple pole')
    for e in (sp.I,-sp.I):
        require(sp.expand(g**2+2*e*g-1-(g+e)**2)==0,'imaginary levels')
    require(all(sp.discriminant(t**3-2*t-b,t)==-76 for b in (-2,2)),'S3')
    require(sum(all(i!=v for i,v in enumerate(s)) for s in it.permutations(range(3)))==2,'derangements')
    # Full mod-p pairs: if p cannot hit the level, the p^2 exclusion still holds.
    correlated=[]
    quadratic=[]
    total=0
    for p in sp.primerange(5,151):
        p=int(p)
        if p==19:
            continue
        roots=[[u for u in range(p) if (u**3-2*u-e)%p==0] for e in (2,-2)]
        require(sorted((-u)%p for u in roots[0])==roots[1],'correlated')
        if not roots[0]:
            correlated.append(p)
            require(len({(e+j*p)%(p*p) for e in (-2,2) for j in range(1,p)})==2*(p-1),'disjoint')
        if p%8==5:
            quadratic.append(p)
            one=[u for u in range(p*p) if (u*u+1)%(p*p)==0]
            require(len(one)==2,'Hensel')
            forbidden={(4*u+j*p)%(p*p) for j in range(1,p) for u in one}
            require(len(forbidden)==2*(p-1),'two congruences')
            for i,j in it.product(range(p),repeat=2):
                z=j*j+1
                f=4*(i*i+2)*z*z+4*i*z+1-2*(i*i+2)
                require(f%(p*p) not in forbidden,'bad valuation')
                total+=1
    # Correlated CRT counts and exact rational Selberg diagonalization.
    primes=correlated[:2]
    obs=[(p,{(e+j*p)%(p*p) for e in (-2,2) for j in range(1,p)}) for p in primes]
    T=math.prod(p*p for p in primes)
    require(sum(all(n%(p*p) in bad for p,bad in obs) for n in range(T))==
            math.prod(len(bad) for _,bad in obs),'CRT')
    ps=correlated[:5]
    w={p:Q(2*(p-1),p*p) for p in ps}
    divs=[math.prod(e) for j in range(len(ps)+1) for e in it.combinations(ps,j) if math.prod(e)<=250]
    def weight(d,odds=False):
        return math.prod((v/(1-v) if odds else v for p,v in w.items() if d%p==0),start=Q(1))
    F=sum(weight(d,True) for d in divs)
    lam={d:(-1)**sum(d%p==0 for p in ps)*weight(d,True)/weight(d)*
         sum(weight(e,True) for e in divs if e*d<=250 and math.gcd(e,d)==1)/F for d in divs}
    require(lam[1]==1 and max(map(abs,lam.values()))==1,'weights')
    require(sum(lam[d]*lam[e]*weight(math.lcm(d,e)) for d,e in it.product(divs,repeat=2))==1/F,'diagonal')
    return [len(correlated),len(quadratic),total,len(divs),T]

def abc_plane():
    L=[3]
    for i in range(6):
        L.append(L[-1]**2)
    def cut(i):
        return L[i]+(i+2)**2*(L[i+1]-L[i])
    tests=0
    for i in range(6):
        for t in (-1,0,1):
            x=cut(i)+Q(t,3)
            f=[Q(j+1,j+2)*(x-u) for j,u in enumerate(L)]
            require(f[i+1]-f[i]==(x-cut(i))/((i+2)*(i+3)),'cross')
            require(f.index(max(f))==i+int(t>0),'tie')
            tests+=1
    for i in range(701):
        require(2*(i+2).bit_length()<12*i+102 and 64000*(i+3)>12*i+90,'tower seed')
        eps=Q(1,i+1)
        require(64000/(eps/(1+2*eps))==64000*(i+3),'EA')
    D=2*10**9
    d=(2**420+D-1)//D
    require(D*(d-1)<2**420<=D*d and D*d>=2**55,'plane boundary')
    for k in range(2,23):
        F=math.factorial(k)
        J=(2*F)**(F+1) if F<=120 else 4*F**3
        require((J//2)**32>64*F*(k+2)**6 and J>=4*F**3,'row32')
    return [tests,d]

def torsion():
    checks=0
    for p in (3,5,7,11,13,17,19,23,29,31):
        def mul(m,n):
            a,b,c,d=m
            x,y,z,w=n
            return ((a*x+b*z)%p,(a*y+b*w)%p,(c*x+d*z)%p,(c*y+d*w)%p)
        C=(1,0,0,p-1)
        U=(1,1,0,1)
        V=(1,0,1,1)
        require(mul(mul(mul(C,U),C),(1,p-1,0,1))==(1,p-2,0,1),'commutator')
        for z in it.product(range(p),repeat=4):
            if z[0]*z[3]%p==z[1]*z[2]%p:
                continue
            tests=[]
            for u in (U,V):
                x,y=mul(z,u),mul(u,z)
                tests.append(x==y or x==tuple(-v%p for v in y))
            require(all(tests)==(z[1]==z[2]==0 and z[0]==z[3]),'projective centralizer')
            checks+=1
        if p==3:
            G={(1,0,0,1)}
            for _ in range(24):
                G|={mul(u,v) for u in (U,V) for v in G}
            require(len(G)==24 and len({mul(g,(1,0,0,0)) for g in G})==8,'faithful action')
    return checks

def validate_grid(rows,stats,answers,pair):
    require(P0==1009 and sp.isprime(P0) and Z0!=1 and pow(Z0,7,P0)==1,'root')
    require(stats[:3]==[156425862,41092,27] and len(rows)==len(set(map(tuple,rows)))==27,'census')
    require(12*stats[3]==27720*grid_count((2,)+(3,)*6)==27720*1654170320,'orbit mass')
    require(sha(canonical(rows))=='4e8b4e04cafa494735a082df9e348149c201a67d43551e5aae88010aa7cbb378','survivors')
    require(Counter(a[0] for a in answers)=={'factor':20,'smooth':7}
            and sha(canonical(answers))=='ea51e2c9ce1b10b00b22b80b804db720ebf04df9199ced5183fa2b2792ff054e','projection')
    require(pair==[357,3],'pairs')

def mutations(files,rows,stats,answers,pair):
    import copy
    n=Counter()
    def reject(tag,check,why):
        try:
            check()
        except ValueError as ex:
            require(str(ex)==why,'unintended rejection '+str(ex))
            n[tag]+=1
        else:
            raise AssertionError('mutation survived '+why)
    # No source digest check here. Change literal predicates one at a time.
    for i in range(10):
        data=files.copy()
        lines=data['SkolemPositivity'].decode().splitlines(True)
        lines[201+i]=lines[201+(i+1)%10]
        data['SkolemPositivity']=''.join(lines).encode()
        reject('conjunct',lambda:literal(data),'ten')
    for name,items in LITERAL.items():
        for j,s in items:
            data=files.copy()
            lines=data[name].decode().splitlines(True)
            lines[j-1]=lines[j-1].replace(s,'False')
            data[name]=''.join(lines).encode()
            reject('literal',lambda:literal(data),f'{name}:{j}')
    for j in range(4):
        variant=stats[:]
        variant[j]-=1
        reject('grid',lambda:validate_grid(rows,variant,answers,pair),'census' if j<3 else 'orbit mass')
    for j in range(6):
        altered=copy.deepcopy(rows)
        altered[0][j]=(altered[0][j]+1)%84
        reject('grid',lambda:validate_grid(altered,stats,answers,pair),'survivors')
    for j in range(2):
        bad=pair[:]
        bad[j]+=1
        reject('grid',lambda:validate_grid(rows,stats,answers,bad),'pairs')
    # Run altered mathematical functions, leaving the literal files alone.
    import inspect
    def altered_run(fn,old,new,why):
        src=inspect.getsource(fn)
        require(src.count(old)==1,'mutation target '+old)
        env=globals().copy()
        exec(compile(src.replace(old,new),'<changed formula>','exec'),env)
        reject('formula',env[fn.__name__],why)
    for fn,old,new,why in [
        (geometry,'strict+M*A-N1','strict+M*A+N1','dual budget'),
        (geometry,'m**abs(b)','1','character'),
        (septic,'[-2,-1,-2]','[-2,-2,-2]','Kummer rank'),
        (recurrences,'abs(B)>=7*a','abs(B)>=6*a','endpoint 7'),
        (geometry,'min(3*a,2*b)','max(3*a,2*b)','chart'),
        (geometry,'f**4','f**3','chart'),
        (geometry,'-ord_a(X,u)+1','-ord_a(X,u)','tangent'),
        (geometry,'discrepancy(t,s,o)>=','discrepancy(t,s,o)>','centre'),
        (geometry,'ord_a(u+u*v,u)','ord_a(u**2+u**2*v,u)','unrefined'),
        (geometry,'vec[2]-2*vec[1]','vec[2]+2*vec[1]','finite place'),
        (recurrences,'(n+3)*z+B','(n+3)*z-B','normal form'),
        (recurrences,'coeff[::-1]','coeff','list order'),
        (recurrences,'[17,1,4]','[1,17,4]','transient'),
        (recurrences,'(2*d)**(d+1)','(2*d)**d','phase bound'),
        (septic,'+6*b-t','+5*b-t','identity'),
        (septic,'box>=0','box>0','endpoint'),
        (septic,'+5*(4*q-j)','+4*(4*q-j)','signatures'),
        (sieve,'g**2+2*a*g-1','g**2+a*g-1','discriminant'),
        (sieve,'==2*(p-1),\'disjoint','==(p-1),\'disjoint','disjoint'),
        (sieve,'len(one)==2','len(one)==1','Hensel'),
        (abc_plane,'(i+2)**2','(i+1)**2','cross'),
        (abc_plane,'int(t>0)','int(t>=0)','tie'),
        (abc_plane,'2**420+D-1','2**420','plane boundary'),
        (torsion,'(1,p-2,0,1)','(1,0,0,1)','commutator')]:
        altered_run(fn,old,new,why)
    require(sum(n.values())>=35,'mutation floor')
    print('rejected',sum(n.values()),'survived 0',dict(n))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=Path.cwd(),help='source snapshot or project root')
    ap.add_argument('--work',type=Path,required=True,help='dedicated directory for resumable census')
    ap.add_argument('--external',type=Path,help='optional local OAI Git root, read at pinned revision')
    ap.add_argument('--selftest',action='store_true',help='exercise individual mutations with reason checks')
    args=ap.parse_args()
    root=args.root.resolve()
    require(not args.work.resolve().is_relative_to(root/'statements_only'),'work location')
    files=custody(root,args.external)
    checks=[geometry(),recurrences(),septic(),sieve(),abc_plane(),torsion()]
    print('S1-S2 S3 F P AM D',checks,flush=True)
    require(checks[0]['cusp']==[[1,1,1,1,2],[1,2,2,2,3],[2,3,4,3,6]] and checks[0]['hits']==90,'S2')
    require(checks[1]['witness']==27 and checks[1]['N']==24,'N order')
    require(checks[2]==[276,130176,36] and checks[3]==[12,9,53217,13,1225] and checks[-1]==2085456,'finite controls')
    rows,stats=grid_replay(args.work)
    answers,pair=grid_end(rows),pair_test()
    validate_grid(rows,stats,answers,pair)
    print('F',stats,'DP',grid_count((2,)+(3,)*6),'elliptic',pair,Counter(a[0] for a in answers))
    for v,y in zip(rows,answers):
        if y[0]=='smooth':
            print('squarefree',v,y[1])
    if args.selftest:
        mutations(files,rows,stats,answers,pair)
    print('PASS',sha(canonical([checks,rows,stats,answers,pair])),'script',sha(Path(__file__).read_bytes()))

if __name__=='__main__':
    main()
