#!/usr/bin/env python3
"""Finite certificates for the three-file attack. Python 3.10+, standard library.
Run with --root . --work WORK --selftest. Cached stages are bound to source and script.
No proof of Vojta, characteristic-zero descent, or the infinite estimates is encoded.
"""
import argparse
import hashlib
import io
import itertools as it
import json
import math
from pathlib import Path
import re
import tarfile
from collections import Counter
from fractions import Fraction as Q

TAR = 'fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
TREE = '8c3d5478ea29beb686fda26c93088e09b2f1e045'
PIN = 'c45426fbf2d5d5f80dfe501994aff3e163f5d455'
PV, FT, FP = 'PolynomialValues', 'FourTermEquation', 'FueterPolyaConjecture'
ARROWS = {
    'DirectArrow_W11_EffectiveSubspace_FueterPolyaExplicit':
        'ef17c856da1d1fe8fbf499bb4c32f1873aea2df85557fdd44ee5b6aaf2215b90',
    'DirectArrow_W12_FueterPolya_4of5_And_ShearReduction':
        '191b6da74422f7bdddfc277c8b59e6c597effea418a3a2e78bd9edfbf4c41c3d',
}
W11, W12 = ARROWS
FRAG = {
    PV: [(13,'(Fin 2) ℚ'), (17,'ℤ × ℤ'), (19,'∃ C : ℝ, ∀ N : ℝ'), (19,'2 ≤ N'),
         (19,'∀ T : Finset ℚ'), (20,'|(r : ℝ)| ≤ N'), (20,'Real.sqrt (Real.log N)'),
         (22,'BddBelow (Set.range (integerEvaluation f))'), (29,'0 < α'),
         (30,'z.2 : ℝ) ≤ α * z.1'), (31,'2 ∧ ¬ Irrational α'),
         (39,'s ≤ θ ∧ θ ≤ t'), (41,'s < t'), (42,'z : ℤ × ℤ'),
         (43,'f.totalDegree = 2'), (51,'DegreeTwo ∧'), (54,'FewValues ∧ Sectors')],
    FT: [(14,'HeightOneSpectrum (𝓞 F)'), (15,'Real.log (Ideal.absNorm v.asIdeal)'),
         (23,'N * logHeight x ≤ logHeight c⁻¹'), (23,'ack 13 28'),
         (24,'∃ i, v.valuation F (c i) ≠ 1'), (24,'ack 13 (finrank ℚ F + n)'),
         (24,'Real.log |(discr F : ℝ)|'), (26,'7 ≤ N'), (26,'N ≠ 8'),
         (26,'∀ c x : Fin 4 → F'), (27,'∀ i, c i ≠ 0'), (27,'∑ i, c i * x i ^ N = 0'),
         (27,'∀ i j, i ≠ j'), (27,'+ c j * x j ^ N ≠ 0'), (27,'HeightLe 29 N c x')],
    FP: [(21,'≠ Set.range (Nat.cast : ℕ → ℚ)'), (23,'ℕ × ℕ ≃ ℕ'),
         (25,'+ 3 * X 0 + X 1 ∨'), (25,'+ X 0 + 3 * X 1'),
         (27,'Set.univ (Set.range (Int.cast : ℤ → ℚ))'), (38,'¬ Function.Bijective'),
         (40,'Odd n → N < n'), (40,'z.1 ^ n + 3 * z.2 ^ n'), (99,'4 ^ m'),
         (123,'/ 2) - 1'), (261,'A 2 1 0 + A 3 1 0'), (263,'sumOfTwoBounds subspaceConstant'),
         (268,'PairingUnique ∧'), (269,'NotOntoNat ∧'), (270,'NoIntPairing'),
         (273,'NoRatPairing ∧'), (274,'∀ A : ℕ, A = c'), (274,'RatInjective (24 + 2 * A)'),
         (277,'RationalValues.termsConst'), (280,'IntegerStatement ∧ RationalCase')],
    'FueterPolyaExplicit': [(11,'^[6] z ≤ n'), (17,'InjectiveFrom 421')],
    'VojtaConjecture': [(347,'def VojtaBothDegrees'), (353,'finrank k F ≤ r'),
                        (354,'logRoot F + C'), (386,'vojtaBothDegrees')],
    W11: [(1914,'EffectiveSubspace.Statement → FueterPolyaExplicit.Statement')],
    W12: [(79,'2 ^ 99082 - 1'), (162,'tower 8 99082 ≤ termsConst'), (165,'^[6] 421 < termsConst'),
          (172,'explicit_to_ratInjective'), (283,'def BoundedPencilSections'),
          (511,'statement_iff_two_residuals'), (512,'ShearRestricted ∧ NoRatPairing'),
          (524,'sections : BoundedPencilSections'), (530,'joint_iff_polynomialShearRestricted')]
}

class Reject(Exception):
    pass

def need(ok, label):
    if not ok:
        raise Reject(label)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def encoded(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()

def git_hash(kind, blob):
    return hashlib.sha1(kind + b' ' + str(len(blob)).encode() + b'\0' + blob).digest()

def bind(files):
    for name, pairs in FRAG.items():
        lines = files[name].decode().splitlines()
        for row, part in pairs:
            need(part in lines[row - 1], f'{name}:{row}:{part}')
    for name in (PV,FT,FP):
        need(files[name].count(b'theorem statement : Statement := sorry') == 1, 'literal theorem')

def custody(root):
    data = (root/'attacks/wave-15r/statements_only.tar').read_bytes()
    need(len(data)==346624 and sha(data)==TAR, 'tar')
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as arc:
        need(len(arc.getmembers())==42 and arc.getmember('statements_only').isdir(), 'members')
        for m in arc:
            if m.isdir():
                continue
            need(m.isfile() and re.fullmatch(r'statements_only/[A-Za-z0-9]+\.lean',m.name), 'filename')
            b = arc.extractfile(m).read()
            need(b == (root/'statements_only'/m.name).read_bytes(), m.name)
            files[Path(m.name).stem] = b
    tree = b''.join(b'100644 '+n.encode()+b'\0'+git_hash(b'blob',v)
                    for n,v in sorted((n+'.lean',v) for n,v in files.items()))
    need(git_hash(b'tree',tree).hex()==TREE and len(files)==41, 'tree')
    need((sum(map(len,files.values())),sum(v.count(b'\n') for v in files.values()))==
         (314896,7424), 'size')
    for name, digest in ARROWS.items():
        files[name] = (root/'attacks/lean_direct'/(name+'.lean')).read_bytes()
        need(sha(files[name])==digest, name)
    bind(files)
    return files

def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,math.isqrt(p)+1))]

def orbit_density(action, reps):
    # action[sigma] = [(target index, permutation of components, multiplicities), ...]
    mass = []
    for a in range(len(action[0])):
        stab = [row[a] for row in action if row[a][0]==a]
        mass.append(Q(sum(all(j!=k or mult[j]!=1 for j,k in enumerate(perm))
                          for _,perm,mult in stab),len(stab)))
    bad = [sum(a==i and all(j!=k or mul[j]!=1 for j,k in enumerate(perm))
               for i,(a,perm,mul) in enumerate(row)) for row in action]
    need(sum(mass[i] for i in reps)==Q(sum(bad),len(action)), 'orbit count')
    return bad, str(Q(sum(bad),len(action)))

def sieve():
    v4 = [[(i^s,(t,t^1),(1,1)) for i in (0,1)] for s,t in it.product((0,1),repeat=2)]
    bad, density = orbit_density(v4,[0])
    need(sorted(bad)==[0,0,0,2] and density=='1/2', 'V4')
    s3 = [[(i,g,(1,1,1)) for i in (0,1)] for g in it.permutations(range(3))]
    bad2, density2 = orbit_density(s3,[0,1])
    need(sorted(bad2)==[0,0,0,0,2,2] and density2=='2/3','S3')
    need(orbit_density([[(0,(0,),(2,))]],[0])==([1],'1'), 'multiplicity')
    # For 4f a bad level is +/-4i. All solutions are singular and have the unique lift.
    pairs = hits = 0
    for p in (5,13,29,37,53,61,101,109):
        need(p%8==5 and pow(2,(p-1)//2,p)==p-1, 'inert')
        roots = [a for a in range(p*p) if (a*a+16)%(p*p)==0]
        need(len(roots)==2 and len({r%p for r in roots})==2,'two levels')
        for x,y in it.product(range(p),repeat=2):
            pairs += 1
            g,t=x*x+2,y*y+1
            w=4*g*t*t+4*x*t+1-2*g
            for a in roots:
                if (w-a)%p==0:
                    hits += 1
                    need((w-a)%(p*p)==0 and (8*x*t*t+4*t-4*x)%p==0
                         and (16*g*t*y+8*x*y)%p==0,'first order')
    need(hits>0,'nonvacuous residues')
    # Cubic square at y^2+x^6+x+1-a: x^5,x^4,x^3 force b=c=d=0 successively.
    for p in (3,5,7,11,13,17,19):
        for b,c,d in it.product(range(p),repeat=3):
            if all(e%p==0 for e in (2*b,b*b+2*c,2*d+2*b*c)):
                need((b,c,d)==(0,0,0) and 2*c*d%p!=1,'cubic')
    # Direct finite Selberg diagonalization with correlated bad shifts.
    ps = [5,13,29,37,53,61,101,109]
    w={p:Q(2*(p-1),p*p) for p in ps}
    den, vv, mu = {},{},{}
    for bits in it.product((0,1),repeat=len(ps)):
        subset=[p for p,b in zip(ps,bits) if b]
        d=math.prod(subset)
        den[d]=math.prod((w[p] for p in subset),start=Q(1))
        vv[d]=math.prod((w[p]/(1-w[p]) for p in subset),start=Q(1))
        mu[d]=(-1)**len(subset)
    ds=[d for d in den if d<=1000]
    G=sum(vv[d] for d in ds)
    lam={d:mu[d]*vv[d]/den[d]/G*sum(vv[e] for e in ds if d*e<=1000 and math.gcd(d,e)==1)
         for d in ds}
    need(lam[1]==1 and max(map(abs,lam.values()))==1, 'Selberg weights')
    need(sum(lam[i]*lam[j]*den[math.lcm(i,j)] for i in ds for j in ds)==1/G, 'Selberg main')
    return dict(V4=density,S3=density2,pairs=pairs,hits=hits,weights=len(ds),G=str(G))

def cusp():
    # Extra x!=0 condition makes the noncoercive substitution etale at the witness.
    count = 0
    pp = primes(479)
    for p in pp:
        found=set()
        for x in range(1,p):
            for y in range(p):
                h=x**3-y*y
                if (1+6*x*x*h)%p or (4*y*h)%p:
                    f=(h*h+x+2)%p
                    w=y*pow(x,-1,p)%p
                    need(((x**3-x*x*w*w)**2+x+2)%p==f, 'pullback')
                    found.add(f)
            if len(found)==p:
                break
        need(len(found)==p, 'smooth classes')
        count+=len(found)
    need((479-9)**2>400*479, 'Weil')
    exponents=0
    for p in range(2,32,2):
        for q in range(p+1,64,2):
            for k in range(q//p+1,q):
                sigma=2*(k-Q(q,p))/(k*(k+1))
                need(0<sigma<Q(1,2) and k+1<=q and
                     sigma*k*(k+1)/2+Q(q,p)-k==0 and
                     sigma*k*(k-1)/2+1-q+Q(q,p)<0,'curvature')
                exponents+=1
    # Replay the sharp shear barrier on the finite sum-of-squares circles.
    for m in range(1,6):
        a=3**m
        pairs=[(u,v) for u in range(-2*a,2*a+1) for v in range(-2*a,2*a+1)
               if u*u+v*v==2*a*a]
        need(len(pairs)==4 and all(abs(u)==abs(v)==a for u,v in pairs), '3-descent')
        for k in range(2,8):
            need(all(abs(u+v**k)>=a**k-a for u,v in pairs),'shear')
    return dict(primes=len(pp),smooth_levels=count,curvature=exponents,threshold=479)

def determinant(matrix):
    # Bareiss elimination, exact even for row exchanges.
    a=[list(r) for r in matrix]
    prev=sign=1
    for j in range(len(a)-1):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            sign=-sign
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                num=a[i][k]*a[j][j]-a[i][j]*a[j][k]
                need(num%prev==0, 'exact division')
                a[i][k]=num//prev
        prev=a[j][j]
    return sign*a[-1][-1]

def product_test():
    estimates=0
    for d in range(2,11):
        for J in range(1,29):
            h=16*J*d+1
            s=d*h
            size=d*h*(h-1)//2+J*h*d*(d-1)//2
            need(Q(1,d)<=Q(size,math.comb(s,2))<Q(1,d)+Q(1,8), 'monomial cost')
            estimates+=1
    for n in range(3,503):
        c=Q(1,n)
        k=8*n+1
        need((k-2)*(1-c/4)-k*(1-c/2)==k*c/4-2+c/2>0,'margin')
        need((1-c/4)+3*c/16==1-c/16,'saving')
    sample=nonzero=0
    for p,h,r in it.product((5,7,11,13,17),range(2,6),(1,2,3)):
        # m=w^2, all points in one smooth residue class. 2h distinct exponents.
        a=[[((r+p*i)**(2*j+k)) for j in range(h) for k in range(2)] for i in range(2*h)]
        val=determinant(a)
        need(val==p**math.comb(2*h,2)*math.prod(math.factorial(i) for i in range(2*h)),
             'Vandermonde')
        sample+=1
        nonzero+=bool(val)
    # The tensor evaluation is nonsingular iff its base is, on a minimal grid.
    for q in (1,2,3):
        rows=[[1,0,0],[1,q,0],[1,0,1]]
        mat=[[x*y for x in a for y in b] for a in rows for b in rows]
        need(determinant(mat)==determinant(rows)**6,'tensor')
    return dict(margins=500,monomial_boxes=estimates,determinants=sample,nonzero=nonzero)


def order_price(row):
    a=sorted(x for x in row if x)
    need(len(a)<=2,'triple')
    if not a:
        return 0
    if len(a)==1:
        return max(0,a[0]-2)
    return sum(a)-3+int(a[0]==a[1])

def contacts():
    sig=[]
    for r in range(7):
        for a in it.product(range(7),repeat=4):
            b=tuple((r-x)%7 for x in a)
            if not all(1<=sum(x>0 for x in z)<=2 for z in (a,b)):
                continue
            sig.append((r,a,b))
    need(Counter(r for r,a,b in sig)=={0:240,**dict.fromkeys(range(1,7),6)}, 'signatures')
    possible=Counter()
    classes=Counter()
    tested=0
    for r,a,b in sig:
        for q in range(6):
            m=7*q+r
            degrees=[(m-x-y)//7 for x,y in zip(a,b)]
            if min(degrees)<0:
                continue
            cost=5*sum(degrees)+order_price(a)+order_price(b)
            slack=3*m-6-cost
            if slack>=0 and m<=35:
                possible[m]+=1
            if m==28 and slack>=0:
                need(slack==0 and cost==78,'28 equality')
                classes[sum(bool(x) for x in a)]+=1
                for z in (a,b):
                    for i in range(4):
                        for k in range(1,degrees[i]+1):
                            row=list(z)
                            row[i]+=7*k
                            if sum(bool(v) for v in row)<=2:
                                need(order_price(row)>order_price(z)+5*k,'end collision')
                                tested+=1
            if r>0:
                need(slack==q-r-2, 'paired slack')
    need(possible=={22:6,28:196,29:6,30:6,35:204} and classes=={1:16,2:180},'census')
    for i,j in it.product(range(5),repeat=2):
        if i+j>=2:
            need(order_price((7*i,7*j))>5*(i+j), 'ordinary collision')
    # Independent contact-matrix coverage at 28: for each row place up to two
    # complete blocks at each end, and one shared inactive column away from them.
    matrices=excluded=0
    for r,a,b in sig:
        if r or order_price(a)+order_price(b)+5*sum((28-x-y)//7 for x,y in zip(a,b))!=78:
            continue
        for i,j,k,l in it.product(range(4),repeat=4):
            da=list(a)
            db=list(b)
            da[i]+=7
            db[j]+=7
            if any(sum(v>0 for v in z)>2 for z in (da,db)):
                continue
            mid=[7*((v==k)+(v==l)) for v in range(4)]
            rest=[28-x-y-z for x,y,z in zip(da,db,mid)]
            if min(rest)<0:
                continue
            matrices+=1
            total=order_price(da)+order_price(db)+order_price(mid)+5*sum(rest)//7
            excluded+=total>78
    need(matrices==excluded and excluded>100,'contact matrices')
    return dict(signatures=len(sig),possible=sorted(possible.items()),ends=tested,
                single=classes[1],different=classes[2],collision_matrices=excluded)

def distinct():
    count=0
    for a,b in it.permutations(range(1,7),2):
        for z in range(1,7):
            mat=[[a*pow(z,a-1,7),b*pow(z,b-1,7)],
                 [a*(a-1)*pow(z,a-2,7),b*(b-1)*pow(z,b-2,7)]]
            need(determinant(mat)%7==a*b*(b-a)*pow(z,a+b-3,7)%7!=0,'two derivatives')
            count+=1
    failures=[]
    for j in range(1,20):
        for l in range(j):
            for eps in (0,1):
                if 7*l+eps>=6*j:
                    failures.append([j,l,eps])
    need(failures[0]==[6,5,1],'multiplicity six')
    # P=(T-1)^6, U=(T-1)^5, V=-U; T U^7+T^2 V^7 = -T P^6 (mod 7).
    lhs=[0]*39
    rhs=[0]*39
    for i in range(6):
        c=math.comb(5,i)*(-1)**(5-i)
        lhs[7*i+1]+=c
        lhs[7*i+2]-=c
    for i in range(37):
        rhs[i+1]=-math.comb(36,i)*(-1)**(36-i)
    need(all((x-y)%7==0 for x,y in zip(lhs,rhs)) and sum(rhs)==0, 'strict countermodel')
    return dict(derivatives=count,first_failure=failures[0])

def partitions(n,low=1):
    if n==0:
        yield ()
    for i in range(low,n+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest

def single():
    roots=[x for x in range(7) if (x**6-(x+1)**6)%7==0]
    need(len(roots)==5 and all(6*(x**5-(x+1)**5)%7 for x in roots), 'five values')
    tested=0
    for d in range(1,5):
        for profile in it.product(list(partitions(d)),repeat=5):
            indices=sum(profile,())
            if sum(e-1 for e in indices)<=2*d-2:
                need(sum((2*e-1)%7!=0 for e in indices)>2, 'critical fibres')
            tested+=1
        need(20*d-1>21*d-6,'reduced W')
        for x,y in it.product(range(-1,d),repeat=2):
            need((x-y)%7!=0 or x==y, 'log orders')
        for x,y in it.product(range(1,d+2),repeat=2):
            need((x-y)%7!=0 or x==y,'log infinity')
    n_profiles=[]
    finite=0
    for n in range(1,5):
        options=[]
        for l in range(1,n+1):
            for j in range(-4,n+1):
                if j and j-3==n+3*l-6:
                    need((l,j)==(1,n) and l*j*j%7,'infinity')
                    options.append([l,j])
        need(options==[[1,n]],'one jump')
        for a,b in it.product(range(n+1),range(n)):
            if a==b==0:
                continue
            finite+=1
            if not a:
                need(3*b+3>n,'unshared Q')
            elif a!=b:
                need((a-b)*a*a%7!=0 and ((-a-3==3*b-4*a)==(a==b+1)),'unequal')
            else:
                need(a*(a+1)%7 and -a-2!=-a,'equal')
        # V=T^(i-2n+2), R=T^-1 gives -(i-2n+3) T^(i-2n).
        allowed=[]
        for i in range(8):
            e=i-2*n+2
            if e==-1:
                continue
            if (-1-e)%7==0 or e-2==4-n:
                allowed.append(i)
                need(i>=n+4,'K order')
        n_profiles.append(allowed)
    need(n_profiles==[[5,6],[6],[7],[]],'K list')
    duties=[]
    for part in partitions(4):
        duties.append(sum(n+4 for n in part))
        need(duties[-1]>4+3,'K degree')
    # Order test for (9), P=T^n, Q=T^(n-1), u=1/P, v=-1/T.
    for n in range(1,5):
        need(n*n%7 and -n-3==3*(n-1)-4*n,'monomial W')
    return dict(critical_profiles=tested,orders=finite,K_indices=n_profiles,K_totals=duties)

def paired():
    # The normalized Euler Wronskian retains the mixed-square term when
    # its mixed logarithmic difference is a unit.
    for r in (1,2,-1,-2):
        for i in range(-4,5):
            need((i*(i-r)%7==0)==(i in (0,r)), 'resonant exponents')
    local=[]
    for a,b,s in it.product(range(5),range(5),range(2)):
        left=s+3*b-4*a
        right=s+3*a-4*b
        if left>=-a-2 and right>=-b-2:
            need(3*abs(a-b)<=2+s, 'jump inequality')
            local.append((a,b,s))
    # At one radius with four nonzero roots on each side, the multiplicity
    # budgets agree, and at most one distinct root can carry the slack.
    cases=[]
    for r in (1,2):
        options=set()
        for part in partitions(4):
            for hit in range(-1,len(part) if r==1 else 0):
                if all(e-(i==hit) not in (1,2) for i,e in enumerate(part)):
                    options.add(part)
        need(options==({(4,),(1,3)} if r==1 else {(4,)}),'contact list')
        cases.append(sorted(options))
    # Independent jets represented by truncated power series with integral
    # coefficients of 1,z,z^2 over Q. T -> t+z. The degree <= 5 identities
    # after clearing (T-1)^4 are checked at 18 exact arguments.
    def mul(a,b):
        return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3))
    witness=[]
    for r in (1,2):
        mismatch=0
        for t in range(2,20):
            x=Q(t)
            z=x-1
            v=(z**-2,-2*z**-3,3*z**-4)
            T=(x,1,0)
            u=mul(T if r==1 else mul(T,T),v)
            def euler(jet,twist):
                return (1+twist)*x*jet[1]+2*x*x*jet[2]
            S=(4-2*r)*x+2*(r+1)
            target=x*S/z**4
            need(euler(v,r)==target and euler(u,-r)==x**r*target, 'mixed log')
            if t%7 not in (0,1):
                err=euler(u,0)-x**r*target
                mismatch+=int(err.numerator%7!=0)
        need(mismatch>0,'omitted quadratic')
        witness.append(mismatch)
    for r,x,y,z in it.product((1,2),range(7),range(7),range(7)):
        # Rows of log jets at one point, with first difference of order 7.
        # The coefficient of the determinant divided by 7 reduces to r(rx-y).
        mat=[[1,1,1],[0,7*x,r],[0,7*y+(7*x)**2,7*z+r*r]]
        need(determinant(mat)//7%7==r*(r*x-y)%7, 'mixed determinant')
    return dict(local=len(local),multiplicities=cases,omission_mismatches=witness,
                log_jets=2*7**3,exact_points=36)

def powers():
    n,q,t=1,9,143
    k6=(8*(q+1)*n).bit_length()
    k7=n+(k6+1)*n+k6
    k8=k6+2*k7+4
    k9=16*n*k8*(t+1)
    exponent=2*((k9+3+k6+1)//2)
    need(exponent==99082 and 8>6 and exponent>421,'cutoff')
    # Formal implication coverage under the paper hypotheses of the report.
    rules=[({'V'},'27'),({'V'},'signed'),({'V'},'rational'),({'18'},'23'),
           ({'23'},'I'),({'27'},'quadrant'),({'27'},'nat'),
           ({'06'},'signed'),({'06'},'rational'),
           ({'signed','rational','I','quadrant','nat'},'22'),({'22'},'I')]
    def closure(*args):
        seen=set(args)
        for _ in rules:
            for premise,result in rules:
                if premise<=seen:
                    seen.add(result)
        return seen
    need({'signed','rational','quadrant','nat'}<=closure('V') and
         '22' in closure('V','I') and '22' not in closure('V') and
         '22' in closure('V','23') and '22' in closure('06','18','27') and
         'I' in closure('22'),'conjunctions')
    return dict(exponent=exponent,under_V=sorted(closure('V')))


def mutations(files):
    import inspect
    # Alter exact binder text in memory after the byte checks. Require rejection
    # at the individual line, never count a generic hash failure.
    caught=[]
    for name,pairs in FRAG.items():
        for line,fragment in pairs:
            copy=dict(files)
            lines=files[name].decode().splitlines(keepends=True)
            lines[line-1]=lines[line-1].replace(fragment,'∅')
            copy[name]=''.join(lines).encode()
            label=f'{name}:{line}:{fragment}'
            try:
                bind(copy)
            except Reject as e:
                need(str(e)==label,'wrong literal rejection '+str(e))
                caught.append(label)
            else:
                raise Reject('survived '+label)
    binders=len(caught)
    # Each edit below changes the implementation of one finite calculation.
    # Only locally defined functions and fixed strings are used as code.
    edits=[
        (sieve,'i^s','i','orbit count'),
        (sieve,'(t,t^1)','(0,1)','V4'),
        (sieve,'(i,g,(1,1,1))','(i,(0,1,2),(1,1,1))','S3'),
        (sieve,'(0,(0,),(2,))','(0,(0,),(1,))','multiplicity'),
        (sieve,'a*a+16','a*a+4','first order'),
        (sieve,'mu[d]*vv[d]','abs(mu[d])*vv[d]','Selberg main'),
        (sieve,'den[math.lcm(i,j)]','den[math.gcd(i,j)]','Selberg main'),
        (cusp,'479-9','479-60','Weil'),
        (cusp,'sigma=2*','sigma=3*','curvature'),
        (cusp,'a**k-a','a**k+a','shear'),
        (product_test,'k=8*n+1','k=2*n+1','margin'),
        (product_test,'(k-2)*','(k-1)*','margin'),
        (product_test,'3*c/16','3*c/12','saving'),
        (product_test,'2*j+k','2*j','Vandermonde'),
        (contacts,'1<=sum(x>0','0<=sum(x>0','signatures'),
        (contacts,'cost=5*','cost=4*','28 equality'),
        (contacts,'slack=3*m-6','slack=3*m-5','28 equality'),
        (distinct,'b*(b-1)*pow','b*(b+1)*pow','two derivatives'),
        (distinct,'7*l+eps>=6*j','7*l+eps>=5*j','multiplicity six'),
        (distinct,'lhs[7*i+2]-=c','lhs[7*i+2]+=c','strict countermodel'),
        (single,'x**6-(x+1)**6','x**5-(x+1)**5','five values'),
        (single,'20*d-1','20*d-2','reduced W'),
        (single,'j-3==n+3*l-6','j-3==n+3*l-5','one jump'),
        (single,'e=i-2*n+2','e=i-2*n+3','K order'),
        (single,'if e==-1','if e==-9','K order'),
        (single,'sum(n+4','sum(n+3','K degree'),
        (paired,'i*(i-r)%7','i*i%7','resonant exponents'),
        (paired,'e-(i==hit)','e','contact list'),
        (paired,'(1+twist)*x','(1+0)*x','mixed log'),
        (paired,'7*z+r*r','7*z','mixed determinant'),
        (powers,'(8*(q+1)*n)','(4*(q+1)*n)','cutoff'),
        (powers,"({'V'},'signed')","({'I'},'signed')",'conjunctions'),
        (powers,"({'23'},'I')","({'22'},'I')",'conjunctions')]
    for fn,src,dst,expected in edits:
        raw=inspect.getsource(fn)
        need(raw.count(src)==1, 'mutation target '+src)
        scope=dict(globals())
        exec(compile(raw.replace(src,dst),'<finite control>','exec'),scope)
        try:
            scope[fn.__name__]()
        except Reject as e:
            need(str(e)==expected, f'wrong {fn.__name__} edit {src}: {e} vs {expected}')
            caught.append([fn.__name__,src,dst,str(e)])
        else:
            raise Reject('survived '+src)
    return dict(binders=binders,math=len(edits),rejected=len(caught),
                survived=0,trace=sha(encoded(caught)))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[2])
    ap.add_argument('--work',type=Path,required=True)
    ap.add_argument('--selftest',action='store_true')
    args=ap.parse_args()
    files=custody(args.root)
    key=sha(encoded([PIN,TAR,TREE,ARROWS,sha(Path(__file__).read_bytes())]))
    folder=args.work/key
    folder.mkdir(parents=True,exist_ok=True)
    print('archive',PIN,TREE,'41 members + 2 arrows','checkpoint',key,flush=True)
    vector={}
    for fn in (sieve,cusp,product_test,contacts,distinct,single,paired,powers):
        name=fn.__name__
        journal=folder/(name+'.jsonl')
        result=None
        if journal.is_file():
            for line in journal.read_bytes().splitlines():
                if not line:
                    continue
                try:
                    record=json.loads(line)
                except (ValueError,UnicodeError):
                    continue
                if isinstance(record,dict) and 'result' in record and record.get('sha')==sha(
                        encoded([key,name,record['result']])):
                    result=record['result']
        resumed=result is not None
        if not resumed:
            result=fn()
            with journal.open('ab') as f:
                f.write(b'\n'+encoded(dict(result=result,sha=sha(encoded([key,name,result]))))+b'\n')
        vector[name]=result
        print('resumed' if resumed else 'computed',name,encoded(result).decode(),flush=True)
    if args.selftest:
        vector['mutations']=mutations(files)
        print('mutations',encoded(vector['mutations']).decode(),flush=True)
    print('vector',sha(encoded(vector)),flush=True)

if __name__=='__main__':
    main()
