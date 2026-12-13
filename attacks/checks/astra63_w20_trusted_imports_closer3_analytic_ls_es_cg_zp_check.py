#!/usr/bin/env python3
"""Exact finite controls for the Wave 20 closer. Standard library only.

python3 -B <this file> --state <fresh-or-resumed-directory>
Add --through NAME to stop after a stage, --bind ROOT for source custody only.
Stage receipts are content-addressed. Reruns reuse complete validated receipts.
No proof search, Lean build, network calls or changes to any inputs.
"""
import argparse
import hashlib
import itertools as it
import json
import math
import os
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import tarfile

TAR = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
MANIFEST = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
HASH = lambda b: hashlib.sha256(b).hexdigest()


def require(x, label):
    if not x:
        raise ValueError(label)


def bind(root):
    a = root / "attacks/wave-15r/statements_only.tar"
    require(HASH(a.read_bytes()) == TAR, "tar")
    with tarfile.open(a) as archive:
        files = [i for i in archive if i.isfile()]
        names = [Path(i.name).name for i in files]
        source = root / "statements_only/statements_only"
        require(len(files) == len(set(names)) == 41 and
                set(names) == {x.name for x in source.glob("*.lean")}, "members")
        for i, name in zip(files, names):
            require(archive.extractfile(i).read() == (source / name).read_bytes(), name)
    tr = root / "trusted_imports"
    manifest = (tr / "MANIFEST.json").read_bytes()
    require(HASH(manifest) == MANIFEST, "manifest")
    entries = json.loads(manifest)["files"]
    for name, entry in entries.items():
        data = (tr / name).read_bytes()
        require(len(data) == entry["bytes"] and HASH(data) == entry["sha256"], name)
    print(json.dumps(dict(members=len(files), imports=len(entries), tar=TAR, manifest=MANIFEST)))


class Tests:
    def __init__(self):
        self.n = 0
        self.dead = []

    def check(self, pred):
        require(pred, f"positive check {self.n + 1}")
        self.n += 1

    def reject(self, name, predicate, genuine, mutant):
        self.check(predicate(genuine))
        require(not predicate(mutant), "survived " + name)
        self.dead.append(name)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, math.isqrt(n) + 1))


def symm(subset):
    a = [1]
    for x in subset:
        a = [u + x * v for u, v in zip(a + [0], [0] + a)]
    return a


def cube(t):
    p, step = 2236133941, 223092870
    primes = [p + step*j for j in range(16)]
    for j, q in enumerate(primes):
        t.reject("composite_%d" % j, prime, q, q + 1)
    energy = sum(u*u for u in Counter(a+b for a in primes for b in primes).values())
    t.check(energy == (2*16**3+16)//3)
    windows = [(j-i+1, i, j) for i in range(16) for j in range(i,16)
               if primes[j] <= 2*primes[i]]
    t.reject("dyadic", lambda pair: primes[pair[1]] <= 2*primes[pair[0]], (3,15), (0,15))
    prod = lambda s: math.prod(primes[i] for i in s)
    identities = [((0,5),(4,11),(1,2),(3,14)), ((0,4,5),(8,9,13),(1,2,6),(7,11,12))]
    for j,(a,b,c,d) in enumerate(identities):
        t.check(len(set(a+b+c+d)) == sum(map(len,(a,b,c,d))))
        t.reject("elementary_%d"%j, lambda v: [x+y for x,y in zip(symm(a),symm(b))] ==
                 [x+y for x,y in zip(symm(c),symm(v))], d, d[:-1]+(10,))
        t.check(prod(a)+prod(b) == prod(c)+prod(d))
    # Repeated equal-size core. Block i is omitted only by summand i.
    rows = []
    for h, length in [(2,1),(2,2),(2,3),(3,1),(3,2),(4,2)]:
        m = 16 - h * length
        sets = list(it.combinations(range(m), m//2))
        inputs = list(map(prod, sets))
        blocks = [tuple(range(m+i*length,m+(i+1)*length)) for i in range(h)]
        masks = [prod(sum((b for j,b in enumerate(blocks) if i != j), ())) for i in range(h)]
        losses = []
        for i, block in enumerate(blocks):
            mod = prod(block)
            ok = lambda v: all(math.gcd(v[i], primes[j]) == 1 and
                               all(w % primes[j] == 0 for u,w in enumerate(v) if u != i)
                               for j in block)
            t.reject("mask_%d_%d_%d"%(h,length,i),ok,masks,
                     [a*primes[block[0]] if b==i else a for b,a in enumerate(masks)])
            counts = Counter(x % mod for x in inputs)
            losses.append([len(counts), sum(z*z for z in counts.values()) - len(sets)])
            for q in block:
                for sub,x in zip(sets,inputs):
                    t.check((x - (-step)**len(sub)*math.prod(q-j for j in sub)) % primes[q] == 0)
        # Independently compute the h=2 sum energy by exact equality of differences.
        if h == 2 and length >= 2:
            diff = Counter((x-y)//masks[1] for x in inputs for y in inputs
                           if (x-y) % masks[1] == 0)
            exact = sum(diff.get((y-x)//masks[0],0) for x in inputs for y in inputs
                        if (x-y) % masks[0] == 0)
            t.check(len(inputs)**2 <= exact <= math.prod(len(inputs)+z[1] for z in losses))
        else:
            exact = None
        rows.append([h,length,len(sets),losses,exact])
    # All product identities of one core separated by consecutive tests, irrespective of primes.
    first = []
    for m in range(2,17):
        subs = list(it.combinations(range(m),m//2))
        groups = [subs]
        for j in range(m,2*m+1):
            nxt = []
            for g in groups:
                buckets = {}
                for s in g:
                    buckets.setdefault(math.prod(j-i for i in s),[]).append(s)
                nxt.extend(z for z in buckets.values() if len(z)>1)
            if not nxt:
                first.append(j-m+1)
                break
            groups = nxt
        t.check(len(first) == m-1)
    return dict(energy=energy, windows=[z for z in windows if z[0]==max(windows)[0]],
                rows=rows, least_separators=first)


def chebyshev(k,x):
    a,b = 1,x
    for _ in range(k):
        a,b = b,2*x*b-a
    return a


def bounds(t):
    for i,r in enumerate([4,9,16,32,63,64,65,128,256,1000,4096,10000]):
        k = math.isqrt(r-1)+1
        b = (2*r).bit_length()
        t.reject("isolation_%d"%i, lambda x: chebyshev(x,Q(r+1,r-1))>r, k*b, 1)
        t.check(chebyshev(k,Q(r+1,r-1)) >= 2)
    for r in range(3,40):
        for i in range(r-2):
            v = [Q(1,math.prod(j-x for j in (r,r+1,r+2))) for x in range(i+2)]
            t.check(v[-1] > max(v[:-1]))
        t.check(math.comb(r,r//2)*(r+1)>=2**r)
    for h in range(2,130):
        for u in (1,2,3,50,301):
            r = (128*h*h*u)**4
            k = math.isqrt(r-1)+1
            size = k*(2*r).bit_length()+2
            t.check(h*size + (r+1).bit_length() < Q(r,2*h*u))
    return dict(form="integer lower bounds and rational isolation", parameters=128*5)


def permul(g,h):
    return tuple(g[i] for i in h)


def inv(g):
    return tuple(g.index(i) for i in range(len(g)))


def cyclic(g):
    h = tuple(range(len(g)))
    out = []
    while h not in out:
        out.append(h)
        h = permul(g,h)
    return out


def rank(a):
    a = [list(map(int,row)) for row in a]
    n = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(n,len(a)) if a[i][j]),None)
        if pivot is None:
            continue
        a[n],a[pivot] = a[pivot],a[n]
        for i in range(n+1,len(a)):
            if a[i][j]:
                x,y = a[n][j],a[i][j]
                row = [x*c-y*d for c,d in zip(a[i],a[n])]
                z = math.gcd(*row) or 1
                a[i] = [v//z for v in row]
        n += 1
    return n


def a5(t):
    group = [g for g in it.permutations(range(5)) if
             sum(x>y for i,x in enumerate(g) for y in g[i+1:])%2 == 0]
    t.check(len(group)==60)
    blue = {permul(permul(g,(1,2,3,4,0)),inv(g)) for g in group}
    def cls(g):
        return {1:0,2:1,3:2,5:3+int(g not in blue)}[len(cyclic(g))]
    index = [[cls(permul(inv(g),h)) for h in group] for g in group]
    t.check(Counter(index[0])==dict(enumerate([1,15,20,12,12])))
    blocks = [[group.index(tuple(int(c)-1 for c in str(i))) for i in row] for row in
              [(12345,13254,24531,25413),(12345,12453,23514,24531)]]
    weights = [(7,5,-7,-5),(5,7,-7,-5)]
    def quad(block,clsnum):
        return sum(a[i]*a[j] for a in weights for i,g in enumerate(block)
                   for j,h in enumerate(block) if index[g][h]==clsnum)
    for i,b in enumerate(blocks):
        for j,c in enumerate(([37,35,0,-36,-36],[37,0,35,-36,-36])[i]):
            t.reject("fourpoint_%d_%d"%(i,j),lambda u: quad(b,j)==8*u,c,c+1)
    def matrix(vals,shift):
        return [[vals[v]+shift*(i==j) for j,v in enumerate(row)] for i,row in enumerate(index)]
    def avg(m,p,z,w):
        return (2*(m+3*p+4*z+5*w),2*(m-p+w),2*(m+z-w),2*m+p-2*z,2*m+p-2*z)
    records=[]
    for i,(m,x,y,z,w) in enumerate([(5,3,3,-3,1),(5,3,3,3,1),(1,3,3,-1,5),
                                    (1,1,1,-1,0),(1,-1,1,0,1)]):
        p=x+y
        v=avg(m,p,z,w)
        t.check(min(m,m+z,p,p+z,w,x+z+w,y+z+w)>=0)
        rr=rank(matrix(v,90))
        t.reject("rank_%d"%i,lambda s: s==rr,44 if z==-3 else 60,60 if z==-3 else 44)
        for j in range(1,m+1):
            t.check(rank(matrix(v,30*j))==(44 if j==-z else 60))
        records.append([m,x,y,z,w,p+4*z+3*w,rr])
    # For reg - 5*chi4 enumerate all four-point diagonal dominance gaps.
    v = (40,0,-5,5,5)
    count = 0
    slack = 60
    for sub in it.combinations(range(60),4):
        slack = min(slack, min(v[0]-sum(abs(v[index[i][j]]) for j in sub if j!=i) for i in sub))
        count += 1
    t.check(slack==25 and count==math.comb(60,4))
    n=0
    for m,x,y,z,w in it.product(range(6),range(-5,6),range(-5,6),range(-5,6),range(6)):
        p=x+y
        if min(m,m+z,p,p+z,w,x+z+w,y+z+w)<0:
            continue
        r=p+4*z+3*w
        v=avg(m,p,z,w)
        t.check(sum(c*quad(b,j)*v[j] for c,b in zip((3,4),blocks)
                    for j in range(5))==16*420*r)
        t.check(r==3*((m+z+w)-m)+p+z)
        t.check((r>=0)==all(z!=-j for j in range(1,m+1) if 4*j>p+3*w))
        n+=1
    return dict(vectors=records,all_fours=count,min_margin=slack,grid=n)

def number_fields(t):
    def idx(g):
        unseen=set(range(len(g)))
        k=0
        while unseen:
            i=next(iter(unseen))
            k+=1
            while i in unseen:
                unseen.discard(i)
                i=g[i]
        return len(g)-k

    def group(n,gens):
        s={tuple(range(n))}
        for _ in range(math.factorial(n)):
            more={permul(g,h) for g in s for h in gens}-s
            if not more:
                break
            s.update(more)
        return s

    answers={}
    for n,extra,name,size,mi in [
        (4,[(1,2,3,0)],"C4",4,2),(4,[(1,0,3,2),(2,3,0,1)],"V4",4,2),
        (4,[(1,2,3,0),(0,3,2,1)],"D4",8,1),(4,[(1,2,0,3),(1,0,3,2)],"A4",12,2),
        (4,[(1,2,3,0),(1,0,2,3)],"S4",24,1),
        (5,[(1,2,3,4,0)],"C5",5,4),(5,[(1,2,3,4,0),(0,4,3,2,1)],"D5",10,2),
        (5,[(1,2,3,4,0),(0,2,4,1,3)],"F20",20,2),
        (5,[(1,2,3,4,0),(1,2,0,3,4)],"A5",60,2),
        (5,[(1,2,3,4,0),(1,0,2,3,4)],"S5",120,1)]:
        gs=group(n,extra)
        t.check(len(gs)==size and len({g[0] for g in gs})==n)
        v=min(idx(g) for g in gs if idx(g)>0)
        t.reject(name,lambda a:v==a,mi,mi+1)
        answers[name]=v
    for p in (3,5,7,11,13,17,19):
        tau=Q(1,2)-Q(1,2*p)
        t.reject("endpoint_%d"%p,lambda g:2*tau/(p-1)<=Q(1,g+1),p-1,p)
        for f in range(1,30):
            t.check(p**f>=f+1)
        t.check((1+tau)*Q(2,p-1)==Q(2,p-1)+Q(1,p))
    # Conductor and character decompositions for the affine groups.
    for n in (5,7,11,13):
        for j in range(2,n):
            v=tuple((x*j)%n for x in range(n))
            order=len(cyclic(v))
            t.check(idx(v)==(n-1)*(order-1)//order)
    for d in range(2,65):
        for g in range(d,70):
            t.check(7*((d+1)*g+4)**4+6*g < (g+2)**27)
        for ell in range(1,12):
            k=32*d*ell
            t.check(Q(2*d*ell,k)<Q(1,2))
    return answers


def heights(t):
    for n in range(1,81):
        # Bernoulli floor on a uniform mesh, including the diagonal.
        b=sum(Q(k*k,n*n)-Q(k,n)+Q(1,6) for k in range(n))
        t.check(b/n==Q(1,6*n*n))
    for i,c in enumerate([1,2,3,4,6,12]):
        t.check(12%c==0)
        if c>1:
            t.reject("component_%d"%i,lambda u:u%c==0,12,13)
    for j in range(1,17):
        t.check(Q(47,48)-Q(1,3)-Q(1,2)==Q(7,48))
        t.reject("packing_%d"%j, lambda b: math.isqrt(b*j) >= 2*j, 4*j, 4*j-1)
        x=2**j
        t.check(Q(47,48)-Q(11,12)==Q(1,16))
        t.check(144*(6*x)**2==(72*x)**2)
        for u in range(1,16):
            b=16*x
            t.check(math.isqrt(b*u)**2>=4*x*u)
    # Inverse Cartan diagonal of a D-type fork.
    for k in range(5,24):
        a=[[2*int(i==j) for j in range(k)] for i in range(k)]
        for i in range(k-2):
            j=i+1
            a[i][j]=a[j][i]=-1
        # D_k has fork at k-3, leaves k-2 and k-1.
        a[k-3][k-1]=a[k-1][k-3]=-1
        for j in (0,k-2,k-1):
            v=[Q(min(i+1,j+1)) if i<k-2 and j==0 else
               Q(1,2) if j==0 else Q(i+1,2) if i<k-2 else
               Q(k,4) if i==j else Q(k-2,4) for i in range(k)]
            t.check([sum(a[i][r]*v[r] for r in range(k)) for i in range(k)]==
                    [int(i==j) for i in range(k)])
    return dict(abc_witt_exponent=64000*48,diagrams=19)


def frames(t):
    # sl2: [J,H]=2S/2, [J,S]=-2H/2 on the noncompact plane.
    # A=[[0,-1],[1,0]], A(1,-i)=i(1,-i). Mixed mu=-iJ.
    u=(1,-1j)
    v=(-u[1],u[0])
    t.check(v==tuple(1j*x for x in u))
    t.check(tuple(1j*x for x in v)==tuple(-x for x in u))
    for s in range(1,9):
        for d in range(2,15):
            r=(s+1)*(d-1)+2
            t.check(r==d+s*(d-1)+1)
            t.check(r<=max(d,s+1)*(max(d,s+1)-1)+2)
            if d==s+1:
                t.reject("tag_%d"%s,lambda q:q==d+s*(d-1)+1,r,r-1)
    # Veronese of a conic on the affine chart: a degree-b hyperplane section
    # gives 2b points in a space of dimension 2b+1.
    for b in range(1,10):
        rows=[[x**i for i in range(2*b+1)] for x in range(2*b+1)]
        t.reject("rank_conic_%d"%b,lambda a:rank(a)==2*b+1,rows,rows[:-1]+rows[:1])
        t.check(rank(rows[:-1])==2*b)
    return dict(sl2=1,receiver_3_4=14,conic_cases=9)


STAGES={"cube":cube,"bounds":bounds,"a5":a5,"fields":number_fields,
        "heights":heights,"frames":frames}


# Additional controls. The first six stages also have a separately sealed v1 run.
def extension_tests(t):
    windows=[]
    for start in (2,3):
        ps=[2236133941+223092870*i for i in range(start,start+13)]
        t.check(ps[-1]<2*ps[0] and all(map(prime,ps)))
        t.check(sum(x*x for x in Counter(a+b for a in ps for b in ps).values())==1469)
        for h,length in [(2,1),(2,2),(3,1),(3,2),(4,2)]:
            m=len(ps)-h*length
            prefix=[math.prod(sub) for sub in it.combinations(ps[:m],m//2)]
            tests=[math.prod(ps[m+i*length:m+(i+1)*length]) for i in range(h)]
            masks=[math.prod(tests)//z for z in tests]
            bins=[Counter(x%z for x in prefix) for z in tests]
            energies=[sum(n*n for n in b.values()) for b in bins]
            t.check(all((len(b)==len(prefix))==(e==len(prefix))
                        for b,e in zip(bins,energies)))
            t.reject("dyadic_mask_%d_%d_%d"%(start,h,length),
                     lambda a: all(math.gcd(z,w)==1 for z,w in zip(tests,a)),
                     masks, masks[1:]+masks[:1])
            # Compute the full sum histogram for all separated boxes and h=2.
            ne=None
            if h==2 or all(e==len(prefix) for e in energies):
                hist=Counter(sum(x*y for x,y in zip(row,masks))
                             for row in it.product(prefix,repeat=h))
                ne=[len(hist),sum(q*q for q in hist.values())]
                t.check(ne[1]<=math.prod(energies))
                t.check(ne[0]*math.prod(energies)>=len(prefix)**(2*h))
                if all(e==len(prefix) for e in energies):
                    t.check(ne[0]==ne[1]==len(prefix)**h)
            windows.append([start,h,length,len(prefix),energies,ne])
    for n in [8,12,16,28,32,64,100,128,256,1024]:
        h=n//8
        # Sum the graded restriction ranks independently, including base normal.
        loss=sum(2*n*(i+1) for i in range(h))
        t.check(loss==n*h*(h+1))
        t.reject("diagonal_%d"%n,lambda r:h*r-loss>=Q(n*r,64), n*n, n)
        t.check(5*n*n+1-2*n>2*n*n and 2*n*n*2*n<n**5)
    for e in [(1,1),(2,2),(2,4),(3,6),(1,2,3),(2,4,6),(2,3,4)]:
        g=math.gcd(*e)
        primitive=tuple(a//g for a in e)
        t.reject("primitive_"+"".join(map(str,e)),
                 lambda v:math.gcd(*v)==1 and all(a*v[0]==e[0]*b for a,b in zip(e,v)),
                 primitive,tuple(2*a for a in primitive))
        for f in it.product(range(1,4),repeat=len(e)):
            step=sum(a*b for a,b in zip(primitive,f))
            t.check(step*g==sum(a*b for a,b in zip(e,f)))
            for a in it.product(range(5),repeat=len(e)):
                t.check((all(j*a[0]==i*e[0] for i,j in zip(a,e)))==
                        any(a==tuple(k*x for x in primitive) for k in range(5)))
    for a,b in [(2,3),(3,5),(5,8),(7,11),(13,17)]:
        # Character (a,b) cuts the quotient by (b,-a).
        t.reject("quotient_%d"%a,lambda v: v[0]*b==a*v[1] and math.gcd(*v)==1,
                 (a,b),(a,-b))
        x=pow(a,-1,b)
        y=(1-x*a)//b
        t.check(x*a+y*b==1)
        for N in range(1,9):
            for u,v in it.product(range(N),repeat=2):
                k= N//math.gcd(N,a*u+b*v)
                t.check(k==next(j for j in range(1,N+1) if (j*(a*u+b*v))%N==0))
    return dict(windows=windows,primitive_rays=7,torus_quotients=5)


STAGES["extensions"]=extension_tests


def cubic_quartic(t):
    # All monic cubics, including every discriminant-zero specialization.
    samples=singular=0
    for p in (3,5,7,11,13,17,19,23,29,31):
        squares={a*a%p for a in range(p)}
        for a,b,c in it.product(range(p),repeat=3):
            vals=[(((x+a)*x+b)*x+c)%p for x in range(p)]
            pos=sum(v in squares for v in vals)
            neg=sum((-v)%p in squares for v in vals)
            zeros=vals.count(0)
            delta=(a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c)%p
            # Hasse if nonsingular, otherwise a linear character up to one root.
            for n in (pos,neg):
                t.check((2*n-p-zeros)**2 <= (4*p if delta else 1))
            singular+=int(not delta)
            samples+=1
    for p in (163,167,173,179,181,191,193,197):
        t.check(prime(p))
        ok=lambda deg: (2*sum(pow(x,deg,p) in {i*i%p for i in range(p)}
                              for x in range(p))-p)**2 <= 12**2*p
        t.reject("odd_degree_%d"%p,ok,3,4)
    # Dyadic weights on the determinant-one section, in binary logarithms.
    cells=0
    for h in range(1,15):
        for b in range(0,2*h+1):
            for c in range(-2*h,1):
                for d in range(c,2*h+1):
                    e=-c-d
                    if e<d:
                        continue
                    z=(c,d,e)
                    w=[[h+j+z[k]+z[l] for k in range(3) for l in range(k,3)]
                       for j in (-b,b)]
                    if min(w[1][0],w[0][2],w[0][3])<0:
                        continue
                    cells+=1
                    t.check(b<=h and c>=-h and e<=2*h)
                    t.check(sum(map(sum,w))==12*h)
                    t.check(sum(max(0,-x) for row in w for x in row)<=2*b+e-d)
        # Both missing directions occur in the admissible extremal box.
        b=h//2
        c=-h//2
        d=0
        e=-c
        deficit=sum(max(0,b-h-c-x) for x in (c,d))
        if h>=2:
            t.reject("shear_budget_%d"%h,lambda a:a>=deficit,2*b+e-d,0)
    # The nontrivial signs on the three opposite-edge lines multiply to 1.
    lines=[(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]
    for g in it.permutations(range(4)):
        images=[tuple(x[i] for i in g) for x in lines]
        signs=[x[0] for x in images]
        induced=[lines.index(tuple(x[0]*y for y in x)) for x in images]
        t.check(sorted(induced)==[0,1,2] and math.prod(signs)==1)
        t.check(sum(signs[i] for i in range(3) if induced[i]==i)==
                sum(g[i]==i for i in range(4))-1)
    for k in range(1,300):
        divs=[i for i in range(1,k+1) if k%i==0]
        coeff=sum((0,1,-1)[i%3] for i in divs)
        fac=[p for p in divs if prime(p)]
        if all(p%3==1 and k%(p*p) for p in fac):
            t.check(coeff==2**len(fac))
        t.check(coeff>=0)
    return dict(monic_cubics=samples,repeated_root_cases=singular,quartic_cells=cells)


STAGES["cubic_quartic"]=cubic_quartic


def tetrahedral(t):
    base=(1,0,0,1)
    group=[x for x in it.product(range(3),repeat=4) if (x[0]*x[3]-x[1]*x[2])%3==1]
    def mul(x,y):
        a,b,c,d=x
        e,f,g,h=y
        return ((a*e+b*g)%3,(a*f+b*h)%3,(c*e+d*g)%3,(c*f+d*h)%3)
    def span(gens):
        result={base}
        todo=[base]
        while todo:
            x=todo.pop()
            for y in gens:
                z=mul(x,y)
                if z not in result:
                    result.add(z)
                    todo.append(z)
        return frozenset(result)
    subgroups=[span([])]
    for H in subgroups:
        for x in group:
            K=span(H|{x})
            if K not in subgroups:
                subgroups.append(K)
    t.check(len(group)==24 and len(subgroups)==15)
    theta={x:{1:2,2:-2,3:2,4:0,6:-2}[len(span([x]))] for x in group}
    u={H:Q(sum(theta[x] for x in H),len(H)) for H in subgroups}
    pairs=failures=0
    for H,K in it.product(subgroups,repeat=2):
        J=span(H|K)
        t.check(not H<=K or u[H]>=u[K])
        cost=u[H&K]+u[J]-u[H]-u[K]
        maximal=H<J and K<J and not any(H<L<J or K<L<J for L in subgroups)
        if maximal:
            pairs+=1
            t.check(cost>=0)
        if cost<0:
            t.check(len(H)==len(K)==3 and H!=K and len(J)==24)
            t.reject("sylow_pair_%d"%failures,lambda a:a==cost,-2,0)
            failures+=1
    t.check(failures==12)
    return dict(subgroups=len(subgroups),ordered_maximal_pairs=pairs,failures=failures)


STAGES["tetrahedral"]=tetrahedral


def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(",",":")).encode()


def save(path,data):
    # A torn receipt is ignored. Each new attempt has its own immutable path.
    record={"data":data,"digest":HASH(canonical(data))}
    with path.open("xb") as f:
        f.write(canonical(record)+b"\n")
        f.flush()
        os.fsync(f.fileno())


def run(root,stop):
    h=HASH(Path(__file__).read_bytes())
    path=root/h
    path.mkdir(parents=True,exist_ok=True)
    total=checks=0
    output=[]
    for name,stage in STAGES.items():
        i=0
        while True:
            target=path/f"{name}.{i}.json"
            if not target.exists():
                test=Tests()
                value=stage(test)
                data=dict(code=h,stage=name,result=value,checks=test.n,kills=test.dead)
                save(target,data)
                break
            try:
                record=json.loads(target.read_bytes())
                data=record["data"]
                if (record["digest"]==HASH(canonical(data)) and data["code"]==h
                        and data["stage"]==name and len(data["kills"])==len(set(data["kills"]))):
                    break
            except (ValueError,TypeError,KeyError):
                pass
            i+=1
        total+=len(data["kills"])
        checks+=data["checks"]
        output.append(data)
        print(name,data["checks"],len(data["kills"]),canonical(data["result"]).decode(),flush=True)
        if name==stop:
            break
    if len(output)==len(STAGES):
        require(total>=50,"mutation minimum")
    print("SUMMARY",len(output),checks,total,HASH(canonical(output)))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--state",type=Path)
    parser.add_argument("--through",choices=list(STAGES))
    parser.add_argument("--bind",type=Path)
    args=parser.parse_args()
    if args.bind is not None:
        bind(args.bind)
    if args.state is not None:
        run(args.state,args.through)
    elif args.bind is None:
        parser.error("provide --bind or --state")
