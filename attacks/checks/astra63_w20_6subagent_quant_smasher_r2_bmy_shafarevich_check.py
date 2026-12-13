#!/usr/bin/env python3
"""Wave 20 round two. Finite checks, including local contact and descent identities. Run with -B, --root DIR --work DIR.
The root contains attacks/wave-15r, statements_only and trusted_imports.
Interruptions preserve completed stages. Use a fresh work directory for a full replay.
Use --export-level7 DIR to write the five optional supplementary programs.
Only the finite calculations listed in the report are certified.
"""
import argparse
import hashlib
import json
import math
import os
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import tarfile
import time


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def require(ok, what):
    if not ok:
        raise ValueError(what)


def sources(root):
    tar = root / "attacks/wave-15r/statements_only.tar"
    mf = root / "trusted_imports/MANIFEST.json"
    expected = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
    manifest = "723d8d1e0fd8e11188454b8f9a281cf1aa343f9ca77464a35a37fc259e568b92"
    require(tar.stat().st_size == 346624 and digest(tar.read_bytes()) == expected, "tar")
    require(digest(mf.read_bytes()) == manifest, "manifest")
    actual = {}
    with tarfile.open(tar) as src:
        for entry in src:
            if not entry.isfile():
                continue
            p = Path(entry.name)
            require(p.parent == Path("statements_only") and p.suffix == ".lean", "member")
            data = src.extractfile(entry).read()
            require(p.name not in actual and data == (root / "statements_only" / p).read_bytes(), entry.name)
            actual[p.name] = digest(data)
    require(len(actual) == 41, "member count")
    files = json.loads(mf.read_bytes())["files"]
    need = ["EffectiveABC", "EffectiveVojta", "SharpHigherABC", "TruncatedVojta", "UnboundedVojta", "Schanuel"]
    for suffix in ["ComparatorChallenges/" + name + ".lean" for name in need] + ["docs/383.md", "docs/382.md"]:
        k = "openai_math_0a7d702b/" + suffix
        data = (mf.parent / k).read_bytes()
        require(len(data) == files[k]["bytes"] and digest(data) == files[k]["sha256"], suffix)
    return dict(tar=expected, members=len(actual), manifest=manifest, interfaces=len(need)+2)


class Test:
    """Compare the unchanged algorithm and one-error variants on the same oracle cases."""

    def __init__(self):
        self.count = 0
        self.killed = {}

    def ok(self, cond, label):
        require(cond, label)
        self.count += 1

    def challenge(self, label, cases, oracle, impl, variants):
        data = [(row, oracle(*row)) for row in cases]
        self.ok(bool(data), label)
        for row, correct in data:
            self.ok(impl(*row) == correct, (label, row, correct))
        for name, changes in variants.items():
            key = label + "/" + name
            require(key not in self.killed, key)
            for row, correct in data:
                got = impl(*row, **changes)
                if got != correct:
                    self.killed[key] = [str(row), str(correct), str(got)]
                    break
            else:
                raise ValueError("survived " + key)


def plus(*ps):
    return [sum(p[i] if i < len(p) else 0 for p in ps) for i in range(max(map(len, ps)))]


def mul(*ps):
    a = [1]
    for p in ps:
        if isinstance(p, int):
            p = [p]
        b = [0] * (len(a) + len(p) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(p):
                b[i+j] += x*y
        a = b
    return a


def deriv(a):
    return [j*a[j] for j in range(1, len(a))]


def rem(a, p=7):
    a = [x % p for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def radical(n):
    prod = 1
    for p in range(2, math.isqrt(n)+1):
        if n % p == 0:
            prod *= p
            while n % p == 0:
                n //= p
    return prod*n


def curve(p,a,b):
    sq={}
    for y in range(p):
        sq.setdefault(y*y%p,[]).append(y)
    pts=[(x,y) for x in range(p) for y in sq.get((x**3+a*x+b)%p,())]
    def add(P,Q):
        if P is None or Q is None:
            return Q if P is None else P
        x,y=P
        u,v=Q
        if x==u and (v+y)%p==0:
            return None
        if x==u:
            m=(3*x*x+a)*pow(2*y,-1,p)%p
        else:
            m=(v-y)*pow(u-x,-1,p)%p
        r=(m*m-x-u)%p
        return r,(m*(x-r)-y)%p
    def rep(n,P):
        R=None
        for _ in range(n):
            R=add(R,P)
        return R
    return pts,add,rep


def elliptic(t):
    p,a,b=211,1,189
    pts,add,rep=curve(p,a,b)
    P,Q=(2,58),(4,62)
    torsion={add(rep(i,P),rep(j,Q)) for i,j in product(range(7),repeat=2)}
    t.ok(len(torsion)==49 and all(rep(7,R) is None for R in torsion),"level")
    def neg(T):
        return (T[0],(-T[1])%p) if T else None

    def miller(R,T):
        # Successive line/vertical quotients for 1+1,...,6+1.
        A=R
        q=1
        for _ in range(6):
            x,y=A
            u,v=R
            X,Y=T
            C=add(A,R)
            if C is None:
                q=q*(X-x)%p
            else:
                m=((3*x*x+a)*pow(2*y,-1,p) if A==R else (v-y)*pow(u-x,-1,p))%p
                q=q*(Y-y-m*(X-x))*pow(X-C[0],-1,p)%p
            A=C
        require(q!=0 and A is None,"Miller evaluation")
        return q

    sample=[T for T in pts if T not in torsion and 0<T[1]<p//2][:9]
    t.ok(len(sample)==9,"odd samples")
    def odd(R):
        # Use evaluations at six pairs as coordinates in the odd space.
        values=[]
        for T in sample:
            u,v=add(T,neg(R))[0],add(neg(T),neg(R))[0]
            A,B=miller(R,T)**2,miller(R,neg(T))**2
            values.append([(math.comb(7,i)*(A*u**i-B*v**i)*pow(2*T[1],-1,p))%p for i in range(8)])
        for j,T in enumerate(sample[6:],6):
            weights=[math.prod((T[0]-U[0])*pow(S[0]-U[0],-1,p)
                      for U in sample[:6] if U!=S)%p for S in sample[:6]]
            t.ok(all(sum(weights[k]*values[k][i] for k in range(6))%p==values[j][i]
                     for i in range(8)),"odd interpolation")
        return values[:6]

    from functools import lru_cache
    @lru_cache(None)
    def bivector(R):
        c=odd(R)
        def bracket(i,j):
            # (u-v)*Q = ai(u)aj(v)-aj(u)ai(v)
            h=[[0]*7 for _ in range(7)]
            for x in range(6,-1,-1):
                for y in range(7):
                    h[x][y]=((h[x+1][y-1] if x<6 and y else 0)+
                              (c[i][x+1]*c[j][y]-c[j][x+1]*c[i][y]))%p
            def value(x,y):
                return h[x][y] if 0<=x<7 and 0<=y<7 else 0
            t.ok(all((value(x-1,y)-value(x,y-1)-c[i][x]*c[j][y]+c[j][x]*c[i][y])%p==0
                     for x,y in product(range(8),repeat=2)),"bracket division")
            return h
        return {(i,j):bracket(i,j) for i,j in combinations(range(6),2)}
    pairs=list(combinations(range(6),2))
    signs=[]
    for I in pairs:
        for J in pairs:
            if set(I)&set(J):
                continue
            K=tuple(sorted(set(range(6))-set(I)-set(J)))
            w=I+J+K
            signs.append((I,J,K,(-1)**sum(i>j for k,i in enumerate(w) for j in w[k+1:])))
    def rank(rows):
        m=0
        for j in range(len(rows)):
            k=next((i for i in range(m,len(rows)) if rows[i][j]),None)
            if k is None:
                continue
            rows[m],rows[k]=rows[k],rows[m]
            z=pow(rows[m][j],-1,p)
            v=[i*z%p for i in rows[m][j:]]
            for i in range(m+1,len(rows)):
                row=rows[i]
                x=row[j]
                if x:
                    row[j:]=[(a-x*b)%p for a,b in zip(row[j:],v)]
            m+=1
        return m
    def matrix(R,S,T):
        A,B,C=map(bivector,(R,S,T))
        rows=[[0]*343 for i in range(343)]
        for i,j in product(range(7),repeat=2):
            for k,l in product(range(7),repeat=2):
                coeff={K:0 for K in pairs}
                for I,J,K,s in signs:
                    coeff[K]+=s*A[I][i][j]*B[J][k][l]
                for x in range(7):
                    row=rows[49*i+7*k+x]
                    y=49*j+7*l
                    row[y:y+7]=[sum(coeff[K]*C[K][x][z] for K in pairs)%p for z in range(7)]
        t.ok(all(rows[i][j]==rows[j][i] for i in range(343) for j in range(i)),"symmetry")
        return rank(rows)
    # Divide by all six brackets of the four equal-pencil arguments.
    # Values on the 15 unordered pairs form coordinates on the symmetric grid.
    from itertools import combinations_with_replacement, permutations
    def confluent(R,T):
        a=odd(R)
        samples=list(combinations_with_replacement(range(5),2))
        columns={(u,k):[sum(math.comb(j,k)*pow(u,j-k,p)*r[j] for j in range(k,8))%p
                         for r in a] for u,k in product(range(5),range(4))}
        def wedge(arguments):
            args=sorted(arguments)
            factors=[]
            for i,u in enumerate(args):
                factors.append(columns[u,args[:i].count(u)])
            d=math.prod(x-y for i,x in enumerate(args) for y in args[:i] if x!=y)%p
            z=pow(d,-1,p)
            def minor(rows):
                val=0
                for s in permutations(rows):
                    sign=(-1)**sum(i>j for k,i in enumerate(s) for j in s[k+1:])
                    val+=sign*math.prod(v[i] for i,v in zip(s,factors))
                return val*z%p
            return {ij:((-1)**(sum(ij)-1)*minor(sorted(set(range(6))-set(ij))))%p for ij in pairs}
        coeff={a:wedge(a) for a in combinations_with_replacement(range(5),4)}
        H=bivector(T)
        rows=[]
        for i in samples:
            block=[coeff[tuple(sorted(i+j))] for j in samples]
            for u in range(7):
                rows.append([sum(d[k]*H[k][u][v] for k in pairs)%p for d in block for v in range(7)])
        t.ok(all(rows[i][j]==rows[j][i] for i in range(105) for j in range(i)),"secant symmetry")
        return rank(rows)
    reduced=[confluent(R,T) for R,T in [(Q,add(P,neg(Q))),(P,rep(2,P)),(P,rep(3,P)),
                (rep(2,P),P),(rep(2,P),rep(3,P)),(rep(3,P),rep(2,P)),(P,P)]]
    t.ok(reduced==[105]*6+[50], "confluent anchors")
    # Translate each of the eight configurations to each anchor. Changing
    # a sign in any column acts by a scalar on the odd projection.
    def cls(i,j):
        return min((i%7,j%7),(-i%7,-j%7))
    def group(S,k):
        T=[add(rep(i,P),rep(j,Q)) for i,j in S]
        return sorted(min(R,neg(R)) for h,U in enumerate(T) if h!=k for R in [add(U,neg(T[k]))])

    def by_labels(S,k, *, sign=-1, sy=-1, modulus=7, pivot=0,
                  swap=False, drop=False, uniq=False, xy=0):
        i,j=S[(k+pivot)%4]
        out=[]
        for h,(u,v) in enumerate(S):
            if h==k:
                continue
            x,y=(u+sign*i+xy*j)%modulus,(v+sy*j)%modulus
            if swap:
                x,y=y,x
            T=add(rep(x,P),rep(y,Q))
            out.append(min(T,neg(T)) if T else (-1,-1))
        return sorted(set(out) if uniq else out[int(drop):])
    forms=[[(0,0),(1,0),(0,1),T] for T in ((0,2),(0,3),(1,1),(1,2),(2,2),(3,6))]
    forms+=[[(0,0),(1,0),(2,0),(i,0)] for i in (3,4)]
    t.challenge("translate",product(forms,range(4)),group,by_labels,dict(
        x=dict(sign=1),y=dict(sy=1),level=dict(modulus=6),anchor=dict(pivot=1),
        basis=dict(swap=True),drop=dict(drop=True),antipodal=dict(uniq=True),shear=dict(xy=1)))
    rows=[]
    ranks={}
    for S in forms:
        v=[]
        for i,j in S:
            sig=tuple(sorted(cls(x-i,y-j) for x,y in S if (x,y)!=(i,j)))
            if sig not in ranks:
                T=[add(rep(x,P),rep(y,Q)) for x,y in sig]
                for X in T:
                    c=odd(X)
                    d=odd(neg(X))
                    flat=list(zip(sum(c,[]),sum(d,[])))
                    x,y=next((x,y) for x,y in flat if x)
                    t.ok(y!=0 and all((a*y-b*x)%p==0 for a,b in flat),"independent signs")
                ranks[sig]=matrix(*T)
            v.append(ranks[sig])
            t.ok(len(set(sig))==3 or v[-1]<343,"antipodal kernel")
        t.ok(343 in v,"one full minor")
        rows.append(v)
    return dict(ranks=rows,distinct=len(ranks),secants=reduced)


# F_7[c]. Coefficients in ascending order, empty tuple for zero.
def ftrim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def fadd(x,y):
    if len(y)>len(x):
        x,y=y,x
    a=list(x)
    for i,b in enumerate(y):
        a[i]=(a[i]+b)%7
    return ftrim(a)


def fmul(x,y):
    if not x or not y:
        return ()
    if len(x)>len(y):
        x,y=y,x
    if len(x)<6:
        a=[0]*(len(x)+len(y)-1)
        for i,b in enumerate(x):
            if b:
                for j,c in enumerate(y):
                    a[i+j]+=b*c
        return tuple(i%7 for i in a)
    step=2 if len(x)<1800 else 3
    assert len(x)*36<1<<(8*step)
    def pack(p):
        a=bytearray(step*len(p))
        a[::step]=bytes(p)
        return int.from_bytes(a,"little")
    p=(pack(x)*pack(y)).to_bytes(step*(len(x)+len(y)-1),"little")
    return tuple((p[i]+4*p[i+1])%7 for i in range(0,len(p),2)) if step==2 else tuple(
        (p[i]+4*p[i+1]+2*p[i+2])%7 for i in range(0,len(p),3))


def fscale(a,k):
    return tuple(i*k%7 for i in a) if k%7 else ()


def fdiv(a,b):
    assert b
    a=list(a)
    k=pow(b[-1],-1,7)
    q=[0]*max(0,len(a)+1-len(b))
    while len(a)>=len(b):
        i=len(a)-len(b)
        t=q[i]=a[-1]*k%7
        for j,val in enumerate(b):
            a[i+j]=(a[i+j]-t*val)%7
        while a and not a[-1]:
            a.pop()
    return tuple(q),tuple(a)


def fgcd(a,b):
    while b:
        a,b=b,fdiv(a,b)[1]
    return fscale(a,pow(a[-1],-1,7)) if a else ()


def fquo(a,b):
    q,r=fdiv(a,b)
    assert not r
    return q


class Rat7:
    def __init__(self,x,b=(1,)):
        if isinstance(x,Rat7):
            self.a,self.b=x.a,x.b
            return
        assert b
        if type(x)==int:
            x=(x%7,) if x%7 else ()
        d=fgcd(x,b)
        k=pow(b[-1],-1,7)
        self.a,self.b=fscale(fquo(x,d),k),fscale(fquo(b,d),k)

    def __add__(self,y):
        y=Rat7(y)
        return Rat7(fadd(fmul(self.a,y.b),fmul(self.b,y.a)),fmul(self.b,y.b))

    __radd__=__add__

    def __neg__(self):
        return Rat7(fscale(self.a,-1),self.b)

    def __sub__(self,y):
        return self+(-Rat7(y))

    def __rsub__(self,y):
        return Rat7(y)+(-self)

    def __mul__(self,y):
        y=Rat7(y)
        return Rat7(fmul(self.a,y.a),fmul(self.b,y.b))

    __rmul__=__mul__

    def __truediv__(self,y):
        y=Rat7(y)
        return Rat7(fmul(self.a,y.b),fmul(self.b,y.a))

    def __pow__(self,n):
        return self*(self**(n-1)) if n else Rat7(1)


def quintparam():
    c=Rat7((0,1))
    alpha=c**7
    P=c-alpha
    h=c*(1+alpha)/P
    q=(h*(1-h),1-2*h,-1)
    coef={-1:q[0]/(2*P)}
    for n in range(4):
        b=P*sum((1-j)*x*y for i,x in coef.items() for j,y in coef.items() if i+j==n-1)
        b+=(alpha+h)*coef[n-1]+coef.get(n-2,0)
        b+=sum(q[n-j]*j*y for j,y in coef.items() if 0<=n-j<=2)
        coef[n]=-b/((3+n)*P*coef[-1])
    A,B,C,D,E=coef.values()
    r=-D/A
    m=E/D
    return c,h,A,B,C,D,E,r,m


def qforms():
    c,h,A,B,C,D,E,r,m=quintparam()
    # Exponent pairs in T and L.
    def add(p,*a):
        p=p.copy()
        for y in a:
            for ij,b in y.items():
                p[ij]=p.get(ij,0)+b
        return {ij:b for ij,b in p.items() if b.a}
    def mul(p,q):
        a={}
        for (i,j),x in p.items():
            for (k,l),y in q.items():
                ij=(i+k,j+l)
                a[ij]=a.get(ij,0)+x*y
        return add(a)
    def shift(p,u,v,d=1):
        return {(i+u,j+v):d*x for (i,j),x in p.items()}
    Q={(i,-2):math.comb(3,i)*(-1)**(3-i)*r for i in range(4)}
    Q.update({(2,0):m,(1,0):-m,(2,1):Rat7(1)})
    W=shift(Q,1,0)
    N=add(mul(Q,Q),{(3,2):Rat7(-1)})
    Z={}
    for i in range(6,0,-1):
        for j in range(-4,3):
            Z[i-1,j]=N.get((i,j),0)+Z.get((i,j),Rat7(0))
    assert add(shift(Z,1,0),shift(Z,0,0,-1),shift(N,0,0,-1))=={}
    S={(3,0):Rat7(1),(2,0):Rat7(-1)}
    Z=add(shift(Z,0,0,A),shift(W,0,0,B),shift(S,0,0,C))
    X=add(shift(Z,0,0,c),shift(W,0,0,h),S)
    Y=add(W,shift(X,0,0,-1),shift(Z,0,0,-1))
    den=(1,)
    for p in X,Y,Z,W:
        for u in p.values():
            den=fmul(den,fquo(u.b,fgcd(den,u.b)))
    return [{k:fmul(u.a,fquo(den,u.b)) for k,u in p.items()} for p in [X,Y,Z,W]],den


def qeqs():
    forms,den=qforms()
    def add(p,q):
        for k,a in q.items():
            p[k]=fadd(p.get(k,()),a)
        return {k:a for k,a in p.items() if a}
    def mul(p,q):
        out={}
        for (i,j),x in p.items():
            for (k,l),y in q.items():
                pos=(i+k,j+l)
                out[pos]=fadd(out.get(pos,()),fmul(x,y))
        return {k:a for k,a in out.items() if a}
    row={}
    for p,sign in zip(forms,[1,1,1,-1]):
        d={(i-1,j):fscale(x,i*sign) for (i,j),x in p.items() if i}
        p2=mul(p,p)
        p3=mul(p,p2)
        row=add(row,mul(p3,mul(p3,d)))
    c,h,A,B,C,D,E,r,m=quintparam()
    bad=fmul(den,fmul(A.a,fmul(D.a,(0,6,0,0,0,0,0,1))))
    for i in range(35):
        # At degrees 7 and 28 one must keep the scalar gamma.
        a={j:x for (k,j),x in row.items() if k==i}
        if i%7 in (0,6) or not a:
            continue
        d=()
        for p in a.values():
            d=fgcd(d,p)
        strip=(1,)
        while True:
            g=fgcd(d,bad)
            if len(g)<=1:
                break
            strip=fmul(strip,g)
            d=fquo(d,g)
        a={k-min(a):fquo(z,strip) for k,z in a.items()}
        yield i,a,d,bad


def fdet(M):
    a=[x[:] for x in M]
    v=(1,)
    sign=1
    for i in range(len(a)-1):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return ()
        if j!=i:
            a[j],a[i]=a[i],a[j]
            sign=-sign
        for r in range(i+1,len(a)):
            for s in range(i+1,len(a)):
                a[r][s]=fquo(fadd(fmul(a[i][i],a[r][s]),
                                  fscale(fmul(a[i][s],a[r][i]),-1)),v)
        v=a[i][i]
    return fscale(a[-1][-1],sign)


def fres(f,g):
    m,n=max(f),max(g)
    a=[[p.get(i-j,()) for i in range(m+n)] for p,s in ((f,n),(g,m)) for j in range(s)]
    return fdet(a)


def fclean(f,bad):
    assert f
    while True:
        g=fgcd(f,bad)
        if len(g)<=1:
            return fscale(f,pow(f[-1],-1,7))
        f=fquo(f,g)


def quintic_obstruction(t):
    """Two independent determinant formulae, as polynomials over F_7[c]."""
    from itertools import permutations
    c,h,A,B,C,D,E,r,m=quintparam()
    forms,den=qforms()
    excl=fmul(fmul(A.a,D.a),(0,6,0,0,0,0,0,1))
    t.ok(fclean(den,excl)==(1,), "denominator exclusions")
    for q in c,h,A,B,C,D,E,r,m:
        t.ok(fclean(q.b,excl)==(1,), "chart denominator")
    # Pack/unpack is a speedup only. Check dense convolution from scratch.
    for p in (den,A.a,D.a,E.a):
        for g in (A.b,B.a,C.b,D.a):
            z=[0]*(len(p)+len(g)-1)
            for i,x in enumerate(p):
                for j,y in enumerate(g):
                    z[i+j]+=x*y
            t.ok(fmul(p,g)==tuple(v%7 for v in z),"dense product")
    def alternate(f,g):
        n,m=max(g),max(f)
        total=()
        for sigma in permutations(range(m+n)):
            parity=sum(a>b for i,a in enumerate(sigma) for b in sigma[i+1:])
            v=(6 if parity%2 else 1,)
            for i,j in enumerate(sigma):
                v=fmul(v,(f if i<n else g).get(j-(i if i<n else i-n),()))
                if not v:
                    break
            total=fadd(total,v)
        return total
    eq={}
    for i,p,common,bad in qeqs():
        t.ok(fclean(bad,excl)==(1,) and common==(1,),"equation content")
        eq[i]=p
    t.ok([max(eq[j]) for j in (8,25,26)]==[2,3,3],"L degrees")
    vals=[]
    polys=[]
    for i in (26,25):
        a,b=eq[8],eq[i]
        v=fres(a,b)
        t.ok(v==alternate(a,b),"Leibniz determinant")
        p=fclean(v,excl)
        polys.append(p)
        vals.append([len(v)-1,len(p)-1])
    t.ok(vals==[[258,186],[288,186]] and fgcd(*polys)==(1,),"no common factor")
    # Direct recurrence at the common tangent, compared to the product expansion.
    def recurrence(P,h,alpha,u):
        q=h*(1-h)
        b=1-2*h
        return [P*sum((1-j)*x*y for i,x in u.items() for j,y in u.items() if i+j==n)
                +(alpha+h)*u.get(n,0)+u.get(n-1,0)
                +(n+1)*q*u.get(n+1,0)+b*n*u.get(n,0)-(n-1)*u.get(n-1,0)
                for n in range(-2,3)]

    def coefficient(P,h,alpha,u, *, square=1, linear=1, slope=1, sign=1, up=1):
        z=[u[i] for i in range(-1,4)]
        a=mul(z,[(2-i)*x for i,x in enumerate(z)])
        b=mul([0,alpha+linear*h,up],z)
        d=mul([h*(1-h),1-2*h,-sign],[(i-1)*x for i,x in enumerate(z)])
        return [P*square*a[j]+b[j]+slope*d[j] for j in range(5)]
    t.challenge("jet",[(P,h,3,{-1:4,0:5,1:k,2:2,3:3})
                       for P,h,k in product((1,3),(-2,4),range(3))],
                recurrence,coefficient,dict(leading=dict(square=2),affine=dict(linear=-1),
                slope=dict(slope=-1),sign=dict(sign=-1),linear=dict(up=-1)))
    return vals


def q1(t):
    # Cost ledger for the single active row, and the first nonconstant disc.
    def exact(q,a):
        k=7*q
        cost=sum(max(i-2,0) for i in [7]*(4*q-1)+[a,7-a])
        return 3*(k-2)-cost,3*(k-2)-5*(4*q)+1,5*q-(2*q-2)

    def estimate(q,a, *, weight=5, degree=21, loss=6, edge=2, marked=1, extra=1,
                 critical=5, rh=2, shift=2):
        j=degree*q-loss
        return (j-weight*(4*q-marked)-max(0,a-edge)-max(0,7-a-edge),
                j-weight*4*q+extra, critical*q-rh*q+shift)
    t.challenge("single-mark",product(range(1,9),range(1,7)),exact,estimate,dict(
        multiplicity=dict(weight=6),jet=dict(degree=20),canonical=dict(loss=4),
        endpoints=dict(edge=1),active=dict(marked=0),twist=dict(extra=0),
        ramification=dict(critical=6),hurwitz=dict(rh=1),base=dict(shift=0)))
    for d in range(1,6):
        t.ok(3*d+2>2+F(2*d-2,3),"centred fibres")
        t.ok((exact(d,1)[1]>=0)==(d==5),"new equality")
    data=elliptic(t)
    data['quintic']=quintic_obstruction(t)
    return data


def gauss(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def gpower(z,k):
    u=(1,0)
    for _ in range(k):
        u=gauss(u,z)
    return u


def q2(t):
    # Two independent norm-one phases with unequal real coefficients.
    A=(39,52)
    B=(25,60)
    L=65**2
    def squared(n,b,c):
        u=gpower(A,n)[0]
        v=gpower(B,n)[0]
        return 4*(u-b*v)**2-c**n

    def spectral(n,b,c, *, sign=-1, trace=2, top=2, power=2, scale=1, tail=-1,
                 mixed=2, flip=True, drop=0):
        phases=[gauss(A,A),gauss(B,B),gauss(A,B),gauss(A,(B[0],-B[1] if flip else B[1]))]
        coeff=[1,b**power,sign*mixed*b,sign*mixed*b]
        return (top*(1+b*b)*(scale*L)**n+tail*c**n+
                trace*sum(x*gpower(z,n)[0] for x,z in list(zip(coeff,phases))[drop:]))

    t.challenge("ten",product(range(33),[1,2,3],[1,169,4224]),squared,spectral,dict(
        sign=dict(sign=1),trace=dict(trace=1),constant=dict(top=1),power=dict(power=1),
        norm=dict(scale=2),tail=dict(tail=1),mixed=dict(mixed=1),phase=dict(flip=False),
        square=dict(drop=1)))
    P=[gauss(A,A),gauss(B,B),gauss(A,B),gauss(A,(25,-60))]
    for c in (1,169,4224):
        C=mul([-L,1],[-c,1],*[[L*L,-2*x,1] for x,y in P])
        t.ok(len(C)==11 and C[0]!=0 and len(set(x for x,y in P))==4 and
             all(x*x+y*y==L*L and y!=0 for x,y in P),"separable")
        for b in (1,2,3):
            vals=[squared(n,b,c) for n in range(65)]
            for j in range(len(vals)-10):
                t.ok(sum(u*v for u,v in zip(C,vals[j:]))==0,"integer evaluator")
        for j in range(22):
            x,y=gpower(A,j)
            u,v=gpower(B,j)
            t.ok((squared(j,1,c)+c**j)*L**j==
                 ((x-u)**2+(y-v)**2)*((x-u)**2+(y+v)**2),"two circles")

    def direct(a,b,c,x,y):
        return math.prod(c+x+s*a+t*b+w*y for s,t,w in product([1,-1],repeat=3))

    def eliminant(a,b,c,x,y, *, first=-1, second=-1, cross=4, add=1, translate=1):
        return math.prod(((c+translate*x+add*w*y)**2+first*a*a+second*b*b)**2-\
                         cross*(a*b)**2 for w in (1,-1))
    t.challenge("corank-one",product(range(1,5),range(1,5),range(1,4),range(-2,3),[0,1]),
                direct,eliminant,dict(a=dict(first=1),b=dict(second=1),cross=dict(cross=2),
                translation=dict(translate=0),constant=dict(add=0)))

    def fact(x,y,b):
        return (x+1/x)-b*(y+1/y)

    def cleared(x,y,b, *, power=2, sign=-1, constant=1, outer=True):
        return (x**power*y+constant*y+sign*b*x*(y*y+1))/(x*y if outer else x)
    t.challenge("curve",product(map(F,range(1,7)),map(F,range(2,6)),[1,2,3]),
                fact,cleared,dict(degree=dict(power=1),sign=dict(sign=1),
                corner=dict(constant=0),monomial=dict(outer=False)))
    for b in range(1,40):
        t.ok(all((i==b*j)==(b==1 and i==j) for i,j in product((-1,1),repeat=2)),
             "singularity criterion")
    # Reverse evaluator, and the quadric missed by the first ambient cut.
    a,b=(16,63),(56,33)
    t.ok(gauss(a,b)==(-7*169,24*169) and gauss(a,(56,-33))==(119*25,120*25),
         "quintic phases")
    cp=mul([4225,-32,1],[4225,-112,1],[-1,1])
    v=[2*gpower(a,n)[0]+4*gpower(b,n)[0]-256 for n in range(55)]
    t.ok(v[:2]==[-250,0] and squared(1,2,4224)==-3740,"hard examples")
    for n in range(50):
        t.ok(v[n+5]==sum(-cp[4-i]*v[n+4-i] for i in range(5)),"reverse evaluator")
    for u,v0 in product(range(-4,5),repeat=2):
        t.ok(4*F(u*v0,4)-u*v0==0,"vertical cut")
    for x in range(-11,12):
        t.ok(eliminant(x,x,8,x,x)==(8+4*x)*(8+2*x)**3*8**3*(8-2*x),"degree drop")
    return dict(real_parts=[x for x,y in P],modulus=L)


def relative_higgs(t):
    # Orbifold defect from the monomials left in the two-variable local quotient.
    def chart(r,m,h,q):
        length = sum(1 for a,b in product(range(2*q),repeat=2) if a<q and b<q)
        return F(length,(m*h)*(r*h))

    def expected(r,m,h,q, *, cover=True, stack=True, power=2, reciprocal=1, order=2):
        a=F(q,h)
        return a**power * h**(order-2) / ((r if cover else 1)*(m**reciprocal if stack else 1))

    t.challenge("node-defect",[(r,m,h,q) for r,m,h in product([1,2,3,5],[1,2,7,18],range(1,10))
                                for q in range(1,h+1)],chart,expected,dict(
                cover=dict(cover=False),stack=dict(stack=False),linear=dict(power=1),
                inverse=dict(reciprocal=-1),index=dict(order=1)))

    def value(g,s,u):
        L=2*g-2
        if u==0:
            return F(L)
        choices=[0,1,min(1,1/u)]
        if s:
            choices.append(min(1,F(L,6*s)))
        return min(L*max(0,1-u*a)+3*s*a*a*u for a in choices)

    def formula(g,s,u, *, slope=3, shift=1, scale=True, clip=True, curved=1, branch=1):
        L=2*(g-shift)
        def rho(z):
            return slope*z if slope*z<=L/2 else L-F(curved*L**2,4*slope*z)
        if u<=1 and clip:
            return L-(L-rho(s))*u**branch
        return rho(s/u if u and scale else s)
    grid=[F(a,6) for a in range(40)]
    cases=list(product(range(2,10),[F(0),F(1,3),F(1),F(5,2),F(6)],grid))
    t.challenge("jensen",cases,value,formula,dict(
        node=dict(slope=2),genus=dict(shift=0),multiply=dict(scale=False),
        below_one=dict(clip=False),bend=dict(curved=2),linear=dict(branch=2)))
    for g,s in product(range(2,10),[F(0),F(1,3),F(1),F(5,2),F(6)]):
        v=[formula(g,s,z) for z in grid]
        t.ok(all(a>=b>=c and a+c>=2*b for a,b,c in zip(v,v[1:],v[2:])),
             "convex decreasing")
    for i in range(25):
        top=F(i,48)
        if top<=F(1,3):
            t.ok(1-2*top+3*top**2>=max(F(2,3),2*top),"rank at least three")
        for j in range(min(i,48-2*i)+1):
            s=F(j,48)
            t.ok(1-2*s*(1-top)+s*s>=max(F(2,3),2*s),"rank two")
            for j0 in range(-12,25):
                u=F(j0,12)
                t.ok(min(0,4*top*u-4*top**2)-2*s*u<=-2*s*top,"line maximum")
    t.ok(1-2*F(1,2)+2*F(1,2)**2<F(2,3),"rank-two shortcut refuted")
    for d in range(1,100):
        boundary=2*1+6*3*2
        L=F((36+2*2)*d,10)
        k=12*L-boundary*d
        t.ok(F(6*d,k+L)==F(3,7)<F(1,2) and
             k==d*(-4+2*F(5,3)+6*F(16,9)),"genus two threshold")
    return len(cases)


def deficit(g, edges):
    s = sum(F(1, m) for m in edges if m)
    L = 2*g-2
    return L-3*s if 6*s <= L else F(L*L, 12*s)


def envelope(g, edges, cap, *, all_e=False, scale=True, pref=True, skip=False,
             sum_all=False, power=1, invert=False, clip=True, edge=0):
    L = 2*g-2
    s = sum(F(1, m+edge) for m in edges if m)
    vals = [F(0)]
    for e in range(1, cap+1-int(skip)):
        if all_e or all(m%e == 0 for m in edges):
            h = (s/e if invert else s*e) if scale else s
            x = F(L, 6*h)
            if clip:
                x = min(x, 1)
            vals.append((e if pref else 1)*(L*x-3*h*x**(1+power)))
    return sum(vals) if sum_all else max(vals)


def q3(t):
    def oracle(g, edges, cap):
        return max(e*deficit(g,[m//e for m in edges])
                   for e in range(1,cap+1) if math.gcd(*edges)%e == 0)

    t.challenge("tame", product(range(2,8),[(1,), (2,2), (0,6), (12,18,6),
                                          (4,16), (7,14,0), (3,8)],range(1,9)),
                oracle,envelope,dict(divisor=dict(all_e=True),reciprocal=dict(scale=False),
                lifted=dict(pref=False),endpoint=dict(skip=True),union=dict(sum_all=True),
                euler=dict(power=0),reverse=dict(invert=True),maximum=dict(clip=False),
                edge=dict(edge=1)))

    def direct(g,m):
        G = g-1
        return F(12-m,13), (F(3,m) if G*m>=3 else 2*G-F(G*G*m,3)), 4*g+2

    def slope(g,m, *, level=13, alpha=12, sign=-1, degree=1, reciprocal=3,
              genus=1, rhs=1, times=1):
        G=g-genus
        x=min(F(G*m,reciprocal),F(1))
        return (F(alpha+sign*degree*m,level),
                2*G*(1-x)+F(reciprocal,m)*x*x, (2*g+rhs)*2*times)

    t.challenge("bridge",product(range(2,14),range(1,50)),direct,slope,dict(
        logK=dict(level=12),kappa=dict(alpha=13),boundary=dict(sign=1),node=dict(degree=2),
        branch=dict(reciprocal=2),dimension=dict(genus=0),delta=dict(rhs=-1),ratio=dict(times=2)))
    for g,m in product(range(2,24),range(1,200)):
        x,y,_=direct(g,m)
        t.ok(x<=y,"printed local comparison")
        t.ok(F((g-1),9)==deficit(g,[1]*(3*g-3)),"18")
    t.ok(deficit(2,[1,100])*2 < deficit(2,[101,101]),"crossing obstruction")
    t.ok(deficit(2,[3]) == 3*deficit(2,[1]),"level equality")
    t.ok(deficit(2,[6]) < 3*deficit(2,[2]),"level obstruction")

    t.ok(deficit(2,[6,6])-2*deficit(2,[1,5])==F(4,9),"prior crossing")
    t.ok(F(12,13)>F(3,4),"unweighted stratum")
    t.ok(tuple(a-b for a,b in zip((13,-1,-1),(9,-1,-3)))==(4,0,2),"coarse")
    for edges in product([1,2,11,19,80],repeat=3):
        for g in (2,3,4):
            t.ok(F(12-sum(edges),13)<=2*g-2-deficit(g,edges),"several nodes")
    def fan(g,cap,A,B):
        def price(v):
            i,j=v
            return oracle(g,tuple(i*x+j*y for x,y in zip(A,B)),cap)

        rays = [(1,0),(0,1)]
        def interpolate(v):
            x,y=v
            for h,((a,b),(c,d)) in enumerate(zip(rays,rays[1:])):
                p,q=x*d-y*c,a*y-b*x
                if p>=0 and q>=0:
                    return h+1, (p*price((a,b))+q*price((c,d)))/(a*d-b*c)
            raise ValueError("missing cone")
        for s in range(2,18*cap):
            for i in range(1,s):
                if math.gcd(i,s)>1:
                    continue
                v=(i,s-i)
                j,u=interpolate(v)
                if u<price(v):
                    rays.insert(j,v)
        for s in range(1,18*cap+5):
            for i in range(s+1):
                v=(i,s-i)
                _,u=interpolate(v)
                t.ok(u>=price(v),"fan payment")
                t.ok(u>=F(s*(g-1),9),"old linear floor")
        return len(rays)
    sizes=[fan(g,e,A,B) for g,e,A,B in [
        (2,1,(1,100),(100,1)), (3,2,(0,1,1),(2,0,7)),
        (2,3,(1,3),(3,1)),(4,4,(2,4,8),(3,6,0)), (2,5,(3,9),(6,3))]]
    for g,m,h,e in product(range(2,7),range(1,9),range(1,14),range(1,11)):
        t.ok(envelope(g,(h*m,2*h*m),e)<=h*envelope(g,(m,2*m),e),"nonprimitive")
    return dict(higgs=relative_higgs(t),rays=sizes, crossing=[str(deficit(2,[1,100])*2),str(deficit(2,[101,101]))])


def generalized_binomial(x,n):
    b=F(1)
    for j in range(n):
        b*=F(x-j,j+1)
    return b


def pade(e,p,n, *, denominator=2, shift=0, top=2, reverse=False,
         flip=False, width=0, truncate=False):
    a=F(p,e)*(-1 if flip else 1)
    def row(s):
        return [e**(denominator*n)*math.comb(top*n-j+shift,n+width)*
                generalized_binomial(n+s*a,j) for j in range(n+1-int(truncate))]
    return (row(1),row(-1)) if not reverse else (row(-1),row(1))


def q4(t):
    def via_vandermonde(e,p,n):
        def row(a):
            terms=[F(0)]*(n+1)
            for j in range(n+1):
                h=generalized_binomial(n+a,j)*generalized_binomial(n-a,n-j)
                for i in range(j+1):
                    terms[i]+=h*math.comb(j,i)
            return [x*e**(2*n) for x in terms]
        return row(F(p,e)),row(F(-p,e))
    data=[(e,p,n) for e in range(2,14) for p in range(1,e) if math.gcd(e,p)==1
          for n in range(1,8)]
    t.challenge("pade",data,via_vandermonde,pade,dict(
        clear=dict(denominator=1),offset=dict(shift=1),order=dict(top=3),
        transpose=dict(reverse=True),width=dict(width=1),truncate=dict(truncate=True)))
    for e,p,n in data:
        P,Q=pade(e,p,n)
        U,V=pade(e,p,n+1)
        t.ok(all(x.denominator==1 for x in P+Q),"integral approximants")
        t.ok(max(sum(P),sum(Q))<=(16*e*e)**n,"coefficient mass")
        series=[generalized_binomial(F(p,e),j) for j in range(2*n+2)]
        err=plus(mul(Q,series),mul(-1,P))
        t.ok(err[:2*n+1]==[0]*(2*n+1) and err[2*n+1]!=0,"exact contact")
        det=plus(mul(P,V),mul(-1,Q,U))
        t.ok(det[:-1]==[0]*(2*n+1) and det[-1]!=0,"adjacent determinant")
    def oracle(d,t):
        u=t+1
        logpart=next(i for i in range(1,100) if (d+1)*u < 2**i)
        return ((16*10)**(70+12)*((1+d)*logpart*u)**7//u,
                16**2*(1+4)**2,
                2**64*u**6*(1+next(i for i in range(1,100) if d*u < 2**i))**5)

    def budget(d,t, *, r=4, R=5, plus=1, shift=1, deg=7, prec=6, logpow=7,
               normal=4, normalexp=2, bits=64, order=5, add=1):
        u=t+shift
        return ((16*(r+R+plus))**(3*r+70)*(d+1)**deg*u**prec*((d+1)*u).bit_length()**logpow,
                normal**r*(r+1)**normalexp,2**bits*u**6*((d*u).bit_length()+add)**order)
    t.challenge("rank-four",product([2,3,4,8,13],range(1,43)),oracle,budget,dict(
        rank=dict(r=3),width=dict(R=4),degree=dict(deg=6),precision=dict(prec=7),
        log=dict(logpow=6),normal=dict(normal=3),normalsq=dict(normalexp=1),
        roth=dict(bits=63),rothlog=dict(order=4),logshift=dict(add=0),index=dict(shift=0)))
    for d in (2,4,8):
        t.ok(budget(d,0)[0]<2**640,"quintic comparison")
    for e,u in product(range(2,19),range(1,18)):
        C=16*e*e
        a=C**(4*u+1)
        t.ok((a*C)**(2*u)==(a//C)**(2*u+1),"limiting irrationality exponent")
        t.ok(2*u*(4+2*(a*C).bit_length()) < 2**64*u**6,"printed threshold")
    # Third-degree covariants and the degree-sensitive jet weight.
    def cov(A,B,C,D,x,z):
        discriminant=B*B*C*C-4*A*C**3-4*B**3*D-27*A*A*D*D+18*A*B*C*D
        f=A*x**3+B*x*x*z+C*x*z*z+D*z**3
        H=(B*B-3*A*C)*x*x+(B*C-9*A*D)*x*z+(C*C-3*B*D)*z*z
        return 4*H**3-27*discriminant*f*f

    def jac(A,B,C,D,x,z, *, cross=9, left=3, right=3, minus=-1, lead=3):
        l,m,n=B*B-left*A*C,B*C-cross*A*D,C*C-right*B*D
        dx=lead*A*x*x+2*B*x*z+C*z*z
        dz=B*x*x+2*C*x*z+3*D*z*z
        return (dx*(m*x+2*n*z)+minus*dz*(2*l*x+m*z))**2
    t.challenge("cubic",product([-2,1,3],range(-2,3),range(-2,3),[1,3],[-1,0,2],[1,3]),
                cov,jac,dict(middle=dict(cross=8),left=dict(left=2),right=dict(right=1),
                             bracket=dict(minus=1),leading=dict(lead=2)))
    from itertools import combinations_with_replacement
    for s,j in product(range(1,7),range(1,7)):
        terms=sorted((x.count(0) for x in combinations_with_replacement(range(s),j)),reverse=True)
        for k in range(1,len(terms)+1):
            t.ok(sum(terms[:k])==sum(min(k,math.comb(s+j-a-1,s-1)) for a in range(1,j+1)),
                 "jet weight")
    return dict(pade_cases=len(data),exponent_bits=budget(8,0)[0].bit_length(),normal=6400)


def matmul(A,B,p):
    return [[sum(u*v for u,v in zip(x,y))%p for y in zip(*B)] for x in A]


def transpose(M):
    return [list(x) for x in zip(*M)]


def modrank(rows,p):
    M=[list(r) for r in rows]
    r=0
    for i in range(len(M[0])):
        j=next((k for k in range(r,len(M)) if M[k][i]%p),None)
        if j is None:
            continue
        M[r],M[j]=M[j],M[r]
        row=M[r]=[v*pow(M[r][i],-1,p)%p for v in M[r]]
        for h in range(r+1,len(M)):
            b=M[h][i]%p
            if b:
                M[h]=[(x-b*y)%p for x,y in zip(M[h],row)]
        r+=1
    return r


def q5(t):
    # E_ij denotes one matrix unit. Compare the two sides entry by entry.
    def textbook(H,i,j,p):
        n=len(H)
        E=[[int((a,b)==(i,j)) for b in range(n)] for a in range(n)]
        X=matmul(H,E,p)
        Y=matmul(transpose(E),H,p)
        return [(X[a][b]-Y[a][b])%p for a,b in combinations(range(n),2)]

    def central(H,i,j,p, *, swap=False, flip=False, sign=-1, shift=0,
                off=False, only=False, symmetry=False):
        n=len(H)
        if swap:
            i,j=j,i
        def value(a,b):
            return (b==(j+shift)%n)*H[a][i] if not off or a!=i else 0
        return [((value(a,b) if not only else 0)+sign*(
                value(b,a) if not flip else value(a,b))+
                (int(a==i)*H[b][j] if symmetry else 0))%p for a,b in combinations(range(n),2)]

    def matrices(sizes):
        n=sum(sizes)
        H=[]
        m=0
        for a in sizes:
            for i in range(m,m+a):
                T=[[0]*n for _ in range(n)]
                if a==3:  # Hesse cubic x^3+y^3+z^3-6xyz
                    j,k=sorted(set(range(m,m+a))-{i})
                    T[i][i]=6
                    T[j][k]=T[k][j]=-6
                elif a==2:  # x^4+x^2 y^2 + y^4
                    T[i][i]=12
                    T[m+(i==m)][m+(i==m)]=2
                else:
                    T[i][i]=1
                H.append(T)
            if a==2:
                T=[[0]*n for _ in range(n)]
                T[m][m+1]=T[m+1][m]=4
                H.append(T)
            m+=a
        return H
    p=101
    hs=matrices([3,1])
    t.challenge("centre",product(hs,range(4),range(4),[p]),textbook,central,
                dict(transposed=dict(swap=True),commutator=dict(flip=True),
                     adjoint=dict(sign=1),column=dict(shift=1),diagonal=dict(off=True),
                     half=dict(only=True),extra=dict(symmetry=True)))
    for p,sizes,seed in product([101,103,107],[[1]*4,[2,2],[2,1,2],[3,3],[3,1,3]],range(5)):
        n=sum(sizes)
        U=[[int(i==j) if i>=j else (i*7+j+seed)**2%p for j in range(n)] for i in range(n)]
        rows=[]
        for H in matrices(sizes):
            H=matmul(matmul(transpose(U),H,p),U,p)
            rows.extend(zip(*(central(H,i,j,p) for i,j in product(range(n),repeat=2))))
        t.ok(n*n-modrank(rows,p)==len(sizes),"block dimension")
    # Blocks are of common degree in each example. A split block may be unary.
    def charge(d,deg,delta,S,R):
        return d*deg, F(delta+S,d)+R, F(2*S,d)+deg*(d+delta+S+d*R)

    def height(d,deg,delta,S,R, *, cap=1, norm=True, ram=True, degree=True,
               alpha=2, base=1, disc=True, scaling=True):
        D=d*deg*cap
        e=(d if norm else 1)
        h=F(delta,e)+(F(S,e) if ram else 0)+R
        return (D,h, F(alpha*S,d if scaling else D)+(D if degree else d)*(base+(h if disc else 0)))

    t.challenge("split",product(range(1,10),[1,2,6,24,720],[0,8,103],[0,1,19],[0,2,7]),
                charge,height,dict(cap=dict(cap=2),norm=dict(norm=False),ram=dict(ram=False),
                  degree=dict(degree=False),slope=dict(alpha=1),unit=dict(base=0),
                  disc=dict(disc=False),scale=dict(scaling=False)))
    for g,r in product(range(2,15),range(1,6)):
        t.ok(math.factorial(g)*(math.factorial(r)**g) <= math.factorial(g*r),
             "wreath product")

    # Log Higgs slope test. Check the whole HN step function at breakpoints
    # and between them on a finite rational grid, including zero slopes.
    from itertools import combinations_with_replacement
    accepted=0
    for r in range(1,7):
        for slopes in combinations_with_replacement(range(9),r):
            if all(sum(s for s in slopes if 2*s>i)<=sum(s for s in slopes if 2*s<16-i)
                   for i in range(8,18)):
                accepted+=1
                t.ok(sum(s*s for s in slopes)<=4*sum(slopes)<=16*r,"Higgs moment")
    def chow(g):
        N,D=7*(g-1),8*(g-1)
        return (F(16*12*N-2*D*73,N),F(-16*N+2*D*6,N))
    def chow_formula(g, *, kap=12, delta=1, mum=73, corr=6, ratio=8, n=7):
        return (16*kap-F(2*ratio*mum,n),-16*delta+F(2*ratio*corr,n))
    t.challenge("chow",[(g,) for g in range(2,25)],chow,chow_formula,
                dict(k=dict(kap=13),d=dict(delta=-1),m=dict(mum=72),
                     corr=dict(corr=7),degree=dict(ratio=7),rank=dict(n=8)))
    # Weighted Higgs moments. The oracle integrates the entire left step
    # function one integer interval at a time, including a negative origin.
    def integrated(row,M):
        grid=[v-p*M for p,v in row]
        floor=min(grid)-1
        integral=sum(sum(v for j,(_,v) in enumerate(row) if grid[j]>s)
                     for s in range(floor,max(grid)+1))
        pair_sum=sum((p-q)**2 for i,(p,v) in enumerate(row) for q,z in row[:i])
        return integral, pair_sum

    def moment(row,M, *, power=2, sign=-1, weight=1, centre=1, size=0):
        return (sum(v**power+sign*p*M*v for p,v in row),
                (len(row)+size)*sum(p**(2*weight) for p,v in row)
                -centre*sum(p for p,v in row)**2)
    hcases=[]
    for poles in ((0,1,2),(0,1,1,2),(0,1,2,3),(0,0,1,2,2),(0,2,4),(0,1,3,4)):
        for vals in product(range(-4,5),repeat=len(poles)//2):
            row=list(zip(poles,list(vals)+[0]*(len(poles)%2)+[-v for v in vals[::-1]]))
            for M in (1,2,3,4):
                if all(sum(v for p,v in row if v-p*M>c)<=0 for c in {v-p*M for p,v in row}):
                    hcases.append((row,M))
    t.challenge("griffiths",hcases,integrated,moment,dict(
        square=dict(power=3),orientation=dict(sign=1),variance=dict(weight=2),
        centre=dict(centre=0),rank=dict(size=1)))
    for row,M in hcases:
        err,num=integrated(row,M)
        degree=sum(p*v for p,v in row)
        t.ok(err<=0 and len(row)*degree<=M*num,"higher Hodge bound")
    for w in range(1,12):
        row=[(p,2*p-w) for p in range(w+1)]
        err,num=integrated(row,2)
        t.ok(err==0 and len(row)*sum(p*v for p,v in row)==2*num,"modular equality")
    return dict(higgs=accepted,griffiths=len(hcases),charts=75,hesse_parameter=2,quartic_discriminant=144)


def partials(s,C):
    u,v=0,1
    a,b=1,0
    out=[]
    while C:
        q,r=divmod(s,C)
        s,C=C,r
        u,a=a,u+q*a
        v,b=b,v+q*b
        out.append((a,b,q))
    return out


def q6(t):
    def algorithm(x,y,C):
        s=y*pow(x,-1,C)%C
        cf=partials(s,C)
        i=next(j for j,(a,b,_) in enumerate(cf) if a*C==s*x-y and b==x)
        # Previous denominator and remainder in the next complete quotient.
        return cf[i+1][2],cf[i-1][1] if i else 0,cf[i+1][1]

    def digit(x,y,C, *, sign=1, reverse=False, carry=False,
              first=False, modulus=0, inverse=True):
        a=(sign*C*(pow(y,-1,x) if inverse else y))%x
        b=(C*pow(x,-1,y))%y
        if reverse:
            a,b=b,a
        if first and x==1:
            a=1
        l=(C-y*a-x*b)//(x*y+modulus)
        if carry:
            l=C//(x*y)
        return l,a,l*x+a

    cases=[(x,y,C) for x in range(1,19) for y in range(1,16) if math.gcd(x,y)==1
           for C in range(2*x*y+1,2*x*y+40) if math.gcd(C,x*y)==1]
    t.challenge("digit",cases,algorithm,digit,dict(sign=dict(sign=-1),swap=dict(reverse=True),
        floor=dict(carry=True),initial=dict(first=True),denom=dict(modulus=1),
        inverse=dict(inverse=False)))
    # Separately compare both residue summands. Dropping either one then flooring
    # the other leaves the digit unchanged, so those are not counted as mutations.
    carries=[0,0]
    for x,y,C in cases:
        l,a,b=digit(x,y,C)
        c=(C*pow(x,-1,y))%y
        t.ok(C==b*y+x*c,"Euclidean remainder")
        t.ok(F(C,x*y)-l==F(a,x)+F(c,y),"fractional parts")
        carries[C//(x*y)-l]+=1
    t.ok(min(carries)>0,"carry needed")
    def direct(u,L,R):
        n=u+1
        h=F(n*n*R-(n*n-1)*L)
        a=64000*n
        z=F(64000,a-1)
        return h,(1-z)*L/(1-(1-z)*F(n,u)),h*(1-(1-z)*F(n,u)),F(u,n)*(h-L)

    def band(u,L,R, *, shift=1, square=2, prev=1, mult=64000, boundary=1,
             denom=0, slope=0, width=1, norm=True):
        N=u+shift
        M=mult*N
        U=N**square*(R-L)+prev*L
        return (U,u*(mult*u-boundary)*L,F(U,(M-boundary)*(u+denom)),
                u*(N+slope)*(R-width*L) if norm else N*(R-width*L))
    t.challenge("band",product(range(2,51),[1,7,37],[10**5,10**8,10**14]),
        direct,band,dict(index=dict(shift=2),log=dict(square=1),carry=dict(prev=0),
        multiplier=dict(mult=64001),endpoint=dict(boundary=0),denominator=dict(denom=1),
        slope=dict(slope=1),previous=dict(width=0),normalization=dict(norm=False)))
    for r in range(5,304,2):
        x=r**4
        U=(x*x-x+1)**3
        V=x*x*(x-1)**2
        factors=[36*U-343*V,4*U-125*V,16*U**2-52504*U*V+389017*V**2,
                 16*U**2-23224*U*V-12167*V**2]
        t.ok([((a&-a).bit_length()-1) for a in factors]==[2,2,4,4],"deleted marks")
        t.ok(all(math.gcd(a,85)==1 for a in factors),"odd credits")
        t.ok(4*U-27*V==((x+1)*(x-2)*(2*x-1))**2,"ramification")
    # Three signed digits and both possible carries under deletion.
    count=0
    for c in range(2,241):
        for a in range(1,c//2+1):
            b=c-a
            if math.gcd(a,b)!=1:
                continue
            x,y,z=map(radical,(a,b,c))
            A,B,C=a//x,b//y,c//z
            l=digit(x,y,C)[0]
            t.ok(l==digit(y,z,A)[0]+digit(x,z,B)[0]+1,"third leg")
            count+=1
            for w in range(1,C+1):
                if C%w==0:
                    t.ok(digit(x,y,C//w)[0] in (l//w,l//w-1),"rescaling")
    for x,y,C,orig,new in [(7,181,16384,12,5),(3,5,64,3,1)]:
        t.ok(digit(x,y,C)[0]==orig and digit(x,y,C//2)[0]==new,"carry witness")
    # All triples of pairs / triples of triples in the last profile sieve.
    profiles=[]
    for k in (2,3):
        pool=[s for s in combinations(range(2,11),k) if sum(s)<=6*k]
        rows=0
        for blocks in combinations(pool,3):
            if len(set().union(*map(set,blocks)))!=3*k:
                continue
            rows+=1
            ok=False
            for i in range(3):
                for g,e,f in product(blocks[i],blocks[i-1],blocks[i-2]):
                    ok |= g*math.gcd(e,f)>=e+f
            t.ok(ok,"two omissions")
        t.ok(rows>0,"profile coverage")
        profiles.append(rows)
    for k in range(4,26):
        t.ok(sum(range(2,3*k+2))*9975>180000*k,"exponent sum")
    for n,values in [(68,(6,1,2)),(136,(7,1,2)),(160,(9,2,1))]:
        for p,v in zip([2,5,17],values):
            t.ok(pow(3,4*n,p**v)==1 and pow(3,4*n,p**(v+1))!=1,"valuation")
    t.ok(544**16>3**(68+16) and (64*5*17**2)**16>3**(136+16),"narrow exceptions")
    t.ok(F(85,1)*F(100,99)**4<89 and sum(F(5**j,math.factorial(j)) for j in range(18))>148
         and F(89,148)*3**10<F(108800,3),"forced cut")
    return dict(digit_cases=len(cases),carry_counts=carries,triples=count,profiles=profiles)


# Optional supplementary calculations. Preserve the exact reviewed source bytes
# and ordinary module boundaries for import and multiprocessing. The five
# programs are exported only on request and never run by the six-stage driver.
LEVEL_SEVEN = {
    "q1extra.py": ("2b1939b7d8725152816c1d46db249f185910b71200c557aca14e10fafc19676e", r'''"""Cyclic level-seven determinant certificate. Pure standard library.

python3 -B q1extra.py --work new-checkpoint-dir --workers 3
Omit --workers for one process. Use the same directory to resume.
Only the coefficient evaluations are cached. Each final interpolation is
rechecked against its fixed coefficient digest. The finite checks prove
no assertion about uniformization, chart transformations, or lifting by
themselves. See the accompanying proof for those steps.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path
import argparse
import hashlib
import math
import time
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
p=131071
assert p==2**17-1 and all(p%i for i in range(2,math.isqrt(p)+1))

I2=list(combinations(range(6),2))
IX={k:i for i,k in enumerate(I2)}
ij=[(i,j) for i in range(7) for j in range(i+1)]
def wedge(x,y):
    a=[]
    for i,j in I2:
        b=[]
        for m,n in ij:
            b.append(sum(x[i][m+1+r]*x[j][n-r]-x[j][m+1+r]*x[i][n-r] for r in range(min(6-m,n)+1))%y)
        a.append(b)
    return list(map(list,zip(*a)))
# contraction
signs=[[] for k in I2]
for i,I in enumerate(I2):
    for j,J in enumerate(I2):
        if set(I)&set(J):continue
        K=tuple(sorted(set(range(6))-set(I)-set(J)))
        w=I+J+K
        signs[IX[K]].append((i,j,(-1)**sum(i>j for k,i in enumerate(w) for j in w[k+1:])))
def contract(a,b,p):
    return [sum(a[i]*b[j]*s for i,j,s in l)%p for l in signs]

outer=contract
IX7={(r,s):ij.index((max(r,s),min(r,s))) for r in range(7) for s in range(7)}

def matrices(A,B,C,p):
    # Each slot initially <= 15*p^2, grows by <= 3*p^2 per pivot.
    width=3*p.bit_length()
    codes=[sum(C[IX7[r,s]][j]<<(width*(7*r+s)) for r in range(7) for s in range(7)) for j in range(15)]
    M=[[sum(z*t for z,t in zip(outer(a,b,p),codes)) for b in B] for a in A]
    rmask=(1<<(7*width))-1
    M=[[(n>>(7*width*j))&rmask for n in row] for row in M for j in range(7)]
    rows=[]
    for i in range(7):
        for k in range(7):
            for x in range(7):
                rows.append(sum(M[7*IX7[i,j]+x][IX7[k,l]]<<(7*width*(7*j+l)) for j in range(7) for l in range(7)))
    return rows
def det(rows,p):
    b=p.bit_length()
    assert p==(1<<b)-1 and (15+3*len(rows))*p*p<1<<(3*b)
    w=3*b
    mask=(1<<w)-1
    d=1
    n=len(rows)
    pattern=p*(((1<<(n*w))-1)//mask)
    for h in range(n):
        a=rows[h]
        t=(a&mask)%p
        if not t:
            k=next((k for k in range(h+1,n) if (rows[k]&mask)%p),0)
            if not k:return 0
            a,rows[k]=rows[k],a
            t=(a&mask)%p
            d=-d
        d=d*t%p
        z= -pow(t,-1,p)
        a>>=w
        v=(a&pattern)+((a>>b)&pattern)+((a>>(b+b))&pattern)
        for i in range(h+1,n):
            r=rows[i]
            rows[i]=(r>>w)+v*((r&mask)*z%p)
    return d

def curve(p,a,b,c):
    def add(P,Q):
        if P is None or Q is None:return Q if P is None else P
        x,y=P
        u,v=Q
        if x==u and (y+v)%p==0:return None
        m=((3*x*x+2*a*x+b)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        r=(m*m-x-u-a)%p
        return r,(m*(x-r)-y)%p
    def mult(P,n):
        if n==0:return None
        if n%2:return add(P,mult(P,n-1))
        return mult(add(P,P),n//2)
    def mul(u,v):
        return [sum(u[j]*v[i-j] for j in range(i+1))%p for i in range(12)]
    def inv(u):
        assert u[0]==1
        v=[1]
        for i in range(1,12):v.append(-sum(u[j]*v[i-j] for j in range(1,i+1))%p)
        return v
    s=[1]
    for n in range(1,6):
        s.append((((a,b,c,0,0)[n-1]-sum(s[j]*s[n-j] for j in range(1,n)))*pow(2,-1,p))%p)
    S=[z for i in s for z in (i,0)]
    def odd(P):
        x,y=P
        assert (y*y-x**3-a*x*x-b*x-c)%p==0
        G=[1]+[0]*11
        R=P
        for j in range(3):
            u,v=R
            m=(3*u*u+2*a*u+b)*pow(2*v,-1,p)%p
            R=add(R,R)
            L=S[:]
            L[1]=-m
            L[3]=(m*u-v)%p
            L=mul(L,inv([1,0,-R[0]]+[0]*9))
            G=mul(mul(G,G),L)
        assert R==P
        # z^14 m_P^2 / S(z), S(z)^2=z^6 F(z^-2).
        Z=mul(mul(G,G),inv(S))
        # x(U-P) = (x_P X^2 + (b + 2a x_P + x_P^2) X + b x_P + 2c + 2 y_P Y)/(X-x_P)^2
        X=[x,0,(b+2*a*x+x*x)%p,0,(b*x+2*c)%p]+[0]*7
        for i in range(1,12,2):X[i]=2*y*S[i-1]%p
        D=inv([1,0,-x]+[0]*9)
        X=mul(mul(X,D),D)
        out=[]
        for i in range(8):
            out.append([n*comb(7,i)%p for n in Z[1::2]])
            Z=mul(Z,X)
        return list(map(list,zip(*out)))
    return add,mult,odd
def make(u,p):
    b=u*u*(u-1)%p
    a1=(1+u-u*u)%p
    t=pow(4,-1,p)
    a=(-b+a1*a1*t)%p
    e=-2*a1*b*t%p
    c=b*b*t%p
    T=(0,-2*b*t%p)
    return T,curve(p,a,e,c)
def cyclic(u,p):
    T,(add,mult,odd)=make(u,p)
    A,B,C=[wedge(odd(mult(T,n)),p) for n in (1,2,3)]
    return det(matrices(A,B,C,p),p)
def param(u,p):
    return (u**3-8*u**2+5*u+1)*pow(u*(u-1),-1,p)%p
def val(u,p):
    return cyclic(u,p)*pow(u*(u-1),-17836,p)%p

L4=list(combinations(range(8),4))
J2=list(combinations_with_replacement(range(5),2))
M4=[tuple(i-j for j,i in enumerate(a)) for a in L4]
def sign(L):return (-1)**sum(i>j for k,i in enumerate(L) for j in L[k+1:])
def vrow(a):
    r={}
    for pp in permutations(range(4)):
        v=tuple(sorted(i-j for i,j in zip(a,pp)))
        if v[0]<0 or v[-1]>4:continue
        j=M4.index(v)
        r[j]=r.get(j,0)+sign(pp)
    return [(j,k) for j,k in r.items() if k]
vv=[vrow(a) for a in L4]
order=sorted(range(70),key=lambda i:sum(x*x for x in M4[i]),reverse=True)
assert all(dict(vv[i])[i]==1 and all(order.index(j)<order.index(i) for j,k in vv[i] if j!=i) for i in range(70))
LU=[[(j,-k) for j,k in vv[i] if i!=j] for i in range(70)]
m4idx=[[M4.index(tuple(sorted(A+B))) for B in J2] for A in J2]
def fourwedge(U,p):
    T=[[U[i][a]*U[j][b]-U[j][a]*U[i][b] for i,j in I2] for a,b in combinations(range(8),2)]
    sub={k:t for k,t in zip(combinations(range(8),2),T)}
    return [outer(sub[a,b],sub[c,d],p) for a,b,c,d in L4]
def confl(A,B,p,out=False):
    # wedge A^4 and complementary B^2
    M=fourwedge(A,p)
    W=wedge(B,p)
    w=p.bit_length()*3
    codes=[sum(W[IX7[r,s]][j]<<(w*(7*r+s)) for r in range(7) for s in range(7)) for j in range(15)]
    for i in order:
        for j,k in LU[i]:
            for a in range(15):M[i][a]+=k*M[j][a]
        M[i]=[t%p for t in M[i]]
    if out:return M,W
    G=[sum(a*b for a,b in zip(R,codes)) for R in M]
    H=[[(t>>(w*7*j))&((1<<(w*7))-1) for t in G] for j in range(7)]
    rows=[sum(r[k]<<(7*w*j) for j,k in enumerate(idx)) for idx in m4idx for r in H]
    return det(rows,p)
def calc(u,p):
    T,(add,mult,odd)=make(u,p)
    A,B,C=[odd(mult(T,n)) for n in (1,2,3)]
    return confl(A,B,p),confl(A,C,p)

def series(e):
    # a[q-power][k][j] coefficient of z^k t^j q^n.
    F={}
    for x in range(-e-2,e+3):
        for r in (0,1):
            n=x*(x+r)
            if n<=e:F[n,2*x+r,r]=1
    G={(0,0,0):1}
    for i in range(7):
        H={}
        for (n,d,t),a in G.items():
            for (m,b,s),v in F.items():
                if n+m<=e:
                    idx=n+m,d+b,t+s
                    H[idx]=H.get(idx,0)+a*v
        G=H
    return [[[G.get((n,d,t),0) for t in range(8)] for d in range(1,7)] for n in range(e+1)]
def sympairs(U):
    # bivectors without reduction
    return [[sum(U[i][m+1+r]*U[j][n-r]-U[j][m+1+r]*U[i][n-r] for r in range(min(6-m,n)+1)) for i,j in I2] for m,n in ij]
def four(U):
    T={(a,b):[U[i][a]*U[j][b]-U[j][a]*U[i][b] for i,j in I2] for a,b in combinations(range(8),2)}
    M=[]
    for a,b,c,d in L4:
        x,y=T[a,b],T[c,d]
        M.append([sum(x[i]*y[j]*s for i,j,s in l) for l in signs])
    for i in order:
        for j,k in LU[i]:
            for a in range(15):M[i][a]+=k*M[j][a]
    return M
def base(e):
    # encode q series with nonnegative integer inputs and 256-bit signed digits
    k=256
    assert e<=12 and 15**42*math.factorial(6)*70*8**6*8*64 < 1<<(k-1)
    B=1<<k
    S=series(e)
    H=[[sum(S[n][i][j]<<(k*n) for n in range(e+1)) for j in range(8)] for i in range(6)]
    M=four(H)
    W=sympairs(H)
    def unpack(t):
        s=[]
        for j in range(e+1):
            x=(t+B//2)%B-B//2
            s.append(x)
            t=(t-x)>>k
        return s
    return M,W,unpack
def mat(e,ratio):
    M,W,unpack=base(e)
    # t=zeta+zeta^-1, t^3+t^2−2t−1=0. rows normalized by first shifts.
    r=[(0,1,0),(-2,0,1),(1,-1,-1),(1,-1,-1),(-2,0,1),(0,1,0)]
    if ratio==3:r=[(x-1,y,z) for x,y,z in map(lambda q:prod3(q,q),r)]
    rr=[prod3(r[i],r[j]) for i,j in I2]
    M1=[[[x*r for x,r in zip(m,t)] for t in zip(*rr)] for m in M]
    P=[[[list(zip(*(unpack(sum(x*y for x,y in zip(v,w))) for v in m))) for w in W] for m in M1]][0]
    def block(d):
        ix=[(i,r) for i,s in enumerate(J2) for r in range(7) if (sum(s)+r)%2==d]
        return [[P[m4idx[i][j]][IX7[r,s]] for j,s in ix] for i,r in ix]
    return block(0),block(1)
def prod3(x,y):
    a,b,c=x
    d,e,f=y
    # t^3=1+2t−t² ; t^4=−1−t+3t²
    v=b*f+c*e
    w=c*f
    return a*d+v-w,a*e+b*d+2*v-w,a*f+b*e+c*d-v+3*w

O=(0,0,0)
def primitive(B):
    g=math.gcd(*(x for y in B for x in y))
    if g==1:return B
    if g==0:return B
    return [(a//g,b//g,c//g) for a,b,c in B]
def adj(T):
    a,b,c=T
    d,e,f=prod3(T,T)
    tr=3*a-b+5*c
    j=(tr*tr-3*d+e-5*f)//2
    return d-a*tr+j,e-b*tr,f-c*tr
def combine(row,piv,t,u):
    v=adj(u)
    d=prod3(u,v)
    assert d[0] and d[1:]==(0,0)
    w=prod3(t,v)
    g=math.gcd(d[0],*w)
    a=d[0]//g
    b=tuple(m//g for m in w)
    def step(X,Y):
        l,m,n=prod3(b,Y)
        return a*X[0]-l,a*X[1]-m,a*X[2]-n
    return primitive([step(x,y) for x,y in zip(row,piv)])
def lower(C,debug=False):
    n=len(C)
    rows=[[z for k in zip(*row) for z in k] for row in C]
    e=len(rows[0])//n-1
    piv={}
    out=[]
    for k in range(e+1):
        rem=[]
        for row in rows:
            for j,g in piv.items():
                if row[j]!=O:
                    row=combine(row,g,row[j],g[j])
            if all(t==O for t in row[:n]):
                rem.append(row[n:])
            else:
                j=min((j for j in range(n) if row[j]!=O),key=lambda i:sum(abs(x) for x in row[i]))
                piv[j]=row
        if debug:print(k,len(rem),max(abs(x).bit_length() for y in piv.values() for t in y for x in t),time.process_time(),flush=True)
        if not rem:break
        out.append(len(rem))
        rows=rem
    return out

def norm(f):
    while f and not f[-1]:f.pop()
    return f
def horner(f,t,p):
    h=0
    for a in reversed(f):h=(t*h+a)%p
    return h
def interpolate(xy,p):
    f=[]
    g=[1]
    for x,y in xy:
        t=(y-horner(f,x,p))*pow(horner(g,x,p),-1,p)%p
        f=[(a+t*b)%p for a,b in zip(f+[0],g)]
        g=[(a-x*b)%p for a,b in zip([0]+g,g+[0])]
    return norm(f)
def rem(f,g,p):
    f=f[:]
    r=pow(g[-1],-1,p)
    while len(f)>=len(g):
        t=-f[-1]*r%p
        j=len(f)-len(g)
        f[j:]=[(a+t*b)%p for a,b in zip(f[j:],g)]
        norm(f)
    return f
def gcd(f,g,p):
    while g:f,g=g,rem(f,g,p)
    t=pow(f[-1],-1,p)
    return [x*t%p for x in f]
def derivative(f,p):return norm([i*x%p for i,x in enumerate(f)][1:])

def exquo(f,g,p):
    f=f[:]
    r=pow(g[-1],-1,p)
    q=[0]*(len(f)-len(g)+1)
    while len(f)>=len(g):
        t=f[-1]*r%p
        j=len(f)-len(g)
        q[j]=t
        f[j:]=[(a-t*b)%p for a,b in zip(f[j:],g)]
        norm(f)
    assert not f
    return q

def cmul(f,g,p):
    h=[0]*(len(f)+len(g)-1)
    for j,a in enumerate(g):
        for i,b in enumerate(f):h[i+j]+=a*b
    return norm([a%p for a in h])
def comp(f,p):
    # (u^2-u)^d f((u^3-8u^2+5u+1)/(u^2-u)).
    a=[1,5,-8,1]
    b=[0,-1,1]
    def rec(x):
        if len(x)==1:return x,[1],[1]
        k=len(x)//2
        f0,a0,b0=rec(x[:k])
        f1,a1,b1=rec(x[k:])
        def pmul(f,g):
            if min(len(f),len(g))<16:return cmul(f,g,p)
            assert min(len(f),len(g))*p*p<2**56
            F=int.from_bytes(b''.join(a.to_bytes(7,'little') for a in f),'little')
            G=int.from_bytes(b''.join(a.to_bytes(7,'little') for a in g),'little')
            B=(F*G).to_bytes(7*(len(f)+len(g)-1),'little')
            return [int.from_bytes(B[i:i+7],'little')%p for i in range(0,len(B),7)]
        if k==1:a0=a
        if len(x)-k==1:b1=b
        ff=pmul(f0,b1)
        gg=pmul(f1,a0)
        return [(i+j)%p for i,j in zip(ff+[0]*max(len(gg)-len(ff),0),gg+[0]*max(len(ff)-len(gg),0))],pmul(a0,a if len(x)-k==1 else a1),pmul(b1,b if k==1 else b0)
    return rec(f)[0]

def points(p,n):
    s=set()
    for u in range(2,p):
        t=param(u,p)
        if t==0 or t in s:continue
        yield u,t
        s.add(t)
        if len(s)==n:break
    assert len(s)==n

def samples(n):
    if n==0:
        return list(points(p,3442))
    return [(u,u) for u in range(2,3167)]


def evaluate(task):
    path,n,slot,workers=task
    memo={}
    if path.exists():
        for line in path.read_text().splitlines():
            if not line.endswith(' ok'):
                continue
            values=[int(a) for a in line.split()[:-1]]
            memo[values[0]]=values[1:]
    with path.open('a') as f:
        print('',file=f)
        for u,x in samples(n)[slot::workers]:
            if u in memo:
                assert x==memo[u][0]
                continue
            assert param(u,p)
            y=calc(u,p) if n else (val(u,p),)
            print(u,x,*y,'ok',file=f,flush=True)
            memo[u]=[x,*y]
    return memo


def acquire(work,workers):
    ids=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:16]
    work.mkdir(parents=True,exist_ok=True)
    jobs=[(work/f'values-{ids}-{n}-{i}-{workers}.txt',n,i,workers)
          for n in (0,1) for i in range(workers)]
    if workers==1:
        results=list(map(evaluate,jobs))
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(workers) as pool:
            results=list(pool.map(evaluate,jobs))
    table=[{},{}]
    for job,data in zip(jobs,results):
        table[job[1]].update(data)
    for n,values in enumerate(table):
        assert sorted((u,x[0]) for u,x in values.items())==sorted(samples(n))
    return table


def check_poly(xy,d,expected):
    xy=sorted(xy)
    assert len(set(x for x,y in xy))==len(xy)>d+1
    F=interpolate(xy[:d+1],p)
    assert all(horner(F,x,p)==y for x,y in xy[d+1:])
    digest=hashlib.sha256(str(F).encode()).hexdigest()
    print('degree',len(F)-1,'extra points',len(xy)-d-1,'sha256',digest,flush=True)
    assert digest==expected
    return F


def check_cusps():
    expected=[
        [[31,18,14,6,5,1,1,1],[28,17,10,8,2,2,1]],
        [[30,18,14,6,5,1,1,1],[27,17,10,8,2,2,1]],
    ]
    for r in (2,3):
        data=[lower(C) for C in mat(8,r)]
        assert data==expected[r-2]
        print('ratio',r,'coranks',data,'cusp order',sum(map(sum,data)),flush=True)


def verify(table):
    V,W=table
    H=check_poly(V.values(),3430,'03aabd6029a3c16ede56895d7ebbea34cd153fb771aad639e8bb0169a48372b1')
    assert len(H)==3431 and H[-1]==1 and not any(H[:538]) and H[538]
    # Strip the cubic cusp from the smaller determinants only.
    # H retains its full cusp factor so no characteristic-zero claim
    # about the 538 is needed to exclude the cyclic configurations.
    G=comp(H,p)
    assert len(G)==10291 and G[-1] and G[0] and horner(G,1,p)
    for u in (7,19,28,100,1000):
        assert horner(G,u,p)==horner(H,param(u,p),p)*pow(u*(u-1),3430,p)%p
    print('large residual chart degree',len(G)-1,'cusp in reduction',538,flush=True)
    for i,d0,d1,dinf,m,digest in (
        (1,50,30,46,145,'1a10e78e3dfd1b5ca80db08cf89e927c9f40d1d412ecd36297e08396f7211e53'),
        (2,38,34,54,143,'74769cc035f03766d4eaa4c6f762dc867a477e20baaae77a51faf20dc46038ad')):
        xy=[(u,v[i]*pow(u,-105*d0,p)*pow(u-1,-105*d1,p)%p) for u,v in W.items()]
        C=check_poly(xy,(156-d0-d1-dinf)*105,digest)
        for _ in range(m):
            C=exquo(C,[1,5,-8,1],p)
        h=gcd(G,C,p)
        assert h==[1]
        print('ratio',i+1,'smaller stripped degree',len(C)-1,'gcd',h,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,choices=(1,2,3),default=1)
    parser.add_argument('--work',type=Path,required=True)
    args=parser.parse_args()
    check_cusps()
    verify(acquire(args.work,args.workers))


if __name__=='__main__':
    main()
'''),
    "q1cusp.py": ("5a89d3584afaff22c213b1b2b39ea58ce4a5f5881a78e6b14d2130043edf4033", r'''"""Optional direct width-one cusp valuation of the cyclic 343 by 343 bracket.
Run python3 -B q1cusp.py 0 and python3 -B q1cusp.py 1.
Each block is independently reproducible. Requires q1extra.py alongside.
"""
from q1extra import series, sympairs, prod3, signs, I2, IX7, lower
from itertools import product
import sys
def big(e):
    k=256
    assert e<=12 and 15**42*720*8**3*128 < 1<<(k-1)
    B=1<<k
    S=series(e)
    H=[[sum(S[n][i][j]<<(k*n) for n in range(e+1)) for j in range(8)] for i in range(6)]
    W=sympairs(H)
    def unpack(t):
        s=[]
        for j in range(e+1):
            x=(t+B//2)%B-B//2
            s.append(x)
            t=(t-x)>>k
        return s
    r=[(0,1,0),(-2,0,1),(1,-1,-1),(1,-1,-1),(-2,0,1),(0,1,0)]
    r3=[(x-1,y,z) for x,y,z in map(lambda q:prod3(q,q),r)]
    rr=[prod3(r[i],r[j]) for i,j in I2]
    rr3=[prod3(r3[i],r3[j]) for i,j in I2]
    W2=[[[x*r for x,r in zip(w,t)] for t in zip(*rr)] for w in W]
    W3=[[[x*r for x,r in zip(w,t)] for t in zip(*rr3)] for w in W]
    mask=(1<<(k*(e+1)))-1
    def combine2(A,B):
        return [[sum(A[i]*T[j]*s for i,j,s in l)&mask for l in signs] for T in B]
    def times2(R,C):
        vals=[sum(x*y for x,y in zip(A,B))&mask for A in R for B in C]
        a,b,c,d,e,f,g,h,i=vals
        return list(zip(unpack(a+f+h-i),unpack(b+d+2*(f+h)-i),unpack(c+e+g-f-h+3*i)))
    D=[[[times2(combine,C) for C in W3] for combine in [combine2(A,B) for B in W2]] for A in W]
    def block(d):
        ix=[(i,r,j) for i,r,j in product(range(7),repeat=3) if (i+j+r)%2==d]
        return [[D[IX7[i,a]][IX7[r,b]][IX7[j,c]] for a,b,c in ix] for i,r,j in ix]
    return block(0),block(1)
if __name__=="__main__":
    b=int(sys.argv[1])
    assert b in (0,1)
    vals=lower(big(12)[b])
    assert vals==([95,58,49,25,22,7,7,7,1,1],[93,60,40,34,13,13,7,3,3])[b]
    print(b,vals,sum(vals))
'''),
    "q1level.py": ("c2832d5201a6b84ea6b11ccab8f3433604ef33d7c01ebeb87a247635b8d8e8cb", r'''"""Finite-field noncollinear level-seven certificate. Needs q1extra.py.
Run python3 -B q1level.py --work checkpoints --workers 3
Use one to three workers. Reusing --work resumes by completed input row.
The matrix digests bind normalized samples. The mathematical reduction,
modular degrees, and treatment of cusps are given in the proof.
"""
from q1extra import (ij,IX7,I2,LU,L4,sign,order,m4idx,wedge,outer,matrices,
                     det,curve,horner,interpolate,norm,gcd,exquo)
from pathlib import Path
from functools import lru_cache
from itertools import combinations,permutations,product,islice
from math import comb
import sys,math,hashlib,time,argparse
from concurrent.futures import ProcessPoolExecutor

p=524287
zeta=next(pow(a,(p-1)//7,p) for a in range(2,100) if pow(a,(p-1)//7,p)!=1)
omega=next(pow(a,(p-1)//3,p) for a in range(2,100) if pow(a,(p-1)//3,p)!=1)
third=pow(3,-1,p)
fourth=pow(4,-1,p)
root3=[0]*p
for a in range(p):
    root3[a*a*a%p]=a
sq=[0]*p
for a in range(1,p//2+1):sq[a*a%p]=a
def model(u):
    b=u*u*(u-1)%p
    a1=(1+u-u*u)%p
    a=(-b+a1*a1*fourth)%p
    e=-2*a1*b*fourth%p
    c=b*b*fourth%p
    return (0,-2*b*fourth%p),a,e,c
def split(u):
    P,a,e,f=model(u)
    d=a*third%p
    A=-(e-3*d*d)*third%p
    B=-(f-d*e+2*d*d*d)*2*fourth%p
    h=sq[(B*B-A*A*A)%p]
    if not h:return
    y=root3[(B+h)%p]
    if not y:return
    x=A*pow(y,-1,p)%p
    r=[(x+y-d)%p,(x*omega+y*omega**2-d)%p,(x*omega**2+y*omega-d)%p]
    for index in range(3):
        r0,r1,r2=r[index:]+r[:index]
        s=sq[(r1-r0)*(r2-r0)%p]
        if s:
            aa,bb=r0+s,r0-s
            t=sq[(r1-aa)*pow(r1-bb,-1,p)%p]
            if not t:
                r1,r2=r2,r1
                t=sq[(r1-aa)*pow(r1-bb,-1,p)%p]
            if not t:continue
            assert all((z**3+a*z*z+e*z+f)%p==0 for z in r)
            return P,(a,e,f),(r0,r1,r2),(aa,bb,t)
def miller(R,U,a,e,add):
    X,Y=U
    G=1
    for i in range(3):
        u,v=R
        m=(3*u*u+2*a*u+e)*pow(2*v,-1,p)%p
        R=add(R,R)
        G=G*G*(Y-v-m*(X-u))*pow(X-R[0],-1,p)%p
    return G
def basis(data):
    P,(a,e,f),rt,ab=data
    add,mult,odd=curve(p,a,e,f)
    base={mult(P,j) for j in range(7)}
    for x in range(1,30):
        y=sq[(x**3+a*x*x+e*x+f)%p]
        if not y:continue
        W=(x,y)
        V=mult(W,196)
        L=mult(V,2667)
        for m in range(2667,2683):
            if L is None:break
            L=add(L,V)
        else:return None
        if m%7==0:return None
        R=mult(W,4*m)
        if R in base:continue
        if mult(R,7) is not None:return None
        ratio=-miller(P,R,a,e,add)*pow(miller(R,P,a,e,add),-1,p)%p
        assert ratio!=1 and pow(ratio,7,p)==1
        for i in range(1,7):
            if pow(ratio,i,p)==zeta:return mult(R,i)
def stream():
    for u in range(2,p):
        d=split(u)
        if not d:continue
        R=basis(d)
        if R:yield u,R

assert all(p%i for i in range(2, math.isqrt(p)+1))
def shift(ab):
    a,b,t=ab
    aa=[-a%p,b*t%p]
    bb=[1,-t%p]
    def xmul(A,B):
        G=[0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):G[i+j]+=a*b
        return [n%p for n in G]
    F=[[1]]
    G=[[1]]
    for j in range(7):
        F.append(xmul(F[-1],aa))
        G.append(xmul(G[-1],bb))
    return list(zip(*(xmul(F[7-i],G[i]) for i in range(8)))),(a-b)*t%p
def change(A,L):
    return [[sum(a*b for a,b in zip(row,col))%p for col in L] for row in A]
def levelrow(u,PQ):
    P,(a,e,f),rt,ab=split(u)
    add,mult,odd=curve(p,a,e,f)
    L,ld=shift(ab)
    delta=pow(u*(u-1),7,p)*(u**3-8*u**2+5*u+1)%p
    fac=pow(delta,2,p)*pow(ld,-21,p)%p
    def cn(R):
        N=R[0],-R[1]%p
        Z=rt[0],0
        C=miller(R,Z,a,e,add)*miller(N,add(Z,N),a,e,add)%p
        return pow(C,-2,p)
    def process(R):
        return wedge(change(odd(R),L),p),cn(R)
    level=[add(PQ,mult(P,k)) for k in range(7)]
    return fac,P,level,add,mult,process
rev=lambda u:tuple(6-x for x in u)

mirror=[IX7[6-i,6-j] for i,j in ij]
def mklink(odd,sign):
    I=[x for x in product(range(7),repeat=3) if sum(x)%2==odd and (x<rev(x) or x==rev(x) and sign==1)]
    ids={}
    def link(x,y):
        i,j,k=[IX7[s,t] for s,t in zip(x,y)]
        ii,jj,kk=mirror[i],mirror[j],mirror[k]
        if (ii,jj)<(i,j):i,j,k=ii,jj,kk
        return ids.setdefault((i,j),len(ids)),57*k
    links=[]
    for x in I:
        links.append([(*link(x,y),*link(x,rev(y)),int(y==rev(y))) for y in I])
    return list(ids),links,sign
layouts=[mklink(1,-1),mklink(1,1),mklink(0,1),mklink(0,-1)]
def block(A,B,C,layout=layouts[0]):
    ids,links,sign=layout
    codes=[sum(x<<(57*r) for r,x in enumerate(row)) for row in zip(*C)]
    M=[sum(t*z for t,z in zip(outer(A[i],B[j],p),codes)) for i,j in ids]
    mask=(1<<57)-1
    BIAS=p*p*20
    if sign<0:
        rows=[sum((BIAS+((M[i]>>j)&mask)-((M[k]>>l)&mask))<<(57*r) for r,(i,j,k,l,d) in enumerate(link)) for link in links]
    else:
        rows=[sum((((M[i]>>j)&mask)+((M[k]>>l)&mask)*(1-d))<<(57*r) for r,(i,j,k,l,d) in enumerate(link)) for link in links]
    return det(rows,p)

def calcG(u,Q,typ):
    fac,P,level,add,mult,process=levelrow(u,Q)
    a,b=typ
    A,az=process(P)
    B=[process(W) for W in level]
    C=[process(mult(W,b)) for W in level] if b!=1 and b!=0 else B
    if b==0:fac2=process(mult(P,a))
    vals=[]
    for j,(X,x) in enumerate(B):
        Y,y=C[(j+a*pow(b,-1,7))%7] if b else fac2
        vals.append(block(A,X,Y)*pow(fac*az*x*y,85,p)%p)
    return vals

def mcurve(p,a,b,c):
    def add(P,Q):
        if P is None or Q is None:return Q if P is None else P
        x,y=P
        u,v=Q
        if x==u and (y+v)%p==0:return None
        m=((3*x*x+2*a*x+b)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        r=(m*m-x-u-a)%p
        return r,(m*(x-r)-y)%p
    def mult(P,n):
        if n==0:return None
        if n%2:return add(P,mult(P,n-1))
        return mult(add(P,P),n//2)
    def mul(u,v):
        return [sum(u[j]*v[i-j] for j in range(i+1))%p for i in range(12)]
    def inv(u):
        assert u[0]==1
        v=[1]
        for i in range(1,12):v.append(-sum(u[j]*v[i-j] for j in range(1,i+1))%p)
        return v
    s=[1]
    for n in range(1,6):
        s.append((((a,b,c,0,0)[n-1]-sum(s[j]*s[n-j] for j in range(1,n)))*pow(2,-1,p))%p)
    S=[z for i in s for z in (i,0)]
    def odd(P):
        x,y=P
        assert (y*y-x**3-a*x*x-b*x-c)%p==0
        G=[1]+[0]*11
        R=P
        for j in range(3):
            u,v=R
            m=(3*u*u+2*a*u+b)*pow(2*v,-1,p)%p
            R=add(R,R)
            L=S[:]
            L[1]=-m
            L[3]=(m*u-v)%p
            L=mul(L,inv([1,0,-R[0]]+[0]*9))
            G=mul(mul(G,G),L)
        assert R==P
        H=mul(G,inv(S))
        return [G[5],H[4],G[3],H[2],G[1],H[0]]
    return add,mult,odd

def deg7(d):
    u,Q=d
    T,a,e,f=model(u)
    add,mult,millercoeff=mcurve(p,a,e,f)
    cache={}
    def col(i,j):
        n=(i%7,j%7)
        if n not in cache:cache[n]=millercoeff(add(mult(T,n[0]),mult(Q,n[1])))
        return cache[n]
    def minors(a,b):
        for I in combinations(range(6),3):
            def minor(x,y,z):
                i,j,k=I
                return (x[i]*(y[j]*z[k]-y[k]*z[j])+x[j]*(y[k]*z[i]-y[i]*z[k])+x[k]*(y[i]*z[j]-y[j]*z[i]))%p
            yield math.prod(minor(col(1,0),col(m,1),col(a+b*m,b)) for m in range(7))%p
    return [[*minors(a,b)] for a,b in [(2,0),(3,0),(1,1),(2,1),(2,2),(3,6)]]
def run7_at(m):
    data=[(u,curve(p,*model(u)[1:])[1](Q,m)) for u,Q in islice(inputs(),180)]
    values=list(map(deg7,data))
    for j in range(6):
        h=None
        for i,I in enumerate(combinations(range(6),3)):
            d=14*(21-sum(a+2 for a in I))
            xy=[(u,row[j][i]) for (u,Q),row in zip(data,values)]
            c=interpolate(xy[:d+1],p)
            assert all(horner(c,x,p)==y for x,y in xy[d+1:])
            if c:
                f=strip(c)[1]
                h=gcd(h,f,p) if h else f
        assert h==[1]
    print("degree-seven gcds",m,[1]*6,flush=True)

def run7():
    for m in range(1,7):run7_at(m)

def evcurve(p,a,b,c):
    def add(P,Q):
        if P is None or Q is None:return Q if P is None else P
        x,y=P
        u,v=Q
        if x==u and (y+v)%p==0:return None
        m=((3*x*x+2*a*x+b)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        r=(m*m-x-u-a)%p
        return r,(m*(x-r)-y)%p
    def mult(P,n):
        if n==0:return None
        if n%2:return add(P,mult(P,n-1))
        return mult(add(P,P),n//2)
    def mul(u,v):
        return [sum(u[j]*v[i-j] for j in range(i+1))%p for i in range(15)]
    def inv(u):
        assert u[0]==1
        v=[1]
        for i in range(1,15):v.append(-sum(u[j]*v[i-j] for j in range(1,i+1))%p)
        return v
    s=[1]
    for n in range(1,9):
        s.append((((a,b,c,0,0,0,0,0)[n-1]-sum(s[j]*s[n-j] for j in range(1,n)))*pow(2,-1,p))%p)
    S=[z for i in s for z in (i,0)]
    def odd(P):
        x,y=P
        assert (y*y-x**3-a*x*x-b*x-c)%p==0
        G=[1]+[0]*14
        R=P
        for j in range(3):
            u,v=R
            m=(3*u*u+2*a*u+b)*pow(2*v,-1,p)%p
            R=add(R,R)
            L=S[:]
            L[1]=-m
            L[3]=(m*u-v)%p
            L=mul(L,inv([1,0,-R[0]]+[0]*12))
            G=mul(mul(G,G),L)
        assert R==P
        # z^14 m_P^2 / S(z), S(z)^2=z^6 F(z^-2).
        Z=mul(G,G)
        # x(U-P) = (x_P X^2 + (b + 2a x_P + x_P^2) X + b x_P + 2c + 2 y_P Y)/(X-x_P)^2
        X=[x,0,(b+2*a*x+x*x)%p,0,(b*x+2*c)%p]+[0]*10
        for i in range(1,15,2):X[i]=2*y*S[i-1]%p
        D=inv([1,0,-x]+[0]*12)
        X=mul(mul(X,D),D)
        out=[]
        for i in range(8):
            out.append([n*comb(7,i)%p for n in Z[::2]])
            Z=mul(Z,X)
        return list(map(list,zip(*out)))
    return add,mult,odd

def d4(mat,I):
    a,b,c,d=[mat[i] for i in I]
    return sum(s*a[i]*b[j]*c[k]*d[l] for (i,j,k,l),s in perms4)
perms4=[(u,sign(u)) for u in permutations(range(4))]
subs=list(combinations(range(8),4))
def ext4(M):
    F=[]
    for I in subs:
        T=[M[i] for i in I]
        C=[[d4([[r[j] for j in J] for r in T],range(4))] for J in subs]
        F.append([r[0] for r in C])
    R=[list(row) for row in zip(*F)]
    for i in order:
        for j,k in LU[i]:
            R[i]=[(x+k*y)%p for x,y in zip(R[i],R[j])]
        R[i]=[x%p for x in R[i]]
    return R
def evenmat(A,B):
    W=ext4(A)
    V=ext4(B)
    D=[(subs.index(J),sign(I+J)) for I in subs for J in [tuple(j for j in range(8) if j not in I)]]
    W1=[[row[i]*s for i,s in D] for row in W]
    H=[[sum(x*y for x,y in zip(r,v))%p for v in V] for r in W1]
    return [[H[i][j] for i in L for j in M] for L in m4idx for M in m4idx]
def rank(M):
    A=[row[:] for row in M]
    h=0
    for j in range(len(M[0])):
        idx=next((i for i in range(h,len(A)) if A[i][j]%p),None)
        if idx is None:continue
        A[h],A[idx]=A[idx],A[h]
        z=pow(A[h][j],-1,p)
        V=[z*t%p for t in A[h][j:]]
        for i in range(h+1,len(A)):
            t=A[i][j]
            if t:A[i][j:]=[(x-t*y)%p for x,y in zip(A[i][j:],V)]
        h+=1
    return h
def od2(A,B):
    T=list(combinations(range(6),4))
    x=wedge(A,p)
    y=wedge(B,p)
    R=[[outer(s,t,p) for t in y] for s in x]
    return [[R[IX7[a,b]][IX7[c,d]] for b,d in product(range(7),repeat=2)] for a,c in product(range(7),repeat=2)]

def midpoint(u,Q):
    P,a,e,f=model(u)
    add,mult,odd=curve(p,a,e,f)
    even=evcurve(p,a,e,f)[2]
    R,S=mult(add(P,Q),4),mult(add(P,mult(Q,6)),4)
    H=evenmat(even(R),even(S))
    V=od2(odd(R),odd(S))
    ranks=rank(H),rank([[sum(v[i]*(i+1) for i in range(15))%p for v in row] for row in V])
    assert ranks==(225,49)
    print("midpoint",u,Q,ranks,flush=True)

def trace(D):
    F={}
    for u,Q in inputs():
        if u in D:
            P,(a,e,f),r,t=split(u)
            add,mult,odd=curve(p,a,e,f)
            L=[add(Q,mult(P,j))[0] for j in range(7)]
            F[u]=L
    return F

def mul(A,B):
    if not A or not B:return []
    if min(len(A),len(B))<20:
        R=[0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                R[i+j]+=a*b
        return [x%p for x in R]
    assert min(len(A),len(B))*p*p<2**56
    def pack(X):return int.from_bytes(b''.join(a.to_bytes(7,'little') for a in X),'little')
    s=(pack(A)*pack(B)).to_bytes(7*(len(A)+len(B)-1),'little')
    return [int.from_bytes(s[i:i+7],'little')%p for i in range(0,len(s),7)]
def plus(A,B):return [(a+b)%p for a,b in zip(A+[0]*max(len(B)-len(A),0),B+[0]*max(len(A)-len(B),0))]
def scale(a,B):return [a*b%p for b in B]
def prod(A,B):return [a*b%p for a,b in zip(A,B)]
def multipoint(X,Y):
    # Lagrange via shared denominator and product tree.
    ww=[]
    for x in X:
        t=1
        for z in X:
            if z!=x:t=t*(x-z)%p
        ww.append(pow(t,-1,p))
    def rec(i,j):
        if j-i==1:return [(-X[i])%p,1],[[ww[i]*y[i]%p] for y in Y]
        q=(i+j)//2
        G,A=rec(i,q)
        H,B=rec(q,j)
        return mul(G,H),[plus(mul(H,a),mul(G,b)) for a,b in zip(A,B)]
    return list(map(norm,rec(0,len(X))[1]))
g=next(a for a in range(2,100) if all(pow(a,(p-1)//f,p)!=1 for f in (2,3,7,19,73)))
@lru_cache(None)
def geom(n):
    X=[1]
    D=[1]
    U=[1]
    for j in range(1,2*n+2):
        X.append(X[-1]*g%p)
        D.append(D[-1]*(X[-1]-1)%p)
        U.append(U[-1]*X[-2]%p)
    V=[pow(t,-1,p) for t in U]
    Q=[1]
    W=[]
    for i in range(n):
        Q.append(-Q[-1]*X[i]*(X[n-i]-1)*pow(X[i+1]-1,-1,p)%p)
        a=n-i-1
        W.append(pow(U[i]*pow(X[i],a,p)*D[i]*D[a]*(-1)**(a%2),-1,p))
    return X,U,V,Q,W
def geo(A,n):
    X,U,V,Q,W=geom(n)
    H=mul(prod(A,V)[::-1],U[:n+len(A)-1])
    return prod(H[len(A)-1:len(A)+n-1],V)
def invgeo(Y):
    n=len(Y)
    X,U,V,Q,W=geom(n)
    T=geo(prod(W,Y),n)
    return norm(mul(Q,T)[:n][::-1])
def d7(C):
    A=[C[i:i+7] for i in range(7)]
    d=1
    for j in range(7):
        if not A[j][j]:
            k=next((i for i in range(j+1,7) if A[i][j]),-1)
            if k<0:return 0
            A[j],A[k]=A[k],A[j]
            d=-d
        r=A[j]
        d=d*r[j]%p
        z=-pow(r[j],-1,p)
        for i in range(j+1,7):
            t=A[i][j]*z%p
            for k in range(j+1,7):A[i][k]=(A[i][k]+t*r[k])%p
    return d
def traces(D,s):
    F=trace(D)
    rows=[]
    for u,v in sorted(F.items()):
        G=D[u]
        H=G[s:]+G[:s]
        rows.append([sum(x)%p for x in (G,H)]+[sum(t)%p for i in range(1,13) for t in ([z*pow(y,i,p) for z,y in zip(G,v)],[z*pow(y,i,p) for z,y in zip(H,v)])])
    L=multipoint(sorted(F)[:3090],list(zip(*rows[:3090]))[:14])
    assert all(len(L[i])-1<=3060+4*(i//2) for i in range(14))
    for u,r in zip(sorted(F)[3090:],rows[3090:]):
        assert [horner(h,u,p) for h in L]==r[:14]
    # Elementary symmetric functions of the seven x-values
    M=[]
    for u,v in sorted(F.items())[:36]:
        X=[1]
        for x in v:X=mul(X,[-x%p,1])
        M.append(X)
    P=[interpolate(list(zip(sorted(F)[:30],c[:30])),p) for c in zip(*M)]
    assert all(len(f)-1<=4*(7-i) for i,f in enumerate(P))
    for i in range(7,13):
        for j in range(2):
            R=[]
            for k in range(7):R=plus(R,mul(P[k],L[2*(i-7+k)+j]))
            L.append(scale(-1,R))
    for u,r in zip(sorted(F)[3090:],rows[3090:]):
        assert [horner(h,u,p) for h in L]==r
    return L,P

cusps=[0,1]+[i for i in range(p) if (i*i*(i-8)+5*i+1)%p==0]
@lru_cache(None)
def factorials(n):
    A=[1]
    for i in range(1,n):A.append(A[-1]*i%p)
    J=[pow(A[-1],-1,p)]
    for i in range(n-1,0,-1):J.append(J[-1]*i%p)
    return A,J[::-1]
def shiftp(f,z):
    if z==0:return f
    n=len(f)
    A,J=factorials(n)
    U=[1]
    for j in range(1,n):U.append(U[-1]*z%p)
    return prod(mul(prod(A,f)[::-1],prod(U,J))[:n][::-1],J)
def strip(f):
    orders=[21589-len(f)]
    a=0
    for z in cusps:
        f=shiftp(f,z-a)
        k=next(i for i,v in enumerate(f) if v)
        orders.append(k)
        f=f[k:]
        a=z
    return orders,shiftp(f,-a)

DIGESTS={(1, 1): '2abdd27f2e862e5a431d375d961da020156c6128508128fe89dcc1f74049a0f5', (2, 0): 'f67ab74df9c10ee32fedc3255e8327e299e925352a76634f49fc9ecd295bb8ea', (3, 0): 'e277447545ecd2c5876b2003f7c3fbfeb1095ec3bd089596f31d6c0f3edb14e0', (2, 1): 'e01bdb9419c8081418040eeab970fe7cd3f135a280500596533536a834abc6be', (3, 6): '51f994a6436297567ca5df068afcf7b5eb5b6ed3bc1712e9999ccf21af7a24af', (2, 2): 'db35412746e6eb1bd46206095a2fb317c693f64368db14c1140cd818f4b34f34', (3, 2): '2b25cedbfbba81b53385822de64498ad00301509b7d5879896c644f02fb5b5a2'}

@lru_cache(None)
def sample_points():
    return list(islice(stream(),3100))


def inputs():
    yield from sample_points()


def verify_points():
    got=set()
    for u,Q in inputs():
        assert u not in got and u not in cusps
        got.add(u)
        P,(a,e,f),rt,ab=split(u)
        add,mult,odd=curve(p,a,e,f)
        assert mult(P,7) is None and mult(Q,7) is None
        assert Q not in {mult(P,j) for j in range(7)}
        assert all((y*y-x**3-a*x*x-e*x-f)%p==0 for x,y in (P,Q))
        assert -miller(P,Q,a,e,add)*pow(miller(Q,P,a,e,add),-1,p)%p==zeta
    assert len(got)==3100
    assert len(cusps)==5 and len(set(geom(21595)[0][:21595]))==21595
    for u,Q in islice(inputs(),3):
        fac,P,level,add,mult,process=levelrow(u,Q)
        A,B,C=[process(R)[0] for R in (P,Q,level[1])]
        assert det(matrices(A,B,C,p),p)==math.prod(block(A,B,C,L) for L in layouts)%p
    print('verified',len(got),'generator charts, zeta',zeta,flush=True)


def read_rows(path):
    d={}
    if path.exists():
        for line in path.read_text().splitlines():
            vals=line.split()
            if len(vals)!=8:
                continue
            u,*v=map(int,vals)
            assert u not in d or d[u]==v
            d[u]=v
    return d


def make_rows(job):
    work,a,b,i=job
    path=work/f'G-{a}-{b}-{i}.txt'
    data=read_rows(path)
    todo=[(u,Q) for u,Q in sample_points()[i::3] if u not in data]
    if todo:
        with path.open('a') as fp:
            print('',file=fp)
            for u,Q in todo:
                data[u]=calcG(u,Q,(a,b))
                print(u,*data[u],file=fp,flush=True)
    assert set(data)=={u for u,Q in sample_points()[i::3]}
    return data


def recover(work,pool,typ):
    a,b=typ
    jobs=[(work,a,b,i) for i in range(3)]
    out={}
    for part in (pool.map(make_rows,jobs) if pool else map(make_rows,jobs)):
        out.update(part)
    digest=hashlib.sha256(str(sorted(out.items())).encode()).hexdigest()
    assert digest==DIGESTS[typ],(typ,digest)
    return out


def resolve_cm(L,P):
    R=[]
    for u in (69493,p+1-69493):
        assert (u*u-u+1)%p==0
        V=[horner(f,u,p) for f in P]
        W=[horner(f,u,p) for f in L]
        roots=[i for i in range(p) if not horner(V,i,p)]
        assert len(roots)==7
        A,a,e,f=model(u)
        add,mult,odd=curve(p,a,e,f)
        for x in roots:
            C=exquo(V,[-x%p,1],p)
            ell=[sum(a*b for a,b in zip(C,W[i::2]))%p for i in range(2)]
            if any(ell):continue
            y=sq[(x**3+a*x*x+e*x+f)%p]
            assert y
            Q=(x,y)
            if -miller(A,Q,a,e,add)*pow(miller(Q,A,a,e,add),-1,p)%p!=zeta:
                Q=x,-y%p
            assert mult(Q,7) is None and -miller(A,Q,a,e,add)*pow(miller(Q,A,a,e,add),-1,p)%p==zeta
            # G(P,Q) and G(P,Q+P) describe the parallelogram with side Q+P.
            midpoint(u,add(A,Q))
            R.append((u,x))
    assert R==[(69493,15628),(p+1-69493,224184)]


def certify(pair,V,W):
    k=21595
    A=[geo(q,k) for q in V]
    B=[geo(q,k) for q in W]
    H=[]
    for t in (0,17):
        D=[d7([(x+t*y)%p for x,y in zip(v,w)]) for v,w in zip(zip(*A),zip(*B))]
        F=invgeo(D)
        assert len(F)-1<=21588 and geo(F,k)==D
        e,Q=strip(F)
        assert sum(e)+len(Q)-1==21588
        for x in [29,39,101]:
            c=pow(x,e[1],p)
            for z,j in zip(cusps[1:],e[2:]):c=c*pow(x-z,j,p)%p
            assert horner(F,x,p)==c*horner(Q,x,p)%p
        print(pair,t,e,len(Q)-1,flush=True)
        H.append(Q)
    J=gcd(*H,p)
    expected=[1]
    if pair==(1,1):
        for _ in range(56):expected=mul(expected,[1,p-1,1])
    assert J==expected
    print(pair,'common residual degree',len(J)-1,flush=True)


def run_all(work,pool):
    cache={}
    def take(typ,s):
        key=typ,s
        if key not in cache:
            D=recover(work,pool,typ)
            cache[key]=traces(D,s)
        return cache[key]
    for typ,s in (((1,1),1),((2,0),2),((2,1),6)):
        L,P=take(typ,s)
        certify(typ,L[::2],L[1::2])
        if typ==(1,1):resolve_cm(L,P)
    for first,second,s in (((3,0),(2,0),6),((3,6),(1,1),5),((2,2),(3,2),6)):
        L,P=take(first,0)
        M,Q=take(second,s)
        assert Q==P
        certify(first,L[::2],M[1::2])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--workers',type=int,choices=(1,2,3),default=1)
    args=parser.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    verify_points()
    run7()
    if args.workers>1:
        with ProcessPoolExecutor(args.workers) as pool:
            run_all(args.work,pool)
    else:
        run_all(args.work,None)


if __name__=='__main__':
    main()
'''),
    "q1support.py": ("474fbee8dae3f941c868167b83f5a8b1c4243598626272f102ec519c1dc5b7db", r'''"""Original odd bracket singular support on the smooth ordered level curve
in characteristic 524287. First run q1level.py with the same --work dir.
Usage: python3 -B q1support.py --work checkpoints --workers 3
"""
from q1level import (Path, lru_cache, islice, stream, split, p, mcurve, calcG, prod,
                     DIGESTS, horner, multipoint, interpolate, plus, mul, scale, norm,
                     geo, invgeo, gcd, d7, shiftp, cusps, recover, argparse, hashlib,
                     ProcessPoolExecutor)
from q1extra import rem, curve

@lru_cache(None)
def samples():
    return list(islice(stream(),3135))
def h_row(u,Q,types):
    P,(a,e,f),roots,ab=split(u)
    answer=[[1]*7 for _ in types]
    for r in roots:
        A=(a+3*r)%p
        B=(3*r*r+2*a*r+e)%p
        ap,bp,cp=A,-4*B%p,-4*A*B%p
        def phi(R):
            x,y=R
            X=(x-r)%p
            J=B*pow(X,-1,p)%p
            return (X+J)%p,y*(1-J*pow(X,-1,p))%p
        U,V=phi(P),phi(Q)
        add,mult,mc=mcurve(p,ap,bp,cp)
        cache={}
        def col(i,j):
            key=(i%7,j%7)
            if key not in cache:
                q=add(mult(U,key[0]),mult(V,key[1]))
                D=mc(q)
                cache[key]=D[1::2]
            return cache[key]
        def det3(x,y,z):
            return (x[0]*(y[1]*z[2]-y[2]*z[1])+x[1]*(y[2]*z[0]-y[0]*z[2])+x[2]*(y[0]*z[1]-y[1]*z[0]))%p
        for t,(i,j) in enumerate(types):
            for k in range(7):
                answer[t][k]=answer[t][k]*det3(col(1,0),col(k,1),col(i+j*k,j))%p
    return answer
def generate(job):
    work,slot=job
    fn=work/Path(f'fixed-{slot}.txt')
    done={int(s.split()[0]) for s in fn.read_text().splitlines() if len(s.split())==50} if fn.exists() else set()
    types=list(DIGESTS)
    with fn.open('a') as fp:
        print('',file=fp)
        for i,(u,Q) in enumerate(samples()):
            if i%3!=slot or u in done:continue
            H=h_row(u,Q,types)
            if i>=3100:
                for j,t in enumerate(types):
                    H[j]=prod(H[j],calcG(u,Q,t))
            print(u,*[k for h in H for k in h],file=fp,flush=True)

def trace(D):
    F={}
    for u,Q in samples():
        if u in D:
            P,(a,e,f),r,t=split(u)
            add,mult,odd=curve(p,a,e,f)
            L=[add(Q,mult(P,j))[0] for j in range(7)]
            F[u]=L
    return F

def traces(D,s):
    F=trace(D)
    rows=[]
    for u,v in sorted(F.items()):
        G=D[u]
        H=G[s:]+G[:s]
        rows.append([sum(x)%p for x in (G,H)]+[sum(t)%p for i in range(1,13) for t in ([z*pow(y,i,p) for z,y in zip(G,v)],[z*pow(y,i,p) for z,y in zip(H,v)])])
    L=multipoint(sorted(F)[:3125],list(zip(*rows[:3125]))[:14])
    assert all(len(L[i])-1<=3096+4*(i//2) for i in range(14))
    for u,r in zip(sorted(F)[3125:],rows[3125:]):
        assert [horner(h,u,p) for h in L]==r[:14]
    # Elementary symmetric functions of the seven x-values
    M=[]
    for u,v in sorted(F.items())[:36]:
        X=[1]
        for x in v:X=mul(X,[-x%p,1])
        M.append(X)
    P=[interpolate(list(zip(sorted(F)[:30],c[:30])),p) for c in zip(*M)]
    assert all(len(f)-1<=4*(7-i) for i,f in enumerate(P))
    for i in range(7,13):
        for j in range(2):
            R=[]
            for k in range(7):R=plus(R,mul(P[k],L[2*(i-7+k)+j]))
            L.append(scale(-1,R))
    for u,r in zip(sorted(F)[3125:],rows[3125:]):
        assert [horner(h,u,p) for h in L]==r
    return L,P

def strip(f):
    orders=[21841-len(f)]
    a=0
    for z in cusps:
        f=shiftp(f,z-a)
        k=next(i for i,v in enumerate(f) if v)
        orders.append(k)
        f=f[k:]
        a=z
    return orders,shiftp(f,-a)

def certify(pair,V,W):
    k=21848
    A=[geo(q,k) for q in V]
    B=[geo(q,k) for q in W]
    H=[]
    for t in (0,17):
        D=[d7([(x+t*y)%p for x,y in zip(v,w)]) for v,w in zip(zip(*A),zip(*B))]
        F=invgeo(D)
        assert len(F)-1<=21840 and geo(F,k)==D
        e,Q=strip(F)
        assert sum(e)+len(Q)-1==21840
        for x in [29,39,101]:
            c=pow(x,e[1],p)
            for z,j in zip(cusps[1:],e[2:]):c=c*pow(x-z,j,p)%p
            assert horner(F,x,p)==c*horner(Q,x,p)%p
        print(pair,t,e,len(Q)-1,flush=True)
        H.append(Q)
    J=gcd(*H,p)

    expected=[1]
    if pair==(1,1):
        expected=q6
        for _ in range(56):expected=mul(expected,q2)
    assert J==expected
    print(pair,'residual gcd degree',len(J)-1,flush=True)

def load(work,typ):
    D=recover(work,None,typ)
    j=list(DIGESTS).index(typ)*7
    T={}
    for i in range(3):
        for line in (work/f'fixed-{i}.txt').read_text().splitlines():
            if len(line.split())!=50:continue
            u,*v=map(int,line.split())
            t=v[j:j+7]
            T[u]=prod(D[u],t) if u in D else t
    assert len(T)==3135
    return T
def run(work,i):
    a,b,s,c,d,r=[(1,1,0,1,1,1),(2,0,0,2,0,2),(2,1,0,2,1,6),(3,0,0,2,0,6),(3,6,0,1,1,5),(2,2,0,3,2,6)][i]
    L,P=traces(load(work,(a,b)),r if (a,b)==(c,d) else 0)
    M,Q=(L,P) if (a,b)==(c,d) else traces(load(work,(c,d)),r)
    assert Q==P
    certify((a,b),L[::2],M[1::2])

    if i==0:
        for k,exp in [(q2,[475144,382761]),(q6,[134615,521331,357904,308093,192449,326551])]:
            F=fib(L,P,k)
            assert F==[exp,[1]]
            print('joint fibre polynomial',F,flush=True)

q2=[1,p-1,1]
q6=[1,p-1,14,p-33,24,p-5,1]
def fib(L,P,k):
    def red(x):return rem(norm(x[:]),k,p)
    def inv(x):
        x=red(x)
        r,t=k,[]
        y,v=x,[1]
        while y:
            R=r[:]
            a=pow(y[-1],-1,p)
            Q=[0]*(len(R)-len(y)+1)
            while len(R)>=len(y):
                i=len(R)-len(y)
                b=R[-1]*a%p
                Q[i]=b
                R=norm(plus(R,[0]*i+scale(-b,y)))
            r,y,t,v=y,R,v,red(plus(t,scale(-1,mul(Q,v))))
        assert len(r)==1
        return red(scale(pow(r[0],-1,p),t))
    def normy(A):
        while A and not A[-1]:A.pop()
        return A
    def remy(A,B):
        C=A[:]
        ib=inv(B[-1])
        while len(C)>=len(B):
            f=red(mul(ib,C[-1]))
            j=len(C)-len(B)
            for t,b in enumerate(B):
                C[t+j]=red(plus(C[t+j],scale(-1,mul(f,b))))
            normy(C)
        return C
    def gcdy(A,B):
        while B:A,B=B,remy(A,B)
        w=inv(A[-1])
        return [red(mul(x,w)) for x in A]
    def interp(L):
        D=[]
        for t in range(7):
            v=[]
            for i in range(7-t):
                v=red(plus(v,mul(red(P[i+t+1]),red(L[i]))))
            D.append(v)
        return D
    F=list(map(red,P))
    for v in (L[::2],L[1::2]):
        A=gcdy(F,normy(interp(v)))
        print('one',len(A)-1,flush=True)
    for v in (L[::2],L[1::2]):F=gcdy(F,normy(interp(v)))
    return F

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--workers',type=int,choices=(1,2,3),default=1)
    args=parser.parse_args()
    work=args.work
    for typ in DIGESTS:recover(work,None,typ)
    tasks=[(work,i) for i in range(3)]
    if args.workers==1:
        for job in tasks:generate(job)
    else:
        with ProcessPoolExecutor(args.workers) as pool:list(pool.map(generate,tasks))
    rows=[]
    for i in range(3):
        rows.extend(s for s in (work/f'fixed-{i}.txt').read_text().splitlines() if len(s.split())==50)
    assert hashlib.sha256(str(sorted(rows)).encode()).hexdigest()=='005c3ae01f024d4d6944a895354a012394c8858f593afc676649366ef0e247ec'
    b2=plus(mul([1,1,p-1],[1,1,p-1]),[0,0,4,p-4])
    b4=mul([1,1,p-1],[0,0,1,p-1])
    c4=plus(mul(b2,b2),scale(-24,b4))
    delta=[1,5,p-8,1]
    for i in range(7):delta=mul(delta,[0,p-1,1])
    for q,j in ((q2,0),(q6,54000)):
        assert gcd(q,delta,p)==[1]
        assert gcd(q,[i*a%p for i,a in enumerate(q)][1:],p)==[1]
        assert not rem(norm(plus(mul(mul(c4,c4),c4),scale(-j,delta))),q,p)
    if args.workers==1:
        for i in range(6):run(work,i)
    else:
        with ProcessPoolExecutor(args.workers) as pool:list(pool.map(run,[work]*6,range(6)))


if __name__=='__main__':
    main()
'''),
    "q1orders.py": ("e46d94886cf01dd60b6e5d7d94d4889856bc637d51e4a4a9aba4ce74fc331eba", r'''"""Run python3 -B q1orders.py. These finite order checks complement the proof."""
from itertools import product
from collections import Counter
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def partitions(n,k=1):
    if not n:
        yield ()
    for j in range(k,n+1):
        for rest in partitions(n-j,j):
            yield (j,)+rest


def main():
    c=Counter()
    for a in range(1,7):
        slack=99-95-max(0,a-2)-max(0,5-a)
        assert slack==(0 if a in (1,6) else 1)
        c['end']+=1
    for d in range(1,6):
        assert 3*(3*d+2)>6+2*d-2
        for gamma in (0,1):
            assert (21*d-6>=20*d-gamma)==(d==5 and gamma==1)
            c['jet']+=1
        assert all((2*j-1)%7!=0 or j==4 for j in range(1,d+1))
    d=13
    for remaining in (4,2):
        assert remaining*6>d
        d=d+7-6-6
        c['mirror']+=1
    assert d<5
    for n,s in product(range(1,6),range(2)):
        for l in range(1,n+1):
            j=n+3*l-3-s
            if j and j<=n:
                assert l==1 and j==n-s and j>0 and (l*j*j)%7
            c['infinity']+=1
        for a,b in product(range(n+1),range(n)):
            j=3*b-4*a+3+s
            if a!=b and -a<=j<=n-a and j:
                assert a==b+1 and j*j%7
            c['local']+=1
    for e,s in product(range(1,5),range(2)):
        for k in range(1,e+1):
            assert (k*(k+1))%7
            assert e-k>1 or -k-2!=-e+s
            c['common']+=1
    print('admissible mixed numerator exponents at most nine')
    for n in range(1,6):
        good=[]
        for i in range(10):
            j=i-2*n+2
            ok=(j!=-1 and ((j+1)%7==0 or j in (6-n,7-n)))
            if n==5 and j < -5:
                assert not ok or i==0
                ok=False
            if ok:good.append(i)
            c['numerator']+=1
        assert min(good)==n+4
        print(n,good)
    ok=[P for P in partitions(5) if sum(n+4 for n in P)<=9]
    assert ok==[(5,)]
    c['partitions']=len(list(partitions(5)))
    for k in (1,0,-2,-3,-4,-5):
        assert (k+1)%7
        c['final log']+=1
    for a,b in product(range(1,6),range(1,5)):
        assert -4*b-2*a < -b-3
        assert b+1<=5 and b%7
        c['last common']+=1
    for k,b in product(range(5),range(1,5)):
        assert (k+1)%7 and k-2<3*b
        c['last disjoint']+=1
    print(dict(c),sum(c.values()))


if __name__=='__main__':
    main()
'''),
}


def level_seven(export):
    if export is not None:
        export.mkdir(parents=True, exist_ok=True)
    for name, (expected, source) in LEVEL_SEVEN.items():
        data = source.encode("utf-8")
        require(digest(data) == expected, "embedded source " + name)
        if export is not None:
            path = export / name
            if not path.exists():
                with path.open("xb") as stream:
                    stream.write(data)
            require(path.read_bytes() == data, "conflicting export " + name)
            print("module", name, expected, flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=Path("."))
    p.add_argument("--work", type=Path, required=True, help="persistent checkpoint directory")
    p.add_argument("--through", type=int, choices=range(1,7), default=6)
    p.add_argument("--export-level7", type=Path, help="export supplementary sources and retain all checkpoints")
    args=p.parse_args()
    pins=sources(args.root)
    script=digest(Path(__file__).read_bytes())
    key=digest(encode([pins,script]))
    directory=args.work/key
    directory.mkdir(parents=True,exist_ok=True)
    print(json.dumps(dict(pins=pins,script=script)),flush=True)
    level_seven(args.export_level7)
    checks=kills=0
    records=[]
    for i,fn in enumerate((q1,q2,q3,q4,q5,q6)[:args.through],1):
        file=directory/(fn.__name__+".json")
        resume=file.is_file()
        if resume:
            item=json.loads(file.read_bytes())
        else:
            t=Test()
            result=fn(t)
            payload=dict(key=key,seat=i,tests=t.count,killed=t.killed,result=result)
            item=dict(data=payload,sha256=digest(encode(payload)))
            part=directory/(fn.__name__+"."+str(os.getpid())+"."+str(time.time_ns())+".part")
            with part.open("xb") as f:
                f.write(encode(item)+b"\n")
                f.flush()
                os.fsync(f.fileno())
            os.replace(part,file)
            item=json.loads(file.read_bytes())
        d=item["data"]
        require(item["sha256"]==digest(encode(d)) and d["key"]==key and d["seat"]==i,
                "invalid checkpoint")
        require(len(d["killed"]) >= 14 and d["tests"]>0 and
                all(len(w)==3 and w[1]!=w[2] for w in d["killed"].values()), "mutation evidence")
        records.append(item["sha256"])
        checks+=d["tests"]
        kills+=len(d["killed"])
        print(json.dumps(dict(seat=i,resumed=resume,checks=d["tests"],killed=len(d["killed"]),
                              result=d["result"],sha256=item["sha256"])),flush=True)
    require(args.through!=6 or kills>=80,"mutation floor")
    print(json.dumps(dict(stages=args.through,checks=checks,killed=kills,receipt=digest(encode(records)))))


if __name__=="__main__":
    main()
