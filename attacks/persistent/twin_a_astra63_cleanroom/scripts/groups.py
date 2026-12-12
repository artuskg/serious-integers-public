"""Exhaustive subgroup pair census; order of columns 3,3',4,5 then 2,2',4s,6s (pairs collapsed)."""
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
from math import gcd
from functools import lru_cache
import sympy as S
P=41959
x=S.Symbol('x'); h=x**5-x**4-18*x**3-15*x**2+13*x+3
f=x**6+54*x**5+937*x**4+4572*x**3-24918*x**2-286363*x-674486

def group():
    a=sorted((a,b,c,d) for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5==1)
    e=(1,0,0,1);a.remove(e); a=[e]+a
    ids={g:i for i,g in enumerate(a)}
    def mul(g,h):
        a,b,c,d=g; i,j,k,l=h
        return ids[tuple(t%5 for t in (a*i+b*k,a*j+b*l,c*i+d*k,c*j+d*l))]
    T=[[mul(g,h) for h in a] for g in a]; Z=ids[(4,0,0,4)]
    def order(g):
        i=g;s=1
        while i: i=T[i][g];s+=1
        return s
    return T,Z,[order(g) for g in range(120)]

def census(T,Z,o):
    G=frozenset(range(120)); I=frozenset([0]);cen=frozenset([0,Z]);
    def adj(H,g):
        if g in H: return H
        K=set(H); frontier={g}
        while frontier:
            v=frontier.pop()
            if v in K: continue
            coset={T[v][h] for h in H}; K|=coset
            frontier.update(T[t][g] for t in coset if T[t][g] not in K)
        return frozenset(K)
    subs=[I];seen={I}
    for H in subs:
        for g in G-H:
            J=adj(H,g)
            if J not in seen: subs.append(J);seen.add(J)
    subs.sort(key=lambda H:(len(H),sorted(H)))
    def name(H):return ('+' if Z in H else '-')+str(len(H)//(1+(Z in H)))
    def join(H,K):return next(L for L in subs if H<=L and K<=L)
    # Rational averages of each conjugate pair; subgroup sums agree since powers are permuted.
    tr={1:(6,4,5,4,4,6),2:(6,4,5,-4,-4,-6),4:(-2,0,1,0,0,0),
        3:(0,1,-1,-2,1,0),6:(0,1,-1,2,-1,0),5:(1,-1,0,-1,-1,1),10:(1,-1,0,1,1,-1)}
    def inv(H):
        z=[]
        for i,d in enumerate((2,1,1,2,1,1)):
            m,r=divmod(sum(tr[o[g]][i] for g in H),len(H)*d);assert not r and m>=0;z.append(m)
        return tuple(z)
    V={H:inv(H) for H in subs};print('subgroups',len(subs),sorted(Counter(map(name,subs)).items()))
    print('fixed',dict(sorted({name(H):V[H] for H in subs}.items())))
    assert len({(name(H),V[H]) for H in subs})==len(set(map(name,subs)))
    a=Counter(); s=Counter(); acc=defaultdict(set); targets=defaultdict(set); raw=Counter()
    for H,K in combinations(subs,2):
        if H<=K or K<=H:continue
        J=join(H,K); D=H&K
        w=tuple(i+j-k-l for i,j,k,l in zip(V[D],V[J],V[H],V[K])); assert min(w)>=0
        assert sum(t*u for t,u in zip(w,(6,4,5,4,4,6)))==120//len(D)+120//len(J)-120//len(H)-120//len(K)
        if J!=G:continue
        u,b,c,v,d,e=w;raw[w]+=1
        # even basis 3+3', 3+3'+4, 5; spin basis 2+2'+6,4s+6,6
        if Z in H and Z in K: a[w[:3]]+=1
        s[w[3:]]+=1
        if b>u or e<v+d: acc[w].add((name(H),name(K),name(D)))
        if b>u: targets[w[:3]].add((name(H),name(K),name(D)))
    print('A5 pair profiles',sorted(a.items()),sum(a.values()));print('binary spin',sorted(s.items()),sum(s.values()))
    print('failures',len(acc),sorted((w,sorted(v)) for w,v in acc.items())); print('even exceptions',sorted((w,sorted(v)) for w,v in targets.items()));return subs,V,tr
if __name__=='__main__':
    assert S.isprime(P) and S.discriminant(h,x)==P**2 and S.Poly(h,x).count_roots(-S.oo,S.oo)==5
    assert S.Poly(h,x).is_irreducible and S.Poly(f,x).is_irreducible
    ds=S.discriminant(f,x); index=S.integer_nthroot(int(ds//P**4),2);assert ds==P**4*index[0]**2
    print('P, discr h, real h, disc f/P^4 square root:',P,P**2,5,index[0],S.factorint(index[0]))
    def degs(t,p):
        u=S.Poly(t,x,modulus=p); assert u.is_sqf
        return sorted(z.degree() for z,m in u.factor_list()[1])
    cycles={(1,1,1,1,1):[1]*6,(1,2,2):[1,1,2,2],(1,1,3):[3,3],(5,):[1,5]};wit={}
    for p in S.primerange(2,250):
        dh=tuple(degs(h,p));wit.setdefault(dh,p)
        if index[0]%p: assert cycles[dh]==degs(f,p)
    print('Frob witnesses',wit)
    T,Z,o=group(); print('order census',Counter(o));subs,V,tr=census(T,Z,o)
    print('FS doubled pair columns',tuple(sum(tr[o[T[g][g]]][i] for g in range(120))//120 for i in range(6)))
