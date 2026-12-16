"""Admissible lists and all-order tests. Exact integer enclosures.
No floating values used for any decision. Python standard library.
"""
from fractions import Fraction as F
from functools import cache
from itertools import permutations,product
from collections import defaultdict
from jets import require

S = 10**18


@cache
def weight(z):
    n = z**5*S**7
    a,b = 0,z*S+1
    while a+1<b:
        t=(a+b)//2
        if t**7<=n:
            a=t
        else:
            b=t
    return a


def log_bounds(x):
    # 2*atanh((x-1)/(x+1)), 1<=x<=2
    y = (x-1)/(x+1)
    v = 2*sum(y**j/j for j in range(1,41,2))
    return v,v+2*y**41/41/(1-y*y)


def bits(l,h,n):
    ln2lo,ln2hi = log_bounds(F(2))
    def reduce(x):
        k=0
        while x>=2:
            x/=2
            k+=1
        m,M = log_bounds(x)
        return (k+m/ln2hi,k+M/ln2lo)
    return F(7,n)*reduce(F(l,S))[0],F(7,n)*reduce(F(h,S))[1]


def display(a,b):
    unit=10**9
    lo,hi=int(a*unit),int(b*unit)+1
    return f'[{lo//unit}.{lo%unit:09d},{hi//unit}.{hi%unit:09d}]'


def admit(seq,M):
    return all(sum(a for a,b in seq[:j+1])+sum(b for a,b in seq[j:])<=M for j in range(len(seq)))


def words(M):
    # Append using the minimum slack for the B increment of every old prefix.
    def extend(seq,suma,slack):
        for b in range(1,min(slack,M-suma-1)+1):
            for a in range(1,M-suma-b+1):
                word=seq+((a,b),)
                yield word
                yield from extend(word,suma+a,min(slack-b,M-suma-a-b))
    yield from extend((),0,M)


@cache
def optimum(M,b):
    # Fixed sum of B. First (p,q) requires p+b<=M, rest has budget M-p.
    if not b:
        return (0,0,())
    best = -1
    upper = -1
    for p in range(1,M-b+1):
        for q in range(1,b+1):
            low,high,path=optimum(M-p,b-q)
            v=weight(p*q)
            if v+low>best:
                best=v+low
                winner=((p,q),)+path
            upper=max(upper,v+1+high)
    return best,upper,winner


def audit(n):
    N=2**n
    M=N+1
    dp=[optimum(M,b) for b in range(1,M)]
    lo,hi=max(x[0] for x in dp),max(x[1] for x in dp)
    a,b=bits(lo,hi,n)
    print(n,'bits',display(a,b),'one near-optimal chain',max(dp)[2])
    limit=F([0,70000,74625,80052,83208,85805,87819][n],10000)
    if n==1:
        require(lo==2*S and hi<=2*S+2,'trivial tie')
    elif b>limit:
        require(a>limit,'refine bound')
        print('WARNING advertised upper below lower')
    if n>3:
        return
    seen=set()
    above=set()
    groups=defaultdict(list)
    bestpair=0
    for w in words(M):
        require(admit(w,M) and sum(p*q for p,q in w)<=N*(N+2)//4,'admission/area')
        unordered=tuple(sorted(w))
        seen.add(unordered)
        areas=tuple(sorted(p*q for p,q in w))
        weight_sum=sum(weight(z) for z in areas)
        groups[areas].append(w)
        if len(w)==2:
            bestpair=max(bestpair,weight_sum)
        if n==3:
            # log2 threshold <-> z^4375 > 2^14472 for 3*7.7184/7.
            # Use rigorous bounds only near the threshold.
            if weight_sum>10*S:
                above.add(unordered)
            elif weight_sum+len(w)>=9*S:
                L,H=bits(weight_sum,weight_sum+len(w),n)
                if L>F(77184,10000):
                    above.add(unordered)
                else:
                    require(H<F(77184,10000),'threshold')
    scores = sorted(((sum(weight(z) for z in areas),areas) for areas in groups),reverse=True)
    require(scores[0][0]==lo and scores[1][0]+N<lo,'ranking')
    total=sum(map(len,groups.values()))
    print('ordered',total,'multisets',len(seen),'winners',groups[scores[0][1]],'runner up',scores[1][1])
    require(total==[0,4,41,4861][n],'count')
    if n==2:
        require(len(seen)==29 and scores[1][1]==(2,4),'two')
    if n==3:
        print('above printed threshold',len(above),'two blocks max',display(*bits(bestpair,bestpair+2,3)))
        require(len(above)==32 and bestpair==2*weight(10),'three')


def neg():
    no2=[((2,2),(2,2)),((3,2),(1,2))]
    no3=[((5,4),(2,2)),((4,4),(3,3)),((4,4),(2,4)),((4,4),(2,2)),
         ((5,4),(2,1)),((4,4),(2,1),(2,1)),((6,3),(2,2)),((4,3),(3,3))]
    for M,seqs in [(5,no2),(9,no3)]:
        for seq in seqs:
            require(not any(admit(w,M) for w in permutations(seq)),seq)
    for p,q,r,s in product(range(9),repeat=4):
        w,h=(p+r-max(0,q-s),max(q,s)) if r>=q else (max(p,r),q+s-max(0,r-p))
        require(0<=w<=p+r and 0<=h<=q+s and w+h==p+s+max(q,r) and w*h>=p*q+r*s,'merge')
    require(admit(((2,4),(4,2)),9) and not admit(((4,2),(2,4)),9),'order matters')


if __name__=='__main__':
    # For a threshold z at n copies, compare (z^(5/7))^6 with W^n.
    a = weight(64)+6*weight(32)+weight(16)
    print('C1',display(*bits(a,a+8,6)))
    require(bits(a,a+8,6)[0]>F(77184,10000),'C1 bound')
    for n,z in [(4,73),(5,211),(6,615)]:
        require((weight(z-1)+1)**6*S**n < a**n*S**6 and
                weight(z)**6*S**n>(a+8)**n*S**6,'threshold')
    neg()
    for n in range(1,7):
        audit(n)
