"""Rational dual and primal certificates for all allowed valuation supports."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations, product
from math import gcd
import json

from divisors_r10 import ck

ROOT = Path(__file__).resolve().parents[1]
NAMES = ('F','D','c','G')
DEG = dict(F=4,D=8,c=16,G=16)
FLOOR = dict(F=F('1.08'),D=F('1.021'),c=F('1.007'),G=F('1.007'))
TOP = dict(F=2,D=5,c=13,G=14)


def caps(data, name):
    d = DEG[name]
    lim = [F(d,k) for k in range(1,d+1)]
    for row in data['high']:
        f,m,k = row[:3]
        if f*m==d and (name!='G' or m==4):
            lim[k-1] = min(lim[k-1],F(row[-1]))
    for deg,k,_,_,left,right,*_ in data['low']:
        if deg==d and k==TOP[name]+1 and F(right)>lim[k-1]:
            ck(F(left)<=FLOOR[name],'overlap left')
            break
    else:
        ck(lim[TOP[name]] < FLOOR[name], 'valuation cap')
    return lim


def matrix(data,name,support):
    lim = caps(data,name)
    z = FLOOR[name]
    A = [[F(v//k) for v in support] for k in range(1,len(lim)+1)]
    b = [t-z*sum(a) for t,a in zip(lim,A)]
    c = [F(7*v-8+gcd(8,v),8) if name=='c' else F(v-1) for v in support]
    return A,b,c


def solve(A,b,c):
    # Primal simplex with Bland's rule. Store nonzero dual multipliers as well.
    N,M = len(c),len(A)
    if min(b)<0:
        return ['empty',b.index(min(b))+1]
    T = [a+[F(i==j) for j in range(M)]+[r] for i,(a,r) in enumerate(zip(A,b))]
    T.append([-x for x in c]+[F(0)]*(M+1))
    basic = list(range(N,N+M))
    while any(x < 0 for x in T[-1][:-1]):
        k = next(i for i,x in enumerate(T[-1][:-1]) if x<0)
        p = min((t[-1]/t[k],basic[i],i) for i,t in enumerate(T[:-1]) if t[k]>0)[2]
        basic[p] = k
        T[p] = [z/T[p][k] for z in T[p]]
        for i,t in enumerate(T):
            if i!=p and t[k]:
                T[i] = [x-t[k]*y for x,y in zip(t,T[p])]
    x = [T[basic.index(j)][-1] if j in basic else F(0) for j in range(N)]
    dual = [[k+1,str(z)] for k,z in enumerate(T[-1][N:-1]) if z]
    return [list(map(str,x)),dual,str(T[-1][-1])]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def testrow(data,name,support,res):
    A,b,c = matrix(data,name,support)
    if res[0]=='empty':
        ck(1<=res[1]<=len(b) and b[res[1]-1]<0,'empty witness')
        return None
    x,du,obj = res
    x = list(map(F,x))
    q = [F(0)]*len(A)
    for i,u in du:
        ck(1<=i<=len(q) and q[i-1]==0 and F(u)>0,'dual support')
        q[i-1] = F(u)
    ck(min(x)>=0 and all(dot(x,a)<=r for a,r in zip(A,b)),'primal feasibility')
    ck(all(dot(q,a)>=r for a,r in zip(zip(*A),c)),'dual feasibility')
    ck(dot(x,c)==F(obj)==dot(q,b),'strong duality')
    return F(obj)+FLOOR[name]*sum(c)


def supports(name):
    # Only values costing at most d may occur, even at the lower cut.
    return [list(s) for h in range(1,TOP[name]) for s in combinations(range(2,TOP[name]+1),h)
            if sum(s)*FLOOR[name]<=DEG[name]]


def checklp(data,name,rows):
    ck([s for s,_ in rows]==supports(name),'all supports')
    valid = []
    for s,r in rows:
        v = testrow(data,name,s,r)
        if v is not None:
            valid.append((v,s))
    price,where = max(valid)
    return [len(rows),len(valid),str(price),where]


def patterns():
    # Endpoints are counts in the two distinct quartic factorizations.
    rows = []
    for a,b in product(range(3),repeat=2):
        h = min(a,b)
        for vals in [[],[2],[3],[4],[2,2],[2,3],[3,3]]:
            L = sum(F(7*k-8+gcd(k,8),8) for k in vals)
            low = FLOOR['c']*L+FLOOR['F']*h
            if low>2:
                tag = 'above'
                ck(low>=F('2.014'),'uniform excess')
            elif vals:
                ck(h==0 and vals in [[2],[3]], 'single threshold')
                tag = str(2/L)
            else:
                ck(h<=1 and F('1.349')*h < 2, 'small endpoint')
                tag = 'below'
            rows.append([a,b,vals,str(low),tag])
    return rows


def run(data):
    out = {}
    for name in NAMES:
        rows = [[s,solve(*matrix(data,name,s))] for s in supports(name)]
        out[name] = dict(summary=checklp(data,name,rows),rows=rows)
    out['patterns'] = patterns()
    return out


if __name__=='__main__':
    data = json.loads((ROOT/'divisors_r10.json').read_text())
    obj = run(data)
    for name in NAMES:
        print(name,obj[name]['summary'])
    (ROOT/'repeat_r10.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
