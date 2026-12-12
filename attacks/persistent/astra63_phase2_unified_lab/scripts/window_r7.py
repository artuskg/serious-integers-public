"""Exact finite window solver and signed pole fixtures. Rational data only."""
from fractions import Fraction as F
import json
from brox_r7 import HERE,ck
LOW=F(7,100);HIGH=F(9,100)
def minimax(A,B):
    # Closed interval feasibility, including constant rows.
    best=F(0)
    for i,(a,b) in enumerate(zip(A,B)):
        x=a+LOW*b;y=a+HIGH*b
        if x*y>0:best=max(best,min(abs(x),abs(y)))
        for c,d in zip(A[:i],B[:i]):
            if b or d:best=max(best,abs(a*d-c*b)/(abs(b)+abs(d)))
    lo=LOW;hi=HIGH
    for a,b in zip(A,B):
        if b:
            l,r=sorted([(-best-a)/b,(best-a)/b]);lo=max(lo,l);hi=min(hi,r)
    ck(lo<=hi and max(abs(a+lo*b) for a,b in zip(A,B))==best,'Helly')
    return lo,hi,best
def times(a,b):
    z=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]+=x*y
    return z
def inverse(a,n):
    b=[1/a[0]]
    for j in range(1,n+1):
        b.append(-sum(a[k]*b[j-k] for k in range(1,min(j+1,len(a))))/a[0])
    return b
def solve(p,n):
    z=[F(3,2),-F(3,2)]
    A=times(times(times(z,z),z),p)[n:n+66]
    B=times(z,p)[n:n+66]
    ck(len(A)==len(B)==66 and n>=3,'width')
    return minimax(A,B)
def run():
    d=F(2,25)
    z=[F(3,2),-F(3,2)]
    f=times(z,z);f[0]+=d
    tests=[]
    for n in (4,29,95):
        v=[]
        for g in (times(z,f),times(f,f),times(z,z)):
            p=inverse(g,n+65);lo,hi,t=solve(p,n)
            # All earlier coefficients can be deleted without changing the answer.
            ck(solve([F(0)]*(n-3)+p[n-3:],n)==(lo,hi,t),'short window')
            v.append(list(map(str,(lo,hi,t))))
        ck(v[0]==['2/25','2/25','0'] and F(v[1][2])>0 and F(v[2][2])==LOW/F(3,2),'pole control')
        tests.append([n,v])
    # Integer orders allowed by the local power count.
    ck(all(2*(g-2*h)-1>=1 for h in (0,1) for g in range(2*h+1,35)),'survival')
    ck(F(144,100)**2+F(93,100)**2>F(9,4)+F(406,1000)**2>F(241,100),'second circle')
    return {'offsets':[-3,65],'window':tests,'degrees':[3,66,69]}
if __name__=='__main__':
    z=run();(HERE/'window_r7.json').write_text(json.dumps(z,separators=(',',':'))+'\n')
    print([(n,[r[2][:18] for r in test]) for n,test in z['window']])
