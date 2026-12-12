#!/usr/bin/env python3
"""Enclose actual thin-cubing changes without a subtractive cancellation of large balls."""
from cusp_r5 import A,S,ctx,ck,scales,MARK,N,X

def quota(k):
    z=A(2)**(A(k)/2)*(-(A(k)**(A(2)/3))).exp()
    return int(z.floor().unique_fmpz())

def diff(J,major):
    ck([quota(k) for k in range(12,27)]==[0]*13+[1,1],'quota')
    x=S([0,1]);w=-3*x/(1-x);l=A(2).log();L=25*l;g=((3-x)/2).gamma()**2
    P=sum(A(5).sqrt()*((x-2)*A(p).log()).exp() for p in MARK)
    E=major*(x*A(X).log()).exp()  # exp(2 missing zeta log)-1
    # Bound the later first terms after shifting 25 log(2); and charge all
    # log powers >=2 before shifting, by Cauchy at x=1/4.
    A1=sum(A(5).sqrt()*quota(k)*A(2)**(-2*k)*((k-24)*l*x).exp() for k in range(27,128))
    first=A1+S([A(8)*2**j/2**128 for j in range(N+1)])
    # On x=1/2 after shifting, the first powers beyond k>=128 are <= 8*2^-128.
    H=S([A(10)*4**j/2**75 for j in range(N+1)])
    W=P+first*(L*x).exp()+H
    err=(1+E)*(W.exp()-1)-W+H
    ck(all(err[j]>0 for j in range(N+1)),'nonlinear')
    results=[]
    for i in (1,2):
        U=g*J[i].exp();out={}
        for name,z in [('b',w),('u',3*x/2)]:
            base=(U*P)(z)*(-1 if i==1 else 1)
            er=[A('1e-37')*13**j for j in range(N+1)]
            for factor,R in [(U*(L*x).exp(),first),(U,err)]:
                Q=factor(z)
                for j in range(N+1):
                    for k in range(j,N+1):er[k]+=abs(Q[k])*R[j]
                    Q*=z
            out[name]=[scales(base[j]+A(0,er[j]),30) for j in range(N+1)]
            print('thin change',i,name,out[name][:4],flush=True)
        results.append(out)
    return {'scale':10**30,'changes':results}
