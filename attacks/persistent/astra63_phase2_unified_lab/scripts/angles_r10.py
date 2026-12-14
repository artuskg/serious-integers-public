"""Rank-matched inactive letters, orthogonal quotients and original-label lifts."""
from itertools import product
from math import prod
from flint import arb_mat, fmpq
from frame_r10 import (M,F,arb,ctx,ROOT,ck,base,eye,cols,zz,spectrum,shortest,roots,
                       enclosure,sq,smith,primitive,load,json)


def minus(W,G):
    return eye(W.nrows())-W*(W.transpose()*G*W).inv()*W.transpose()*G


def grid(G,Q,ev,k,I,V):
    d=G.nrows()
    r=I.ncols()
    ck(r==k-1,'inactive dimensions')
    J=arb_mat(eye(d))
    A=arb_mat(Q)
    W=arb_mat(d,d)
    for i in range(r):
        H=J
        for j in range(d):
            if j!=i:
                H=H*(A-J*ev[j])*(1/(ev[i]-ev[j]))
        W+=H
    ck((W*W-W).contains(arb_mat(d,d)),'weak projector')
    # Equal nonzero angles for a pair and the pair of complements.
    X=I if 2*r<=d else minus(I,G)*V
    P=W if 2*r<=d else J-W
    H=arb_mat((X.transpose()*G*X).inv()*X.transpose()*G)*P*arb_mat(X)
    roots0=H.eig(algorithm='rump')
    ck(all(w.imag.contains(0) and 0<w.real<1 for w in roots0),'angle range')
    u=sorted([w.real for w in roots0],key=float,reverse=True)
    ck(all(x>y for x,y in zip(u,u[1:])) and len(u)==min(r,d-r),'angle count')
    return [max(0,2*r-d), [enclosure(x) for x in u],
            [enclosure(180*x.sqrt().acos()/arb.pi()) for x in u]]


def reduce_word(A,ker):
    # Proposal only. The returned lifts are checked by multiplication.
    h,R=zz(A.transpose()).hnf(transform=True)
    D=M(R.tolist()[:19]).transpose()
    ck(A*D==eye(19),'integral section')
    basis=[]
    for row in ker:
        x=M([row])
        for _,z in basis:
            x-=z*(x*z.transpose())[0,0]/(z*z.transpose())[0,0]
        basis.append((M([row]),x))
    def nearest(x):
        p,q=int(x.p),int(x.q)
        return (2*p+q)//(2*q)
    def rep(w):
        z=(D*w).transpose()
        for row,x in basis[::-1]:
            z-=row*nearest((z*x.transpose())[0,0]/(x*x.transpose())[0,0])
        return list(map(int,zz(z).entries()))
    return rep


def pull(A,I,w,rep,word=None):
    z=word if word is not None else rep(w)
    ck(len(z)==66 and all(type(i)==int for i in z),'letter alphabet')
    diff=A*M([z]).transpose()-w
    R=I.transpose()
    J=(R*I).inv()*R*diff
    ck(I*J==diff,'wrong projected witness')
    # The only nonsaturation in this computation has exponent two.
    den=int(J.numer_denom()[1])
    ck(den in (1,2) and max(map(abs,z))<=12,'unpriced torsion or height')
    return [max(map(abs,z)),32*sum(t!=0 for t in z),den,z]


def matched(A,G,T,Q,ev,k,rep):
    r=k-1
    z=T.transpose()*G*A/13440
    U=cols(A,range(1,r+1))+cols(A,[0])*cols(z,range(1,r+1))
    ck(T.transpose()*G*U==M(1,r) and U.rank()==r,'marked kernel')
    index=smith(U)
    ck(index==[1]*7 if r==7 else index==[1]*12+[2],'inactive index')
    H,J=zz(U).hnf(transform=True)
    V=cols(M(J).inv(),range(r,19))
    ck(abs(J.det())==1,'basis')
    X=minus(U,G)*V
    gram=X.transpose()*G*X
    compressed=X.transpose()*G*Q*X
    _,_,iso=roots(gram.inv()*compressed)
    out=dict(smith=index,cost=list(map(int,cols(z,range(1,r+1)).entries())),
             spectrum=iso,angles=grid(G,Q,ev,k,U,V),min2={})
    if r==13:
        # Find the unique class of order two in the saturation.
        hits=[]
        for u in product(range(2),repeat=r):
            if any(u) and all(q%2==0 for q in zz(U*M([u]).transpose()).entries()):
                hits.append(u)
        ck(len(hits)==1,'index-two class')
        w=U*M([list(hits[0])]).transpose()/2
        out['torsion']=[list(hits[0]),pull(A,U,w,rep)]
        ck(A*M([out['torsion'][1][3]]).transpose()==w,'torsion lift')
    for name,h in [('trace',gram),('compress',compressed),
                   ('forward',V.transpose()*G*Q*minus(U,G*Q)*V),
                   ('inverse',V.transpose()*G*Q.inv()*minus(U,G*Q.inv())*V)]:
        pick=shortest(h)
        w=V*M([pick[2]]).transpose()
        # Shorten the representative along the inactive letters before lifting.
        t=(U.transpose()*G*U).inv()*U.transpose()*G*w
        n=M([[int((2*x.p+x.q)//(2*x.q))] for x in t.entries()])
        lift=pull(A,U,w-U*n,rep)
        ck(lift[2]==1,'integral inactive shift')
        out['min2'][name]=[pick,lift]
    return out


def pair(old,name,a):
    A=M(a).transpose()
    u=M([[13441],[1]])
    Q,_,_,_=spectrum(A,eye(2),True)
    m=smith(A)[1]
    sg=lambda x:(x>0)-(x<0)
    h=sum(abs(x-y) for x,y in a)
    s=sum(sg(x-y)*y for x,y in a)
    q=sum(abs(y) for x,y in a if x==y)
    c=F(13440,h)
    v=[c*sg(x-y) if x!=y else -c*s*sg(y)/q for x,y in a]
    ck(max(map(abs,v))==c and A*M([[fmpq(x.numerator,x.denominator)] for x in v])==M([[13440],[0]]),'pair real height')
    def gap(n,z):
        return list(map(str,(sq(Q,n)/sq(eye(2),n),z*z/sq(eye(2),n),
                              z*z/sq(Q.inv(),n),z*z/sq(Q,n))))
    return dict(response=[m,h,s,q,str(c)],
                tail=gap(M([[1],[-13441]]),fmpq(m)),
                mark=gap(M([[1],[0]]),fmpq(1)))


def run(z,fr,box,small):
    ctx.prec=640
    G,V,A,U,T,tail=base(z)
    rep=reduce_word(A,box['kernel'])
    ans={}
    for name in ['unit','raw']:
        Q,p,ev,sp=spectrum(A,G,name=='unit')
        k=sp['k']
        ck(k==fr[name]['k'],'weak rank')
        t=matched(A,G,T,Q,ev,k,rep)
        t['line']={}
        for kind,(_,_,q,_) in fr[name]['tail']['min2'].items():
            w=primitive(tail)*M([q]).transpose()
            word=([1]+[0]*65) if q==fr['unit']['tail']['min2']['trace'][2] else list(small)
            if name=='raw' and kind=='inverse':
                word[0]+=1
            t['line'][kind]=pull(A,tail,w,rep,word)
        ans[name]=t
    old=load('frame_r9.json')
    ans['pair66']=pair(old,66,old['terms'])
    ans['pair4']=pair(old,4,old['result']['blocks'])
    return ans


if __name__=='__main__':
    z,fr,box=[json.loads((ROOT/(n+'_r10.json')).read_text()) for n in ['sector','frame','box']]
    small=json.loads((ROOT/'angles_r10.json').read_text())['unit']['line']['compress'][3]
    obj=run(z,fr,box,small)
    for name in ['unit','raw']:
        o=obj[name]
        print(name,o['angles'])
        print([(k,float(F(v[0][0])),v[1][:3]) for k,v in o['min2'].items()])
    (ROOT/'angles_r10.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
