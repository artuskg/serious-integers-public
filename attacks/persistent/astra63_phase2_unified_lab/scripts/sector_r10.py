"""Full 2730k sign-packet Hecke order in the integral prefix lattice."""
from pathlib import Path
from hashlib import sha256
import json
from verify_r3 import gp, ck, load, sha, unpack

ROOT = Path(__file__).resolve().parents[1]
GP = r'''
default(parisizemax,3000000000);
rows(B)=vector(matsize(B)[1],i,Vec(B[i,]));
sector(L,c)={
 my(N=2730,Ek=ellinit("2730k1"),El=ellinit("2730l1"),P=[2,3,5,7,13],s=[1,-1,1,1,1],
    M=msinit(N,2,1),W=vector(5,j,msatkinlehner(M,P[j])),H=vector(13,j,mshecke(M,prime(j))),
    X=matid(msdim(M)),J,d,Y,I,A=vector(42),U,T,Z,V,K,Q,F,B,idx,p,R,E,
    cyc=0,cc,kk,ll,q,h,tmp,inv,basis,cr,co,cm,trg,pr,cp,z,cu,ab,g);
 if(ellglobalred(Ek)[1]!=N||ellglobalred(El)[1]!=N,error("conductor"));
 for(j=1,5,X=matimage(X+s[j]*W[j]*X));
 X=matimage((H[5]-12)*X); d=matsize(X)[2];if(d!=19,error("sign space"));
 for(j=1,5,if(W[j]*X!=s[j]*X,error("Atkin-Lehner")));
 J=matindexrank(X)[1]; Y=vecextract(X,J,Str("1..",d))^-1; I=matid(d);
 K=I; E=I;
 for(j=1,13,p=prime(j);idx=setsearch(P,p);U=H[j]*X;
   if(idx,U=U+s[idx]*(W[idx]*U+X));
   T=Y*vecextract(U,J,Str("1..",d)); if(X*T!=U,error("action"));
   A[p]=T;
   K=K*matker((T-ellap(Ek,p))*K);
   E=E*matker((T-ellap(El,p))*E));
 if(matsize(K)[2]!=1||matsize(E)[2]!=1,error("projected lines"));
 V=vector(#L);Z=0*I;kk=vector(#L);ll=vector(#L);
 for(i=1,#L,F=factor(L[i]);Q=I;
   for(j=1,matsize(F)[1],p=F[j,1];idx=setsearch(P,p);R=I;T=A[p];U=T;
     for(l=2,F[j,2],B=(T-if(idx,s[idx]*p,0))*U-p*R; R=U;U=B);Q=Q*U);
   V[i]=Q;Z+=c[i]*Q;
   kk[i]=ellak(Ek,L[i]);ll[i]=ellak(El,L[i]);
   if(Q*K!=kk[i]*K||Q*E!=ll[i]*E,error("primitive comparison")));
 if(matrank(Z)!=1||Z*K!=13440*K||Z*E!=0,error("primitive"));
 for(i=1,#L,if(Z*V[i]!=kk[i]*Z,error("complement")));
 for(t=1,20,tmp=vector(d,j,(j+1)^t)~;cc=Mat(vector(#L,j,V[j]*tmp));
   if(matrank(vecextract(cc,Str("1..",42)))==d,cyc=t;break));
 if(!cyc,error("cyclic"));
 basis=matindexrank(cc)[2];cr=vecextract(cc,basis)^-1*cc;
 for(j=1,#L,if(sum(i=1,d,cr[i,j]*V[basis[i]])!=V[j],error("order span")));
 for(i=1,d,for(j=1,i-1,if(V[basis[i]]*V[basis[j]]!=V[basis[j]]*V[basis[i]],error("Hecke"))));
 tmp=denominator(cr);R=mathnf(vecextract(tmp*cr,Str("1..",42)))/tmp;
 co=R^-1*cr;
 if(denominator(co)!=1||mathnf(vecextract(co,Str("1..",42)))!=I,error("integral prefix"));
 g=matrix(d,d,i,j,trace(V[basis[i]]*V[basis[j]]));g=R~*g*R;
 if(denominator(g)!=1||matdet(g)<=0,error("trace form"));
 [T,U]=msfromell(Ek);J=mslattice(T,Mat([U[1],U[2]]));cu=abs(mspetersson(T,J)[1,2]);
 if(cu!=430080,error("integral cup"));
 return([d,cyc,Vec(basis),rows(g),rows(co),kk,ll,cu]);
}
'''


def source():
    ck(sha('selectors_r3.json')=='4876983cebd8ef7c0f37e90d0c27e20e0860c05d656adf0342cb1a2041b40e73','selector')
    z = load('selectors_r3.json')['2730k']
    args,meta = unpack('2730k',z)
    L, c = args[4:6]
    ck(meta==[42,66,2112,141151,19734,142641] and args[1]=='2730k1','word shape')
    src = GP+'print(sector('+json.dumps(L)+','+json.dumps(c)+'));\n'
    return src,L,c


def run():
    src,L,c = source()
    d,t,J,G,V,k,l,cup = gp(src)
    return dict(source=sha256(src.encode()).hexdigest(), L=L, c=c, d=d, cyclic=t, pivots=J,
                gram=G, coords=V, k=k, l=l, cup=cup)


if __name__=='__main__':
    o = run()
    print(o['d'],o['cyclic'],o['pivots'],o['source'])
    (ROOT/'sector_r10.json').write_text(json.dumps(o,separators=(',',':'))+'\n')
