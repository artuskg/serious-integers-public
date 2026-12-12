#!/usr/bin/env python3
"""Independent sign-sector selector certificates from rational PARI modular symbols. No degree inputs."""
from census import ROOT,gp
import json,concurrent.futures, argparse
LEVELS=[30,33,37,42,65,66,70,78,91,102,105,110,130,154,174,182,210,222,231,330,390,462,510,690,714,770,930,1155,1218,1290,1938,2130,2310,2534]
GP=r'''
default(parisizemax,5000000000);
sector(N,es,E,Ws,Ts,Ps,B,P0,l0)={
 my(X=matid(matsize(Ws[1])[1]),d,a=ellan(E,B),A=vector(B),W,T,F,J,Y,U,p,n,j,idx,k,H,ZH,Hw,y,v,V,L,R,q,dim,rows,ret,LL,zz,K,DD,ff,tests=List(),ix,ct=1);
 for(i=1,#Ws,X=matimage(X+es[i]*Ws[i]*X));
 X=matimage((P0-(l0+1))*X);d=matsize(X)[2];if(d<1,error("sign"));
 J=matindexrank(X)[1];Y=vecextract(X,J,Str("1..",d))^-1;
 A[1]=matid(d);L=matid(d);
 for(i=1,#Ts,
  p=prime(i);T=Ts[i];U=T*X;idx=setsearch(Ps,p);
  if(idx,U=U+es[idx]*(Ws[idx]*U+X));
  A[p]=Y*vecextract(U,J,Str("1..",d));if(X*A[p]!=U,error("stable"));
  if(matsize(L)[2]>1,L=L*matker((A[p]-a[p])*L));
  if(matsize(L)[2]<1||(A[p]-a[p])*L!=0,error("target"));
  listput(tests,[p,matsize(L)[2]]);
 );
 if(matsize(L)[2]!=1,error("multiplicity"));
 for(n=2,B,if(type(A[n])=="t_MAT",next);p=factor(n)[1,1];j=n/p;
   if(j%p,A[n]=A[p]*A[j],idx=setsearch(Ps,p);A[n]=(A[p]-if(idx,es[idx]*p,0))*A[j]-p*A[j/p]);
 );
 for(t=1,12,v=vector(d,j,(j+1)^t)~;V=Mat(vector(B,n,A[n]*v));if(matrank(V)==d,break));
 if(matrank(V)!=d,error("cyclic"));
 ff=matinverseimage(V~,a~);if(#ff==0||V~*ff!=a~,error("evaluation"));
 y=L[,1]/(ff~*L[,1]);DD=denominator(V);H=mathnf(V*DD);ZH=H^-1*DD;
 R=ZH*V;Hw=ZH*y;q=denominator(Hw);Hw=q*Hw;
 if(denominator(R)!=1||mathnf(R)!=matid(d),error("hnf"));
 K=matkerint(concat(R,-Hw));
 ix=matsize(K)[2]; zz=K[B+1,];if(content(zz)!=1,error("axis"));
 LL=mathnf(Mat(zz),1)[2];
 U=K*LL[,ix];if(U[B+1]<0,U=-U);if(U[B+1]!=1,error("response"));
 if(ix>1,F=K*vecextract(LL,Str("1..",ix-1));F=F*qflll(F,1);forpass=0;for(pass=1,6,forstep(i=ix-1,1,-1,U-=round((F[,i]~*U)/(F[,i]~*F[,i]))*F[,i])));
 for(i=1,ix,if(abs(zz[i])==1&&vecmax(abs(K[,i]))<vecmax(abs(U)),U=zz[i]*K[,i]));
 U=vecextract(U,Str("1..",B));if(a*U!=q||R*U!=Hw,error("lift"));
 T=sum(i=1,B,U[i]*A[i]);if(T!=q*y*ff~,error("matrix projector"));
 for(i=1,#Ts,if((A[prime(i)]-a[prime(i)])*T||T*(A[prime(i)]-a[prime(i)]),error("check")));
 return([es,d,q,Vec(a),Vec(U),Vec(tests),Vec(Hw),vector(d,i,Vec(R[i,]))]);
}
run(N)={
 my(P=Vec(factor(N)[,1]),B=prod(i=1,#P,P[i]+1)\(6*2^#P),M=msinit(N,2,1),Ws=vector(#P,i,msatkinlehner(M,P[i])),Ts=vector(primepi(B),i,mshecke(M,prime(i))),l=2,P0,es,classes=List(),v=ellsearch(N),out=List(),E,name);
 while(N%l==0,l=nextprime(l+1));P0=if(l<=B,Ts[primepi(l)],mshecke(M,l));
 for(i=1,#v,my(nm=Vec(v[i][1]));while(#nm&&nm[#nm]>="0"&&nm[#nm]<="9",nm=vecextract(nm,Str("1..",#nm-1)));
  name=concat(nm);if(setsearch(Set(Vec(classes)),name),next);listput(classes,name);
  E=ellinit(v[i][2]);es=vector(#P,j,-ellap(E,P[j]));
  listput(out,concat([name],sector(N,es,E,Ws,Ts,P,B,P0,l)));
 );print([N,B,Vec(out)]);
}
'''
def compute(n): return gp(GP+f'run({n})\n')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=3);a=ap.parse_args()
    cache=ROOT/'partial';cache.mkdir(exist_ok=True)
    def one(n):
        path=cache/f'sector{n}.json'
        if path.exists(): return json.loads(path.read_text())
        z=compute(n); path.with_suffix('.part').write_text(json.dumps(z)+'\n');path.with_suffix('.part').replace(path);print(n,len(z[2]),flush=True);return z
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex: rows=list(ex.map(one,reversed(LEVELS)))
    (ROOT/'sectors.json').write_text('[\n'+',\n'.join(json.dumps(z,separators=(',',':')) for z in sorted(rows))+'\n]\n')
    print('levels/classes',len(rows),sum(len(z[2]) for z in rows))
if __name__=='__main__': main()
