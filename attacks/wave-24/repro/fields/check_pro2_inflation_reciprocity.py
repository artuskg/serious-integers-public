"""Exact finite controls for the ordinary and narrow calculations.

Run with Python 3.10+ and PARI/GP 2.17.4. Use --gp to specify its executable.
The arithmetic portion must run. An incomplete transcript fails the check.
"""
import argparse
from itertools import product
from math import gcd, isqrt
import subprocess


def need(condition, label):
    if not condition:
        raise ValueError(label)


def forms(D):
    for a in range(1, isqrt((-D) // 3) + 1):
        for b in range(-a, a + 1):
            c, rem = divmod(b*b - D, 4*a)
            if rem or c < a or (b < 0 and (abs(b) == a or a == c)):
                continue
            if gcd(a, b, c) == 1:
                yield a, b, c


def binary_checks():
    need(list(forms(-20)) == [(1, 0, 5), (2, 2, 3)], "D = -20")
    need(set(forms(-39)) == {(1, 1, 10), (2, 1, 5), (2, -1, 5), (3, 3, 4)}, "D = -39")
    # Test both a cyclic involution and a pair of inverse ideal classes.
    need(len(list(forms(-95))) == 8, "D = -95")
    print("reduced forms -20 -39 -95 counts 2 4 8")

    # The two projected bits are the first two bits of u. The last
    # bit of u is an independent character. The low central bit is z.
    group = list(product(range(2), range(8)))

    def mul(g, h):
        z, u = g
        t, v = h
        return z ^ t ^ ((u & 1) & (v >> 1)), u ^ v

    def shear(g):
        z, u = g
        return z ^ (u >> 2), u

    def ker(transform, mask):
        return {g for g in group if transform(g)[0] == 0 and transform(g)[1] & mask == 0}

    for g, h, i in product(group, repeat=3):
        need(mul(mul(g, h), i) == mul(g, mul(h, i)), "cocycle")
        need(shear(mul(g, h)) == mul(shear(g), shear(h)), "automorphism")
    need(len(set(map(shear, group))) == 16, "permutation")
    need(ker(shear, 7) == ker(tuple, 7) and ker(shear, 3) != ker(tuple, 3), "projection")
    print("central shear full kernel fixed and projected kernel moved")

    fibre = {x for x in range(8) if x.bit_count() < 2}
    need(fibre == {0, 1, 2, 4} and (1 ^ 2) not in fibre, "closure")
    swap = [0, 2, 1, 3]
    for m, n in product(range(4), repeat=2):
        need(swap[m ^ n] == swap[m] ^ swap[n], "change of coordinates")
        need(len({0, m, n, m ^ n}) == len({0, swap[m], swap[n], swap[m ^ n]}), "rank")
    need(swap[1] != 1, "named coefficient")
    print("size-four fibre fails addition and output rank loses labels")

    # Coefficient bits in order x^2, xy, y^2. Ordinary products only.
    products = set()
    for a, b in product(range(1, 4), repeat=2):
        i, j = a & 1, a >> 1
        u, v = b & 1, b >> 1
        products.add((i*u) | ((i*v ^ j*u) << 1) | ((j*v) << 2))
    need(products == set(range(1, 7)), "six products")
    images = (2, 3, 1)
    table = [0]
    for v in images:
        table += [v ^ w for w in table]
    need({i for i, v in enumerate(table) if v == 0} == {0, 7}, "anisotropic relation")
    print("Sym^2 nonzero products 6 and unique nonzero kernel vector 111")


GP = r"""
default(realbitprecision,512);
need(t,msg)=if(!t,error(msg));
cert(f)={my(B=bnfinit(f,1));need(bnfcertify(B)==1,"class and unit certificate");B};
rk(B)=sum(i=1,#B.cyc,B.cyc[i]%2==0);
ordinary(B,a)={
  if(nfeltissquare(B,a),return(0));
  if(vecmin(concat([1],Vec(nfeltsign(B,a))))<0,return(0));
  idealnorm(B,rnfdisc(B,x^2-a)[1])==1
};
sel(B)={
  my(L=concat([-1],B.fu),z);
  for(i=1,#B.cyc,if(B.cyc[i]%2==0,
    z=bnfisprincipal(B,idealpow(B,B.gen[i],B.cyc[i]),3);
    need(z[1]==0,"principal power");
    L=concat(L,[nfbasistoalg(B,z[2])])
  ));
  vector(2^#L,i,prod(j=1,#L,if(bittest(i-1,j-1),L[j],1)))
};
diag(B,a,s)={
  my(m=idealfactor(B,s),v=0);
  for(i=1,matsize(m)[1],
    need(m[i,2]%2==0,"odd base valuation");
    if(!nfislocalpower(B,m[i,1],a,2),v+=m[i,2]/2)
  );
  v%2
};
column(B,b,S)={
  my(R=rnfinit(B,x^2-b,1),N=nfinit(R),T=rnfisnorminit(B,x^2-b,1));
  my(L=List(),q,v,m,pr,u,t,d);
  for(i=1,#S,
    q=rnfisnorm(T,S[i]);
    need(q[2]==1 && rnfeltnorm(R,q[1])==S[i],"norm witness");
    v=rnfeltreltoabs(R,q[1]); m=idealfactor(N,v); u=List();
    pr=Set(vector(matsize(m)[1],j,m[j,1].p));
    for(j=1,#pr,
      t=rnfidealprimedec(R,pr[j]);
      for(k=1,#t[1],
        d=vector(#t[2][k],h,idealval(N,v,t[2][k][h])%2);
        need(vecmin(d)==vecmax(d),"split parity");
        if(d[1],listput(u,t[1][k]))
      )
    );
    listput(L,Vec(u))
  );
  Vec(L)
};
bits(B,a,L)=vector(#L,i,sum(j=1,#L[i],1-nfislocalpower(B,L[i][j],a,2))%2);
quartic(B,b,g)={
  my(t=nfelttrace(B,b),n=nfeltnorm(B,b),v=2*nfelttrace(B,b^2)-t^2);
  my(f=x^4-2*t*x^2-8*sqrtint(n)*x+v,K=cert(g));
  need(ordinary(B,b) && issquare(n) && polisirreducible(f) && nfisisom(f,g)!=0,"mark");
  need(K.sign==[2,1] && #K.fu==2,"signature");
  vecmin(vector(#K.fu,i,nfeltnorm(K,K.fu[i])))
};
mixed(f,b,a,g,expected)={
  my(B=cert(f),r=rk(B),V=select(t->ordinary(B,t),sel(B)),S,H);
  b=Mod(b,f); a=Mod(a,f);
  need(B.sign==[1,1] && r==if(a==0,2,3) && #V==2^r-1,"ordinary dimension");
  for(i=1,#V,need(diag(B,V[i],b)==diag(B,b,V[i]),"radical"));
  if(a==0,
    need(diag(B,b,b)==1,"quadratic value"),
    need(ordinary(B,a),"other class");
    S=column(B,b,[B.fu[1]]);
    need(bits(B,a,S)==[1],"unit coefficient")
  );
  H=quartic(B,b,g); need(H==expected,"norm image");
  print("mixed ",B.disc," rank ",r," radical 1 ",if(a==0,"Q -1","unit bit 1")," minimum unit norm ",H)
};
mixed(y^3+3*y^2+14*y+33,y^2+y+12,0,x^4-2*x^3+3*x^2+x-4,-1);
mixed(y^3+3*y^2+14*y+33,-2*y^2-11*y-15,0,x^4-x^3+5*x-4,1);
mixed(y^3+15*y^2+23*y+130,356251*y^2+3284855*y-23977077,-y^2-5*y+127,x^4-18*x^2-37*x-14,1);
mixed(y^3+3*y^2+62*y+222,-38*y^2-576*y-1546,4*y^2-2*y+255,x^4-x^3+3*x^2-31*x-52,1);
mixed(y^3+22*y^2+396*y+3807,5860*y^2+49640*y+1648980,-2456*y^2-65607*y-438066,x^4+10*x^2-107*x+133,1);
mixed(y^3+y^2+650*y+625,-y,(13*y^2+38*y+25)/25,x^4-13*x^2-5*x+42,1);
{
  my(F=cert(y^2+5),B=cert(y^2-y+10),C=cert(y^2-y+24));
  need(F.cyc==[2] && B.cyc==[4] && C.cyc==[8],"cyclic examples");
  need(ordinary(F,-1) && diag(F,-1,-1)==0 && diag(F,-1,2)==1,"full obstruction");
  for(i=1,2,
    my(M=if(i==1,B,C),V=select(t->ordinary(M,t),sel(M)));
    need(#V==1 && diag(M,V[1],V[1])==0,"cyclic diagonal")
  );
  print("diagonal -20 Q +1 no lift; -39 Q +1 lift; -95 cyclic 8")
}
{
  my(F=cert(y^2-y+49),R=rnfinit(F,x^2-5,1),B=cert(R.polabs));
  my(P=idealhnf(F,7,y),I=rnfidealup(R,P,1));
  need(ordinary(F,5) && B.disc==38025 && 5^2-5*2^2==5,"tensor");
  need(idealnorm(F,P)==7 && bnfisprincipal(B,I,0)!=0,"extended prime");
  print("dependent tensor dimensions 8 and 4; invariant class nontrivial")
}
{
  my(F=cert(y^2+165),z=Mod(y,F.pol),L=[-1,2-z,2,3],v,a,b);
  v=vector(16,i,prod(j=1,4,if(bittest(i-1,j-1),L[j],1)));
  need(rk(F)==3 && #select(t->nfeltissquare(F,t),v)==1,"Selmer basis");
  need(select(i->ordinary(F,v[i+1]),[0..15])==[1,6,7,8,9,14,15],"label space");
  a=v[7]; b=v[15]; need(bits(F,a,column(F,b,L))==[0,0,0,0],"shear");
  print("unramified pair 6 14; twist 1 outside plane")
}
{
  my(B=cert(y^2-15),c=bnfnarrow(B)[2]);
  need(sum(i=1,#c,c[i]%2==0)==2,"narrow rank");
  print("identity mark narrow rank 2 versus 3")
}
{
  my(F=cert(y^2+30),V=[-3,5,2],S=[-3,5,-1],A,B,C,T,K);
  need(F.cyc==[2,2] && nfeltissquare(F,-30),"base");
  for(i=1,3,
    need(ordinary(F,V[i]),"ordinary");
    K=cert(rnfequation(F,x^2-V[i])); need(rk(K)==1,"index two rank")
  );
  T=column(F,5,S); A=bits(F,-3,column(F,-3,S)); B=bits(F,-3,T); C=bits(F,5,T);
  need(A==[0,1,0] && C==[1,0,0] && B==[1,1,0],"coordinates");
  K=cert(polcompositum(polcompositum(x^2+3,x^2-5)[1],x^2-2)[1]);
  need(K.cyc==[2] && poldegree(K.pol)==8 && K.disc==120^4,"genus field");
  print("images ",A," ",B," ",C,"; index-two ranks 1 1 1; genus field ",K.cyc)
}
print("arithmetic complete")
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    binary_checks()
    result = subprocess.run([args.gp, "-qf", "-s", "128000000", "--default", "nbthreads=1",
                             "--default", "parisizemax=2G"],
                            text=True, input=GP, capture_output=True, check=True)
    need(not result.stderr, result.stderr)
    lines = result.stdout.splitlines()
    need(len(lines) == 12 and lines[-1] == "arithmetic complete", "incomplete GP output")
    print(result.stdout, end="")


if __name__ == "__main__":
    main()
