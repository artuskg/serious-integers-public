#!/usr/bin/env python3
"""Minimize the stabilizer index over additive matrix subrings at small levels."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
checkindex(p,t)={
 my(q=p^t,diagv=[q,q,q,q],verts=List(),pad=q*matid(4),volume=q^4,B,R,W,H,matrices,best=1,v,index,flag);
 for(a=0,q-1,for(b=0,q-1,for(c=0,q-1,for(d=0,q-1,
    if((a*d-b*c-1)%q==0,listput(verts,[a-1,b,c,d-1]~))))));
 B=Mat(Vec(verts));
 forsubgroup(Lat=diagv,,
   H=mathnf(concat(Lat,pad));
   if(volume<=best*matdet(H),next);
   R=H^-1; if(denominator(R)!=q,next);
   matrices=vector(4,i,[H[1,i],H[2,i];H[3,i],H[4,i]]);
   flag=1;
   for(i=1,4,for(j=1,4,
     v=matrices[i]*matrices[j];
     if(denominator(R*[v[1,1],v[1,2],v[2,1],v[2,2]]~)!=1,flag=0;break(2))));
   if(!flag,next);
   W=R*B;
   index=sum(k=1,matsize(W)[2],denominator(W[,k])==1);
   if(index>best,best=index)
 );
 print([p,t,#verts/best])
};
checkindex(2,1);
checkindex(3,1);
checkindex(2,2);
checkindex(2,3);
checkindex(3,2);
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    proc = run(["gp", "-fq", "-s", "128000000"], text=True,
               capture_output=True, input=GP, check=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    got = [literal_eval(line) for line in proc.stdout.splitlines()]
    expected = [[2, 1, 2], [3, 1, 4], [2, 2, 6], [2, 3, 12], [3, 2, 12]]
    if got != expected:
        raise RuntimeError(f"unexpected index minima {got}")
    print("The binary nonsplit exception occurs at level two. "
          "At four, eight and nine the cyclic-line indices are minimal.")


if __name__ == "__main__":
    main()
