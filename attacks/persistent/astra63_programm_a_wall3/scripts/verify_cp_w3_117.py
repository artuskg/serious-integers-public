#!/usr/bin/env python3
"""Compare whole orbit reductions in actual normal closures with PARI/GP."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""{test(T,q,d)=
 my(S=nfsplitting(subst(T,x,y)),K=nfinit(S),R=nfroots(K,T),h=R[1]^d,
 A=select(z->z^d==h,R),B=select(z->z^d!=h,R),Q=idealprimedec(K,q));
 if(#A!=d || #B!=d,error("incomplete fibre"));
 for(j=1,#Q,
  my(P=Q[j],e=P[3],v=idealval(K,h-B[1]^d,P),a=#A,b=#B);
  print([e,P[4],v,vector(a,i,vector(b,k,idealval(K,A[i]-B[k],P)))])
 )
};
test(x^4-4*x^2-1,5,2)
test(x^4-5,5,2)
test(x^6-3,3,3)
"""


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    result = run(["gp","-fq"],input=GP,text=True,capture_output=True,check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    data = [literal_eval(row) for row in result.stdout.splitlines()]
    swap = [[0,1],[1,0]]
    stay = [[1,0],[0,1]]
    if sorted(data[:2])!=[[2,2,1,swap],[2,2,1,stay]]:
        raise RuntimeError("a uniform choice of partners has become possible")
    if data[2:4]!=[[4,1,2,[[1,1],[1,1]]]]*2:
        raise RuntimeError("quadratic contact loss no longer sharp")
    if data[4:]!=[[6,2,3,[[1]*3 for j in range(3)]]]:
        raise RuntimeError("the wild cubic contact loss changed")
    print("The matching permutation switches over five. Quadratic and wild "
          "cubic pairs attain exactly the divided depth.")


if __name__=="__main__":
    main()
