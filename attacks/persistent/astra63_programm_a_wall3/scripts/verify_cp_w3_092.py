#!/usr/bin/env python3
"""Certify ideal classes and compare integral quadratic minima in CM examples."""
from ast import literal_eval
from subprocess import run
from sys import argv

GP = r"""
exam(r)={
 my(b=r-2,D=b^2-4*r^2,t=quadgen(D)+(b-1)/2,
    k=lift(1/Mod(b,r)),w=[1-k*conj(t),k*r],
    L=[conj(w[1]),conj(w[2]);-t,r],
    J=[r,t,0,0;0,0,r,t],F=L*J,G=matrix(4,4,i,j,trace(conj(F[1,i])*F[1,j]+conj(F[2,i])*F[2,j])/r),
    B=bnfinit(x^2-b*x+r^2),K=B.nf,th=Mod(x,K.pol),I0=idealadd(K,r,th),cl=Vec(bnfisprincipal(B,I0,0)),V,H);
 if(!bnfcertify(B),error("uncertified group"));
 H=matrix(2,2,i,j,trace(conj(J[1,i])*J[1,j]));
 V=qfminim(G);
 print([D,B.cyc,cl,qfminim(H)[2],V[2],V[1]])
};
exam(5);
exam(15);
"""


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    proc = run(["gp", "-fq", "-s", "128000000"], text=True,
               input=GP, capture_output=True, check=True)
    if proc.stderr.strip():
        raise RuntimeError(proc.stderr)
    data = [literal_eval(row) for row in proc.stdout.splitlines()]
    if data != [[-91, [2], [1], 50, 10, 4], [-731, [12], [6], 450, 30, 4]]:
        raise RuntimeError(f"CM class or lattice minimum mismatch {data}")
    print("The certified order-two classes give height losses five and fifteen "
          "on the corresponding Hermitian squares.")


if __name__ == "__main__":
    main()
