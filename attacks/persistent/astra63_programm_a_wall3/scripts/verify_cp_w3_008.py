#!/usr/bin/env python3
"""A class obstruction to untwisting the genus-two auxiliary curve."""
import argparse
from subprocess import run


GP = r"""
p=y^4+43*y^2+1849;
b=bnfinit(p);
if(bnfcertify(b)!=1 || b.cyc!=[6] || poldegree(nffactor(b,x^2+x+1)[1,1])!=1,error("ground field"));
a=Mod(1756*y^3-340200/43*y^2-51880*y-835339,p);
F=idealfactor(b,a);
if(matsize(F)[1]!=1 || F[1,1].p!=7 || F[1,2]!=12,error("wrong support"));
hI=idealpow(b,F[1,1],2);
if(bnfisprincipal(b,hI,0)==[0]~ || bnfisprincipal(b,idealpow(b,hI,3),0)!=[0]~,error("no order-three obstruction"));
if(poldegree(nffactor(b,x^6-1/a)[1,1])!=6,error("extra quadratic step missing"));
if(poldegree(nffactor(b,x^3-a)[1,1])!=3 || poldegree(nffactor(b,x^3-1/a)[1,1])!=3,error("wrong elliptic torsion"));
L=rnfinit(b,x^3-a);
if(nfdisc(L.polabs)!=b.disc^3*3^12,error("cubic different"));
print("certified base and relative discriminant");
"""
# Over good finite residue fields the product of the elliptic zeta factors
# predicts the genus-two trace. Check nonsquare twists and the two infinities.
def trace_test():
    for p, a, b in [(7, 3, 1), (13, 5, 2), (19, 2, 7), (31, 5, 3), (37, 6, 17)]:
        def chi(t):
            u = pow(t, (p-1)//2, p)
            return -1 if u == p-1 else u

        def count(f):
            return sum(1+chi(b*f(x)) for x in range(p))

        curve = count(lambda x: a*x**6-1)+1+chi(a*b)
        left = count(lambda x: a*x**3-1)+1
        right = count(lambda x: a-x**3)+1
        if curve != left+right-(p+1):
            raise ValueError("wrong pair of elliptic factors")
        yield curve != 2*left-(p+1), chi(a*b)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    witness = run(["gp", "-fq", "-s", "192M"], input=GP, text=True, capture_output=True,
                  timeout=90, check=True)
    if witness.stderr or witness.stdout.strip() != "certified base and relative discriminant":
        raise ValueError(witness.stderr or "missing PARI witness")
    cases = list(trace_test())
    if not any(u for u, _ in cases) or {v for _, v in cases} != {-1, 1}:
        raise ValueError("missed second-factor or infinity distinction")
    print("The order-three class survives sixth-divisible valuations. Cubic torsion splitting suffices for both elliptic factors.")


if __name__ == "__main__":
    main()
