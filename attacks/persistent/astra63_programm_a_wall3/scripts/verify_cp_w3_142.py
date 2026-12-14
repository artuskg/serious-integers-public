#!/usr/bin/env python3
"""Check a nonsymmetric pair of local indices and a translated short ball."""
from itertools import product
from sys import argv

from sympy import Matrix, Rational, diag, eye


def num_classes(A,mod):
    mats=[M.applyfunc(lambda x:int(x*mod)%mod) for M in A]
    return len({tuple(sum((a*N for a,N in zip(v,mats)),0*mats[0])%mod)
                for v in product(range(mod),repeat=len(A))})


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    # At three the first column is constrained at only one partner.
    # The other two copies of the same denominator need no extra direction.
    p=3
    U=diag(1,1,1)
    V=eye(3)/p
    P=p*eye(3)
    A=[
        eye(6).row(i).reshape(3,2)*diag(Rational(1,p),1) for i in range(6)]
    pos=num_classes([U.inv()*M for M in A],p)
    neg=num_classes([V.inv()*M for M in A],p)
    if (pos,neg)!=(27,1):
        raise RuntimeError(("bad paired indices",pos,neg))
    F=Matrix([[1,41],[41,1682]])
    def gram(B):
        return Matrix(len(B),len(B),lambda i,j:(B[i].T*P*B[j]*F).trace())
    if gram(A).det()!=1 or gram(A[::2]).det()!=Rational(1,27):
        raise RuntimeError("basis dependence or wrong small directions")
    # Test the rank-two collapse when a third vector adds only an integral row.
    B=A[::2][:2]+[A[0]-A[2]+A[1]]
    if num_classes(B,p)!=9 or gram(B).det()!=Rational(1,3):
        raise RuntimeError("contraction rank lost")
    # A rational translate and unequal spacings, after clearing by 60.
    weights=[3,5,12,60]
    center=[1,2,5,17]
    radius=24
    X=[w for w in product(*(range((c-radius)//a,(c+radius)//a+1)
                           for c,a in zip(center,weights)))
       if sum((c-a*y)**2 for c,a,y in zip(center,weights,w))<=radius**2]
    if len(X)!=104 or len({tuple(v%2 for v in w) for w in X})!=8:
        raise RuntimeError("wrong affine cosets at the first scale")
    # Subdivide only nonsingleton fibres and test the rank at each scale.
    stack=[(0,X)]
    while stack:
        depth,W=stack.pop()
        scale=1<<depth
        buckets={}
        for w in W:
            buckets.setdefault(tuple(v%(2*scale) for v in w),[]).append(w)
        if len(buckets)>2**sum(scale*a<=2*radius for a in weights):
            raise RuntimeError("a missing short direction doubled the count")
        stack.extend((depth+1,B) for B in buckets.values() if len(B)>1)
    print("The local indices are unequal, and the skew point basis retains "
          "the predicted determinant. A translated ball passes the rank filtration.")


if __name__=="__main__":
    main()
