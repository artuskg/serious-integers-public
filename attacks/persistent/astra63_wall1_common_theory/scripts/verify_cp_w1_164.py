"""Direct homogeneous row construction, exact determinant, and shared divisors of the modulus."""

from fractions import Fraction as F
from math import gcd
from itertools import product
import sympy as sp

def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def step_matrix(a,b,D):
    L=sp.zeros(D,D+1)
    for j in range(D):
        L[j,j]=a
        L[j,j+1]=-b
    return L


def nsol(a,b,D,j):
    # Exact solution of (a*v_i - b*v_{i+1})_i = gcd(a,b)*e_j over Z.
    g=gcd(a,b)
    A,B=a//g,b//g
    X=[0]*(D+1)
    if not B:
        X[j]=A  # a/g is a signed unit, so this solves a*w_j=g.
        return X
    # Choose w0=k*B^j. Then w_j=k*A^j, and solve
    # k*A^(j+1)=1 modulo B^(D-j) to make the remaining values integral.
    k=pow(A**(j+1),-1,abs(B)**(D-j)) if abs(B)>1 else 0
    X[0]=k*B**j
    for i in range(D):
        num=A*X[i]-(i==j)
        check(num%B==0, (a,b,D,j,"integral recurrence"))
        X[i+1]=num//B
    return X


def signed_det(V,t,q):
    return V.det()==(-t*q)**(V.rows-1)


for D,a,b in product(range(1,8), (-21,-12,-5,0,1,7,10,18), (-15,-6,0,1,2,7,11)):
    if not (a or b):
        continue
    h=max(abs(a),abs(b))
    g=gcd(a,b)
    t=30*g*h**(D+1)
    z=[a**i*b**(D-i) for i in range(D+1)]
    L=step_matrix(a,b,D)
    anchor=0 if b else D
    left=sp.eye(D+1)[anchor,:].col_join(L)
    check(left.det()==((-b)**D if b else (-a)**D), (a,b,D,"anchor branch"))
    V=[z]
    for j in range(D):
        w=nsol(a,b,D,j)
        v0=[0]*(D+1)
        if abs(a)>=abs(b):
            for i in reversed(range(D)):
                v0[i]=F(b*v0[i+1]+int(i==j)*g*t,a)
        else:
            for i in range(D):
                v0[i+1]=F(a*v0[i]-int(i==j)*g*t,b)
        alpha=F(v0[anchor]-t*w[anchor],z[anchor])
        u=round(alpha)
        v=[t*wi+u*zi for wi,zi in zip(w,z)]
        V.append(v)
        check(max(map(abs,v))<=F(g*t,h)+F(h**D,2), (a,b,D,j,"shortening"))
        check(L*sp.Matrix(v)==g*t*sp.eye(D)[:,j], (a,b,D,j,"edge"))
    V=sp.Matrix.hstack(*map(sp.Matrix,V))
    check(signed_det(V,t,g), (a,b,D,"signed determinant"))
    flipped=V.copy()
    flipped[:,0]=-flipped[:,0]
    check(not signed_det(flipped,t,g), (a,b,D,"negated anchor survived"))
    for j in range(D+1):
        cols=[i for i in range(D+1) if i!=j]
        check(L[:,cols].det()==(-b)**(D-j)*a**j, (a,b,D,j,"cofactor"))


# Both right inverses satisfy the same scaled recurrence. Only one is in
# the required coset, checked by independent enumeration modulo eight.
L=step_matrix(2,4,2)
z=sp.Matrix([16,8,4])
good,other=sp.Matrix([8,0,0]),sp.Matrix([0,-4,-2])
def in_coset(v):
    return any(all(x%8==0 for x in v-u*z) for u in range(8))


check(L*good==L*other==sp.Matrix([16,0]), "scaled recurrence witness")
check(in_coset(good) and not in_coset(other), "noncoprime coset witness")
print("PASS: signed recurrence on both axes, cofactors, shortening, anchor reversal and noncoprime cosets")
