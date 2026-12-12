"""Toeplitz obstruction on rational models and exact initial U coefficients."""
from math import isqrt
from sympy import Matrix,Rational as R,Poly,expand,symbols,eye,zeros,primerange
from groups import P,h,x
z=symbols('z')
def block(t,n,r):
    p=Poly(expand(t.subs(z,r*z)),z);return Matrix(n,n,lambda i,j:p.nth(int(i-j)) if i>=j else 0)
def energy(f,g,h,n,r):
    A=block(f,n,r).row_join(block(g,n,r));b=block(h,n,r)[:,0]; Gram=A*A.T
    v=Gram.inv()*b;coeff=A.T*v
    assert A*coeff==b and (coeff.T*coeff)[0]==(b.T*v)[0]
    assert Gram.det()>0 and (Gram+b*b.T).det()==Gram.det()*(1+(b.T*v)[0]);return (b.T*v)[0]

def coeffs(N):
    # U=Ind quadratic: det(1-T rho) from cycles, by log derivative recurrence.
    a=[0]*(N+1);a[1]=1
    for p in primerange(2,N+1):
        if p==P:ds=[]
        else:
            pp=Poly(h,x,modulus=p);assert pp.is_sqf
            ds=[f.degree() for f,m in pp.factor_list()[1]]
        v=[1];s=[0];k=1
        while p**k<=N:
            r=sum(d for d in ds if k%d==0);s.append(2 if p==P else (2-13*r+8*r*r-r**3)//2)
            b,c=divmod(sum(s[j]*v[k-j] for j in range(1,k+1)),k);assert c==0
            v.append(b);q=p**k
            for m in range(1,N//q+1):
                if m%p:a[q*m]=b*a[m]
            k+=1
    return a
if __name__=='__main__':
    for n in [2,4,8,12,16]:
        r=isqrt(n-1)+1;f=1-z/2;g=2*f;one=1+0*z
        q=energy(f,g,one,n,r);assert q==sum(R(r,2)**(2*i) for i in range(n))/5
        ok=energy(f,1+z/2,one,n,r);assert ok==R(1,2)
        # A common zero of orders 3,2. Matching down to order 2 is enough; 1 is not.
        assert energy(f**3,f**2,f**2,n,r)<=1
        bad=energy(f**3,f**2,f,n,r)
        print('n,scale,shared,safe,deficient',n,r,q,ok,bad)
    a=coeffs(128);print('a_U(1..32)',a[1:33]);assert [a[p] for p in (2,3,17,101)]==[1,0,-2,6]
    for j in range(3):
        n=5;r=3;f=1-z;g=f**(1+j)
        # Mutual derivative ideal targets allow arbitrary common multiplicity but only imbalance one.
        cost=energy(g,g.diff(z),f,n,r)
        if j<2:assert cost<=1
        else:assert cost>1
    print('exact Toeplitz determinants and local recursions checked')
