"""Arithmetic dual numbers, alternating circuits and the immutable Frey inputs."""
from math import gcd,lcm,prod
from sympy import Matrix,symbols,factorint,Rational as Q,expand,factor
from sympy.matrices.normalforms import hermite_normal_form
triples=[(121,48234375,48234496,53130,1579253760,40320),(15625,48384,64009,53130,3833856,416),(7,181**2,2**15,2534,49500,1125),(1,4374,4375,3360,107520,None)]
def packet(n):
    f=factorint(n);r=prod(f); h=gcd(*[int(e*r//p) for p,e in f.items()]); return r,h,n//r*h

def dual(a,b,c):
    (x,h,A),(y,k,B),(z,j,C)=map(packet,(a,b,c)); R=x*y*z; base=a*b*c//R
    J=Matrix([[A,B,-C],[-b*A,a*B,0]]); H=hermite_normal_form(J)
    g=gcd(A,B,C); w=gcd(c*A*B,b*A*C,a*B*C)//g
    assert abs(H.det())==g*w and w%base==0 and w//base*g==gcd(z*h*k,y*h*j,x*k*j)
    # Solve the two rows simultaneously with a prescribed positive W.
    t=H.inv()*Matrix([0,w]); assert all(e.is_Integer for e in t)
    if not h: assert a==1;u=Q(0);L=0
    else:
        L=lcm(h//gcd(h,x),k//gcd(k,y),j//gcd(j,z)); assert L*g*(w//base)==h*k*j
        # Center the common shift from the exact CRT coset.
        d,e=t; v=H[1,1]; assert d*H[0,0]+e*H[0,1]==0 and v*e==w
        # a u = 0 mod A, b u + w/a = 0 mod B, c u + w/a = 0 mod C.
        from sympy.ntheory.modular import solve_congruence
        def cond(a1,b1,m):
            g=gcd(a1,m); assert b1%g==0
            return (b1//g*pow(a1//g,-1,m//g)%(m//g),m//g)
        i,m=solve_congruence(cond(b*A,-w,a*B),cond(c*A,-w,a*C));u=Q(A*i,a); assert Q(A*m,a)==L,(a,b,c,i,m,L,A,B,C,cond(b*A,-w,a*B),cond(c*A,-w,a*C))
        u-=L*((u+Q(w,2*a*b)+Q(L,2))//L)
    vec=[u,u+Q(w,a*b),u+Q(w,a*c)]
    assert all((v*n/D).is_Integer if D else v==0 for v,n,D in zip(vec,[a,b,c],[A,B,C]))
    assert max(map(abs,vec))<=Q(w,2*a*b)+Q(L,2) if a>1 else max(map(abs,vec))==Q(w,a*b)
    return R,(h,k,j),w//base,L,vec

def M(s,p): return Matrix([[0,p],[-1,s]])
if __name__=='__main__':
    for a,b,c,N,m,r in triples:
        assert a+b==c and gcd(a,b)==1
        R,h,K,L,vec=dual(a,b,c); assert (N==R if r else N==16*R)
        print('R h K L lift',R,h,K,L,vec,'given mf factors',factorint(m),'given r',factorint(r) if r else '-')
        assert M(c,c*a)*M(b,b*c)*M(a,a*b)==-a*b*c*Matrix.eye(2)
    n=0
    for c in range(3,93):
        for a in range(1,(c+1)//2):
            if gcd(a,c)==1: dual(a,c-a,c); n+=1
    print('extra triples',n)
    a,b,c,p,q,r=symbols('a b c p q r'); T=M(c,r)*M(b,q)*M(a,p);print('word3',T)
    assert (T.subs({p:a*b,q:b*c,r:c*a})+a*b*c*Matrix.eye(2)).applyfunc(expand).is_zero_matrix
    A,B,C,D,E,F,G,H=symbols('A B C D E F G H');W=M(G,H)*M(E,F)*M(C,D)*M(A,B)
    print('word4',W.applyfunc(expand))
