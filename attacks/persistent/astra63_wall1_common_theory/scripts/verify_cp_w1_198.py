"""Finite arithmetic for the conditional endpoint. No tensor hypothesis is tested."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd
from sympy import factorint


def require(ok, example):
    if not ok:
        raise ArithmeticError(example)


def ceil_log2(n):
    return (n-1).bit_length()


def thresholds():
    # Solve both strict and weak inequalities on a rational lattice.
    def admissible(E, eps):
        return (E-2)*eps >= 4+Q(2,E) and 1-eps > Q(5,6)
    E, eps = next((e,Q(j,1000)) for e in range(7,40) for j in range(1,167)
                  if admissible(e,Q(j,1000)))
    require((E,eps)==(27,Q(163,1000)), ("first feasible",E,eps))
    require((E-2)*eps-4-Q(2,E)==Q(1,1080), "contact surplus")
    require(1-eps-Q(5,6)==Q(11,3000), "elliptic gap")
    require(not admissible(E,Q(162,1000)), "survived previous thousandth")
    require(not admissible(E-1,Q(1,6)), "survived zero slope gap")
    for r in (3,4,5,8,23,191,10001):
        for e in (E,7,35,63):
            s = (2*r)**e
            inside = ceil_log2(4*s)
            outside = e*ceil_log2(2*r)+3
            require(4*s <= 2**outside, ("tower",r,e))
            if (r,e)==(3,E):
                require((inside,outside)==(72,84), (inside,outside))
                require(4*s > 2**71, "survived insufficient tower argument")
            A = 4*e*s**6
            require(2*A<=s**9 and 5*r*e*e*A<=s**12, ("coefficient sizes",r,e))
            # Compare after a second log; avoid materializing 2^s.
            require(ceil_log2(39*ceil_log2(s))<=s, ("recurrence envelope",s))
            require((2*e+s)*(4*s+1)*100*e <= 2*A, ("perturbation",s,e))
    return eps


def schedule(s,u):
    # Count by a truncated generating series without using the double sum.
    series = [1]+[0]*(s-1)
    for _ in range(s-1):
        series = [series[0]]+[x+y for x,y in zip(series,series[1:])]
    ords = [1]
    for i in range(1,s):
        ords.append(ords[-1]*(u+i)//i)
    r = s+u
    W = r+sum((s-i-j)*ords[i]*series[j] for i in range(s) for j in range(s-i))
    formula = r+sum((s-i-j)*comb(u+i,i)*comb(s-1,j) for i in range(s) for j in range(s-i))
    require(W==formula, ("mask enumeration",s,u))
    C = 400*s**2
    Y = (r+1)**(s-1)
    B = C**16*(r+1)**(s+1)*ceil_log2(2*(r+1))
    R = C**8*Y**2
    ai = 4*10**4*C*4096*(C+4)
    li = 128*s*W
    kap = Q(10**4*ai,3)
    gi = Q(2*ai*li,3)
    N = 8*s*s*r*W*ai
    logV = 1+(s+r)*ceil_log2(2*s*W*ai)+s*r*ceil_log2(N)
    cp = 2*(kap+1)*li*(r+s)/W
    require(B >= 10**5*s*W*ceil_log2(R), ("first comparison",s,u))
    require(B >= 10**10*gi*cp*(100*(C+1)+logV), ("visible output",s,u))
    require(32*C**6*Q(2,3) >= 128*(kap+1), ("digit scale",s,u))
    require(R >= max(N,4*s*Y**2,logV,2*(kap+1)*li,2**(s+4)*W), ("size",s,u))
    rho = Q(1,10**4*C)
    worst = C-Q(24,100)-(1-4*rho)*(C-Q(1,100))
    require(worst <= -Q(1,5), ("signed gain",s,u,worst))


def taylor(coeffs, x, j):
    return sum(a*comb(i,j)*x**(i-j) for i,a in enumerate(coeffs) if i>=j)


def jets():
    # Compare actual translated rows to the linear map on the truncated jet.
    for p,s,J in product((3,5,13),(2,4),(2,3,6)):
        coeffs = [(-3)**j*(j*j+1) for j in range(2*J+3)]
        x, h = 7, 2*p**s
        local = [taylor(coeffs,x,i) for i in range(J+1)]
        for j in range(J//2+1):
            exact = taylor(coeffs,x+h,j)
            result = taylor(local,h,j)
            require((exact-result)%p**(s*(J+1-j)) == 0, ("jet",p,s,J,j))
    # At the origin X^(J+1) has a zero J-jet yet nonzero translated j-th entry.
    J, j, s, p = 4,2,3,7
    row = [0]*(J+1)+[1]
    translated = taylor(row,p**s,j)
    local = [taylor(row,0,i) for i in range(J+1)]
    diff = translated-taylor(local,p**s,j)
    require(diff%p**(s*(J+1-j)+1)!=0, "survived one extra power of precision")


def support(a,b):
    if not a*b*(a-b):
        raise ValueError("mark")
    factors = [factorint(abs(n)) for n in (a,b,a-b)]
    hits = set()
    for p in set().union(*factors):
        i,j,k = (int(row.get(p,0)) for row in factors)
        r,t = i-j,k-j
        v = max(i,j,k)-min(i,j)
        if v:
            hits.add(p)
        require(bool(v)==bool(r or t), ("support",p,a,b))
        if p>3:
            charge = r<0 or (r>0 and r%3!=0) or (t>0 and t%2!=0)
            require(6*int(bool(v))<=6*int(charge)+2*max(0,r)+3*max(0,t),
                    ("local inequality",p,r,t))
    return hits


def transfer(eps):
    for a,b in product(range(-30,31),range(1,24)):
        if a and a!=b:
            g = gcd(a,b)
            exact = set(factorint(abs(a*b*(a-b))//g**3))
            require(support(a,b)==exact==support(a*35,b*35), ("scaling",a,b))
    for d,k,b,c in product((1,3,12,700),(1,3,7,64),(0,1,43,10**6),(0,7,901)):
        if k>d:
            continue
        for F in (128,2**75):
            high = (b+3)/(1-eps-Q(5,6))+9+c
            low = F*(b+7*k)+9+c
            U = 8*F
            require(max(low,high) <= U*(d+b+c), ("both branches",d,k,b,c))
            # Optimize the dyadic multiplier directly from these branch costs.
            minimum = -(-max(low,high)//(F*(d+b+c)))
            if k==d and b==0 and c==0:
                require(minimum==8, ("below-threshold prefactor",d,F))
                V = 4*d*minimum*F
                height_cost = 2**165*V**6
                torsion = ceil_log2(2**71*V**2//(d*F)**2)
                point = ceil_log2(16*d*height_cost//(d**7*F**6))
                require((torsion,point)==(81,199), ("embedding constants",d,F))
    # Dropping poles from the selection cannot pay the primitive radical there.
    a,b,p = 1,5,5
    vb = factorint(b)[p]
    r,t = factorint(a).get(p,0)-vb,factorint(abs(a-b)).get(p,0)-vb
    changed_charge = (r>0 and r%3!=0) or (t>0 and t%2!=0)
    require(6*int(p in support(a,b))>6*int(changed_charge)+2*max(0,r)+3*max(0,t),
            "survived omitted pole")


if __name__ == "__main__":
    loss = thresholds()
    for args in product((64,91,128),(1,29,10**4,2**200)):
        schedule(*args)
    jets()
    transfer(loss)
    print("PASS: contact cutoff, tower exponents, partial masks, truncated Taylor maps, support and elliptic transfer")
