"""Exact finite checks of the length, absolute profile cost and correction margins."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, lcm, prod


def demand(ok, witness):
    if not ok:
        raise ArithmeticError(witness)


def length(k, w):
    return 1 + ceil(k*w)


def absolute_bound(r, E, A, B, C, C1, linear=False):
    if linear:
        return 2*B*C1
    return 4*B**2*C1


def profiles(r, E, s, big):
    A = 4*E*s**6 if big else 4*E*ceil(Q(E, 2))
    D = 2*A if not big else 2*A**3 + s
    B = 5*r*E**2*A
    M = 100*(D+s+B+1)**2
    k = 10**6*(4*M)**2
    C, C1, CF = Q(11, 4), Q(41, 8), Q(129, 8)
    H = k**4*(1+C1+CF)
    L = (2+Q(1,E**2))*A
    coarse = B*C + A*(2*r*r*C1 + r*E*C)
    demand(coarse <= absolute_bound(r,E,A,B,C,C1), ("loss", r,E))
    demand(coarse/H + Q(2*B,k) <= Q(1,100), ("absolute", r,E))
    demand((2+Q(3,2*E**2))*A >= L+1, ("correction", r,E,A))
    length_sum = 1 + 2*length(k, 1+Q(2,E**4))
    length_sum += D*((D+1)*(length(k,M-Q(2,5))+length(k,2*D+1))+length(k,M+1))
    max_b = 0
    for arch, e in [(True,E)] + [(False,j) for j in range(2,2*E+1)]:
        b = A*(e-1)-A*e//E
        max_b += r*b
        largest = 0
        for ai in (Q(0),H/3,H,H+C1):
            for ew in (0,ai/7,ai):
                ai, ew = Q(ai), Q(ew)
                if arch:
                    wc, wy = ((H+C1-ai)/E+C)/H, ai/H+Q(1,E**4)
                else:
                    wc, wy = (ew/e+C)/H, 1-ew/H+Q(1,E**4)
                mc, my = length(k,wc), length(k,wy)
                largest = max(largest,mc+my)
                demand(2*A*(e*mc+my) <= k*L, ("substitution", r,E,e,ai,ew))
                demand(0 <= mc*H/k - (H*wc if arch else ew/e) <= C+2*H/k,
                       ("rounded cost", r,E,e,ai,ew))
        length_sum += r*largest
    demand(length_sum <= k*k and max_b <= B, ("contact slots", r,E))


def valuations(n):
    p = 2
    out = {}
    while p*p <= n:
        while n%p == 0:
            out[p] = out.get(p,0)+1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def finite_max(t, entries, count_all=False):
    supp = [valuations(t*c**b) for c,b in entries] + [valuations(t)]
    combine = sum if count_all else max
    return prod(p**combine(row.get(p,0) for row in supp) for p in set().union(*supp))


def overlaps():
    for t,c,d in product((1,6,35), (2,6,12,15), (5,10,20,35)):
        choices = ((c,3),(d,2))
        expected = lcm(t,t*c**3,t*d**2)
        demand(finite_max(t,choices)==expected, ("shared support",t,c,d))
    case = ((6,1),(10,1))
    demand(finite_max(1,case,True) != lcm(*(c**b for c,b in case)),
           "survived double counting an undesignated divisor")


def mutations():
    E,r,A,C,C1 = 7,245,112,1,2
    B = 5*r*E**2*A
    loss = B*C + A*(2*r*r*C1+r*E*C)
    demand(absolute_bound(r,E,A,B,C,C1,linear=True) < loss,
           "survived absorption linear in mark count")
    # Actual base expansion at the exact endpoint of a digit range.
    base, j = 13, 7
    value = base**j
    left = value
    digits = []
    while left:
        left, rem = divmod(left,base)
        digits.append(rem)
    m = length(21,Q(1,3))
    demand(sum(a*base**i for i,a in enumerate(digits[:m]))==value, "canonical expansion")
    demand(sum(a*base**i for i,a in enumerate(digits[:m-1]))!=value,
           "survived omission of final quotient")
    # Former derivative allowance compared with the new lower profile guarantee.
    E = 27
    A = 4*E*6**(6*E)
    old = (2+Q(1,2*E))*A
    floor = (2+Q(3,2*E**2))*A
    demand(old+1 > floor, "survived former substitution allowance")


if __name__ == "__main__":
    for r,E in ((3,7),(245,7),(100000,7),(3,27),(43,35),(19,128)):
        profiles(r,E,2,False)
        profiles(r,E,(2*r)**E,True)
    overlaps()
    mutations()
    print("PASS: finite and infinite lengths, absolute loss, shared support, correction boundaries")
