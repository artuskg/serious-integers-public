"""Independent rational checks for the asymmetric tails and homogeneous divisibility windows."""
from fractions import Fraction as Q
from math import ceil
from itertools import product

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


def exp_bounds(x, n=40):
    x=Q(x)
    if x<0:
        lo,hi=exp_bounds(-x,n)
        return 1/hi,1/lo
    assert x<n+2
    y=S=Q(1)
    for i in range(1,n+1):
        y*=x/i
        S+=y
    return S,S+y*x/(n+1)/(1-x/(n+2))


def tail_tests():
    # Use integral of (1-t)^m/t from q to 1 for the lower stop-loss.
    log2_lo=2*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(160))
    log2_hi=log2_lo+Q(3,3**321)
    trials=0
    for m in (32,41,76,107,201,450):
        for h in range(1,13):
            q=Q(1,2**h)
            v=m*q
            if v>12:
                continue
            poly=sum((1-q)**k/k for k in range(1,m+1))
            lower=h*log2_lo-poly
            upper=h*log2_hi-poly
            el,eh=exp_bounds(-v,100)
            check(0<lower and upper<=el*(v+1)/(v*(v+2)))
            # Replacing the integrated survival estimate with a mean-only
            # Jensen bound reverses its orientation for large m at fixed v.
            if m>=200 and Q(1,2)<=v<=1:
                kill(lower<=eh/(v+1))
            trials+=1
    return trials


def constants():
    H=sum(Q(1,j) for j in range(1,33))
    a,b=exp_bounds(H)
    check(Q(27,50)<=32/b and 33/a<=Q(3,5))
    # Certify the derivative test for the lower-tail envelope at all x.
    beta=Q(5,16)
    b0=Q(27,50)*exp_bounds(Q(5,6))[0]
    need=(1-beta*(Q(4,5)+b0/6))/(2*beta)
    check(need**2<b0)
    # Joint endpoint with certified x_0, exp(-v_0), and inverse cube root.
    x=Q(179,100)
    check(exp_bounds(x)[1]<6)
    v=Q(27,50)*exp_bounds(beta*x)[0]
    ev=exp_bounds(-v)[1]
    t=exp_bounds(-x/3)[1]
    upper=Q(3,5)/6*(Q(1,2)+t/(3*(1-t)))
    pref=Q(101,100)*Q(3,4)*6/x
    joint=pref*(ev*(v+1)/(v*(v+2))+upper)
    check(joint<1)
    # The coarser tail integral exp(-v)/v does not close this estimate.
    kill(pref*(ev/v+upper)<1)
    print("joint endpoint upper, rounded up to millionths",ceil(joint*10**6))


def windows():
    cases=rounding=sign=0
    for E in (7,8,11,17):
        for D in (4*E,20*E,100*E):
            cut=(1-Q(13,20*E))*D
            for e in range(2,2*E+1):
                stop=(e-1-Q(99*e,100*E))*D
                # Positive slot weights w,z are integers. Compare direct enumeration
                # of the two base exponents with counting via the original U weight.
                for w,z in product(range(0,2*D,max(1,D//27)),(0,D//3,D,D+1)):
                    low=max(0,ceil(e*cut-w))
                    hi=min(ceil(stop),e*(2*D-z)-w+1)
                    direct=list(range(low+(-w-low)%e,hi,e))
                    begin=max(ceil(cut),ceil(Q(w,e)))
                    end=min(2*D-z+1,ceil((stop+w)/e))
                    original=[e*k-w for k in range(begin,end)]
                    check(direct==original)
                    width=max(Q(0),(stop-e*cut+w)/e)
                    check(len(original)<=width+1)
                    if len(original)>width:
                        rounding+=1
                    wrong=list(range(low+(w-low)%e,hi,e))
                    if wrong!=original:
                        sign+=1
                    cases+=1
    kill(rounding==0)
    kill(sign==0)
    return cases,rounding,sign


def margins():
    for r,E in product((3,7,13,41,317),(7,9,12,27,73,403)):
        s=(2*r)**E
        A=4*E*s**6
        delta=Q(s*(s-1),A)
        nu=1-Q(1,3*E)
        check((2*delta+Q(1,A))<=Q(13,20*E)-Q(1,3*E)-Q(5,16*E))
        check((2*delta+Q(2*E,A))<=2*(Q(99,100*E)-Q(13,20*E)-Q(1,3*E)))
        check(s*delta/nu<Q(1,101))
        check((2*E+s)*(4*s+1)<=Q(2*A,100*E))
        for e in range(2,2*E+1):
            initial=ceil((e-1-Q(99*e,100*E))*A)
            desired=(e-1-Q(e,E))*A
            check(initial-(2*E+s)*(4*s+1)>=desired)


constants()
print("exact stop-loss cases",tail_tests())
print("windows, missed rounding, wrong congruence",windows())
margins()

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
