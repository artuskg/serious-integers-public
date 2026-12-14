"""Induced character calculation on all elements, reduced in Z[zeta_20]."""
from pathlib import Path
from itertools import product


def check(ok,why):
    if not ok:
        raise AssertionError(why)


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)


def inv(x):
    a,b,c,d=x
    return d,-b%5,-c%5,a


def conj(g,x):
    return mul(mul(inv(g),x),g)


def pow0(x,t):
    z=(1,0,0,1)
    for _ in range(t):
        z=mul(z,x)
    return z


def reduce20(poly):
    p=[0]*20
    for j,c in poly:
        p[j%20]+=c
    # Phi20= x^8-x^6+x^4-x^2+1
    for i in range(19,7,-1):
        for j,s in ((2,1),(4,-1),(6,1),(8,-1)):
            p[i-j]+=s*p[i]
    return p[:8]


def verify():
    G=[x for x in product(range(5),repeat=4) if (x[0]*x[3]-x[1]*x[2])%5==1]
    z=(4,0,0,4)
    w=(1,1,0,1)
    def dic(x,p):
        H={pow0(x,j) for j in range(p)}
        s=next(g for g in G if conj(g,x)==inv(x))
        check(mul(s,s)==z,"binary reflection")
        return {mul(pow0(s,j),h):5*j for h in H for j in range(4)}
    a=dic((0,4,1,4),3)
    b=dic(w,5)
    c={mul(pow0(z,j),pow0(w,h)):10*j+4*h for j in range(2) for h in range(5)}
    check([len(x) for x in [a,b,c]]==[12,20,10],"subgroup orders")
    for H in (a,b,c):
        check(all((H[mul(x,y)]-H[x]-H[y])%20==0 for x,y in product(H,repeat=2)),
              "subgroup character")
        # The two real characters of each cyclic quotient.
        for exponent in (0,10):
            order=len(set(t%20 for t in H.values()))
            check(reduce20([(r+exponent*(r//(20//order)),1) for r in H.values()])==[0]*8,
                  "real exceptional character killed")
    plus={conj(g,w) for g in G}
    for x in G:
        j=next(i for i in (1,2,3,5) if pow0(x,i) in ((1,0,0,1),z))
        e=-1 if pow0(x,j)==z else 1
        odd=x if e==1 else mul(z,x)
        def ind(H,power=1,scale=1):
            return [(H[q]*power,scale*(60//len(H))) for g in G if (q:=conj(g,x)) in H]
        for power in (1,3):
            h=power*(1 if odd in plus else 2)
            target={1:[(0,2*e)],2:[],3:[(0,-e)],5:[(4*h,e),(-4*h,e)]}[j]
            check(reduce20(ind(c,power)+ind(a,1,-1))==reduce20([(r,60*v) for r,v in target]),
                  "oriented doublet induction")
        check(reduce20(ind(b,1,2)+ind(a,1,-1))==
              reduce20([(0,60*e*{1:2,2:0,3:-1,5:2}[j])]),"Adams negative control")

# Controls

def mutations(entry, changes):
    source = Path(__file__).read_text().split('\n# Controls\n', 1)[0]
    for label, old, new in changes:
        if old == new or source.count(old) != 1:
            raise RuntimeError(('mutation anchor', label, source.count(old)))
        scope = {'__name__': 'altered'}
        exec(compile(source.replace(old, new), label, 'exec'), scope)
        try:
            scope[entry]()
        except AssertionError as error:
            print('Detected', label, 'by', error.args[0])
        else:
            raise RuntimeError(('undetected mutation', label))

if __name__ == "__main__":
    verify()
    mutations("verify", [
        ("omit degree-ten subtraction", "ind(c,power)+ind(a,1,-1)", "ind(c,power)"),
        ("erase orientation", "power*(1 if odd in plus else 2)", "power"),
        ("lose negative central sign", "10*j+4*h", "4*h"),
        ("identify degree-six control", "ind(b,1,2)", "ind(b,1,1)"),
    ])
    print("PASS CP-W2-152 finite controls")
