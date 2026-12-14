"""Rectangular probe reindexing and the geometric growth rule in the repaired comparison."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def schedule(s, u):
    # Compute the first crossing by integer comparison, then test the
    # independent budget and the one-step conjugation bound of CP186.
    w = u+s+sum((s-i-j)*comb(u+i,i)*comb(s-1,j)
                for i in range(s) for j in range(s-i))
    c = 400*s*s
    inva = 4*10**4*c*4096*(c+4)
    threshold = (Fraction(10**4*inva,3)+1)*128*s*w
    base = 1+Fraction(1,8*s)
    lo,hi = 0,1
    def reaches(j):
        return (base.numerator**j * threshold.denominator >=
                base.denominator**j * threshold.numerator)
    while not reaches(hi):
        lo,hi=hi,2*hi
    while hi-lo>1:
        j=(hi+lo)//2
        if reaches(j):
            hi=j
        else:
            lo=j
    check(base.numerator**hi<=base.denominator**hi*c**7*(u+s+1)**(s-1),
          "crossing exceeds the arithmetic budget")
    def admissible(scale):
        return all((w-h)*scale-w <= Fraction(1,8)-h
                   for w in range(1,s+1) for h in range(1,w+1))
    check(admissible(base), "conjugation loss")
    check(not admissible(1+Fraction(1,4*s)), "accelerated scale survived")


# Three-variable jets with j0=1 and J=2. Keep both row blocks of a
# difference of probes. Here h_a=1 and the rows are monomials through J.
indices=sorted((v for v in product(range(3),repeat=3) if sum(v)<=2),key=sum)
dc=sum(sum(v)<=1 for v in indices)
widths=(len(indices),dc-1)
transports=(((1,2),(3,1)), ((2,1),(1,3)))
centres=((2,-1,3),(-2,3,1))


def jet(I,R,z):
    if any(i<r for i,r in zip(I,R)):
        return 0
    return prod(comb(i,r)*a**(i-r) for i,r,a in zip(I,R,z))


def probe(padded):
    out={}
    for i,width in enumerate(widths):
        for x,y in product(range(2),repeat=2):
            for block,start in enumerate(range(0,width,dc if padded else width)):
                for j in range(dc if padded else width):
                    k=start+j
                    if k>=width:
                        continue
                    for a,I in enumerate(indices):
                        v=transports[i][y][x]*jet(I,indices[k],centres[i])
                        if v:
                            for row,sign in ((a,1),(a+len(indices),-1)):
                                m=(y,i,block,j) if padded else (y,i,k)
                                out[x,x,m,(y,row)]=v*sign
    return out


def encode(m):
    y,i,k=m
    return y,i,*divmod(k,dc)


def project(m):
    y,i,b,j=m
    k=b*dc+j
    return (y,i,k) if k<widths[i] else None


def push(tensor,action):
    out=defaultdict(int)
    for (a,l,m,t),v in tensor.items():
        im=action(m)
        if im is not None:
            out[a,l,im,t]+=v
    return {k:v for k,v in out.items() if v}


def marked(tensor):
    # Two positions. The fixed target uses identity transport and a dc-wire.
    out={}
    for (a,l,m,(v,r)),value in tensor.items():
        for pos,x,c in product((0,1),range(2),range(dc)):
            target=(x,"target",c)
            def pair(first,second):
                return (first,second) if pos==0 else (second,first)
            out[(pos,pair(x,a)),pair(x,l),(pos,pair(target,m)),(pos,pair(x,v),r,c)]=value
    return out


def lift(action):
    def transform(m):
        pos,word=m
        new=list(word)
        new[1-pos]=action(new[1-pos])
        return (pos,tuple(new)) if new[1-pos] is not None else None
    return transform


def decoded(tensor):
    # Different row maps for the two output masks, neither using the block.
    out=defaultdict(int)
    for (a,l,m,(v,r)),value in tensor.items():
        out[a,l,m,(v,(r+v)%dc)]+=value*(1+(v+1)*r)
    return {k:x for k,x in out.items() if x}


def rectangles():
    raw,padded=probe(False),probe(True)
    check(push(raw,encode)==padded and push(padded,project)==raw,"stack")
    check(push(marked(raw),lift(encode))==marked(padded),"tagged injection")
    check(push(marked(padded),lift(project))==marked(raw),"tagged projection")
    check(push(decoded(padded),project)==decoded(raw),"mask-dependent decoding")
    dropped=push(padded,lambda m:(m[0],m[1],m[3]))
    check(decoded(dropped)!=decoded(raw),"omitting block address survived")
    cropped=push(padded,lambda m:project(m) if m[2]==0 else None)
    check(marked(cropped)!=marked(raw),"truncating higher Taylor orders survived")


if __name__=="__main__":
    rectangles()
    for s,u in ((64,2),(77,31)):
        schedule(s,u)
    print("PASS: rectangular jet blocks, tagged words, mask-dependent row maps and geometric schedule")
