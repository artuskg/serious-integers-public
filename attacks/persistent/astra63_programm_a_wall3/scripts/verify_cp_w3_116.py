#!/usr/bin/env python3
"""Use full elliptic sections on sums with incompatible matching places."""
from sys import argv


def add(p,q,a,l):
    if p is None or q is None:
        return q if p is None else p
    x,y = p
    z,w = q
    if x==z and (y+w)%l==0:
        return None
    s = (3*x*x+a)*pow(2*y,-1,l) if x==z else (w-y)*pow(z-x,-1,l)
    t = (s*s-x-z)%l
    return (t,(s*(x-t)-y)%l)


def multiples(l):
    p = add((0,1),(1,1),-1,l)
    r = add((0,1),(1,l-1),-1,l)
    q = add((0,1),(1,6%l),34,l)
    a = b = c = None
    pairs = {}
    inputs = []
    for j in range(1,41):
        a,b,c = add(a,p,-1,l),add(b,r,-1,l),add(c,q,34,l)
        if j<=20:
            inputs.append((a if j<=10 else b,c))
        if 2<=j<=19:
            pairs[j] = a,c
        if 22<=j<=39:
            pairs[j] = b,c
    return pairs,inputs


def sections(p,l):
    if p is None:
        return (0,0,0,0,0,1)
    x,y = p
    return (1,x,y,x*x%l,x*y%l,pow(x,3,l))


def rank(rows,l):
    basis = {}
    for p,q in rows:
        v = [x*y%l for x in sections(p,l) for y in sections(q,l)]
        for k in range(len(v)):
            if not v[k]:
                continue
            if k not in basis:
                basis[k] = [x*pow(v[k],-1,l)%l for x in v]
                break
            v = [(a-v[k]*b)%l for a,b in zip(v,basis[k])]
    return len(basis)


def main():
    if argv[1:]!=["--self-test"]:
        raise SystemExit("use --self-test")
    for l in (5,7,1009):
        pairs,inputs = multiples(l)
        matched = {j for j,(p,q) in pairs.items() if p==q}
        if l==1009:
            if any(len(set(t))!=20 for t in zip(*inputs)):
                raise RuntimeError("repeated projections on the original set")
            if rank(pairs.values(),l)!=36:
                raise RuntimeError("the mixed selection has deficient generic rank")
            continue
        expected = (set(range(2,20))|{24,28,32,36} if l==5
                    else set(range(22,40))|{6,12,18})
        if matched!=expected:
            raise RuntimeError("wrong matching places on the sums")
        actual = (rank(pairs.values(),l),rank([pairs[j] for j in matched],l))
        if actual!=({5:(7,4),7:(8,3)}[l]):
            raise RuntimeError("unexpected local evaluation ranks")
    print("The full two-axis evaluation is nonsingular modulo 1009. "
          "Different rows gain diagonal rank losses at five and seven.")


if __name__=="__main__":
    main()
