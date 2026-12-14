#!/usr/bin/env python3
"""Fixed-degree torsion on a nonmaximal two-adic elliptic image."""
from sys import argv

I = (1,0,0,1)
generators = [(1,1,0,1),(1,0,4,1),(-1,0,0,1),(5,0,0,1),
              (1,0,0,-1),(1,0,0,5)]


def forms(r):
    for j in range(r+1):
        for b in range(1<<j):
            yield (1<<j,b,0,1<<(r-j))


def mul(a,b):
    x,y,z,w = a
    i,j,k,l = b
    return x*i+y*k,x*j+y*l,z*i+w*k,z*j+w*l


def adj(x):
    a,b,c,d = x
    return d,-b,-c,a


def orbit(L,Q):
    # Upper lattice L Q^(-transpose). The ordered quotient is fixed pointwise.
    a,b,c,d = adj(Q)
    U = mul(L,(a,c,b,d))
    modulus = L[0]*L[3]*Q[0]*Q[3]
    def same(g,h):
        change = mul(adj(h),tuple(i-j for i,j in zip(g,h)))
        return all(z%modulus == 0 for z in mul(mul(adj(L),change),U))
    seen = [I]
    for x in seen:
        for s in generators:
            y = mul(s,x)
            if not any(same(y,h) for h in seen):
                seen.append(y)
                if len(seen)>4:
                    return None
    return len(seen)


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    best = [1]*4
    base = [1]*4
    for k in range(5):
        for L in forms(k):
            if not any(x%2 for x in L):
                continue
            for r in range(1,4):
                for Q in forms(r):
                    e = orbit(L,Q)
                    if e is None:
                        continue
                    for f in range(e,5,e):
                        best[f-1] = max(best[f-1],2**r)
                        if L==I:
                            base[f-1] = max(base[f-1],2**r)
    if best != [4,4,4,8] or base != [2,4,2,8]:
        raise RuntimeError(f"wrong fixed-degree maxima {best}, {base}")
    if orbit((1,0,0,2),(2,0,0,2)) != 1 or orbit(I,(2,0,0,2)) != 2:
        raise RuntimeError("failed to distinguish the two full-level fields")
    print("The neighbouring lattice gains full two-torsion already at "
          "degree one. The source needs an even degree to match it.")


if __name__ == "__main__":
    main()
