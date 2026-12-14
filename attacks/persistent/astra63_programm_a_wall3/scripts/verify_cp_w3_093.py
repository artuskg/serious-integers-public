#!/usr/bin/env python3
"""Orbits of point cosets for variable integral lattices and the trace model."""
from itertools import product
from sys import argv


def binary():
    vectors = list(product(range(4), repeat=4))
    code = {v: i for i, v in enumerate(vectors)}
    add = [bytes(code[tuple((x+y)%4 for x,y in zip(u,v))] for v in vectors)
           for u in vectors]
    twice = bytes(row[i] for i,row in enumerate(add))
    full = frozenset(range(256))
    queue = [frozenset([0])]
    lattices = set(queue)
    points = set()
    for group in queue:
        left = set(full-group)
        while left:
            i = left.pop()
            coset = frozenset(add[i][j] for j in group)
            left.difference_update(coset)
            if twice[i] in group:
                bigger = group | coset
                if bigger not in lattices:
                    lattices.add(bigger)
                    queue.append(bigger)
            else:
                points.add(coset)
    # Transvections and the common determinant generator.
    def permutations(joint):
        for target, source in [(0,1), (1,0), (0,0)]:
            choices = [[0],[2]] if joint and target != source else [[0,2]]
            for axes in choices:
                image = []
                for v in vectors:
                    w = list(v)
                    for a in axes:
                        if target == source:
                            w[a] = -v[a] % 4
                        else:
                            w[a+target] = (v[a+target]+v[a+source])%4
                    image.append(code[tuple(w)])
                yield bytes(image)
    def minimum(joint):
        generators = list(permutations(joint))
        unseen = points.copy()
        smallest = len(unseen)+1
        mixed = smallest
        while unseen:
            orbit = [unseen.pop()]
            for c in orbit:
                for g in generators:
                    b = frozenset(g[i] for i in c)
                    if b in unseen:
                        unseen.remove(b)
                        orbit.append(b)
            smallest = min(smallest, len(orbit))
            if not any(i < 16 or i % 16 == 0 for i in orbit[0]):
                mixed = min(mixed, len(orbit))
        return smallest, mixed
    return minimum(False), minimum(True)


def ternary():
    # Row-major matrices in I+B, with B the traceless upper triangular
    # matrices having diagonal divisible by three.
    C = {(1+3*a,b,0,(1-3*a)%9) for a in range(3) for b in range(9)}
    def shear(w, vertical):
        a,b,c,d = w
        if vertical:
            return a,b,(a+c)%9,(b+d)%9
        return (a+c)%9,(b+d)%9,c,d
    queue = [frozenset(C)]
    seen = set(queue)
    for coset in queue:
        for v in (True,False):
            nxt = frozenset(shear(w,v) for w in coset)
            if nxt not in seen:
                queue.append(nxt)
                seen.add(nxt)
    return len(seen)


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    result = binary(), ternary()
    if result != (((12, 12), (12, 36)), 24):
        raise RuntimeError(f"unexpected point-coset orbit sizes {result}")
    print("Order-four minima distinguish repeated and independent mixed slots. "
          "At order nine the special linear trace model has orbit size 24.")


if __name__ == "__main__":
    main()
