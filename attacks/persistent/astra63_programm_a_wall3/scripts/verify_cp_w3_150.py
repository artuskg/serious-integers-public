#!/usr/bin/env python3
"""Direct normal closures in a signed six-letter cover with cyclotomic coupling."""
from itertools import combinations, permutations
from math import factorial, prod
from sys import argv

from sympy.combinatorics import Permutation, PermutationGroup

letters = tuple(range(6))
orders = (6, 3, 2, 2)
zero = (0,)*4


def check(flag, why):
    if not flag:
        raise ValueError(why)


def signed(pi=letters, mask=0, units=zero):
    # Two letters per geometric point, and disjoint regular cyclic orbits.
    out = [2*pi[i]+(j ^ ((mask >> i) & 1)) for i in letters for j in (0, 1)]
    for n, power in zip(orders, units, strict=True):
        offset = len(out)
        out.extend(offset+(i+power) % n for i in range(n))
    return Permutation(out)


def switch(i, j):
    p = list(letters)
    p[i], p[j] = p[j], p[i]
    return tuple(p)


def in_blocks(p, blocks):
    return all({p[i] for i in block} == set(block) for block in blocks)


def stabilizer(blocks):
    # The sign relation is parity of cycle slots 0, 2, 3.
    gs = [signed(mask=1+(1 << i)) for i in letters[1:]]
    gs.extend(signed(units=v) for v in [(1, 0, 1, 0), (0, 1, 0, 0), (0, 0, 1, 1)])
    gs.extend(signed(switch(i, j), units=(0, 0, 1, 0))
              for block in blocks for i, j in combinations(block, 2))
    return PermutationGroup(gs)


def inertia(blocks, single_swap=False):
    gen = set()
    # Inertia can have nonzero sign offsets. Here each cycle has even total.
    shapes = [(1, 2, 3, 4, 5, 0), (1, 2, 0, 4, 5, 3), switch(0, 1), switch(2, 5)]
    for slot, shape in enumerate(shapes):
        for s in permutations(letters):
            q = [0]*6
            for i in letters:
                q[s[i]] = s[shape[i]]
            g = signed(q, (1 << s[0]) ^ (1 << s[shape[0]]),
                       tuple(int(k == slot) for k in range(4)))
            for power in range(1, orders[slot]+1):
                b = g**power
                if in_blocks([b(2*i)//2 for i in letters], blocks):
                    gen.add(b)
                    break
            if single_swap and slot >= 2:
                break
    return gen


def reduction(g, blocks, moduli):
    bits = [sum(g(2*i) % 2 for i in b) % 2 for b in blocks]
    units = []
    i = 12
    for n, h in zip(orders, moduli, strict=True):
        units.append((g(i)-i) % h)
        i += n
    return tuple(bits+units)


def test(blocks, moduli):
    G = stabilizer(blocks)
    gens = inertia(blocks)
    check(all(g in G for g in gens), "incompatible inertia")
    N = G.normal_closure(list(gens))
    check(all(not any(reduction(g, blocks, moduli)) for g in N.generators), "bad kernel")
    # Compute the image as a permutation group on the reduced cyclic factors.
    lengths = (2,)*len(blocks)+moduli
    def project(g):
        z = []
        for d, e in zip(lengths, reduction(g, blocks, moduli), strict=True):
            base = len(z)
            z.extend(base+(j+e) % d for j in range(d))
        return Permutation(z)
    image = PermutationGroup([project(g) for g in G.generators])
    check(N.order()*image.order() == G.order(), "hidden surviving factor")
    check(image.order() == 2**(len(blocks)-1)*prod(moduli), "unexpected relation")
    print("Block sizes", tuple(map(len, blocks)), "image order", image.order())
    if len(blocks) == 2 and len(blocks[0]) == 2:
        wrong = G.normal_closure(list(inertia(blocks, single_swap=True)))
        check(wrong.order() < N.order(), "missing other places was invisible")


def alternating():
    gs = [signed(mask=1+(1 << i)) for i in letters[1:]]
    for i in range(1, 4):
        s = list(letters)
        s[0], s[i], s[i+1] = i, i+1, 0
        gs.append(signed(s))
    G = PermutationGroup(gs)
    D = G.derived_subgroup()
    check(G.order() == 32*factorial(5)//2 and G.order() == 2*D.order()
          and D.derived_subgroup().order() == D.order(), "wrong perfect kernel")
    # No power stabilizing the distinguished letter acts nontrivially and evenly.
    for g in inertia([letters[:5], (5,)]):
        p = Permutation([g(2*i)//2 for i in letters])
        check(p.is_Identity or p.signature() == -1, "ramified alternating cover")
    print("Even stabilizer with signs", G.order(), "perfect derived group", D.order())


if __name__ == "__main__":
    check(argv[1:] == ["--self-test"], "use --self-test")
    test([letters], (1, 1, 1, 1))
    test([letters[:1], letters[1:]], (6, 3, 1, 1))
    test([letters[:2], letters[2:]], (3, 3, 1, 1))
    test([letters[:3], letters[3:]], (2, 1, 1, 1))
    test([letters[:2], letters[2:4], letters[4:]], (3, 3, 1, 1))
    alternating()
