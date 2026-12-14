#!/usr/bin/env python3
"""Minimize independent SL orbits of kernels missing all pure slots."""
from itertools import product
from sys import argv


def minima(q, p, r):
    if q not in (p, p*p):
        raise ValueError('only one or two levels')
    vectors = list(product(range(q), repeat=2*r))
    index = {v: i for i, v in enumerate(vectors)}
    add = [[index[tuple((x+y)%q for x,y in zip(v,w))] for v in vectors]
           for w in vectors]
    mul = [[index[tuple(a*x % q for x in v)] for v in vectors] for a in range(p)]
    times_p = [index[tuple(p*x%q for x in v)] for v in vectors]
    support = [sum((1 << i) for i in range(r) if v[2*i] or v[2*i+1]) for v in vectors]
    axes = {i for i,s in enumerate(support) if s and (s & (s-1)) == 0}
    group = frozenset([0])
    stack = [group]
    allgroups = set(stack)
    universe = set(range(len(vectors)))
    for h in stack:
        todo = universe-h-axes
        while todo:
            v = todo.pop()
            if times_p[v] not in h:
                continue
            k = frozenset(add[m[v]][w] for m in mul for w in h)
            todo.difference_update(k)
            if k & axes or k in allgroups:
                continue
            allgroups.add(k)
            stack.append(k)
    generators = []
    for t in range(2*r):
        g = []
        for v in vectors:
            w = list(v)
            w[t] = (w[t]+w[t^1])%q
            g.append(index[tuple(w)])
        generators.append(g)
    out = {}
    while allgroups:
        h = allgroups.pop()
        if q > p and not any(times_p[i] for i in h):
            continue
        orbit = [h]
        for u in orbit:
            for g in generators:
                k = frozenset(g[i] for i in u)
                if k in allgroups:
                    allgroups.remove(k)
                    orbit.append(k)
        shape = tuple(sorted(len({vectors[i][2*j:2*j+2] for i in h})
                             for j in range(r)))
        if shape[-1] > 1:
            out[shape] = min(out.get(shape, len(orbit)),len(orbit))
    return sorted(out.items())


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    pairs = minima(4, 2, 2)
    triples = minima(2, 2, 3)
    odd = minima(3, 3, 2)
    if pairs != [((4,4),72), ((8,8),72), ((16,16),48)]:
        raise RuntimeError(f"level-four kernels {pairs}")
    if triples != [((1,2,2),9), ((1,4,4),6), ((2,2,2),27),
                   ((2,2,4),54), ((2,4,4),54), ((4,4,4),36)]:
        raise RuntimeError(f"three-type kernels {triples}")
    if odd != [((3,3),32), ((9,9),24)]:
        raise RuntimeError(f"ternary pair kernels {odd}")
    print("Full graphs minimize the pair orbits at three and four. "
          "At two a kernel using all three slots costs at least 27.")


if __name__ == "__main__":
    main()
