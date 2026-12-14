#!/usr/bin/env python3
"""Exhaust the four-dimensional obstruction forms in characteristic two."""
from collections import Counter, deque
from sys import argv

# Each row occupies a nibble. J exchanges coordinates 0,1 and 2,3.
unit = sum(1 << (5*i) for i in range(4))
J = sum(1 << (4*i+(i^1)) for i in range(4))


def mul(a,b):
    out = 0
    while a:
        i = (a & -a).bit_length()-1
        out ^= ((b >> (4*(i%4))) & 15) << (4*(i//4))
        a &= a-1
    return out


def trans(a):
    return sum(((a >> (4*i+j)) & 1) << (4*j+i)
               for i in range(4) for j in range(4))


def rank(rows):
    pivots = {}
    for u in rows:
        while u:
            i = u.bit_length()
            if i not in pivots:
                pivots[i] = u
                break
            u ^= pivots[i]
    return len(pivots)


def special():
    # Build by transvections, independently of the Lie-space test.
    generators = [unit ^ mul(mul(trans(v),v),J) for v in range(1,16)]
    seen = {unit}
    todo = deque([unit])
    while todo:
        x = todo.popleft()
        for a in generators:
            y = mul(a,x)
            if y not in seen:
                todo.append(y)
                seen.add(y)
    return seen


def main():
    if argv[1:] != ["--self-test"]:
        raise SystemExit("use --self-test")
    lie = [a for a in range(1 << 16) if mul(trans(a),J) == mul(J,a)]
    basis = []
    for a in lie:
        if rank(basis+[a]) > len(basis):
            basis.append(a)
    products = [[trans(mul(a,b)) for b in basis] for a in basis]
    spectrum = Counter()
    for d in range(1,1<<16):
        rows = (sum(((d & v).bit_count() & 1) << j
                    for j,v in enumerate(row)) for row in products)
        spectrum[rank(rows)] += 1
    group = special()
    if len(group) != 720:
        raise RuntimeError("generation failed")
    alt = {x for x in range(1,1<<16) if x & unit == 0 and x == trans(x)}
    counts = Counter(sum(mul(h,x) in alt for h in group) for x in alt)
    if set(spectrum) != {4,6,7,8,9,10} or spectrum[4] != 226:
        raise RuntimeError("wrong minimum or spectrum of product pairings")
    if counts != {1:12,6:20,8:15,16:16}:
        raise RuntimeError("unexpected alternating translate profile")
    print("The least product rank is four. The largest set preserving "
          "alternation under translation has size sixteen.")


if __name__ == "__main__":
    main()
