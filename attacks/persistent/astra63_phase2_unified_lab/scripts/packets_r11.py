"""Whole-copy changes on the two monomial spin columns and their reflections."""
from fractions import Fraction as F
from itertools import product
from common_r11 import Audit, commitment, dot
from group_r11 import (DIMS, ZERO, times, total, mul, lin, group, subgroups,
                       inv, mult, psd_rank, markers)


A = (0, 0, 0, 0, 0, 1, 0, 0, 0)
B = (0, 0, 0, 0, 0, 0, 1, 0, 0)
D = (0, 0, 0, 0, 0, 0, 0, 1, 1)
U = tuple(x+y for x, y in zip(A, D))
V = tuple(x+y for x, y in zip(B, D))
DELTA = tuple(x-y for x, y in zip(A, B))


def changed(x, t):
    return tuple(a+t*b for a, b in zip(x, DELTA))


def library(c):
    group_list, powers, order, table = group()
    H = subgroups(group_list)
    # Compute multiplicities by the inner product inside each normalizer.
    counts, action = [], []
    for h in H[:-1]:
        if not any(order[g] == 5 for g in h):
            c.check('unchanged proper', all(table[g][5] == table[g][6] for g in h))
        else:
            c.check('normalizer cover', any(len(j) == 20 and h <= j for j in H))
        if len(h) == 20:
            for j, row in ((5, U), (6, V)):
                acc = [total(mul(table[g][j], table[g][k]) for g in h) for k in range(9)]
                c.check('order twenty column', acc == [(20*m, 0) for m in row])
                other = 11-j
                c.check('rotation labels distinct', acc[j] == (20, 0) and acc[other] == ZERO)
            counts.append(len(h))
        if len(h) == 12:
            # On its order-six rotations the relevant line takes (-1)^t.
            # On the other coset, all spin traces vanish and ordinary
            # character pairs cancel because of the central involution.
            R = next(g for g in sorted(h) if order[g] == 6)
            cyc = powers[R][:6]
            rest = h-set(cyc)
            for x in rest:
                c.check('paired inversion coset', order[x] == 4 and
                        all(table[x][j] == ZERO for j in range(5, 9)))
            for k in range(9):
                val = total(times(table[g][k], (-1)**t) for t, g in enumerate(cyc))
                c.check('order twelve column', val == (12*D[k], 0))
            counts.append(len(h))
    c.check('normalizer counts', counts.count(20) == 6 and counts.count(12) == 10)
    for col in (7, 8):
        original = tuple(int(j == col) for j in range(9))
        for sign in (-1, 1):
            x = changed(original, sign)
            val = {g: lin(x, table[g]) for g in group_list}
            ranks = []
            for h in H[:-1]:
                elems = sorted(h)
                K = [[val[mult(inv(a), b)] for b in elems] for a in elems]
                rank = psd_rank(K)
                c.check('proper at both extremes', rank > 0)
                ranks.append(rank)
            c.reject('global positivity from all proper', min(x) >= 0)
            c.check('same top and signed marks', [dot(y, x) for y in (DIMS,)+markers(True)]
                    == [dot(y, original) for y in (DIMS,)+markers(True)])
            action.append([col, sign, ranks])
    return dict(normalizers=counts, rank_digest=commitment(action))


def allowable(c):
    # u and v may vanish independently. Every capacity is a count of copies.
    counts = [0, 0, 0]
    for spin in product(range(-2, 4), repeat=4):
        x = (0,)*5+spin
        u, v, d = dot(x, U), dot(x, V), dot(x, D)
        if min(u, v, d) < 0:
            continue
        for t in range(-u-1, v+2):
            y = changed(x, t)
            c.check('fixed columns', dot(y, D) == d and dot(y, DIMS) == dot(x, DIMS))
            ok = dot(y, U) >= 0 and dot(y, V) >= 0
            c.check('exact range', ok == (-u <= t <= v))
            if not ok:
                c.reject('one extra copy', ok)
                counts[2] += 1
            elif abs(t) <= d and min(spin[:2]) >= 0:
                c.check('two centred options', min(u, v) >= d and
                        tuple(a+b for a, b in zip(y, changed(x, -t))) == tuple(2*a for a in x))
                counts[1] += 1
            else:
                counts[0] += 1
    c.reject('common copy at pure a', min(dot(A, U), dot(A, V)) >= 1)
    return counts


def gmul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def gconj(x):
    return x[0], -x[1]


def quotient(points, w):
    a, b = (1, 0), (1, 0)
    for t, j in points:
        v = (w[0], w[1]-t)
        if j == 1:
            a = gmul(a, v)
        else:
            b = gmul(b, v)
    den = gmul(b, gconj(b))[0]
    return tuple(F(y, den) for y in gmul(a, gconj(b)))


def movements(c):
    out = []
    for copies in range(1, 9):
        moves, prefixes, run_sum = [], [], 0
        for cell in range(24):
            # Width 10, two central regions of length 6 in each pair.
            options = []
            for direction in (-1, 1):
                sign = 0 if direction == 1 else 1
                opt = []
                for i in range(copies):
                    x = cell*20+2+(i+3*cell+sign) % 6
                    y = cell*20+12+(3*i+cell+2*sign) % 6
                    opt.extend(((x, -direction), (y, direction)))
                c.check('zero local charge', sum(h for t, h in opt) == 0)
                c.check('first moment orientation', direction*sum(t*h for t, h in opt) > 0)
                c.check('opposite negative cells',
                        sorted(sum(h for t, h in opt if (t//10) % 2 == parity)
                               for parity in (0, 1)) == [-copies, copies])
                options.append(opt)
            chosen = options[int(run_sum <= 0)]
            moves.extend(chosen)
            run_sum += sum(t*h for t, h in chosen)
            c.check('bounded prefix', abs(run_sum) <= 20*copies)
            prefixes.append(run_sum)
        c.reject('same sign all along', sum(abs(t-h) for t, h in
                 zip(prefixes, [0]+prefixes[:-1])) <= 20*copies)
        for k in (1, 2, 3, 4):
            size = abs(sum(h*t**k for t, h in moves))
            deriv = k*480**(k-1)
            c.check('summation by parts', size <= 20*copies*(deriv+3*deriv))
        for w in ((1, 0), (7, -3), (-2, 5)):
            value = quotient(moves, w)
            c.check('exact reflection', gconj(quotient(moves, (-w[0], w[1]))) == value)
            c.check('dual twist', gconj(quotient([(-t, j) for t, j in moves], gconj(w))) == value)
            c.check('reciprocal', gmul(value, quotient([(t, -j) for t, j in moves], w)) == (1, 0))
            c.reject('one unbalanced copy',
                     gconj(quotient(moves[:-1], (-w[0], w[1]))) == quotient(moves[:-1], w))
        out.append([copies, prefixes, commitment(moves)])
    return out


def run():
    c = Audit()
    return c.receipt(dict(library=library(c), capacities=allowable(c), movements=movements(c)))
