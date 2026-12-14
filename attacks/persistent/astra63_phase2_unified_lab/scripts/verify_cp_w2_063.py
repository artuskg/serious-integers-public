#!/usr/bin/env python3
"""CP-W2-063 finite bottom-up pruning and simultaneous budget test."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ok, why):
    if not ok:
        raise AssertionError(why)


def success(leaves, targets):
    current = set(leaves)
    levels = {len(targets): current}
    losses = {}
    for i in range(len(targets), 0, -1):
        candidates = {c[:-1] for c in current}
        keep = {c for c in candidates
                if sum(v[:-1] == c for v in current) >= targets[i-1]}
        losses[i] = {v for v in current if v[:-1] not in keep}
        current = keep
        levels[i-1] = current
    return levels, losses


def check_tree(leaves, targets, universe, weights):
    levels, losses = success(leaves, targets)
    def true(prefix):
        j = len(prefix)
        if j == len(targets):
            return prefix in leaves
        # Disjoint child labels, even when the parent has many more leaves.
        return sum(true(prefix+(i,)) for i in range(universe[j])) >= targets[j]
    check((() in levels[0]) == true(()), 'nested feasibility')
    recovered = set()
    charged = F()
    budget = F()
    for i in losses:
        par = {v[:i-1] for v in leaves}
        # Charge only surviving children of a pruned parent.
        actual = sum(weights[c] for c in losses[i])
        top = max([weights[v[:i]] for v in leaves]+[F()])
        check(actual <= len(par)*(targets[i-1]-1)*top, 'one-generation budget')
        charged += actual
        budget += len(par)*targets[i-1]*top
        for c in losses[i]:
            recovered |= {v for v in leaves if v[:i] == c}
    if () not in levels[0]:
        check(recovered == leaves, 'failed path charged somewhere')
        check(sum(weights[v] for v in leaves) <= charged <= budget, 'joint weighted cover')
    return () in levels[0]


def verify():
    universe = (3, 3)
    all_leaves = list(product(*map(range, universe)))
    yes, no, flat = False, False, False
    for mask in range(1 << len(all_leaves)):
        leaves = {v for i, v in enumerate(all_leaves) if (mask >> i) & 1}
        weights = {v: F(1+v[0]+2*v[1], 7) for v in leaves}
        for i in range(universe[0]):
            weights[i,] = sum(weights[v] for v in leaves if v[0] == i)
        passed = check_tree(leaves, (2, 2), universe, weights)
        yes |= passed
        no |= not passed
        flat |= len(leaves) >= 4 and not passed
    check(yes and no and flat, 'flat-count false positive')
    # Powers encode the total charge at each level for positive and
    # negative height thresholds.
    for parent, child, slack in ((7, 1, 3), (2, -1, 2), (-2, -7, 1)):
        two = F(2)
        count = two**(-2*parent)
        branch = two**(2*(parent-child)-slack)
        sample = two**(2*child)
        check(count*branch*sample == two**(-slack), 'signed exponent cancellation')
    for width in range(8, 31):
        child = list(range(1, width-1))
        retained = child[::4]
        check(4*len(retained) >= width-2, 'separated fraction')
        check(all(j-i >= 4 for i, j in zip(retained, retained[1:])), 'spacing')
    return 'weighted cover, nested criterion, exponent and separated samples'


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

if __name__ == '__main__':
    print('Verified', verify())
    mutations('verify', [
        ('strict child threshold', '>= targets[i-1]', '> targets[i-1]'),
        ('dropped first loss', 'if v[:-1] not in keep', 'if v[:-1] in keep'),
        ('incorrect descendant count', '2*(parent-child)-slack', '2*(parent+child)-slack'),
        ('reversed sample weight', 'two**(2*child)', 'two**(-2*child)'),
        ('overlapping subsample', 'child[::4]', 'child[::2]'),
    ])
    print('PASS CP-W2-063 finite controls')
