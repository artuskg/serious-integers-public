#!/usr/bin/env python3
"""Exact integer minor tests for the two finite multiquadratic interpolation witnesses.
No third-party packages. These certify interpolation, not serialized four-map data.
"""
from math import comb, isqrt, lcm

P = 1_000_003
def det(matrix):
    n = len(matrix)
    assert n > 0 and all(len(row) == n for row in matrix)
    a = [row[:] for row in matrix]
    v = 1
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j] % P), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            v = -v
        b = a[j][j] % P
        v = v*b % P
        inv = pow(b, -1, P)
        for i in range(j+1, n):
            factor = a[i][j]*inv % P
            if factor:
                a[i][j:] = [(x-factor*y) % P for x,y in zip(a[i][j:], a[j][j:])]
    return v % P

def rows(m, k):
    return [(s,j) for s in range(1 << m) for j in range(1,(k+s.bit_count()+1)//2)]

def coefficients(m, q):
    scale = lcm(*(i*i for i in range(1,m+1)))
    factors = [[comb(2*j,j)*pow(-(scale//(i*i)),j,P) % P for j in range(q)]
               for i in range(1,m+1)]
    table = [[1]+[0]*(q-1)]
    for s in range(1,1<<m):
        a = table[s & (s-1)]
        b = factors[(s & -s).bit_length()-1]
        table.append([sum(a[i]*b[j-i] for i in range(j+1)) % P for j in range(q)])
    return table

def verify(m, n, expected_a, expected_det, expected_gap):
    b, r = 1<<m, 1<<(n-m)
    e, g, k = m*b//2, 1+(m-3)*b//4, 2*r-m
    q = b*r-e+g-1
    assert r == 8 and k > 0 and q >= 2*g
    assert all(gamma+i*i > 0 for gamma in range(9) for i in range(1,m+1))
    assert len(rows(m,k)) == q and len(rows(m,0)) == g
    table = coefficients(m,q)
    def matrix(z, size):
        return [[0 if col < j else table[s][col-j] for col in range(1,size+1)]
                for s,j in rows(m,z)]
    h = matrix(k,q)
    d = det(h)
    gap_matrix = matrix(0,g)
    d0 = det(gap_matrix)
    assert d0 == expected_gap
    gap_matrix[-1] = gap_matrix[0][:]
    assert det(gap_matrix) == 0
    assert d == expected_det and d != 0 and d0 != 0
    labels = [u for u in range(q+1) if not (1 <= u <= g or 1 <= q-u <= g)]
    assert len(labels) == expected_a == b*r-e-g and labels[0] == 0 and labels[-1] == q
    h[-1] = h[0][:]
    assert det(h) == 0
    print(f'n={n} m={m} r={r} k={k} g={g} e={e} q={q} block={len(labels)}x{b} '
          f'det={d} gap_det={d0} duplicate_row=0 duplicate_gap_row=0')
if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    assert all(P%i for i in range(2,isqrt(P)+1))
    print('prime', P, 'rows in mask then j order, columns from 1')
    verify(5,8,159,404902,281911)
    verify(6,9,271,856042,91046)
    print('Both integer jet tests passed.')
