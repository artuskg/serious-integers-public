#!/usr/bin/env python3
"""Exhaust the seventh-contact divisors of degree six on the plane Fermat septic.

Requires Python 3, SymPy and a C11 compiler. An optional checkpoint is a JSON
file. A candidate file contains four lists of seven integer coefficients, in
ascending powers of t on the chart s=1. See --help for the independent stages.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections import Counter
from itertools import combinations, product

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES

BASE = "e360ccdb6756355c499b9aa66c0fc4c43fc1e977"
REVIEW = "e7f84f7f8412d16360f1461750256842a43925d4"
T = sp.Symbol("t")
MONOMIALS = [(i, j) for j in range(7) for i in range(7 - j)]
STAGES = ("counts", "mixed", "single", "lifting")


EXPECTED = {
    "counts": "ba15a676ec57681fc1f9565173be91fe423ad5572e60b8ed69e43ac8858405b3",
    "mixed": "97361bae35043b6ada8136e12fab2ad363f796684ab133ce13c8a2ed2061feb7",
    "single": "02b58121c5fb9f15ff48e77f38f607aad82e332e06a089bf10fc20dabaa547ab",
    "lifting": "45cb9d09aa3f6a4ec72ad415312ff35c919f6ce3e827c95f92229bfd6e1c577e",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


# The field tables below are constructed and checked anew on every native run.
NATIVE = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { P = 29, D = 6, N3 = 24389, JKEYS = 65536, LABELS = 71 * 71 * 71 };
static void need(int ok, const char *s) {
    if (!ok) {
        fprintf(stderr, "%s\n", s);
        exit(2);
    }
}
static int mod(int a) {
    int b = a % P;
    return b < 0 ? b + P : b;
}
static int pinv[P];

/* Small polynomials over the prime field. The zero polynomial has degree -1. */
typedef struct {
    int d, c[26];
} Poly;
static Poly zero(void) {
    Poly a = {.d = -1};
    return a;
}
static Poly constant(int n) {
    Poly a = zero();
    if ((a.c[0] = mod(n))) {
        a.d = 0;
    }
    return a;
}
static void trim(Poly *a) {
    while (a->d >= 0 && !a->c[a->d]) {
        --a->d;
    }
}
static Poly addmul(Poly a, Poly b, int k) {
    for (int i = 0; i <= b.d; ++i) {
        a.c[i] = mod((i <= a.d ? a.c[i] : 0) + k * b.c[i]);
    }
    if (a.d < b.d) {
        a.d = b.d;
    }
    trim(&a);
    return a;
}
static Poly mult(Poly a, Poly b) {
    Poly c = zero();
    if (a.d < 0 || b.d < 0) {
        return c;
    }
    c.d = a.d + b.d;
    need(c.d < 26, "polynomial capacity");
    for (int i = 0; i <= a.d; ++i) {
        for (int j = 0; j <= b.d; ++j) {
            c.c[i + j] += a.c[i] * b.c[j];
        }
    }
    for (int j = 0; j <= c.d; ++j) {
        c.c[j] %= P;
    }
    return c;
}
static Poly divide(Poly a, Poly b, Poly *rem) {
    need(b.d >= 0, "division by zero");
    Poly q = zero();
    q.d = a.d - b.d;
    if (q.d < 0) {
        q.d = -1;
    }
    for (int j = q.d; j >= 0; --j) {
        int k = q.c[j] = a.c[j + b.d] * pinv[b.c[b.d]] % P;
        if (k) {
            for (int i = 0; i <= b.d; ++i) {
                a.c[j + i] = mod(a.c[j + i] - k * b.c[i]);
            }
        }
    }
    trim(&a);
    *rem = a;
    return q;
}
static Poly exact(Poly a, Poly b) {
    Poly r, q = divide(a, b, &r);
    need(r.d < 0, "inexact division");
    return q;
}
static Poly rem(Poly a, Poly b) {
    Poly r;
    divide(a, b, &r);
    return r;
}
static Poly scale(Poly a, int c) {
    for (int i = 0; i <= a.d; ++i) {
        a.c[i] = mod(a.c[i] * c);
    }
    trim(&a);
    return a;
}
static Poly monic(Poly a) {
    return scale(a, pinv[a.c[a.d]]);
}
static Poly egcd(Poly a, Poly b, Poly *s, Poly *t) {
    Poly s0 = constant(1), s1 = zero(), t0 = zero(), t1 = constant(1);
    while (b.d >= 0) {
        Poly r, q = divide(a, b, &r);
        a = b;
        b = r;
        r = addmul(s0, mult(q, s1), -1);
        s0 = s1;
        s1 = r;
        r = addmul(t0, mult(q, t1), -1);
        t0 = t1;
        t1 = r;
    }
    int k = pinv[a.c[a.d]];
    *s = scale(s0, k);
    *t = scale(t0, k);
    return scale(a, k);
}
static Poly hc;
typedef struct {
    Poly u, v;
} Jac;
static Jac neutral(void) {
    Jac a = {constant(1), zero()};
    return a;
}
static Jac reduced(Poly u, Poly v) {
    u = monic(u);
    v = rem(v, u);
    while (u.d > 3) {
        u = monic(exact(addmul(hc, mult(v, v), -1), u));
        v = rem(scale(v, -1), u);
    }
    Jac a = {u, v};
    return a;
}
static Jac plus(Jac a, Jac b) {
    Poly e, f, h = egcd(a.u, b.u, &e, &f), i, j;
    Poly d = egcd(h, addmul(a.v, b.v, 1), &i, &j);
    Poly u = exact(mult(a.u, b.u), mult(d, d));
    Poly v = addmul(mult(e, mult(a.u, b.v)), mult(f, mult(b.u, a.v)), 1);
    v = addmul(mult(i, v), mult(j, addmul(mult(a.v, b.v), hc, 1)), 1);
    return reduced(u, exact(v, d));
}
static Jac times(Jac a, int k) {
    Jac b = neutral();
    for (; k; k /= 2) {
        if (k & 1) {
            b = plus(b, a);
        }
        if (k > 1) {
            a = plus(a, a);
        }
    }
    return b;
}
static uint32_t jac_key(Jac a) {
    uint32_t v = a.u.d;
    for (int i = 0; i < 3; ++i) {
        v = 29 * v + (i < a.u.d ? a.u.c[i] : 0);
    }
    for (int i = 0; i < 3; ++i) {
        v = 29 * v + (i <= a.v.d ? a.v.c[i] : 0);
    }
    return v;
}
static int jac_used[JKEYS], jac_label[JKEYS];
static uint32_t jac_keys[JKEYS];
static unsigned slot(uint32_t key) {
    unsigned h = (key * 2654435761u) >> 16;
    while (jac_used[h] && jac_keys[h] != key) {
        h = (h + 1) & (JKEYS - 1);
    }
    return h;
}
static int insert(Jac a, int label) {
    uint32_t k = jac_key(a);
    unsigned h = slot(k);
    if (jac_used[h]) {
        need(jac_label[h] == label, "class label conflict");
        return 0;
    }
    jac_used[h] = 1;
    jac_keys[h] = k;
    jac_label[h] = label;
    return 1;
}
static int label(Jac a) {
    unsigned h = slot(jac_key(a));
    need(jac_used[h], "unknown Jacobian class");
    return jac_label[h];
}
static void jac_table(void) {
    Jac tors[343], free_gen = neutral();
    int n = 1;
    tors[0] = neutral();
    insert(tors[0], 0);
    hc = constant(1);
    hc.d = 7;
    hc.c[7] = 25;
    for (int x = 0; x < P; ++x) {
        for (int y = 0; y < P; ++y) {
            int x7 = 1;
            for (int k = 0; k < 7; ++k) {
                x7 = x7 * x % P;
            }
            if (mod(y * y - 1 + 4 * x7)) {
                continue;
            }
            Poly u = constant(-x);
            u.d = 1;
            u.c[1] = 1;
            Jac a = {u, constant(y)}, t = times(a, 71);
            if (jac_key(free_gen) == 0) {
                free_gen = times(a, 7);
            }
            if (jac_used[slot(jac_key(t))]) {
                continue;
            }
            need(jac_key(times(t, 7)) == 0 && n <= 49, "torsion generator");
            int old = n;
            Jac at = neutral();
            for (int j = 1; j < 7; ++j) {
                at = plus(at, t);
                for (int z = 0; z < old; ++z) {
                    Jac elt = plus(tors[z], at);
                    need(insert(elt, 0), "torsion independence");
                    tors[n++] = elt;
                }
            }
        }
    }
    need(n == 343 && jac_key(free_gen) != 0 && jac_key(times(free_gen, 71)) == 0,
         "Jacobian orders");
    Jac coset = neutral();
    for (int i = 1; i < 71; ++i) {
        coset = plus(coset, free_gen);
        for (int j = 0; j < n; ++j) {
            need(insert(plus(tors[j], coset), i), "coset");
        }
    }
}

/* A power basis in degrees 2,3,4. In degree 6 use a quadratic tower over degree 3. */
typedef struct {
    int n, g, *logs, *exp;
} Field;
static Field fields[7];
static int fadd(int a, int b, int d) {
    int v = 0, place = 1;
    for (int i = 0; i < d; ++i) {
        int c = a % 29 + b % 29;
        v += (c >= 29 ? c - 29 : c) * place;
        a /= 29;
        b /= 29;
        place *= 29;
    }
    return v;
}
static int fsub(int a, int b, int d) {
    int v = 0, place = 1;
    for (int i = 0; i < d; ++i) {
        int c = a % 29 - b % 29;
        v += (c < 0 ? c + 29 : c) * place;
        a /= 29;
        b /= 29;
        place *= 29;
    }
    return v;
}
static int scalar_field(int a, int k, int d) {
    int v = 0, place = 1;
    for (int i = 0; i < d; ++i) {
        v += ((a % 29) * k % 29) * place;
        a /= 29;
        place *= 29;
    }
    return v;
}
static int ipow(int a, int b) {
    int c = 1;
    for (int j = 0; j < b; ++j) {
        c *= a;
    }
    return c;
}
static void field_init(int d, const int *poly) {
    Field *f = &fields[d];
    f->n = ipow(29, d);
    f->g = 29;
    f->logs = malloc(f->n * sizeof(int));
    f->exp = malloc(2 * f->n * sizeof(int));
    need(f->logs && f->exp, "field allocation");
    /* The modulus was chosen so its residue X is primitive. Verify the entire cycle. */
    int a = 1;
    for (int i = 0; i < f->n - 1; ++i) {
        need(i == 0 || a != 1, "nonprimitive field modulus");
        f->exp[i] = f->exp[i + f->n - 1] = a;
        f->logs[a] = i;
        int high = a / (f->n / 29);
        a = (a % (f->n / 29)) * 29;
        if (high) {
            for (int j = 0, pos = 1; j < d; ++j, pos *= 29) {
                int digit = (a / pos) % 29;
                a += (mod(digit - high * poly[j]) - digit) * pos;
            }
        }
    }
    need(a == 1, "field modulus period");
    f->logs[0] = -1;
}
static inline int smallmul(int a, int b, Field *f) {
    return !a || !b ? 0 : f->exp[f->logs[a] + f->logs[b]];
}
static int mul(int a, int b, int d) {
    if (d != 6) {
        return smallmul(a, b, &fields[d]);
    }
    Field *k = &fields[3];
    int a0 = a % N3, a1 = a / N3, b0 = b % N3, b1 = b / N3;
    int re = fadd(smallmul(a0, b0, k), smallmul(k->g, smallmul(a1, b1, k), k), 3);
    int im = fadd(smallmul(a0, b1, k), smallmul(a1, b0, k), 3);
    return re + N3 * im;
}
static int fpow(int a, uint32_t e, int d) {
    if (!e) {
        return 1;
    }
    if (!a) {
        return 0;
    }
    if (d != 6) {
        Field *f = &fields[d];
        return f->exp[(uint64_t)f->logs[a] * e % (f->n - 1)];
    }
    int b = 1;
    while (e) {
        if (e & 1) {
            b = mul(b, a, d);
        }
        e /= 2;
        if (e) {
            a = mul(a, a, d);
        }
    }
    return b;
}
static int inv(int a, int d) {
    need(a != 0, "zero field inverse");
    if (d != 6) {
        Field *f = &fields[d];
        return f->exp[f->n - 1 - f->logs[a]];
    }
    Field *k = &fields[3];
    int l = a % N3, h = a / N3;
    int n = fsub(smallmul(l, l, k), smallmul(k->g, smallmul(h, h, k), k), 3);
    int r = inv(n, 3);
    return smallmul(l, r, k) + N3 * fsub(0, smallmul(h, r, k), 3);
}
static int frob(int a, int d) {
    if (d != 6) {
        return fpow(a, 29, d);
    }
    Field *k = &fields[3];
    return fpow(a % N3, 29, 3) + N3 * smallmul(fpow(a / N3, 29, 3), k->exp[14], k);
}
static int eliminate(int a[][30], int rows, int columns, int width, int *piv) {
    int r = 0;
    for (int c = 0; c < columns && r < rows; ++c) {
        int t = r;
        while (t < rows && !a[t][c]) {
            ++t;
        }
        if (t == rows) {
            continue;
        }
        if (t != r) {
            for (int j = c; j < width; ++j) {
                int h = a[t][j];
                a[t][j] = a[r][j];
                a[r][j] = h;
            }
        }
        int den = pinv[a[r][c]];
        for (int j = c; j < width; ++j) {
            a[r][j] = a[r][j] * den % 29;
        }
        for (int i = 0; i < rows; ++i) {
            if (i != r && a[i][c]) {
                int k = a[i][c];
                for (int j = c; j < width; ++j) {
                    a[i][j] = mod(a[i][j] - k * a[r][j]);
                }
            }
        }
        if (piv) {
            piv[r] = c;
        }
        ++r;
    }
    return r;
}
/* Interpolate the graph v(w) and reduce its Mumford divisor. A proper
   w-subfield gives an entire hyperelliptic pair and therefore class zero. */
static int image_label(int w, int v, int d) {
    int a[6][30], t = 1;
    for (int j = 0; j <= d + 1; ++j) {
        int e = j == d + 1 ? v : t;
        for (int i = 0; i < d; ++i) {
            a[i][j] = e % 29;
            e /= 29;
        }
        if (j < d) {
            t = mul(t, w, d);
        }
    }
    if (eliminate(a, d, d, d + 2, NULL) < d) {
        return 0;
    }
    Poly u = zero(), b = zero();
    u.d = d;
    u.c[d] = 1;
    b.d = d - 1;
    for (int i = 0; i < d; ++i) {
        u.c[i] = mod(-a[i][d]);
        b.c[i] = a[i][d + 1];
    }
    trim(&b);
    return label(reduced(u, b));
}
typedef struct {
    int x, y, d, lab[3], next;
} Place;
static void three_labels(Place *s, int first) {
    int d = s->d, x = s->x, y = s->y;
    int x7 = fpow(x, 7, d), y7 = fsub(1, x7, d), ix = inv(x, d), iy = inv(y, d);
    if (first) {
        s->lab[0] = image_label(mul(x, y, d), fsub(x7, y7, d), d);
    }
    int w = mul(fsub(0, y, d), mul(ix, ix, d), d);
    s->lab[1] = image_label(w, mul(fsub(0, fadd(1, y7, d), d), inv(x7, d), d), d);
    w = mul(fsub(0, x, d), mul(iy, iy, d), d);
    s->lab[2] = image_label(w, mul(fadd(1, x7, d), inv(y7, d), d), d);
}
static int group_key(const int *a) {
    return (a[0] * 71 + a[1]) * 71 + a[2];
}
static int inverse_sum(Place *a, Place *b) {
    int v[3];
    for (int j = 0; j < 3; ++j) {
        v[j] = (142 - a->lab[j] - (b ? b->lab[j] : 0)) % 71;
    }
    return group_key(v);
}
static int counts[4][4]; /* quotient matches, noncollinear supports, contact divisors, supports on a
                            conic */
static int choose_small(int n, int k) {
    int b = 1;
    for (int j = 1; j <= k; ++j) {
        b = b * (n - j + 1) / j;
    }
    return b;
}
/* A second contact matrix uses y as parameter. In characteristic 29 and
   through order 20, a unit series A with A(0)=1 has seventh root A^25.
   Precompute [(z^n)](1+z)^j*((1+z)^7-1)^ell by ordinary multiplication. */
static int pascal[29][29], binjet[7][21][21];
static void binomial_tables(void) {
    for (int i = 0; i < 29; ++i) {
        pascal[i][0] = pascal[i][i] = 1;
        for (int j = 1; j < i; ++j) {
            pascal[i][j] = (pascal[i - 1][j - 1] + pascal[i - 1][j]) % 29;
        }
    }
    for (int j = 0; j <= 6; ++j) {
        for (int n = 0; n <= j; ++n) {
            binjet[j][0][n] = pascal[j][n];
        }
        for (int l = 1; l <= 20; ++l) {
            for (int n = l; n <= 20; ++n) {
                int c = 0;
                for (int h = 1; h <= 7 && h <= n; ++h) {
                    c += pascal[7][h] * binjet[j][l - 1][n - h];
                }
                binjet[j][l][n] = c % 29;
            }
        }
    }
}
static int second_rank(Place **pts, int np) {
    int mat[42][30] = {0}, r = 0;
    for (int j = 0; j < np;) {
        Place s = *pts[j];
        int m = 1;
        while (j + m < np && pts[j + m] == pts[j]) {
            ++m;
        }
        j += m;
        int d = s.d, nj = 7 * m,
            ratio = fsub(0, mul(fpow(s.y, 7, d), inv(fpow(s.x, 7, d), d), d), d);
        int power[21] = {1}, xp[7] = {1}, yp[7] = {1};
        for (int l = 1; l < nj; ++l) {
            power[l] = mul(power[l - 1], ratio, d);
        }
        for (int i = 1; i <= 6; ++i) {
            xp[i] = mul(xp[i - 1], s.x, d);
            yp[i] = mul(yp[i - 1], s.y, d);
        }
        int col = 0;
        for (int b = 0; b <= 6; ++b) {
            for (int a = 0; a + b <= 6; ++a, ++col) {
                int exponent = 25 * a % 29, mon = mul(xp[a], yp[b], d);
                for (int n = 0; n < nj; ++n) {
                    int z = 0;
                    for (int l = 0; l <= n && l <= exponent; ++l) {
                        int c = pascal[exponent][l] * binjet[b][l][n] % 29;
                        if (c) {
                            z = fadd(z, scalar_field(power[l], c, d), d);
                        }
                    }
                    z = mul(mon, z, d);
                    for (int h = 0; h < d; ++h) {
                        mat[r + n * d + h][col] = z % 29;
                        z /= 29;
                    }
                }
            }
        }
        r += d * nj;
    }
    return eliminate(mat, r, 28, 28, NULL);
}

/* Impose 7m vanishing coefficients on each closed place of multiplicity m.
   Use x=x0(1+h), so y/y0 is the local seventh root of (1-x^7)/y0^7. */
static void inspect(Place **pts, int np, int type) {
    ++counts[type][0];
    int lin[42][30] = {0}, mat[42][30] = {0}, piv[28], r = 0;
    for (int j = 0; j < np; ++j) {
        if (!j || pts[j] != pts[j - 1]) {
            Place s = *pts[j];
            int x = s.x, y = s.y;
            for (int k = 0; k < s.d; ++k) {
                lin[r][0] = !k;
                lin[r][1] = x % 29;
                lin[r++][2] = y % 29;
                x /= 29;
                y /= 29;
            }
        }
    }
    int line_rank = eliminate(lin, r, 3, 3, NULL);
    if (line_rank == 3) {
        ++counts[type][1];
    }
    r = 0;
    for (int j = 0; j < np;) {
        Place s = *pts[j];
        int m = 1;
        while (j + m < np && pts[j + m] == pts[j]) {
            ++m;
        }
        j += m;
        int d = s.d, x = s.x, y = s.y, njet = 7 * m, a[8] = {0}, xp[7], yp[7], coef[7][21] = {{0}};
        int q = fsub(0, mul(fpow(x, 7, d), inv(fpow(y, 7, d), d), d), d);
        for (int h = 1; h <= 7; ++h) {
            a[h] = scalar_field(q, choose_small(7, h) % 29, d);
        }
        xp[0] = yp[0] = 1;
        for (int i = 1; i <= 6; ++i) {
            xp[i] = mul(xp[i - 1], x, d);
            yp[i] = mul(yp[i - 1], y, d);
        }
        int col = 0;
        for (int b = 0; b <= 6; ++b) {
            coef[b][0] = 1;
            for (int n = 1; n < njet; ++n) {
                int z = 0;
                for (int h = 1; h <= n && h <= 7; ++h) {
                    int k = mod(((b * pinv[7] + 1) * h - n) * pinv[n]);
                    z = fadd(z, scalar_field(mul(a[h], coef[b][n - h], d), k, d), d);
                }
                coef[b][n] = z;
            }
            for (int i = 0; i + b <= 6; ++i, ++col) {
                int mon = mul(xp[i], yp[b], d);
                for (int n = 0; n < njet; ++n) {
                    int z = 0;
                    for (int h = 0; h <= i && h <= n; ++h) {
                        z = fadd(z, scalar_field(coef[b][n - h], choose_small(i, h), d), d);
                    }
                    z = mul(mon, z, d);
                    for (int l = 0; l < d; ++l) {
                        mat[r + n * d + l][col] = z % 29;
                        z /= 29;
                    }
                }
            }
        }
        r += njet * d;
    }
    need(r == 42, "contact length");
    int rank = eliminate(mat, 42, 28, 28, piv);
    need(rank == second_rank(pts, np), "independent contact parameter disagrees");
    if (rank == 28) {
        return;
    }
    need(rank == 27, "contact kernel dimension");
    ++counts[type][2];
    /* For the quadric screen use just values at support; this also retains tangencies. */
    int cq[42][30] = {0}, cr = 0;
    for (int j = 0; j < np; ++j) {
        if (!j || pts[j] != pts[j - 1]) {
            Place s = *pts[j];
            int d = s.d,
                mon[6] = {1, s.x, s.y, mul(s.x, s.x, d), mul(s.x, s.y, d), mul(s.y, s.y, d)};
            for (int k = 0; k < 6; ++k) {
                for (int h = 0; h < d; ++h) {
                    cq[cr + h][k] = mon[k] % 29;
                    mon[k] /= 29;
                }
            }
            cr += d;
        }
    }
    int qr = eliminate(cq, cr, 6, 6, NULL);
    if (qr < 6) {
        ++counts[type][3];
    }
    int v[28] = {0}, freecol = 0;
    for (int j = 0; j < rank && piv[j] == freecol; ++j) {
        ++freecol;
    }
    v[freecol] = 1;
    for (int j = 0; j < rank; ++j) {
        v[piv[j]] = mod(-mat[j][freecol]);
    }
    printf("contact %d %d %d", type, line_rank, qr);
    for (int j = 0; j < 28; ++j) {
        printf(" %d", v[j]);
    }
    putchar('\n');
}
static Place *points[5];
static int npoints[5], buckets[2][LABELS];
static void small_points(int d) {
    Field *f = &fields[d];
    int n = f->n, zeta = fpow(f->g, (n - 1) / 7, d);
    points[d] = malloc((n + 1000) * sizeof(Place));
    need(points[d] != NULL, "place allocation");
    for (int x = 1; x < n; ++x) {
        int fx = frob(x, d), conj = fx, minimal = 1;
        for (int k = 1; k < d; ++k) {
            if (conj <= x) {
                minimal = 0;
                break;
            }
            conj = frob(conj, d);
        }
        if (!minimal) {
            continue; /* The x-projection has residue degree 1 at every admitted place. */
        }
        int rhs = fsub(1, fpow(x, 7, d), d);
        if (!rhs || f->logs[rhs] % 7) {
            continue;
        }
        int y = f->exp[f->logs[rhs] / 7];
        for (int t = 0; t < 7; ++t, y = mul(y, zeta, d)) {
            int ix = npoints[d]++;
            Place *s = &points[d][ix];
            s->x = x;
            s->y = y;
            s->d = d;
            three_labels(s, 1);
            if (d <= 3) {
                int k = group_key(s->lab);
                s->next = buckets[d - 2][k];
                buckets[d - 2][k] = ix;
            }
        }
    }
}
static void mixed(void) {
    memset(buckets, 255, sizeof(buckets));
    for (int d = 2; d <= 4; ++d) {
        small_points(d);
    }
    for (int i = 0; i < npoints[2]; ++i) {
        for (int j = i; j < npoints[2]; ++j) {
            Place *a = &points[2][i], *b = &points[2][j];
            for (int h = buckets[0][inverse_sum(a, b)]; h >= 0; h = points[2][h].next) {
                if (j <= h) {
                    Place *p[] = {a, b, &points[2][h]};
                    inspect(p, 3, 0);
                }
            }
        }
    }
    for (int d = 3; d <= 4; ++d) {
        for (int i = 0; i < npoints[d]; ++i) {
            Place *a = &points[d][i];
            int e = 6 - d;
            for (int h = buckets[e - 2][inverse_sum(a, NULL)]; h >= 0; h = points[e][h].next) {
                if (d != 3 || i <= h) {
                    Place *p[] = {a, &points[e][h]};
                    inspect(p, 2, d == 3 ? 1 : 2);
                }
            }
        }
    }
    printf("places %d %d %d\n", npoints[2], npoints[3], npoints[4]);
}
static int smaller_pair(int i, int j, int a, int b, int n) {
    for (int k = 0; k < 3; ++k) {
        if (a < i || (a == i && b < j)) {
            return 1;
        }
        a = 29 * a % n;
        b = 29 * b % n;
    }
    return 0;
}
static int norm_rep(int i, int j, int n) {
    if (j < i) {
        return 0;
    }
    int vals[3] = {i, j, 0};
    for (int h = 0; h < 3; ++h) {
        int a = (n + vals[(h + 1) % 3] - vals[h]) % n, b = (n + vals[(h + 2) % 3] - vals[h]) % n;
        if (smaller_pair(i, j, a, b, n) || smaller_pair(i, j, b, a, n)) {
            return 0;
        }
    }
    return 1;
}
static int seventh_tower(int a, int normlog) {
    Field *k = &fields[3];
    int denexp = (k->n - 1 - 3 * normlog % (k->n - 1)) % (k->n - 1);
    return mul(fpow(a, (3 * N3 + 4) / 7, 6), k->exp[denexp], 6);
}
/* The 18 permutations and cubic Frobenius powers act on relative norm pairs.
   One norm pair gives two values of lambda, 49 points above each, and
   six geometric points per degree-six closed place. */
static int orbit_size(int i, int j, int n) {
    int z[3] = {i, j, 0}, stabilizer = 0;
    for (int k = 0; k < 3; ++k) {
        for (int step = 1; step <= 2; ++step) {
            int a = (n + z[(k + step) % 3] - z[k]) % n, b = (n + z[(k + 2 * step) % 3] - z[k]) % n;
            for (int f = 0; f < 3; ++f) {
                stabilizer += (a == i && b == j);
                a = 29 * a % n;
                b = 29 * b % n;
            }
        }
    }
    need(stabilizer > 0 && 18 % stabilizer == 0, "orbit size");
    return 18 / stabilizer;
}
static void single(void) {
    Field *k = &fields[3];
    int n = (N3 - 1) / 7;
    int reps = 0, p1 = 0, p2 = 0, p3 = 0, places = 0, terminal_places = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i; j < n; ++j) {
            if (!norm_rep(i, j, n)) {
                continue;
            }
            int u = k->exp[7 * i], v = k->exp[7 * j];
            if (u < 29 && v < 29) {
                continue;
            }
            int a = scalar_field(fsub(fadd(1, u, 3), v, 3), 15, 3);
            int disc = fsub(smallmul(a, a, k), u, 3);
            if (!disc || !(k->logs[disc] & 1)) {
                continue;
            }
            int b = k->exp[(k->logs[disc] - 1) / 2], lam = a + N3 * b, other = fsub(1, lam, 6);
            int weight = 49 * orbit_size(i, j, n);
            need(weight % 3 == 0, "closed-place orbit");
            places += weight / 3;
            ++reps;
            int w = seventh_tower(mul(lam, other, 6), i + j);
            int value = fsub(lam, other, 6);
            if (image_label(w, value, 6)) {
                continue;
            }
            ++p1;
            int x = seventh_tower(lam, i), y = mul(w, inv(x, 6), 6);
            need(fpow(x, 7, 6) == lam && fpow(y, 7, 6) == other, "seventh root");
            Place s = {.d = 6, .x = x, .y = y};
            three_labels(&s, 0);
            if (s.lab[1]) {
                continue;
            }
            ++p2;
            if (s.lab[2]) {
                continue;
            }
            ++p3;
            Place *ps[] = {&s};
            int before = counts[3][2];
            inspect(ps, 1, 3);
            if (counts[3][2] > before) {
                terminal_places += weight / 3;
            }
        }
    }
    printf("single %d %d %d %d %d %d\n", reps, p1, p2, p3, places, terminal_places);
}
int main(int argc, char **argv) {
    need(argc == 2, "expected a sieve stage");
    for (int i = 1; i < 29; ++i) {
        for (int j = 1; j < 29; ++j) {
            if (i * j % 29 == 1) {
                pinv[i] = j;
            }
        }
    }
    binomial_tables();
    jac_table();
    field_init(3, (int[]){27, 2, 0});
    if (strcmp(argv[1], "mixed") == 0) {
        field_init(2, (int[]){2, 24});
        field_init(4, (int[]){2, 15, 2, 0});
        mixed();
    } else {
        need(strcmp(argv[1], "single") == 0, "unknown sieve stage");
        single();
    }
    for (int t = 0; t < 4; ++t) {
        printf("type %d %d %d %d %d\n", t, counts[t][0], counts[t][1], counts[t][2], counts[t][3]);
    }
    return 0;
}
"""


def projective_points(p):
    seventh = [pow(x, 7, p) for x in range(p)]
    total = off = 0
    for first in range(4):
        for tail in product(range(p), repeat=3 - first):
            vals = (0,) * first + (1,) + tuple(seventh[x] for x in tail)
            if sum(vals) % p == 0:
                total += 1
                off += all((vals[0] + a) % p for a in vals[1:])
    return [total, off]


def count_control():
    # Jacobi sums for x^7+y^7=1. Use the extension-field lifting formula
    # and inclusion-exclusion for the number of closed places of each degree.
    z = sp.Symbol("z")
    phi = sp.Poly(sp.cyclotomic_poly(7, z), z)
    logs = {pow(2, j, 29): j for j in range(28)}
    require(len(logs) == 28, "primitive generator")
    trace = [sp.Poly(0, z) for _ in range(7)]
    for a, b in product(range(1, 7), repeat=2):
        if (a + b) % 7 == 0:
            continue
        eigenvalue = sp.Poly(-sum(z ** ((a*logs[x] + b*logs[(1-x) % 29]) % 7)
                                  for x in range(2, 29)), z)
        power = sp.Poly(1, z)
        for n in range(1, 7):
            power = (power * eigenvalue).rem(phi)
            trace[n] += power
    closed = [0]
    for n in range(1, 7):
        require(trace[n].degree() <= 0, "nonrational Frobenius trace")
        geom = 29**n + 1 - int(trace[n].nth(0))
        closed.append((geom - sum(d*closed[d] for d in sp.divisors(n) if d < n)) // n)
    require(closed[1:] == [21, 490, 8330, 171402, 4094832, 99140181], "place count")
    # The six eigenvalues for v^2=1-4w^7 are conjugates of this Jacobi sum.
    alpha = sp.Poly(-sum(int(sp.legendre_symbol((1-4*x) % 29, 29))*z**(j % 7)
                         for x, j in logs.items()), z).rem(phi)
    jac_order = int(phi.resultant(1-alpha))
    require(jac_order == 343*71, "Jacobian order")
    pts = {str(p): projective_points(p) for p in (29, 71)}
    require(pts == {"29": [3129, 0], "71": [9303, 0]}, "split-prime lines")
    return {"plane_closed_places": closed[1:], "jacobian_order": jac_order, "surface": pts}


def normalized_orbit(coeff):
    unit = next(k for k, val in enumerate(coeff) if val)
    i0, j0 = MONOMIALS[unit]
    lead = pow(coeff[unit], -1, 29)
    mu = [k for k in range(1, 29) if pow(k, 7, 29) == 1]
    return min(tuple(c*lead*pow(a, i-i0, 29)*pow(b, j-j0, 29) % 29
                     for c, (i, j) in zip(coeff, MONOMIALS)) for a, b in product(mu, repeat=2))


def affine_jet(coeff, x, y):
    value = dx = dy = 0
    for c, (i, j) in zip(coeff, MONOMIALS):
        value += c*x**i*y**j
        if i:
            dx += c*i*x**(i-1)*y**j
        if j:
            dy += c*j*x**i*y**(j-1)
    return value % 29, dx % 29, dy % 29


def native_stage(stage, work):
    exe = work / "seventh-contact"
    if not exe.exists():
        compiler = shutil.which("cc")
        require(compiler, "a C11 compiler is required")
        source = work / "seventh-contact.c"
        source.write_text(NATIVE)
        subprocess.run([compiler, "-O3", "-std=c11", "-o", str(exe), str(source)],
                       capture_output=True, check=True, timeout=10)
    lines = subprocess.run([str(exe), stage], capture_output=True, text=True,
                           check=True, timeout=12).stdout.splitlines()
    inventory, table, orbits = None, {}, Counter()
    equations = []
    for line in lines:
        tag, *raw = line.split()
        row = list(map(int, raw))
        if tag == "contact":
            typ, line_rank, quad_rank, *coeff = row
            require(len(coeff) == 28 and 1 <= line_rank <= 3 and 1 <= quad_rank <= 6,
                    "malformed contact record")
            equations.append(row)
            orbits[typ, line_rank, normalized_orbit(coeff)] += 1
        elif tag == "type":
            table[str(row[0])] = row[1:]
        else:
            require(inventory is None and tag == ("places" if stage == "mixed" else "single"),
                    "unexpected enumeration output")
            inventory = row
    require(len(table) == 4 and inventory is not None, "incomplete native result")
    if stage == "mixed":
        require(inventory == [490, 8330, 171402] and
                list(table.values()) == [[21413,21364,98,98], [1911,1764,196,196],
                                         [294,147,147,147], [0,0,0,0]], "mixed coverage")
    else:
        require(inventory == [337593,4677,66,10,99140181,147] and
                list(table.values()) == [[0,0,0,0]]*3 + [[10,9,1,1]], "degree-six coverage")
    terminal = []
    for (typ, line_rank, coeff), size in sorted(orbits.items()):
        zeros = smooth = 0
        for x, y in product(range(29), repeat=2):
            val, dx, dy = affine_jet(coeff, x, y)
            if not val:
                zeros += 1
                smooth += bool(dx or dy)
        require(smooth > 30, "surviving rational normalization")
        terminal.append([typ, line_rank, size, zeros, smooth, list(coeff)])
    require(len(terminal) == (9 if stage == "mixed" else 1), "terminal orbit count")
    return {"inventory": inventory, "table": table, "terminal": terminal,
            "contact_rows_sha256": digest(canonical(equations))}


def matrix_solve(columns, rhs, prime):
    rows = [list(row) + [value % prime] for row, value in zip(zip(*columns), rhs, strict=True)]
    nr, nc = len(rows), len(columns)
    pivots = []
    for c in range(nc):
        r = len(pivots)
        found = next((j for j in range(r, nr) if rows[j][c] % prime), None)
        if found is None:
            continue
        rows[r], rows[found] = rows[found], rows[r]
        inverse = pow(rows[r][c] % prime, -1, prime)
        rows[r] = [(v*inverse) % prime for v in rows[r]]
        for k, row in enumerate(rows):
            if k != r and row[c] % prime:
                rows[k] = [(v-row[c]*w) % prime for v,w in zip(row,rows[r])]
        pivots.append(c)
    inconsistent = any(row[-1] for row in rows[len(pivots):])
    solution = None
    if not inconsistent:
        solution = [0]*nc
        for j, c in enumerate(pivots):
            solution[c] = rows[j][-1]
    return len(pivots), len(pivots) + int(inconsistent), solution


def poly(coeff, prime=None):
    options = {"modulus": prime} if prime else {"domain": sp.ZZ}
    return sp.Poly.from_list(list(reversed(coeff)), T, **options)


def derivative_columns(gradients, degree):
    return [[int(g.nth(n-j)) if n >= j else 0 for n in range(7*degree+1)]
            for g in gradients for j in range(degree+1)]


def residual(fvalue, p, degree):
    values = [int(fvalue.nth(n)) for n in range(7*degree+1)]
    require(all(v % p == 0 for v in values), "the map misses the special fibre")
    return [(v//p) % p for v in values]


def ode(forms):
    F = math.prod(forms)
    omit = [math.prod(forms[j] for j in range(4) if j != i) for i in range(4)]
    Q1 = 15*F.diff((T, 2)) - 28*sum(g*f.diff((T, 2)) for g, f in zip(omit, forms))
    R = []
    for i, f in enumerate(forms):
        S = sum(forms[j].diff((T, 2))*math.prod(forms[k] for k in range(4) if k not in (i,j))
                for j in range(4) if j != i)
        g = omit[i]
        R.append(-7*(g*f.diff((T,3))-5*g.diff()*f.diff((T,2))+(15*g.diff((T,2))-28*S)*f.diff()))
    return F, Q1, R


def lifting_controls():
    out = {}
    t = poly([0, 1])
    for p in (29, 71):
        # On Q: [s*u:t*u:s*v:t*v], the septic restricts to
        # s^2*u^6*(s^5*v-t^5*u). The added Q*x3^5 is smooth at s=0.
        gradient = [4*t**5+t**36, -5*t**4-t**35, 1-t**31, t**30]
        mat = derivative_columns(gradient,6)
        lift = matrix_solve(mat, [0]*43, p)
        obstruction = matrix_solve(mat, [int(n == 15) for n in range(43)], p)
        require(lift[:2] == (24,24) and obstruction[:2] == (24,25), "sextic control")
        f = [1+0*t,t,t**5,t**6]
        def fixture(z):
            a,b,c,d = z
            return a**6*c-a**2*b**5+(a*d-b*c)*d**5
        shifted = [fi+p*(i+1)*t**(i+1) for i,fi in enumerate(f)]
        r = residual(fixture(shifted),p,6)
        rank, aug, sol = matrix_solve(mat, [-a for a in r],p)
        require(any(r) and (rank,aug)==(24,24), "translated lifting control")
        fixed = [fi+p*poly(sol[7*i:7*i+7]) for i,fi in enumerate(shifted)]
        require(all(int(v)%(p*p)==0 for v in fixture(fixed).all_coeffs()), "lift substitution")
        line = derivative_columns([7+0*t,7+0*t,7*t**6,7*t**6],1)
        line_ranks = [matrix_solve(line, [int(k==n) for k in range(8)],p)[:2] for n in (-1,3)]
        require(line_ranks == [(4,4),(4,5)], "Fermat line controls")
        sample = [poly(a,p) for a in ([1,2,0,3,1],[4,1,2],[2,5,1,1],[3,4,1,0,0,1])]
        F,Q1,R = ode(sample)
        for fi,ri in zip(sample,R):
            g=fi**7
            require((F*g.diff((T,3))-5*F.diff()*g.diff((T,2))+Q1*g.diff()+ri*g).is_zero,
                    "universal ODE identity")
        out[str(p)] = {"sextic": [24,24,25], "line": line_ranks, "cokernel":43-rank}
    return out


def test_candidate(coeff, p):
    require(isinstance(coeff,list) and len(coeff)==4 and
            all(isinstance(row,list) and len(row)==7 and all(type(x) is int for x in row)
                for row in coeff), "expected four rows of seven integer coefficients")
    f = [poly(row,p) for row in coeff]
    require(sum(u**7 for u in f).is_zero, "Fermat polynomial identity fails")
    require(matrix_solve(coeff,[0]*7,p)[0]==4, "coordinate span has rank below four")
    minors=[a.diff()*b-a*b.diff() for a,b in combinations(f,2)]
    require(sp.gcd_list(minors).degree()==0 and any(
        (coeff[i][6]*coeff[j][5]-coeff[j][6]*coeff[i][5])%p for i,j in combinations(range(4),2)),
        "differential or basepoint test fails")
    prod=math.prod(f)
    require(prod.degree()==24 and prod.gcd(prod.diff()).degree()==0, "coordinate divisors")
    _,_,rows=ode(f)
    require(all(r==rows[0] for r in rows), "third-order ODE")
    incidence=math.prod(f[0]**7+u**7 for u in f[1:])
    t=poly([0,1],p)
    require(incidence.rem(t**p-t).is_zero and incidence.degree()<126, "projective line incidence")
    lifts=[poly(row) for row in coeff]
    r=residual(sum(u**7 for u in lifts),p,6)
    rank,aug,h=matrix_solve(derivative_columns([7*u**6 for u in lifts],6),[-x for x in r],p)
    require(rank==24,"immersed sextic rank")
    if h is not None:
        result=[u+p*poly(h[7*i:7*i+7]) for i,u in enumerate(lifts)]
        require(all(int(v)%(p*p)==0 for v in sum(u**7 for u in result).all_coeffs()),"lift substitution")
    return {"prime":p,"rank":rank,"augmented_rank":aug,"cokernel":43-rank,
            "correction":None if h is None else [h[7*i:7*i+7] for i in range(4)]}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage",choices=("all",)+STAGES,default="all")
    parser.add_argument("--checkpoint",type=Path)
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--candidate",type=Path,help="test a supplied binary Fermat sextic")
    parser.add_argument("--prime",type=int,choices=(29,71),default=29)
    args=parser.parse_args()
    def timeout(signum, frame):
        raise TimeoutError("15-second verifier alarm")
    signal.signal(signal.SIGALRM,timeout)
    signal.alarm(15)
    if args.candidate:
        require(not (args.resume or args.checkpoint), "candidate tests have independent inputs")
        print(json.dumps(test_candidate(json.loads(args.candidate.read_text()),args.prime)))
        return
    token={"script":digest(Path(__file__).read_bytes()),"base":BASE,"review":REVIEW,
           "sympy":sp.__version__,"ground":str(GROUND_TYPES)}
    results={}
    if args.resume:
        require(args.checkpoint and args.checkpoint.is_file(),"missing checkpoint")
        saved=json.loads(args.checkpoint.read_text())
        require(saved["token"]==token and saved["sha256"]==digest(canonical(saved["results"])),
                "checkpoint provenance or digest mismatch")
        results=saved["results"]
        require(set(results)<=set(STAGES),"unknown cached stage")
        for name,result in results.items():
            require(digest(canonical(result))==EXPECTED[name],"cached result mismatch")
    elif args.checkpoint:
        require(not args.checkpoint.exists(),"checkpoint exists; pass --resume")
    print(f"ground={GROUND_TYPES} sympy={sp.__version__}")
    with tempfile.TemporaryDirectory() as dirname:
        for stage in STAGES if args.stage=="all" else (args.stage,):
            if stage in results:
                print(f"{stage} reused")
                continue
            start=time.perf_counter()
            if stage=="counts":
                result=count_control()
            elif stage=="lifting":
                result=lifting_controls()
            else:
                result=native_stage(stage,Path(dirname))
            fingerprint=digest(canonical(result))
            require(fingerprint==EXPECTED[stage],f"{stage} result mismatch")
            results[stage]=result
            print(f"{stage} {time.perf_counter()-start:.3f}s {fingerprint}")
            if args.checkpoint:
                payload={"token":token,"results":results,"sha256":digest(canonical(results))}
                with tempfile.NamedTemporaryFile(dir=args.checkpoint.parent,delete=False) as out:
                    out.write(canonical(payload)); out.flush(); os.fsync(out.fileno())
                os.replace(out.name,args.checkpoint)
    print("results_sha256="+digest(canonical(results)))
    signal.alarm(0)


if __name__ == "__main__":
    try:
        main()
    except (ValueError,KeyError,OSError,TimeoutError,subprocess.SubprocessError) as error:
        sys.exit(str(error))
