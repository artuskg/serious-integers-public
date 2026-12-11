#!/usr/bin/env python3
"""Independent label-free audit of the degree-six seventh-contact sieve on the
plane Fermat septic B: x^7 + y^7 = 1 over F_29 (Wave 11, Wall 2, Module #80).

The audited verifier removes candidate divisors with Jacobian labels on three
genus-three quotients.  This file uses no Jacobian arithmetic at all.  A C11
core enumerates every effective prime-field divisor E of degree six on the
torus of B, up to the free diagonal action, and decides by exact rank
computations over F_29 whether a plane sextic meets B in 7E.  Python then
re-proves every emitted contact with its own field arithmetic, identifies the
588 survivors with two closed-form families, counts the smooth prime-field
points of every survivor and re-derives the lifting ranks on the comparison
septic.

Requires Python 3, SymPy and a C11 compiler named cc.  Stages: custody,
counts, sieve, survivors, lifting.  --checkpoint PATH stores finished stages
as JSON and --resume reuses them.  --selftest runs negative controls,
cross-route comparisons of the native core and a checkpoint round trip.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import signal
import struct
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from itertools import product

import sympy as sp
from sympy.external.gmpy import GROUND_TYPES

REPO_ROOT = Path(__file__).resolve().parents[2]
BASE = "cd5759aa4ca7cce8cb4a335256b87f9c464cb0da"
CUSTODY = {
    "report": ("attacks/wave-11/astra_w11_x7_pa4_and_p29_sieve.md",
               "03f7a67e178b64e54d674565e1163d2bc098e74d78fe67319fea25632d3a6a45"),
    "verifier": ("attacks/checks/astra_w11_x7_pa4_and_p29_sieve_check.py",
                 "8e797eae6a67019921f98306f085f8472372d45906eb2111ef7d384be3d3e8e3"),
    "lean": ("attacks/lean_direct/Wave11_Wall2_X7_QuadricSextics_And_Rigidity.lean",
             "0c0a06ac94ea1cbdc903dd31093a5500c55cf7f628c1c8545a545960f1de6d05"),
    "descent_audit": ("attacks/wave-10/carbon_audit_astra_w10_x7_m72.md",
                      "c9df3fa959b10c3a3db22de2853d980ff64ec3c211d022cdde4210554241f176"),
    "archive_statement": ("statements_only/statements_only/FourTermEquation.lean",
                          "d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e"),
}
LEAN_ROWS_SHA256 = "e776857d7fd535718482643c769651673bc437271c91ce1a9958396f621ec969"
HEARTBEAT_CAP = 1600000
# SHA-256 of the canonical JSON list of the 588 normalized coefficient rows in sorted order.
SURVIVOR_ROWS_SHA256 = "3faa22876214fb3b7126b63147661607e242fd269b85d804ce1e66f5c6f28da3"

P = 29
MON = [(i, j) for j in range(7) for i in range(7 - j)]
COLUMN = {m: k for k, m in enumerate(MON)}
ZETA = 16  # a primitive seventh root of unity modulo 29
ZPOW = [pow(ZETA, k, P) for k in range(7)]
# Monic defining polynomials, low coefficients first.  The native core checks
# that the class of the variable generates each multiplicative group.
MODULI = {2: (2, 5), 3: (2, 0, 3), 4: (2, 0, 0, 1)}
# F_{29^6} = F_{29^3}[s]/(s^2 - z) is F_29[u]/(m_3(u^2)) with u = s.
SEXTIC_MODULUS = (2, 0, 0, 0, 3, 0)
PLACES = {2: 490, 3: 8330, 4: 171402, 5: 4094832, 6: 99140181}
SEARCH_SPACE = 237554156
TYPE_PARTITION = {0: [2, 2, 2], 1: [3, 3], 2: [4, 2], 3: [6]}
TYPE_COUNT = {0: 98, 1: 196, 2: 147, 3: 147}
STAGES = ("custody", "counts", "sieve", "survivors", "lifting")
NEEDS = {"survivors": ("sieve",)}

EXPECTED = {
    "custody": "47eb6a3f382336e0a2d974cad93e2e9e0341a28e57a959cc0d7c3212dfa3f0bf",
    "counts": "e8bd8fa19c6459f033b67c759480b7338bd37bcd7d0efc01eb862583e2af2638",
    "sieve": "17b6e769c463057cc57a60624a82fcf4010ac014aff572a4eecea3283c266cd9",
    "survivors": "a17743714783e7010cc70aa0b7c681876ece60a77c2a3db372937deb7274490a",
    "lifting": "221028e952b57b76b0ba98c5555c53c3a4ac8e334e88bad595f5e110165dcde9",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


NATIVE = r'''
/* Label-free exhaustive search for seventh-contact divisors of degree six on
   B : x^7 + y^7 = 1 over F_29.  No Jacobian arithmetic is used anywhere.

   Every effective F_29-rational divisor E of degree six supported on the torus
   is a sum of closed points of degrees 2+2+2, 3+3, 4+2 or 6.  E is a contact
   divisor when a nonzero sextic F in F_29[x,y] has div(F|B) >= 7E.  With
   K(D) = { sextics vanishing to order 7 m_P at each place P of D } we use
   K(E) subset K(D) for every sub-divisor D <= E, the free action of the
   diagonal group mu_7 x mu_7, and for single degree-six places the six plane
   coordinate permutations and Frobenius acting on relative norm pairs. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { P = 29, NM = 28, NJ = 21 };
static void need(int ok, const char *msg) {
    if (!ok) {
        fprintf(stderr, "native check failed: %s\n", msg);
        exit(3);
    }
}
static int inv29[P], bin7[8];

/* ---------- finite fields F_{29^d}, d = 2,3,4, in logarithmic form ---------- */
typedef struct {
    int d, q;      /* q = 29^d                                         */
    int *ex;       /* ex[e]  = base-29 integer of g^e, 0 <= e < q-1     */
    int *lg;       /* lg[v]  = e, lg[0] = -1                            */
    int *zech;     /* zech[e] = log(1 + g^e), or -1                     */
    uint8_t *dig;  /* dig[d*e + i] = i-th base-29 digit of g^e          */
} Fld;
static Fld F2, F3, F4;

static void fld_init(Fld *f, int d, const int *mod) {
    int q = 1;
    for (int i = 0; i < d; ++i) q *= P;
    f->d = d;
    f->q = q;
    f->ex = malloc(sizeof(int) * (size_t)q);
    f->lg = malloc(sizeof(int) * (size_t)q);
    f->zech = malloc(sizeof(int) * (size_t)q);
    f->dig = malloc((size_t)d * (size_t)q);
    need(f->ex && f->lg && f->zech && f->dig, "allocation");
    for (int v = 0; v < q; ++v) f->lg[v] = -2;
    int c[6] = {1, 0, 0, 0, 0, 0};
    for (int e = 0; e < q - 1; ++e) {
        int v = 0;
        for (int i = d - 1; i >= 0; --i) v = v * P + c[i];
        need(e == 0 || v != 1, "generator has small order");
        need(f->lg[v] == -2, "generator cycle repeats");
        f->ex[e] = v;
        f->lg[v] = e;
        for (int i = 0; i < d; ++i) f->dig[(size_t)d * e + i] = (uint8_t)c[i];
        int top = c[d - 1];
        for (int i = d - 1; i > 0; --i) c[i] = ((c[i - 1] - top * mod[i]) % P + P) % P;
        c[0] = ((-top * mod[0]) % P + P) % P;
    }
    need(c[0] == 1, "generator period");
    for (int i = 1; i < d; ++i) need(c[i] == 0, "generator period");
    f->lg[0] = -1;
    for (int e = 0; e < q - 1; ++e) {
        int v = f->ex[e], d0 = v % P;
        v = v - d0 + (d0 + 1) % P;
        f->zech[e] = v ? f->lg[v] : -1;
    }
}
static inline int fmul(const Fld *f, int a, int b) {
    if (a < 0 || b < 0) return -1;
    int s = a + b;
    return s >= f->q - 1 ? s - (f->q - 1) : s;
}
static inline int fadd(const Fld *f, int a, int b) {
    if (a < 0) return b;
    if (b < 0) return a;
    int t = b - a;
    if (t < 0) t += f->q - 1;
    int z = f->zech[t];
    if (z < 0) return -1;
    int s = a + z;
    return s >= f->q - 1 ? s - (f->q - 1) : s;
}
static inline int fneg(const Fld *f, int a) {
    if (a < 0) return -1;
    int s = a + (f->q - 1) / 2;
    return s >= f->q - 1 ? s - (f->q - 1) : s;
}
static inline int finv(const Fld *f, int a) {
    need(a >= 0, "inverse of zero");
    return a ? f->q - 1 - a : 0;
}
static inline int fpow(const Fld *f, int a, long long n) {
    if (a < 0) return -1;
    return (int)(((long long)a * (n % (f->q - 1))) % (f->q - 1));
}
static inline int fsmall(const Fld *f, int k) { /* element of the prime field */
    k %= P;
    if (k < 0) k += P;
    return k ? f->lg[k] : -1;
}

/* ---------- generic element: F_{29^d} for d<=4, or the tower F_{29^3}[s]/(s^2-g) ---------- */
typedef struct {
    int a, b;
} El;
static const Fld *CUR; /* base field of the current computation */
static int TOWER;      /* 1 when working in the quadratic tower  */
static inline El el(int a, int b) {
    El r = {a, b};
    return r;
}
static inline El emul(El u, El v) {
    if (!TOWER) return el(fmul(CUR, u.a, v.a), -1);
    int t = fmul(CUR, u.b, v.b);
    if (t >= 0) t = fmul(CUR, t, 1); /* times s^2 = g */
    return el(fadd(CUR, fmul(CUR, u.a, v.a), t), fadd(CUR, fmul(CUR, u.a, v.b), fmul(CUR, u.b, v.a)));
}
static inline El eadd(El u, El v) {
    if (!TOWER) return el(fadd(CUR, u.a, v.a), -1);
    return el(fadd(CUR, u.a, v.a), fadd(CUR, u.b, v.b));
}
static inline El esmall(El u, int k) { /* multiply by an integer */
    int s = fsmall(CUR, k);
    if (!TOWER) return el(fmul(CUR, u.a, s), -1);
    return el(fmul(CUR, u.a, s), fmul(CUR, u.b, s));
}
static El einv(El u) {
    if (!TOWER) return el(finv(CUR, u.a), -1);
    int n = fadd(CUR, fmul(CUR, u.a, u.a), fneg(CUR, fmul(CUR, fmul(CUR, u.b, u.b), 1)));
    int r = finv(CUR, n);
    return el(fmul(CUR, u.a, r), fneg(CUR, fmul(CUR, u.b, r)));
}
static El epow(El u, long long n) {
    El r = el(0, -1);
    while (n) {
        if (n & 1) r = emul(r, u);
        n >>= 1;
        if (n) u = emul(u, u);
    }
    return r;
}
static inline int eeq(El u, El v) { return u.a == v.a && (!TOWER || u.b == v.b); }
static inline int edeg(void) { return TOWER ? 6 : CUR->d; }
static inline void edigits(El u, uint8_t *out) {
    int d = CUR->d;
    if (u.a < 0) memset(out, 0, (size_t)d);
    else memcpy(out, CUR->dig + (size_t)d * u.a, (size_t)d);
    if (TOWER) {
        if (u.b < 0) memset(out + d, 0, (size_t)d);
        else memcpy(out + d, CUR->dig + (size_t)d * u.b, (size_t)d);
    }
}
static void use_field(const Fld *f, int tower) {
    CUR = f;
    TOWER = tower;
}

/* ---------- local expansion of the 28 monomials along the branch through (x0,y0) ----------
   With x = x0 + t the branch is y(t), y^7 = c(t) = 1 - (x0+t)^7.  Multiplying
   7 y^6 y' = c' by y gives the linear equation 7 c y' = c' y, hence
     7 c_0 (n+1) y_{n+1} = sum_k (k+1) c_{k+1} y_{n-k} - 7 sum_{k>=1} c_k (n+1-k) y_{n+1-k}.
   All divisions are by 7 c_0 (n+1) with n+1 <= 20 < 29.  Row n*d+h is the h-th
   F_29-coordinate of the coefficient of t^n; column COL[i][j] belongs to x^i y^j. */
static int COL[7][7];
static void jets(El x0, El y0, int njet, uint8_t (*rows)[NM]) {
    int d = edeg();
    El xp[8], c[8], ys[NJ], Y[NJ], cur[NJ];
    uint8_t buf[6];
    need(njet >= 1 && njet <= NJ, "jet order");
    xp[0] = el(0, -1);
    for (int k = 1; k <= 7; ++k) xp[k] = emul(xp[k - 1], x0);
    c[0] = epow(y0, 7);
    need(c[0].a >= 0 || (TOWER && c[0].b >= 0), "branch point");
    need(eeq(eadd(c[0], xp[7]), el(0, -1)), "point is off the curve");
    for (int k = 1; k <= 7; ++k) c[k] = esmall(xp[7 - k], -bin7[k]);
    ys[0] = y0;
    El den0 = einv(esmall(c[0], 7));
    for (int n = 0; n + 1 < njet; ++n) {
        El num = el(-1, -1);
        for (int k = 0; k <= n && k <= 6; ++k) num = eadd(num, esmall(emul(c[k + 1], ys[n - k]), k + 1));
        for (int k = 1; k <= n && k <= 7; ++k)
            num = eadd(num, esmall(emul(c[k], ys[n + 1 - k]), -7 * (n + 1 - k)));
        ys[n + 1] = esmall(emul(num, den0), inv29[(n + 1) % P]);
    }
    for (int j = 0; j <= 6; ++j) {
        if (j == 0) {
            for (int n = 0; n < njet; ++n) Y[n] = n ? el(-1, -1) : el(0, -1);
        } else {
            for (int n = njet - 1; n >= 0; --n) {
                El s = el(-1, -1);
                for (int k = 0; k <= n; ++k) s = eadd(s, emul(Y[k], ys[n - k]));
                cur[n] = s;
            }
            memcpy(Y, cur, sizeof(El) * (size_t)njet);
        }
        memcpy(cur, Y, sizeof(El) * (size_t)njet);
        for (int i = 0; i + j <= 6; ++i) {
            if (i)
                for (int n = njet - 1; n >= 0; --n) {
                    El s = emul(cur[n], x0);
                    cur[n] = n ? eadd(s, cur[n - 1]) : s;
                }
            int col = COL[i][j];
            for (int n = 0; n < njet; ++n) {
                edigits(cur[n], buf);
                for (int h = 0; h < d; ++h) rows[n * d + h][col] = buf[h];
            }
        }
    }
}

/* ---------- linear algebra over F_29 ---------- */
typedef struct {
    int rank, pc[NM];
    uint8_t row[NM][NM]; /* reduced echelon basis: row[r] has a one in column pc[r] */
} Ech;
static void ech_init(Ech *e) { e->rank = 0; }
static int ech_add(Ech *e, const uint8_t *in) { /* returns 1 when the rank grows */
    int v[NM];
    for (int j = 0; j < NM; ++j) v[j] = in[j];
    for (int r = 0; r < e->rank; ++r) {
        int f = in[e->pc[r]];
        if (f) {
            const uint8_t *pr = e->row[r];
            for (int j = 0; j < NM; ++j) v[j] += (P - f) * pr[j];
        }
    }
    int lead = -1;
    for (int j = 0; j < NM; ++j) {
        v[j] %= P;
        if (lead < 0 && v[j]) lead = j;
    }
    if (lead < 0) return 0;
    int s = inv29[v[lead]];
    for (int j = 0; j < NM; ++j) v[j] = v[j] * s % P;
    for (int r = 0; r < e->rank; ++r) {
        int f = e->row[r][lead];
        if (f)
            for (int j = 0; j < NM; ++j) e->row[r][j] = (uint8_t)((e->row[r][j] + (P - f) * v[j]) % P);
    }
    for (int j = 0; j < NM; ++j) e->row[e->rank][j] = (uint8_t)v[j];
    e->pc[e->rank++] = lead;
    return 1;
}
/* basis of the common kernel; returns its dimension */
static int ech_kernel(const Ech *e, uint8_t (*ker)[NM]) {
    int ispc[NM] = {0}, n = 0;
    for (int r = 0; r < e->rank; ++r) ispc[e->pc[r]] = 1;
    for (int f = 0; f < NM; ++f) {
        if (ispc[f]) continue;
        memset(ker[n], 0, NM);
        ker[n][f] = 1;
        for (int r = 0; r < e->rank; ++r) ker[n][e->pc[r]] = (uint8_t)((P - e->row[r][f]) % P);
        ++n;
    }
    return n;
}
/* plain elimination: 1 exactly when the nr x 28 matrix has rank 28 */
static int full_rank(uint8_t (*rows)[NM], int nr) {
    uint16_t a[42][NM];
    need(nr <= 42, "matrix height");
    for (int i = 0; i < nr; ++i)
        for (int j = 0; j < NM; ++j) a[i][j] = rows[i][j];
    for (int c = 0; c < NM; ++c) {
        int r = c;
        while (r < nr && !a[r][c]) ++r;
        if (r == nr) return 0;
        if (r != c) {
            uint16_t h[NM];
            memcpy(h, a[r], sizeof h);
            memcpy(a[r], a[c], sizeof h);
            memcpy(a[c], h, sizeof h);
        }
        int s = inv29[a[c][c]];
        for (int j = c; j < NM; ++j) a[c][j] = (uint16_t)(a[c][j] * s % P);
        for (int i = c + 1; i < nr; ++i) {
            int f = a[i][c];
            if (!f) continue;
            f = P - f;
            for (int j = c; j < NM; ++j) a[i][j] = (uint16_t)((a[i][j] + f * a[c][j]) % P);
        }
    }
    return 1;
}

/* ---------- places of degree 2,3,4 ---------- */
typedef struct {
    const Fld *f;
    int n, *x, *y, *first; /* logarithms of the canonical geometric point; first[xlog] */
    int norb, *orb, *rep;  /* diagonal orbit of each place, representative of each orbit */
} Places;
static Places PL[5];
static void canonical(const Fld *f, int d, int x, int y, int *cx, int *cy, int *deg) {
    int bx = x, by = y, ux = x, uy = y, k = 0;
    do {
        ux = (int)((long long)ux * P % (f->q - 1));
        uy = (int)((long long)uy * P % (f->q - 1));
        ++k;
        if (ux < bx || (ux == bx && uy < by)) bx = ux, by = uy;
    } while (ux != x || uy != y);
    need(d % k == 0, "Frobenius orbit");
    *cx = bx;
    *cy = by;
    *deg = k;
}
static int place_index(const Places *pl, int x, int y) {
    int cx, cy, deg;
    canonical(pl->f, pl->f->d, x, y, &cx, &cy, &deg);
    need(deg == pl->f->d, "translate changes the degree");
    int i = pl->first[cx];
    need(i >= 0, "unknown place");
    while (i < pl->n && pl->x[i] == cx) {
        if (pl->y[i] == cy) return i;
        ++i;
    }
    need(0, "unknown place");
    return -1;
}
static void places_init(Places *pl, const Fld *f) {
    int d = f->d, q = f->q, step = (q - 1) / 7, cap = 0;
    pl->f = f;
    pl->n = 0;
    pl->x = pl->y = NULL;
    pl->first = malloc(sizeof(int) * (size_t)q);
    need(pl->first != NULL, "allocation");
    for (int i = 0; i < q; ++i) pl->first[i] = -1;
    for (int x = 0; x < q - 1; ++x) {
        int rhs = fadd(f, 0, fneg(f, fpow(f, x, 7))); /* 1 - x^7 */
        if (rhs < 0 || rhs % 7) continue;
        for (int t = 0; t < 7; ++t) {
            int y = (rhs / 7 + t * step) % (q - 1), cx, cy, deg;
            canonical(f, d, x, y, &cx, &cy, &deg);
            if (deg != d || cx != x || cy != y) continue;
            if (pl->n == cap) {
                cap = cap ? 2 * cap : 1024;
                pl->x = realloc(pl->x, sizeof(int) * (size_t)cap);
                pl->y = realloc(pl->y, sizeof(int) * (size_t)cap);
                need(pl->x && pl->y, "allocation");
            }
            if (pl->first[x] < 0) pl->first[x] = pl->n;
            pl->x[pl->n] = x;
            pl->y[pl->n++] = y;
        }
    }
    /* canonical y of equal x must be contiguous and sorted: re-sort each run */
    for (int i = 0; i < pl->n;) {
        int j = i;
        while (j < pl->n && pl->x[j] == pl->x[i]) ++j;
        for (int a = i; a < j; ++a)
            for (int b = a + 1; b < j; ++b)
                if (pl->y[b] < pl->y[a]) {
                    int h = pl->y[a];
                    pl->y[a] = pl->y[b];
                    pl->y[b] = h;
                }
        i = j;
    }
    pl->orb = malloc(sizeof(int) * (size_t)pl->n);
    pl->rep = malloc(sizeof(int) * (size_t)(pl->n / 49 + 1));
    need(pl->orb && pl->rep, "allocation");
    for (int i = 0; i < pl->n; ++i) pl->orb[i] = -1;
    pl->norb = 0;
    for (int i = 0; i < pl->n; ++i) {
        if (pl->orb[i] >= 0) continue;
        int members = 0;
        for (int a = 0; a < 7; ++a)
            for (int b = 0; b < 7; ++b) {
                int j = place_index(pl, (pl->x[i] + a * step) % (q - 1), (pl->y[i] + b * step) % (q - 1));
                if (pl->orb[j] < 0) {
                    pl->orb[j] = pl->norb;
                    ++members;
                } else
                    need(pl->orb[j] == pl->norb, "diagonal orbits overlap");
            }
        need(members == 49, "diagonal action is not free");
        pl->rep[pl->norb++] = i;
    }
    need(pl->norb * 49 == pl->n, "diagonal orbit count");
}
/* rows of the place i with multiplicity m; returns the number of rows */
static int place_rows(const Places *pl, int i, int m, uint8_t (*rows)[NM]) {
    use_field(pl->f, 0);
    jets(el(pl->x[i], -1), el(pl->y[i], -1), 7 * m, rows);
    return 7 * m * pl->f->d;
}

static long long counter[40];
enum {
    C_PAIR22, C_PAIR22_NONZERO, C_TRIPLE222, C_CONTACT222, C_PAIR33, C_PAIR33_HIT, C_CONTACT33,
    C_DOUBLE33, C_K3_DIM7, C_P4, C_P4_NONZERO, C_PAIR42, C_CONTACT42, C_VALID6, C_REP6, C_ORBITSUM6,
    C_CONTACT6_REP, C_CONTACT6_PAIR, C_TEST6, C_RETEST6, C_SELF_A, C_SELF_B, C_SELF_C, C_NCOUNT
};
static const char *counter_name[] = {"pair22", "pair22_nonzero", "triple222", "contact222", "pair33", "pair33_hit",
                                     "contact33", "double33", "k3_dim7", "p4", "p4_nonzero", "pair42",
                                     "contact42", "valid6", "rep6", "orbitsum6", "contact6_rep", "contact6_pair",
                                     "test6", "retest6", "self_a", "self_b", "self_c"};

/* An emitted line is: eq <type> <28 coefficients> then per supporting place
   "pt <degree> <multiplicity> <digits of x0> <digits of y0>". */
static void emit_eq(int type, const Ech *e) {
    uint8_t ker[NM][NM];
    need(ech_kernel(e, ker) == 1, "contact kernel is not a line");
    printf("eq %d", type);
    for (int j = 0; j < NM; ++j) printf(" %d", ker[0][j]);
}
static void emit_pt(El x, El y, int mult) {
    uint8_t buf[6];
    int d = edeg();
    printf(" pt %d %d", d, mult);
    edigits(x, buf);
    for (int h = 0; h < d; ++h) printf(" %d", buf[h]);
    edigits(y, buf);
    for (int h = 0; h < d; ++h) printf(" %d", buf[h]);
}
static void emit_place(const Places *pl, int i, int mult) {
    use_field(pl->f, 0);
    emit_pt(el(pl->x[i], -1), el(pl->y[i], -1), mult);
}

/* ---------- stratum 2+2+2 ---------- */
static uint8_t (*ROW2)[42][NM]; /* 21 jets of every quadratic place: prefixes give multiplicity 1,2,3 */
static void cache2(void) {
    Places *pl = &PL[2];
    ROW2 = malloc(sizeof(uint8_t[42][NM]) * (size_t)pl->n);
    need(ROW2 != NULL, "allocation");
    for (int i = 0; i < pl->n; ++i) need(place_rows(pl, i, 3, ROW2[i]) == 42, "cache length");
}
static void add_rows(Ech *e, uint8_t (*rows)[NM], int n) {
    for (int k = 0; k < n; ++k) ech_add(e, rows[k]);
}
/* direct = 1 disables the sub-divisor filter and restricts to q <= s */
static void stratum222(int direct, int first_rep, int last_rep) {
    Places *pl = &PL[2];
    for (int r = first_rep; r < last_rep; ++r) {
        int p = pl->rep[r];
        long long found = 0;
        for (int q = 0; q < pl->n; ++q) {
            Ech e;
            ech_init(&e);
            if (q == p) add_rows(&e, ROW2[p], 28);
            else {
                add_rows(&e, ROW2[p], 14);
                add_rows(&e, ROW2[q], 14);
            }
            ++counter[C_PAIR22];
            if (e.rank == NM && !direct) continue;
            if (e.rank < NM) ++counter[C_PAIR22_NONZERO];
            for (int s = direct ? q : 0; s < pl->n; ++s) {
                Ech e2;
                int mp = 1 + (q == p) + (s == p), mq = q == p ? 0 : 1 + (s == q), ms = (s == p || s == q) ? 0 : 1;
                if (ms) {
                    e2 = e;
                    add_rows(&e2, ROW2[s], 14);
                } else {
                    ech_init(&e2);
                    add_rows(&e2, ROW2[p], 14 * mp);
                    if (mq) add_rows(&e2, ROW2[q], 14 * mq);
                }
                need(mp + mq + ms == 3, "multiset degree");
                ++counter[C_TRIPLE222];
                if (e2.rank == NM) continue;
                ++counter[C_CONTACT222];
                ++found;
                emit_eq(0, &e2);
                emit_place(pl, p, mp);
                if (mq) emit_place(pl, q, mq);
                if (ms) emit_place(pl, s, ms);
                putchar('\n');
            }
        }
        printf("rep222 %d %lld\n", r, found);
    }
}
/* the cached prefixes agree with jets recomputed at the exact order */
static void selftest_cache2(void) {
    Places *pl = &PL[2];
    static uint8_t rows[42][NM];
    for (int i = 0; i < pl->n; ++i)
        for (int m = 1; m <= 2; ++m) {
            int nr = place_rows(pl, i, m, rows);
            need(nr == 14 * m && !memcmp(rows, ROW2[i], sizeof(uint8_t[NM]) * (size_t)nr), "jet prefix");
            ++counter[C_SELF_A];
        }
}

/* ---------- stratum 4+2 ---------- */
static void stratum42(void) {
    Places *p4 = &PL[4], *p2 = &PL[2];
    static uint8_t rows[42][NM];
    for (int r = 0; r < p4->norb; ++r) {
        int p = p4->rep[r];
        Ech e;
        ech_init(&e);
        int nr = place_rows(p4, p, 1, rows);
        need(nr == 28, "quartic place length");
        add_rows(&e, rows, nr);
        ++counter[C_P4];
        if (e.rank == NM) continue;
        ++counter[C_P4_NONZERO];
        for (int q = 0; q < p2->n; ++q) {
            Ech e2 = e;
            add_rows(&e2, ROW2[q], 14);
            ++counter[C_PAIR42];
            if (e2.rank == NM) continue;
            ++counter[C_CONTACT42];
            emit_eq(2, &e2);
            emit_place(p4, p, 1);
            emit_place(p2, q, 1);
            putchar('\n');
        }
    }
}

/* ---------- stratum 3+3 ---------- */
static void stratum33(int shard, int nshards, int direct) {
    Places *pl = &PL[3];
    static uint8_t rows[42][NM];
    int n = pl->n;
    uint8_t (*ker)[7][NM] = malloc(sizeof(uint8_t[7][NM]) * (size_t)n);
    need(ker != NULL, "allocation");
    for (int i = 0; i < n; ++i) {
        Ech e;
        ech_init(&e);
        add_rows(&e, rows, place_rows(pl, i, 1, rows));
        uint8_t tmp[NM][NM];
        need(ech_kernel(&e, tmp) == 7, "kernel dimension of a cubic place");
        memcpy(ker[i], tmp, sizeof(uint8_t[7][NM]));
        if (shard == 0) ++counter[C_K3_DIM7];
    }
    for (int r = shard; r < pl->norb; r += nshards) {
        int p = pl->rep[r];
        Ech e;
        ech_init(&e);
        add_rows(&e, rows, place_rows(pl, p, 1, rows));
        need(e.rank == 21, "rank of a cubic place");
        int free_[NM], nf = 0, ispc[NM] = {0};
        for (int k = 0; k < e.rank; ++k) ispc[e.pc[k]] = 1;
        for (int j = 0; j < NM; ++j)
            if (!ispc[j]) free_[nf++] = j;
        /* the divisor 2P */
        {
            Ech e2;
            ech_init(&e2);
            int n2 = place_rows(pl, p, 2, rows);
            need(n2 == 42, "double cubic length");
            add_rows(&e2, rows, n2);
            ++counter[C_DOUBLE33];
            if (e2.rank < NM) {
                ++counter[C_CONTACT33];
                emit_eq(1, &e2);
                emit_place(pl, p, 2);
                putchar('\n');
            }
        }
        for (int q = 0; q < n; ++q) {
            if (q == p) continue;
            ++counter[C_PAIR33];
            /* K(P) meets K(Q) exactly when the 21 conditions of P, restricted to
               K(Q), have rank below seven.  Conditions are consumed one at a time. */
            int m[7][7], piv[7], rank = 0;
            for (int k = 0; k < e.rank && rank < 7; ++k) {
                int v[7];
                for (int c = 0; c < 7; ++c) {
                    int s = ker[q][c][e.pc[k]];
                    for (int j = 0; j < nf; ++j) s += e.row[k][free_[j]] * ker[q][c][free_[j]];
                    v[c] = s % P;
                }
                for (int t = 0; t < rank; ++t) {
                    int f = v[piv[t]];
                    if (f)
                        for (int c = 0; c < 7; ++c) v[c] = (v[c] + (P - f) * m[t][c]) % P;
                }
                int lead = -1;
                for (int c = 0; c < 7 && lead < 0; ++c)
                    if (v[c]) lead = c;
                if (lead < 0) continue;
                int s = inv29[v[lead]];
                for (int c = 0; c < 7; ++c) m[rank][c] = v[c] * s % P;
                piv[rank++] = lead;
            }
            int hit = rank < 7;
            if (direct) {
                Ech e2 = e;
                add_rows(&e2, rows, place_rows(pl, q, 1, rows));
                need((e2.rank < NM) == hit, "kernel intersection and direct test disagree");
                ++counter[C_SELF_B];
            }
            if (!hit) continue;
            ++counter[C_PAIR33_HIT];
            Ech e2 = e;
            add_rows(&e2, rows, place_rows(pl, q, 1, rows));
            need(e2.rank < NM, "kernel intersection and direct test disagree");
            ++counter[C_CONTACT33];
            emit_eq(1, &e2);
            emit_place(pl, p, 1);
            emit_place(pl, q, 1);
            putchar('\n');
        }
    }
}

/* ---------- single places of degree six ---------- */
static int valid_pair(int i, int j, El *lam) {
    const Fld *f = &F3;
    int u = 7 * i, v = 7 * j;
    if (f->ex[u] < P && f->ex[v] < P) return 0; /* lambda of degree two */
    int a = fmul(f, fadd(f, fadd(f, 0, u), fneg(f, v)), fsmall(f, 15)); /* (1+U-V)/2 */
    int disc = fadd(f, fmul(f, a, a), fneg(f, u));
    if (disc < 0 || !(disc & 1)) return 0; /* need a nonsquare: odd logarithm */
    if (lam) *lam = el(a, (disc - 1) / 2);  /* (b s)^2 = b^2 g = disc */
    return 1;
}
static long long ROOT7; /* 7 * ROOT7 = 1 modulo (29^6-1)/7 */
static void point6(El lam, El *x, El *y) {
    use_field(&F3, 1);
    El one = el(0, -1), mu = eadd(one, esmall(lam, -1));
    *x = epow(lam, ROOT7);
    *y = epow(mu, ROOT7);
    need(eeq(epow(*x, 7), lam) && eeq(epow(*y, 7), mu), "seventh roots in the sextic field");
}
/* mode 0: five jets first, all seven only when those 30 conditions are dependent;
   mode 1: always the full 42 conditions through the echelon routine */
static int test6(El lam, Ech *e, int mode, El *xo, El *yo) {
    static uint8_t rows[42][NM];
    El x, y;
    point6(lam, &x, &y);
    if (xo) *xo = x, *yo = y;
    ++counter[C_TEST6];
    if (!mode) {
        jets(x, y, 5, rows);
        if (full_rank(rows, 30)) return 0;
        ++counter[C_RETEST6];
    }
    jets(x, y, 7, rows);
    ech_init(e);
    add_rows(e, rows, 42);
    return e->rank < NM;
}
static void stratum6(int shard, int nshards, int self) {
    enum { N = 3484 };
    uint8_t *seen = calloc((size_t)N * N, 1);
    int stack[64], rep = 0;
    need(seen != NULL, "allocation");
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) {
            if (seen[i * N + j]) continue;
            if (!valid_pair(i, j, NULL)) continue;
            int orbit[64], no = 0, top = 0;
            stack[top++] = i * N + j;
            seen[i * N + j] = 1;
            while (top) {
                int c = stack[--top], a = c / N, b = c % N;
                need(no < 64, "orbit overflow");
                orbit[no++] = c;
                int img[3] = {(29 * a % N) * N + 29 * b % N, b * N + a, ((N - a) % N) * N + (b - a + N) % N};
                for (int g = 0; g < 3; ++g)
                    if (!seen[img[g]]) {
                        need(valid_pair(img[g] / N, img[g] % N, NULL), "symmetry leaves the valid set");
                        seen[img[g]] = 1;
                        need(top < 64, "stack overflow");
                        stack[top++] = img[g];
                    }
            }
            need(18 % no == 0 && no % 3 == 0, "norm-pair orbit size");
            if (shard == 0) {
                ++counter[C_REP6];
                counter[C_ORBITSUM6] += no;
            }
            if (rep++ % nshards != shard) continue;
            El lam, x, y;
            Ech e;
            valid_pair(i, j, &lam);
            if (self) { /* both rank routes on the sampled representatives, every orbit member */
                int first = test6(lam, &e, 0, NULL, NULL);
                for (int k = 0; k < no; ++k) {
                    valid_pair(orbit[k] / N, orbit[k] % N, &lam);
                    need(test6(lam, &e, 1, NULL, NULL) == first, "orbit members or rank routes disagree");
                    ++counter[C_SELF_C];
                }
                continue;
            }
            if (!test6(lam, &e, 0, NULL, NULL)) continue;
            ++counter[C_CONTACT6_REP];
            for (int k = 0; k < no; ++k) {
                valid_pair(orbit[k] / N, orbit[k] % N, &lam);
                need(test6(lam, &e, 1, &x, &y), "symmetric image of a contact place is not contact");
                ++counter[C_CONTACT6_PAIR];
                emit_eq(3, &e);
                emit_pt(x, y, 1);
                putchar('\n');
            }
        }
    if (shard == 0)
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) counter[C_VALID6] += valid_pair(i, j, NULL);
}

/* ---------- raw condition rows of sampled places, for an external recomputation ---------- */
static void dump_rows(El x, El y, int njet) {
    static uint8_t rows[42][NM];
    uint8_t buf[6];
    int d = edeg();
    need(njet * d <= 42, "dump size");
    jets(x, y, njet, rows);
    printf("rows %d %d", d, njet);
    edigits(x, buf);
    for (int h = 0; h < d; ++h) printf(" %d", buf[h]);
    edigits(y, buf);
    for (int h = 0; h < d; ++h) printf(" %d", buf[h]);
    for (int r = 0; r < njet * d; ++r)
        for (int j = 0; j < NM; ++j) printf(" %d", rows[r][j]);
    putchar('\n');
}
static void dump(int offset, int count) {
    static const int mod2[] = {@MOD2@}, mod4[] = {@MOD4@};
    fld_init(&F2, 2, mod2);
    fld_init(&F4, 4, mod4);
    places_init(&PL[2], &F2);
    places_init(&PL[3], &F3);
    places_init(&PL[4], &F4);
    for (int d = 2; d <= 4; ++d) {
        Places *pl = &PL[d];
        use_field(pl->f, 0);
        for (int k = 0; k < count; ++k) {
            int i = (offset + k * (pl->n / count)) % pl->n;
            dump_rows(el(pl->x[i], -1), el(pl->y[i], -1), 42 / d);
        }
    }
    for (int k = 0; k < count; ++k) {
        El lam, x, y;
        int i = (offset + 1 + k * (3484 / count)) % 3484, j = 0;
        while (j < 3484 && !valid_pair(i, j, &lam)) ++j;
        need(j < 3484, "no sextic place in this norm class");
        point6(lam, &x, &y);
        dump_rows(x, y, 7);
    }
}

int main(int argc, char **argv) {
    need(argc == 4, "usage: mode shard nshards");
    int shard = atoi(argv[2]), nshards = atoi(argv[3]);
    need(nshards >= 1 && shard >= 0 && shard < nshards, "shard");
    for (int i = 1; i < P; ++i)
        for (int j = 1; j < P; ++j)
            if (i * j % P == 1) inv29[i] = j;
    static const int b7[8] = {1, 7, 21, 35, 35, 21, 7, 1};
    for (int k = 0; k < 8; ++k) bin7[k] = b7[k] % P;
    int col = 0;
    for (int j = 0; j <= 6; ++j)
        for (int i = 0; i + j <= 6; ++i) COL[i][j] = col++;
    {
        const long long M = 84974760LL; /* (29^6-1)/7, prime to 7 */
        need(M * 7 == 594823320LL && M % 7 != 0, "sextic field order");
        for (long long k = 1; k < 7; ++k)
            if ((k * M + 1) % 7 == 0) ROOT7 = (k * M + 1) / 7;
        need(ROOT7 > 0 && (7 * ROOT7) % M == 1, "seventh-root exponent");
    }
    const char *st = argv[1];
    static const int mod2[] = {@MOD2@}, mod3[] = {@MOD3@}, mod4[] = {@MOD4@};
    fld_init(&F3, 3, mod3);
    int want2 = !strcmp(st, "222") || !strcmp(st, "42") || !strcmp(st, "self222");
    if (want2) {
        fld_init(&F2, 2, mod2);
        places_init(&PL[2], &F2);
        cache2();
        printf("count places2 %d\ncount orbits2 %d\n", PL[2].n, PL[2].norb);
    }
    if (!strcmp(st, "222")) stratum222(0, 0, PL[2].norb);
    else if (!strcmp(st, "self222")) {
        selftest_cache2();
        stratum222(1, shard, shard + 1);
    } else if (!strcmp(st, "42")) {
        fld_init(&F4, 4, mod4);
        places_init(&PL[4], &F4);
        printf("count places4 %d\ncount orbits4 %d\n", PL[4].n, PL[4].norb);
        stratum42();
    } else if (!strcmp(st, "33") || !strcmp(st, "self33")) {
        places_init(&PL[3], &F3);
        printf("count places3 %d\ncount orbits3 %d\n", PL[3].n, PL[3].norb);
        stratum33(shard, nshards, st[0] == 's');
    } else if (!strcmp(st, "6")) stratum6(shard, nshards, 0);
    else if (!strcmp(st, "self6")) stratum6(shard, nshards, 1);
    else {
        need(!strcmp(st, "dump"), "unknown mode");
        dump(shard, nshards);
    }
    for (int k = 0; k < C_NCOUNT; ++k) printf("count %s %lld\n", counter_name[k], counter[k]);
    return 0;
}
'''


# ------------------------------------------------------------------ finite fields
class Field:
    """F_29[u]/(m) for a monic m of degree d given by its low coefficients."""

    def __init__(self, low):
        self.d = d = len(low)
        self.low = tuple(low)
        self.zero = (0,) * d
        self.one = (1,) + (0,) * (d - 1)
        self.gen = (0, 1) + (0,) * (d - 2)
        cur = [(-c) % P for c in low]
        self.red = []
        for _ in range(d - 1):
            self.red.append(tuple(cur))
            top = cur[-1]
            cur = [0] + cur[:-1]
            cur = [(c - top * m) % P for c, m in zip(cur, low)]
        # Irreducible exactly when Frobenius has order d on the class of u and
        # m has no prime-field root (d is 2, 3, 4 or 6).
        frob = [self.gen]
        for _ in range(d):
            frob.append(self.pow(frob[-1], P))
        require(d in (2, 3, 4, 6) and frob[d] == self.gen and len(set(frob[:d])) == d,
                "field modulus is reducible")
        require(all((pow(r, d, P) + sum(c * pow(r, k, P) for k, c in enumerate(low))) % P
                    for r in range(P)), "field modulus has a prime-field root")

    def add(self, a, b):
        return tuple((x + y) % P for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x - y) % P for x, y in zip(a, b))

    def scal(self, a, k):
        return tuple(x * k % P for x in a)

    def mul(self, a, b):
        d = self.d
        prod = [0] * (2 * d - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    prod[i + j] += ai * bj
        out = prod[:d]
        for k in range(d - 1):
            c = prod[d + k] % P
            if c:
                row = self.red[k]
                for i in range(d):
                    out[i] += c * row[i]
        return tuple(v % P for v in out)

    def pow(self, a, n):
        out = self.one
        while n:
            if n & 1:
                out = self.mul(out, a)
            n >>= 1
            if n:
                a = self.mul(a, a)
        return out

    def inv(self, a):
        require(any(a), "inverse of zero")
        return self.pow(a, P ** self.d - 2)


_FIELDS = {}


def fields():
    if not _FIELDS:
        for d, low in MODULI.items():
            _FIELDS[d] = Field(low)
        _FIELDS[6] = Field(SEXTIC_MODULUS)
    return _FIELDS


PERM6 = (0, 2, 4, 1, 3, 5)  # native tower digit h is the coefficient of u^PERM6[h]


def to_field(d, digits):
    if d != 6:
        return tuple(digits)
    out = [0] * 6
    for h, v in enumerate(digits):
        out[PERM6[h]] = v
    return tuple(out)


def series_mul(K, a, b, n):
    out = []
    for k in range(n):
        acc = K.zero
        for i in range(k + 1):
            if any(a[i]) and any(b[k - i]):
                acc = K.add(acc, K.mul(a[i], b[k - i]))
        out.append(acc)
    return out


def monomial_jets(K, x0, y0, n):
    """Coefficients of t^0..t^(n-1) of (x0+t)^i y(t)^j on the branch of B at (x0,y0).

    The branch is y = y0 (c(t)/c(0))^(1/7) with c = 1-(x0+t)^7, expanded by the
    binomial series; this differs from the differential recursion of the C core.
    """
    require(1 <= n <= 22, "jet order")
    xp = [K.one]
    for _ in range(7):
        xp.append(K.mul(xp[-1], x0))
    c = [K.sub(K.one, xp[7])] + [K.scal(xp[7 - k], -math.comb(7, k)) for k in range(1, 8)]
    require(any(x0) and any(c[0]) and K.pow(y0, 7) == c[0], "point is not on the torus of B")
    inverse = K.inv(c[0])
    u = ([K.zero] + [K.mul(v, inverse) for v in c[1:]] + [K.zero] * n)[:n]
    seventh = pow(7, -1, P)
    coeff = [1]
    for k in range(1, n):
        coeff.append(coeff[-1] * (seventh - (k - 1)) * pow(k, -1, P) % P)
    s = [K.zero] * n
    for k in range(n - 1, -1, -1):
        s = series_mul(K, s, u, n)
        s[0] = K.add(s[0], K.scal(K.one, coeff[k]))
    y = [K.mul(y0, v) for v in s]
    powers = [[K.one] + [K.zero] * (n - 1)]
    for _ in range(7):
        powers.append(series_mul(K, powers[-1], y, n))
    require(powers[7] == (c + [K.zero] * n)[:n], "branch expansion")
    jets = {}
    for j in range(7):
        cur = powers[j]
        for i in range(7 - j):
            if i:
                cur = [K.add(K.mul(x0, cur[k]), cur[k - 1] if k else K.zero) for k in range(n)]
            jets[(i, j)] = cur
    return [jets[m] for m in MON]


def contact_order(K, coeff, x0, y0, n):
    """Order of vanishing of the sextic along the branch, capped at n."""
    jets = monomial_jets(K, x0, y0, n)
    for k in range(n):
        acc = [0] * K.d
        for cf, series in zip(coeff, jets):
            if cf:
                for h, v in enumerate(series[k]):
                    acc[h] += cf * v
        if any(v % P for v in acc):
            return k
    return n


def frobenius_orbit(K, x, y):
    orbit = []
    for _ in range(K.d):
        orbit.append((x, y))
        x, y = K.pow(x, P), K.pow(y, P)
    require((x, y) == orbit[0] and len(set(orbit)) == K.d, "support point has the wrong degree")
    return set(orbit)


def verify_record(typ, coeff, pts):
    """Python proof that div(F|B) = 7E for the recorded divisor E of the given type."""
    F = fields()
    require(sorted((d for d, m, _, _ in pts for _ in range(m)), reverse=True) == TYPE_PARTITION[typ],
            "support partition")
    seen = []
    for d, m, x, y in pts:
        K = F[d]
        x0, y0 = to_field(d, x), to_field(d, y)
        orbit = frobenius_orbit(K, x0, y0)
        require(all(orbit.isdisjoint(o) for o in seen), "repeated place")
        seen.append(orbit)
        require(contact_order(K, coeff, x0, y0, 7 * m + 1) == 7 * m, "contact order")


# ------------------------------------------------------------------ small linear algebra
def normalize(vec):
    lead = next(v for v in vec if v % P)
    inverse = pow(lead, -1, P)
    return tuple(v * inverse % P for v in vec)


def translates(coeff):
    """The 49 images of a sextic under (x,y) -> (zeta^a x, zeta^b y)."""
    return {normalize(tuple(v * ZPOW[(a * i + b * j) % 7] % P for v, (i, j) in zip(coeff, MON)))
            for a in range(7) for b in range(7)}


def echelon(rows, p):
    """Row-reduce a copy modulo p; returns (reduced rows, pivot columns)."""
    rows = [[v % p for v in r] for r in rows]
    pivots = []
    width = len(rows[0]) if rows else 0
    for col in range(width):
        r = len(pivots)
        pick = next((k for k in range(r, len(rows)) if rows[k][col]), None)
        if pick is None:
            continue
        rows[r], rows[pick] = rows[pick], rows[r]
        inverse = pow(rows[r][col], -1, p)
        rows[r] = [v * inverse % p for v in rows[r]]
        base = rows[r]
        for k in range(len(rows)):
            if k != r and rows[k][col]:
                f = rows[k][col]
                rows[k] = [(a - f * b) % p for a, b in zip(rows[k], base)]
        pivots.append(col)
    return rows, pivots


def rank_mod(rows, p):
    return len(echelon(rows, p)[1])


def solve_mod(matrix, target, p):
    """A solution h of matrix h = target modulo p, or None."""
    width = len(matrix[0])
    rows, pivots = echelon([list(r) + [t] for r, t in zip(matrix, target)], p)
    if width in pivots:
        return None
    h = [0] * width
    for r, col in enumerate(pivots):
        h[col] = rows[r][width]
    return h


def det_mod(matrix):
    m = [[v % P for v in r] for r in matrix]
    n, det = len(m), 1
    for col in range(n):
        pick = next((k for k in range(col, n) if m[k][col]), None)
        if pick is None:
            return 0
        if pick != col:
            m[col], m[pick] = m[pick], m[col]
            det = -det
        det = det * m[col][col] % P
        inverse = pow(m[col][col], -1, P)
        for k in range(col + 1, n):
            if m[k][col]:
                f = m[k][col] * inverse % P
                m[k] = [(a - f * b) % P for a, b in zip(m[k], m[col])]
    return det % P


# ------------------------------------------------------------------ stage: custody
def load_lean():
    path, want = CUSTODY["lean"]
    data = (REPO_ROOT / path).read_bytes()
    require(digest(data) == want, "custody mismatch: lean")
    text = data.decode()
    block = text[text.index("def witnesses"):text.index("set_option maxRecDepth")]
    rows, codes = [], []
    for coeffs, listed in re.findall(r"\(\[(\[.*?\])\],\s*\[([0-9, ]+)\]\)", block, re.S):
        parts = [[int(v) for v in r.split(",")] for r in re.findall(r"\[([0-9, ]+)\]", coeffs)]
        require([len(r) for r in parts] == [7, 6, 5, 4, 3, 2, 1], "witness row shape")
        rows.append([v for r in parts for v in r])
        codes.append([int(v) for v in listed.split(",")])
    return text, rows, codes


def check_digest(name, data):
    require(digest(data) == CUSTODY[name][1], f"custody mismatch: {name}")


def stage_custody():
    files = {}
    for name, (path, want) in CUSTODY.items():
        data = (REPO_ROOT / path).read_bytes()
        check_digest(name, data)
        files[path] = want
    text, rows, codes = load_lean()
    require(len(rows) == 10 and all(len(c) == 31 for c in codes), "witness inventory")
    require(digest(canonical(rows)) == LEAN_ROWS_SHA256, "witness row digest")
    imports = re.findall(r"^import (\S+)", text, re.M)
    heartbeats = [int(v) for v in re.findall(r"set_option maxHeartbeats (\d+)", text)]
    depth = [int(v) for v in re.findall(r"set_option maxRecDepth (\d+)", text)]
    theorems = re.findall(r"^theorem (\S+)", text, re.M)
    require(imports == ["Init"] and len(theorems) == 4, "Lean module shape")
    respected = all(0 < h <= HEARTBEAT_CAP for h in heartbeats)
    # Recorded audit finding: both explicit heartbeat options exceed the cap.
    require(heartbeats == [8000000, 8000000] and not respected, "heartbeat finding changed")
    require(not re.search(r"\b(sorry|axiom|unsafe|native_decide)\b", text), "forbidden Lean token")
    archive = (REPO_ROOT / CUSTODY["archive_statement"][0]).read_text()
    require("theorem statement : Statement := sorry" in archive, "archive placeholder")
    report = (REPO_ROOT / CUSTODY["report"][0]).read_text()
    literals = ["237,554,156", "19,728,380", "34,698,615", "83,986,980", "99,140,181", "337,593",
                "exactly **588 effective divisors**", LEAN_ROWS_SHA256]
    require(all(s in report for s in literals), "the report no longer states the audited figures")
    disclosed = "heartbeat" in report.lower()
    require(not disclosed, "heartbeat disclosure changed")
    return {"base": BASE, "files": files,
            "lean": {"imports": imports, "theorems": theorems, "max_heartbeats": heartbeats,
                     "max_rec_depth": depth, "heartbeat_cap": HEARTBEAT_CAP,
                     "heartbeat_cap_respected": respected, "heartbeat_excess_disclosed": disclosed,
                     "witness_rows": len(rows),
                     "witness_codes_per_row": 31, "witness_rows_sha256": LEAN_ROWS_SHA256,
                     "archive_imports": 0}}


# ------------------------------------------------------------------ stage: counts
def cyc_mul(a, b):
    out = [0] * 7
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[(i + j) % 7] += ai * bj
    return out


def cyc_int(a):
    """The rational integer represented in Z[zeta_7], or None."""
    reduced = [v - a[6] for v in a[:6]]
    return None if any(reduced[1:]) else reduced[0]


def jacobi_torus_counts():
    """Torus points of B over F_{29^n}, n <= 6, from the thirty Jacobi sums."""
    index = {pow(2, k, P): k for k in range(28)}
    require(len(index) == 28, "primitive root")
    sums = {}
    for a in range(1, 7):
        for b in range(1, 7):
            if (a + b) % 7:
                v = [0] * 7
                for x in range(2, P):
                    v[(a * index[x] + b * index[(1 - x) % P]) % 7] += 1
                sums[(a, b)] = v
    require(len(sums) == 30, "Jacobi sum inventory")
    for v in sums.values():
        require(cyc_int(cyc_mul(v, [v[(-k) % 7] for k in range(7)])) == P, "Jacobi sum norm")
    torus = {}
    power = {key: [1, 0, 0, 0, 0, 0, 0] for key in sums}
    for n in range(1, 7):
        total = [0] * 7
        for key, v in sums.items():
            power[key] = cyc_mul(power[key], [-c for c in v])
            total = [s + t for s, t in zip(total, power[key])]
        trace = cyc_int(total)
        require(trace is not None, "Frobenius trace is not rational")
        torus[n] = P ** n - 20 - trace
    return torus


def direct_torus_count(n):
    """Torus points over F_{29^n} for n <= 3 by listing the seventh powers."""
    if n == 1:
        powers = {pow(x, 7, P) for x in range(1, P)}
        return 49 * sum(1 for s in powers if (1 - s) % P in powers)
    K = fields()[n]
    h = K.pow(K.gen, 7)
    powers, cur = set(), K.one
    for _ in range((P ** n - 1) // 7):
        powers.add(cur)
        cur = K.mul(cur, h)
    require(cur == K.one and len(powers) == (P ** n - 1) // 7, "seventh-power subgroup")
    return 49 * sum(1 for s in powers if K.sub(K.one, s) in powers)


def projective_points():
    yield (0, 0, 0, 1)
    for a in range(P):
        yield (0, 0, 1, a)
    for a, b in product(range(P), repeat=2):
        yield (0, 1, a, b)
    for a, b, c in product(range(P), repeat=3):
        yield (1, a, b, c)


def point_key(v):
    inverse = pow(next(c for c in v if c), -1, P)
    return tuple(c * inverse % P for c in v)


def fermat_lines():
    eps = [(-z) % P for z in ZPOW]
    lines = []
    for (a, b), (c, d) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for e1 in eps:
            for e2 in eps:
                pts = set()
                for s, t in [(1, t) for t in range(P)] + [(0, 1)]:
                    v = [0] * 4
                    v[a], v[b], v[c], v[d] = e1 * s % P, s, e2 * t % P, t
                    pts.add(point_key(v))
                require(len(pts) == P + 1, "line size")
                lines.append(frozenset(pts))
    return lines


def stage_counts():
    out = {}
    sevenths = sorted({pow(x, 7, P) for x in range(1, P)})
    require(sevenths == [1, 12, 17, 28], "seventh powers")
    torus = jacobi_torus_counts()
    for n in (1, 2, 3):
        require(direct_torus_count(n) == torus[n], "Jacobi count against direct count")
    require(torus[1] == 0, "the torus has prime-field points")
    mobius = {1: 1, 2: -1, 3: -1, 4: 0, 5: -1, 6: 1}
    places = {}
    for n in range(2, 7):
        total = sum(mobius[n // d] * torus[d] for d in range(1, n + 1) if n % d == 0)
        require(total % n == 0, "closed-point count")
        places[n] = total // n
    require(places == PLACES, "closed-point inventory")
    strata = {"2+2+2": math.comb(places[2] + 2, 3), "3+3": math.comb(places[3] + 1, 2),
              "4+2": places[4] * places[2], "6": places[6]}
    require(strata == {"2+2+2": 19728380, "3+3": 34698615, "4+2": 83986980, "6": 99140181}
            and sum(strata.values()) == SEARCH_SPACE == 49 * 4848044, "search space")
    out["torus_points"] = {str(n): torus[n] for n in torus}
    out["places"] = {str(n): places[n] for n in places}
    out["axis_points"] = 21
    out["strata"] = strata
    out["search_space"] = SEARCH_SPACE

    # The surface: all prime-field points lie on the 147 lines; the lines span rank 91.
    lines = fermat_lines()
    require(len(set(lines)) == 147, "line inventory")
    seventh = [pow(x, 7, P) for x in range(P)]
    surface = {v for v in projective_points() if sum(seventh[c] for c in v) % P == 0}
    on_lines = set().union(*lines)
    require(len(surface) == 3129 and on_lines == surface, "surface points and lines")
    through = {}
    for k, line in enumerate(lines):
        for pt in line:
            through.setdefault(pt, []).append(k)
    gram = [[0] * 147 for _ in range(147)]
    for members in through.values():
        for i in members:
            for j in members:
                gram[i][j] = 1
    for i in range(147):
        gram[i][i] = -5
    require(rank_mod(gram, 10007) == 91, "rank of the line lattice")
    hodge = 0
    for alpha in product(range(1, 7), repeat=4):
        if sum(alpha) % 7 == 0 and all(sum((t * a) % 7 for a in alpha) == 14 for t in range(1, 7)):
            hodge += 1
    require(hodge == 90, "character count")
    out["surface"] = {"points": len(surface), "off_lines": len(surface - on_lines), "lines": 147,
                      "line_meets": sorted(Counter(sum(r) + 5 for r in gram).items()),
                      "gram_rank": 91, "picard_number": 1 + hodge}

    # Numerical inputs of the descent chain.
    require([math.comb(7, j) % P for j in range(4)] == [1, 7, 21, 6], "binomials of exponent seven")
    wronskian = {str(e): math.prod(math.comb(7 * e, j) for j in range(4)) % P for e in (5, 6)}
    require(wronskian == {"5": 2, "6": 4}, "binomial products")
    require([e for e in range(1, 7) if 20 * e <= 21 * e - 6] == [6], "Wronskian degree bound")
    m, eps = divmod(6 - 1, 3 - 1)
    castelnuovo = m * (m - 1) // 2 * (3 - 1) + m * eps
    require(castelnuovo == 4, "Castelnuovo bound")
    weil = [P + 1 + math.isqrt(4 * g * g * P) for g in range(5)]
    require(weil == [30, 40, 51, 62, 73], "Weil bounds")
    out["chain"] = {"binomial_products": wronskian, "castelnuovo": castelnuovo,
                    "self_intersections": [2 * pa - 20 for pa in range(castelnuovo + 1)],
                    "weil_bounds": weil, "split_prime": P % 7 == 1}
    return out


# ------------------------------------------------------------------ stage: sieve
SIEVE_JOBS = ([("222", 0, 1), ("42", 0, 1), ("33", 0, 2), ("33", 1, 2)]
              + [("6", s, 4) for s in range(4)] + [("dump", 1, 6)])
SHARED = {"places2", "orbits2", "places3", "orbits3", "places4", "orbits4"}


def build_native(folder):
    code = NATIVE
    for d, low in MODULI.items():
        code = code.replace(f"@MOD{d}@", ", ".join(str(v) for v in low))
    source, binary = folder / "core.c", folder / "core"
    source.write_text(code)
    proc = subprocess.run(["cc", "-O2", "-std=c11", "-o", str(binary), str(source)],
                          capture_output=True, text=True)
    require(proc.returncode == 0, "C compilation failed")
    return binary


def run_native(binary, jobs):
    procs = [subprocess.Popen([str(binary), mode, str(shard), str(n)], stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True) for mode, shard, n in jobs]
    outputs = []
    try:
        for job, proc in zip(jobs, procs):
            out, err = proc.communicate()
            require(proc.returncode == 0, f"native {job[0]} {job[1]}/{job[2]}: {err.strip()[-200:]}")
            outputs.append(out)
    finally:
        for proc in procs:
            if proc.poll() is None:
                proc.kill()
    return outputs


def parse_native(text):
    counts, records, rows, reps = {}, [], [], []
    for line in text.splitlines():
        t = line.split()
        if t[0] == "count":
            counts[t[1]] = int(t[2])
        elif t[0] == "rep222":
            reps.append((int(t[1]), int(t[2]), len(records)))
        elif t[0] == "rows":
            rows.append([int(v) for v in t[1:]])
        else:
            require(t[0] == "eq" and len(t) > 29, "native output")
            typ, coeff, pts, k = int(t[1]), tuple(int(v) for v in t[2:30]), [], 30
            while k < len(t):
                require(t[k] == "pt", "native support")
                d, m = int(t[k + 1]), int(t[k + 2])
                pts.append((d, m, tuple(int(v) for v in t[k + 3:k + 3 + d]),
                            tuple(int(v) for v in t[k + 3 + d:k + 3 + 2 * d])))
                k += 3 + 2 * d
            records.append((typ, coeff, tuple(sorted(pts))))
    return counts, records, rows, reps


def merge_counts(parts):
    merged = {}
    for counts in parts:
        for key, value in counts.items():
            if key in SHARED:
                require(merged.setdefault(key, value) == value, "place inventory differs between shards")
            else:
                merged[key] = merged.get(key, 0) + value
    return {key: value for key, value in merged.items() if value}


def check_dump(rows):
    """Recompute sampled native condition rows with the Python binomial expansion."""
    F = fields()
    checked = Counter()
    for nums in rows:
        d, njet = nums[0], nums[1]
        x, y, body = nums[2:2 + d], nums[2 + d:2 + 2 * d], nums[2 + 2 * d:]
        require(len(body) == njet * d * 28, "dump length")
        jets = monomial_jets(F[d], to_field(d, x), to_field(d, y), njet)
        perm = PERM6 if d == 6 else range(d)
        for k in range(njet):
            for h in range(d):
                start = (k * d + h) * 28
                require(body[start:start + 28] == [series[k][perm[h]] for series in jets],
                        "native condition row differs from the Python expansion")
        checked[d] += 1
    return checked


def collect(jobs, outputs):
    by_mode, records, rows, reps = {}, [], [], []
    for (mode, _, _), text in zip(jobs, outputs):
        counts, recs, dumped, rep = parse_native(text)
        by_mode.setdefault(mode, []).append(counts)
        records += recs
        rows += dumped
        reps += rep
    return {mode: merge_counts(parts) for mode, parts in by_mode.items()}, records, rows, reps


def check_sieve_counts(counts):
    c = Counter(counts["222"])
    require(c["places2"] == PLACES[2] and c["orbits2"] * 49 == PLACES[2]
            and c["pair22"] == c["orbits2"] * PLACES[2]
            and c["triple222"] == c["pair22_nonzero"] * PLACES[2], "2+2+2 coverage")
    c = Counter(counts["42"])
    require(c["places4"] == PLACES[4] and c["orbits4"] * 49 == PLACES[4] and c["p4"] == c["orbits4"]
            and c["places2"] == PLACES[2] and c["pair42"] == c["p4_nonzero"] * PLACES[2], "4+2 coverage")
    c = Counter(counts["33"])
    require(c["places3"] == PLACES[3] and c["orbits3"] * 49 == PLACES[3] and c["k3_dim7"] == PLACES[3]
            and c["double33"] == c["orbits3"] and c["pair33"] == c["orbits3"] * (PLACES[3] - 1)
            and c["contact33"] >= c["pair33_hit"], "3+3 coverage")
    c = Counter(counts["6"])
    require(c["valid6"] == c["orbitsum6"] and 49 * 2 * c["valid6"] == 6 * PLACES[6]
            and c["test6"] == c["rep6"] + c["contact6_pair"] and c["contact6_rep"] >= 1, "sextic-place coverage")


def expand_survivors(records):
    by_type = {t: set() for t in TYPE_PARTITION}
    for typ, coeff, _ in records:
        orbit = translates(coeff)
        require(len(orbit) == 49, "diagonal orbit of a contact sextic")
        by_type[typ] |= orbit
    return by_type


def stage_sieve(folder):
    binary = build_native(folder)
    counts, records, rows, _ = collect(SIEVE_JOBS, run_native(binary, SIEVE_JOBS))
    check_sieve_counts(counts)
    records = sorted(set(records))
    by_type = expand_survivors(records)
    require({t: len(s) for t, s in by_type.items()} == TYPE_COUNT, "survivor counts by partition")
    survivors = sorted((t, list(c)) for t, s in by_type.items() for c in s)
    require(len({tuple(c) for _, c in survivors}) == 588, "a sextic occurs in two strata")
    require(digest(canonical(sorted(c for _, c in survivors))) == SURVIVOR_ROWS_SHA256, "survivor rows")
    sampled = check_dump(rows)
    require(sampled == Counter({2: 6, 3: 6, 4: 6, 6: 6}), "jet sample inventory")
    return {"moduli": {str(d): list(low) for d, low in MODULI.items()},
            "counts": counts, "jet_sample": {str(d): n for d, n in sorted(sampled.items())},
            "records": [[t, list(c), [[d, m, list(x), list(y)] for d, m, x, y in pts]]
                        for t, c, pts in records],
            "by_type": {"+".join(map(str, TYPE_PARTITION[t])): len(by_type[t]) for t in by_type},
            "total": len(survivors), "survivors": survivors,
            "survivors_sha256": digest(canonical(survivors))}


# ------------------------------------------------------------------ stage: survivors
def tri_clean(f):
    return {m: c % P for m, c in f.items() if c % P}


def tri_add(a, b, sign=1):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + sign * c
    return tri_clean(out)


def tri_mul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
            out[m] = out.get(m, 0) + c1 * c2
    return tri_clean(out)


def tri_pow(a, n):
    out = {(0, 0, 0): 1}
    for _ in range(n):
        out = tri_mul(out, a)
    return out


def tri_linear(a, b, c):
    return tri_clean({(1, 0, 0): a, (0, 1, 0): b, (0, 0, 1): c})


def tri_eval(f, pt):
    return sum(c * pow(pt[0], m[0], P) * pow(pt[1], m[1], P) * pow(pt[2], m[2], P) for m, c in f.items()) % P


def tri_divide(f, t):
    """Exact quotient of a form by a linear form, or None."""
    lead = max(t)
    inverse = pow(t[lead], -1, P)
    quotient, rest = {}, dict(f)
    while rest:
        m = max(rest)
        q = (m[0] - lead[0], m[1] - lead[1], m[2] - lead[2])
        if min(q) < 0:
            return None
        c = rest[m] * inverse % P
        quotient[q] = c
        rest = tri_add(rest, tri_mul({q: c}, t), -1)
    return quotient


def planar_family():
    """Residual sextics (G - l^7)/T for the lines l through a flex with tangent T."""
    G = {(7, 0, 0): 1, (0, 7, 0): 1, (0, 0, 7): P - 1}
    flexes = []
    for e in ZPOW:
        flexes.append(((0, e, 1), tri_linear(0, 1, -e), tri_linear(1, 0, 0)))
        flexes.append(((e, 0, 1), tri_linear(1, 0, -e), tri_linear(0, 1, 0)))
        flexes.append(((1, (-e) % P, 0), tri_linear(-e, -1, 0), tri_linear(0, 0, -1)))
    require(len({pt for pt, _, _ in flexes}) == 21, "flex inventory")
    family = set()
    for pt, T, base in flexes:
        require(tri_eval(G, pt) == 0 and tri_eval(T, pt) == 0 and tri_eval(base, pt) == 0, "flex")
        require(tri_divide(tri_add(G, tri_pow(base, 7), -1), T) is not None, "sevenfold tangent")
        kinds = Counter()
        for beta in range(P):
            line = tri_add(base, {m: c * beta for m, c in T.items()})
            others = sum(1 for q, _, _ in flexes if q != pt and tri_eval(line, q) == 0)
            kinds[others] += 1
            if others:
                continue
            seventh = tri_pow(line, 7)
            quotient = tri_divide(tri_add(G, seventh, -1), T)
            require(quotient is not None and tri_add(tri_add(tri_mul(quotient, T), seventh), G, -1) == {},
                    "planar identity F T + l^7 = G")
            vec = normalize(tuple(quotient.get((i, j, 6 - i - j), 0) for i, j in MON))
            require(vec not in family, "planar family repeats")
            family.add(vec)
        require(kinds == Counter({0: 21, 2: 7, 6: 1}), "lines through a flex")
    return family


def symmetric_curves():
    """Characteristic-zero identities for C_a = {p_2 = a p_1^2, p_3 = b p_1^3}."""
    a, b, c, v, w = sp.symbols("a b c v w")
    p = {1: sp.Integer(1), 2: a, 3: b, 4: c}
    e1 = p[1]
    e2 = sp.expand((e1 * p[1] - p[2]) / 2)
    e3 = sp.expand((e2 * p[1] - e1 * p[2] + p[3]) / 3)
    e4 = sp.expand((e3 * p[1] - e2 * p[2] + e1 * p[3] - p[4]) / 4)
    for k in range(5, 8):
        p[k] = sp.expand(e1 * p[k - 1] - e2 * p[k - 2] + e3 * p[k - 3] - e4 * p[k - 4])
    seventh = sp.Poly(p[7], c)
    require(seventh.degree() == 1, "p_7 is not linear in p_4")
    # Newton's identities against direct power sums at integer points.
    rng = random.Random(7)
    for _ in range(12):
        X = [rng.randint(-9, 9) for _ in range(4)]
        s = [sum(x ** k for x in X) for k in range(8)]
        if s[1] == 0:
            continue
        values = {a: sp.Rational(s[2], s[1] ** 2), b: sp.Rational(s[3], s[1] ** 3), c: sp.Rational(s[4], s[1] ** 4)}
        require(p[7].subs(values) * s[1] ** 7 == s[7], "Newton identity")
    require(all(set(sp.factorint(int(sp.Rational(k).q))) <= {2, 3} for k in sp.Poly(p[7], a, b, c).coeffs()),
            "denominators of the Newton formula")
    require(sp.expand(seventh.nth(1) - sp.Rational(7, 24) * (3 * a + 2 * b + 1)) == 0, "coefficient of p_4")
    bsub = -(3 * a + 1) / 2
    cubic = sp.Poly(7 * a ** 3 - 7 * a ** 2 - 7 * a - 1, a)
    require(sp.expand(seventh.nth(0).subs(b, bsub) + cubic.as_expr() / 8) == 0, "constant part of p_7")
    disc = int(sp.discriminant(cubic.as_expr(), a))
    require(cubic.is_irreducible and disc == 3136 == 56 ** 2, "cubic")
    real = (1 + 6 * c + 2 * c ** 2) / sp.Integer(7)
    require(sp.rem(sp.expand(cubic.as_expr().subs(a, real)), c ** 3 + c ** 2 - 2 * c - 1, c) == 0,
            "explicit root in the real cyclotomic field")
    # No point with at most two distinct coordinates lies on C_a, hence C_a is smooth.
    first = 3 + v ** 2 - a * (3 + v) ** 2
    second = sp.expand(2 * (3 + v ** 3) - 2 * bsub * (3 + v) ** 3)
    singular = sp.Poly(sp.resultant(first, second, v), a)
    require(sp.gcd(singular, cubic).degree() == 0, "a point of type (3,1) on C_a")
    special = [sp.Integer(1), sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(-1, 6)]
    require(all(cubic.eval(s) != 0 for s in special), "a degenerate value of a")
    roots = [r for r in range(P) if cubic.eval(r) % P == 0]
    require(roots == [16, 17, 26], "roots modulo 29")
    for r in roots:
        require(int(singular.eval(r)) % P != 0 and r not in [int(s.p) * pow(int(s.q), -1, P) % P for s in special],
                "smoothness modulo 29")
    return roots, {"cubic": [int(k) for k in cubic.all_coeffs()], "discriminant": disc,
                   "p4_coefficient": "7(3a+2b+1)/24", "b": "-(3a+1)/2",
                   "real_cyclotomic_root": "(1+6c+2c^2)/7, c^3+c^2-2c-1=0",
                   "type_31_resultant": [int(k) for k in singular.all_coeffs()],
                   "excluded_values": [str(s) for s in special]}


def curve_data(a):
    """The projected plane sextic of C_a and the prime-field points of C_a."""
    b = -(3 * a + 1) * pow(2, -1, P) % P
    require((1 - a) % P and (1 - b) % P, "leading coefficients")

    def resultant(x0, y0):
        s, t, u = (1 - x0 - y0) % P, (1 + x0 * x0 + y0 * y0) % P, (1 - x0 ** 3 - y0 ** 3) % P
        q = [(1 - a) % P, -2 * a * s % P, (t - a * s * s) % P]
        k = [(1 - b) % P, -3 * b * s % P, -3 * b * s * s % P, (u - b * s ** 3) % P]
        return det_mod([q + [0, 0], [0] + q + [0], [0, 0] + q, k + [0], [0] + k])

    grid = [(i, j) for i, j in MON]
    system = [[pow(x0, i, P) * pow(y0, j, P) % P for i, j in MON] for x0, y0 in grid]
    coeff = solve_mod(system, [resultant(x0, y0) for x0, y0 in grid], P)
    require(coeff is not None and rank_mod(system, P) == 28 and any(coeff), "interpolation")
    for x0, y0 in product(range(P), repeat=2):
        value = sum(cf * pow(x0, i, P) * pow(y0, j, P) for cf, (i, j) in zip(coeff, MON)) % P
        require(value == resultant(x0, y0), "projected sextic")
    points = 0
    for X in projective_points():
        p1 = sum(X) % P
        if (sum(x * x for x in X) - a * p1 * p1) % P or (sum(x ** 3 for x in X) - b * p1 ** 3) % P:
            continue
        g1 = [(x - a * p1) % P for x in X]
        g2 = [(x * x - b * p1 * p1) % P for x in X]
        require(sum(pow(x, 7, P) for x in X) % P == 0, "a point of C_a off the septic")
        require(any((g1[i] * g2[j] - g1[j] * g2[i]) % P for i in range(4) for j in range(i)),
                "a singular point of C_a")
        points += 1
    return b, tuple(coeff), points


def pack(values):
    return int.from_bytes(struct.pack(f"<{len(values)}H", *values), "little")


def unpack(value, n):
    return struct.unpack(f"<{n}H", value.to_bytes(2 * n, "little"))


def point_tables():
    pts = [(x, y) for x in range(P) for y in range(P)]  # index = 29 x + y
    mono = [pack([pow(x, i, P) * pow(y, j, P) % P for x, y in pts]) for i, j in MON]
    dx = [pack([i * pow(x, i - 1, P) * pow(y, j, P) % P if i else 0 for x, y in pts]) for i, j in MON]
    dy = [pack([j * pow(x, i, P) * pow(y, j - 1, P) % P if j else 0 for x, y in pts]) for i, j in MON]
    branch = [(pow(x, 7, P) + pow(y, 7, P) - 1) % P for x, y in pts]
    return mono, dx, dy, branch


def affine_points(coeff, tables):
    """Indices of the affine zeros and of the smooth affine zeros."""
    mono, dx, dy, _ = tables
    value = unpack(sum(c * m for c, m in zip(coeff, mono)), P * P)
    zeros = [k for k, v in enumerate(value) if v % P == 0]
    fx = unpack(sum(c * m for c, m in zip(coeff, dx)), P * P)
    fy = unpack(sum(c * m for c, m in zip(coeff, dy)), P * P)
    return zeros, [k for k in zeros if fx[k] % P or fy[k] % P]


def naive_points(coeff):
    zeros, smooth = [], []
    for x, y in product(range(P), repeat=2):
        f = sum(c * pow(x, i, P) * pow(y, j, P) for c, (i, j) in zip(coeff, MON)) % P
        if f:
            continue
        fx = sum(c * i * pow(x, i - 1, P) * pow(y, j, P) for c, (i, j) in zip(coeff, MON) if i) % P
        fy = sum(c * j * pow(x, i, P) * pow(y, j - 1, P) for c, (i, j) in zip(coeff, MON) if j) % P
        zeros.append(P * x + y)
        if fx or fy:
            smooth.append(P * x + y)
    return zeros, smooth


def infinite_points(coeff):
    """Smooth prime-field points on the line at infinity."""
    top = [(c, i, j) for c, (i, j) in zip(coeff, MON) if i + j == 6]
    sub = [(c, i, j) for c, (i, j) in zip(coeff, MON) if i + j == 5]
    smooth = 0
    for x, y in [(1, m) for m in range(P)] + [(0, 1)]:
        if sum(c * pow(x, i, P) * pow(y, j, P) for c, i, j in top) % P:
            continue
        fx = sum(c * i * pow(x, i - 1, P) * pow(y, j, P) for c, i, j in top if i) % P
        fy = sum(c * j * pow(x, i, P) * pow(y, j - 1, P) for c, i, j in top if j) % P
        fz = sum(c * pow(x, i, P) * pow(y, j, P) for c, i, j in sub) % P
        smooth += bool(fx or fy or fz)
    return smooth


def irreducible_restriction(coeff):
    """A line y = m x + c on which the sextic restricts to an irreducible sextic polynomial.

    Such a line proves irreducibility over F_29; a smooth prime-field point then
    forces geometric irreducibility, since conjugate components would all pass through it.
    """
    for m, c in product(range(P), repeat=2):
        f = [0] * 7
        for cf, (i, j) in zip(coeff, MON):
            for k in range(j + 1):
                f[i + k] += cf * math.comb(j, k) * pow(m, k, P) * pow(c, j - k, P)
        if f[6] % P == 0:
            continue
        inverse = pow(f[6], -1, P)
        try:
            Field([v * inverse % P for v in f[:6]])
        except ValueError:
            continue
        return [m, c]
    return None


def swap_xy(coeff):
    return normalize(tuple(coeff[COLUMN[(j, i)]] for i, j in MON))


def swap_xz(coeff):
    """The automorphism (x:y:z) -> (-z:y:-x) of x^7 + y^7 = z^7."""
    out = [0] * 28
    for v, (i, j) in zip(coeff, MON):
        out[COLUMN[(6 - i - j, j)]] = v * (-1) ** j % P
    return normalize(tuple(out))


def stage_survivors(sieve):
    survivors = {tuple(c): t for t, c in sieve["survivors"]}
    require(len(survivors) == 588 and digest(canonical(sieve["survivors"])) == sieve["survivors_sha256"],
            "survivor list")
    names = {t: "+".join(map(str, part)) for t, part in TYPE_PARTITION.items()}

    # 1. Every native contact is re-proved: div(F|B) = 7E with E of the stated type.
    for typ, coeff, pts in sieve["records"]:
        verify_record(typ, coeff, [(d, m, tuple(x), tuple(y)) for d, m, x, y in pts])
        require(survivors[normalize(tuple(coeff))] == typ, "record outside the survivor list")
    orbit_reps, seen = set(), set()
    for coeff in sorted(survivors):
        if coeff not in seen:
            orbit = translates(coeff)
            require(orbit <= set(survivors), "survivors are not closed under the diagonal group")
            seen |= orbit
            orbit_reps.add(min(orbit))
    require(len(orbit_reps) == 12 and {min(translates(tuple(c))) for _, c, _ in sieve["records"]} == orbit_reps,
            "every diagonal orbit of survivors has a re-proved member")

    # Each diagonal orbit has a member that is irreducible on a prime-field line.
    lines = [irreducible_restriction(c) for c in sorted(orbit_reps)]
    require(all(lines), "a survivor without an irreducible line restriction")

    # The search never used the six coordinate permutations on the mixed strata.
    require(all(swap_xy(c) in survivors and swap_xz(c) in survivors for c in survivors),
            "survivors are not closed under the coordinate permutations")

    # 2. Closed forms: 441 residual sextics of planes through a line and 147 projections
    #    of the smooth genus-four curves C_a.
    planar = planar_family()
    roots, char0 = symmetric_curves()
    nonplanar, curves = {}, []
    for a in roots:
        b, coeff, points = curve_data(a)
        orbit = translates(coeff)
        require(len(orbit) == 49 and not (orbit & set(nonplanar)), "projected orbit")
        nonplanar.update({vec: a for vec in orbit})
        curves.append({"a": a, "b": b, "points": points, "sextic": list(normalize(coeff))})
    require(len(planar) == 441 and len(nonplanar) == 147 and not (planar & set(nonplanar)), "family sizes")
    require(planar | set(nonplanar) == set(survivors), "closed forms differ from the sieve output")
    for curve in curves:
        curve["partition"] = names[survivors[tuple(curve.pop("sextic"))]]
    cross = {"planar": Counter(names[survivors[c]] for c in planar),
             "nonplanar": Counter(names[survivors[c]] for c in nonplanar)}
    require(cross["planar"] == Counter({"3+3": 147, "4+2": 147, "6": 147})
            and cross["nonplanar"] == Counter({"2+2+2": 98, "3+3": 49}), "partition of the families")

    # 3. Smooth prime-field points of every survivor.
    tables = point_tables()
    affine, infinite, singular, least = Counter(), Counter(), 0, {}
    for coeff in sorted(survivors):
        zeros, smooth = affine_points(coeff, tables)
        require(all(tables[3][k] in (1, 12, 17, 28) for k in zeros), "a zero below a non-split fibre")
        kind = "planar" if coeff in planar else "nonplanar"
        affine[(kind, len(smooth))] += 1
        infinite[(kind, infinite_points(coeff))] += 1
        singular += len(zeros) - len(smooth)
        least[kind] = min(least.get(kind, 999), len(smooth))
    require(min(least.values()) == 54 and singular == 0, "smooth point counts")
    weil = [P + 1 + math.isqrt(4 * g * g * P) for g in range(11)]
    genus = {kind: next(g for g in range(11) if weil[g] >= n) for kind, n in least.items()}
    require(genus == {"nonplanar": 3, "planar": 6}, "Weil comparison")

    # 4. The ten kernel-checked rows are survivors and their codes are smooth points.
    _, rows, codes = load_lean()
    lean = []
    for row, listed in zip(rows, codes):
        vec = normalize(tuple(row))
        require(vec in survivors, "Lean row outside the survivor list")
        zeros, smooth = naive_points(row)
        require(listed == smooth[:31] and (zeros, smooth) == affine_points(row, tables),
                "Lean witness codes")
        lean.append([names[survivors[vec]], "planar" if vec in planar else "nonplanar", len(smooth)])
    # Under the diagonal group and the coordinate permutations, which preserve the number of
    # smooth prime-field points, the ten rows represent every survivor.
    covered, frontier = set(), [normalize(tuple(r)) for r in rows]
    while frontier:
        vec = frontier.pop()
        if vec not in covered:
            covered |= translates(vec)
            frontier += [swap_xy(vec), swap_xz(vec)]
    require(covered == set(survivors) and len(lean) == 10, "the Lean rows do not represent every survivor")
    return {"records_reproved": len(sieve["records"]), "diagonal_orbits": len(orbit_reps),
            "closed_under_coordinate_permutations": True, "irreducible_lines": lines,
            "curves_on_the_surface": {"planar": 7 * len(planar), "nonplanar": 7 * len(nonplanar)},
            "planar": {"count": len(planar), "flexes": 21, "lines_per_flex": 21,
                       "by_partition": dict(sorted(cross["planar"].items()))},
            "nonplanar": {"count": len(nonplanar), "curves": curves,
                          "by_partition": dict(sorted(cross["nonplanar"].items()))},
            "characteristic_zero": char0,
            "smooth_affine": sorted([k, n, v] for (k, n), v in affine.items()),
            "smooth_infinite": sorted([k, n, v] for (k, n), v in infinite.items()),
            "singular_affine_zeros": singular, "least_smooth": dict(sorted(least.items())),
            "weil_genus_lower_bound": dict(sorted(genus.items())), "nonplanar_genus": 4,
            "lean_rows": lean, "lean_rows_represent": len(covered)}


# ------------------------------------------------------------------ stage: lifting
def pol_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def pol_add(a, b):
    n = max(len(a), len(b))
    return [(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(n)]


def pol_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def compose(form, f):
    """Substitute four polynomials in t into a form {exponents: coefficient}."""
    total = [0]
    for expo, c in form.items():
        term = [c]
        for fi, e in zip(f, expo):
            for _ in range(e):
                term = pol_mul(term, fi)
        total = pol_add(total, term)
    return pol_trim(total)


def partial(form, k):
    out = {}
    for expo, c in form.items():
        if expo[k]:
            e = list(expo)
            e[k] -= 1
            out[tuple(e)] = out.get(tuple(e), 0) + c * expo[k]
    return out


def coefficient_jacobian(grad, degree, height):
    """Matrix of h -> sum grad_i h_i on coefficient vectors of four forms of the given degree."""
    matrix = [[0] * (4 * (degree + 1)) for _ in range(height)]
    for i, g in enumerate(grad):
        for k in range(degree + 1):
            for e, c in enumerate(g):
                if c:
                    matrix[e + k][i * (degree + 1) + k] = c
    return matrix


def reparametrizations(f, degree):
    """Scaling and the three infinitesimal source motions, as coefficient vectors."""
    def vector(h):
        return [(hi[k] if k < len(hi) else 0) for hi in h for k in range(degree + 1)]

    def derivative(a):
        return [k * a[k] for k in range(1, len(a))] or [0]

    out = [vector(f), vector([derivative(a) for a in f]),
           vector([[0] + derivative(a) for a in f]),
           vector([pol_trim(pol_add([0, 0] + derivative(a), [0] + [-degree * c for c in a])) or [0] for a in f])]
    return out


def stage_lifting():
    septic = {(6, 0, 1, 0): 1, (2, 5, 0, 0): -1, (1, 0, 0, 6): 1, (0, 1, 1, 5): -1}
    f = [[1], [0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1]]
    require(compose(septic, f) == [], "the comparison sextic is off the comparison septic")
    grad = [compose(partial(septic, k), f) for k in range(4)]
    t = lambda *terms: pol_trim([dict(terms).get(k, 0) for k in range(37)])
    require(grad == [t((5, 4), (36, 1)), t((4, -5), (35, -1)), t((0, 1), (31, -1)), t((30, 1))],
            "gradient along the comparison sextic")
    matrix = coefficient_jacobian(grad, 6, 43)
    kernel = reparametrizations(f, 6)
    require(all(not any(sum(r * h for r, h in zip(row, vec)) for row in matrix) for vec in kernel),
            "a reparametrization leaves the kernel")
    line = [[1], [-1], [0, 1], [0, -1]]
    fermat = {tuple(7 if k == i else 0 for k in range(4)): 1 for i in range(4)}
    require(compose(fermat, line) == [], "the control line is off the Fermat septic")
    line_matrix = coefficient_jacobian([compose(partial(fermat, k), line) for k in range(4)], 1, 8)
    line_kernel = reparametrizations(line, 1)
    require(all(not any(sum(r * h for r, h in zip(row, vec)) for row in line_matrix) for vec in line_kernel),
            "a reparametrization leaves the line kernel")
    out = {"formula": {"degree_6": [4 * 6, 4, 3 * 6 + 1], "degree_1": [4, 4, 4]},
           "zero_rows": [r for r, row in enumerate(matrix) if not any(row)]}
    for p in (29, 71):
        # the gradient has no zero on the curve: its last entry is t^30, the third is 1 at t = 0,
        # and at infinity the first entry has the top coefficient
        require(grad[3] == [0] * 30 + [1] and grad[2][0] % p and len(grad[0]) == 37 and grad[0][36] % p,
                "the comparison septic is singular on the curve")
        rank = rank_mod(matrix, p)
        require(rank == 24 and rank_mod(kernel, p) == 4 and 28 - rank == 4 and 43 - rank == 19, "sextic ranks")
        solvable = [n for n in range(43) if solve_mod(matrix, [int(k == n) for k in range(43)], p) is not None]
        require(15 not in solvable and rank_mod([row + [int(r == 15)] for r, row in enumerate(matrix)], p) == 25,
                "obstructed direction")
        # deform the surface by p X^e: a lift modulo p^2 exists exactly for soluble residuals
        lifted = 0
        for expo in ((7, 0, 0, 0), (4, 0, 3, 0), (0, 0, 0, 7), (5, 1, 1, 0)):
            residual = compose({expo: 1}, f)
            residual = [(residual[k] if k < len(residual) else 0) for k in range(43)]
            h = solve_mod(matrix, [-r for r in residual], p)
            n = residual.index(1)
            require((h is not None) == (n in solvable), "augmented rank criterion")
            if h is None:
                continue
            moved = dict(septic)
            moved[expo] = moved.get(expo, 0) + p
            shifted = [pol_add(fi, [p * c for c in h[7 * i:7 * i + 7]]) for i, fi in enumerate(f)]
            require(all(c % (p * p) == 0 for c in compose(moved, shifted))
                    and any(c % (p * p) for c in compose(moved, f)), "lift modulo p^2")
            lifted += 1
        line_rank = rank_mod(line_matrix, p)
        require(line_rank == 4 and rank_mod(line_kernel, p) == 4, "line ranks")
        out[str(p)] = {"rank": rank, "kernel": 28 - rank, "cokernel": 43 - rank, "soluble_monomials": solvable,
                       "lifted_deformations": lifted, "line": [line_rank, 8 - line_rank, 8 - line_rank]}
    return out


# ------------------------------------------------------------------ driver
def run_stage(stage, results, folder):
    if stage == "custody":
        return stage_custody()
    if stage == "counts":
        return stage_counts()
    if stage == "sieve":
        return stage_sieve(folder)
    if stage == "survivors":
        return stage_survivors(results["sieve"])
    return stage_lifting()


def provenance():
    return {"script": digest(Path(__file__).read_bytes()), "base": BASE,
            "sympy": sp.__version__, "ground": str(GROUND_TYPES)}


def load_checkpoint(path):
    require(path is not None and path.is_file(), "missing checkpoint")
    saved = json.loads(path.read_text())
    require(saved["token"] == provenance() and saved["sha256"] == digest(canonical(saved["results"])),
            "checkpoint provenance or digest mismatch")
    results = saved["results"]
    require(set(results) <= set(STAGES), "unknown cached stage")
    for name, result in results.items():
        require(digest(canonical(result)) == EXPECTED[name], "cached result mismatch")
    return results


def save_checkpoint(path, results):
    payload = {"token": provenance(), "results": results, "sha256": digest(canonical(results))}
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        out.write(canonical(payload))
        out.flush()
        os.fsync(out.fileno())
    os.replace(out.name, path)


def run(stage="all", checkpoint=None, resume=False, report=print):
    results = {}
    if resume:
        results = load_checkpoint(checkpoint)
    elif checkpoint is not None:
        require(not checkpoint.exists(), "checkpoint exists; pass --resume")
    wanted = STAGES if stage == "all" else NEEDS.get(stage, ()) + (stage,)
    with tempfile.TemporaryDirectory() as dirname:
        for name in wanted:
            if name in results:
                report(f"{name} reused")
                continue
            start = time.perf_counter()
            result = json.loads(canonical(run_stage(name, results, Path(dirname))))
            fingerprint = digest(canonical(result))
            require(fingerprint == EXPECTED[name], f"{name} result mismatch")
            results[name] = result
            report(f"{name} {time.perf_counter() - start:.3f}s {fingerprint}")
            if checkpoint is not None:
                save_checkpoint(checkpoint, results)
    return results


def rejects(action):
    try:
        action()
    except ValueError:
        return True
    return False


def selftest():
    passed = []

    def control(name, test):
        require(test, f"selftest failed: {name}")
        passed.append(name)

    with tempfile.TemporaryDirectory() as dirname:
        folder = Path(dirname)
        binary = build_native(folder)
        # native cross-routes: direct 2+2+2 search without the sub-divisor filter, direct
        # 3+3 tests against the kernel shortcut, both rank routes on sampled sextic places,
        # a larger jet sample, and a different sharding of the two long strata
        jobs = ([("self222", r, 10) for r in range(10)] + [("self33", 0, 17), ("self6", 5, 337), ("dump", 2, 12)]
                + [("222", 0, 1), ("33", 0, 1)] + [("33", s, 3) for s in range(3)]
                + [("6", s, 4) for s in range(4)] + [("6", s, 3) for s in range(3)] + [("42", 0, 1)])
        outputs = run_native(binary, jobs)
        parsed = [parse_native(text) for text in outputs]
        fast_counts, fast_records, _, fast_reps = parsed[13]
        bounds = [0] + [end for _, _, end in fast_reps]
        for r in range(10):
            counts, records, _, _ = parsed[r]
            mine = {(c, pts) for _, c, pts in fast_records[bounds[r]:bounds[r + 1]]}
            control(f"direct 2+2+2 search, orbit {r}",
                    counts["self_a"] == 980 and counts["triple222"] == 490 * 491 // 2
                    and {(c, pts) for _, c, pts in records} == mine)
        control("direct 3+3 tests agree with the kernel shortcut", parsed[10][0]["self_b"] == 10 * 8329)
        control("both rank routes agree on sampled sextic places", parsed[11][0]["self_c"] > 10000)
        control("native condition rows against the Python expansion",
                check_dump(parsed[12][2]) == Counter({2: 12, 3: 12, 4: 12, 6: 12}))
        one = merge_counts([parsed[14][0]])
        three = merge_counts([p[0] for p in parsed[15:18]])
        control("3+3 stratum is independent of sharding",
                one == three and sorted(parsed[14][1]) == sorted(r for p in parsed[15:18] for r in p[1]))
        four = merge_counts([p[0] for p in parsed[18:22]])
        other = merge_counts([p[0] for p in parsed[22:25]])
        control("sextic-place stratum is independent of sharding",
                four == other and sorted(r for p in parsed[18:22] for r in p[1])
                == sorted(r for p in parsed[22:25] for r in p[1]))
        records = sorted(set(fast_records) | {r for p in parsed[14:22] + parsed[25:] for r in p[1]})

        # Python negative controls on the contact proof
        typ, coeff, pts = next(r for r in records if r[0] == 0)
        verify_record(typ, coeff, pts)
        bad = list(coeff)
        bad[5] = (bad[5] + 1) % P
        control("a perturbed coefficient loses the contact", rejects(lambda: verify_record(typ, tuple(bad), pts)))
        d, m, x, y = pts[0]
        control("the contact order is exactly seven",
                rejects(lambda: verify_record(typ, coeff, ((d, m + 1, x, y),) + pts[2:])))
        control("a support of the wrong partition is rejected", rejects(lambda: verify_record(1, coeff, pts)))
        K = fields()[2]
        control("an off-curve point is rejected",
                rejects(lambda: monomial_jets(K, K.gen, K.one, 7)))
        control("a reducible modulus is rejected", rejects(lambda: Field((28, 0))) and rejects(lambda: Field((1, 0, 0, 0, 0, 0))))

        # evaluation, rank and family controls
        tables = point_tables()
        rng = random.Random(29)
        control("packed evaluation equals naive evaluation",
                all(affine_points(c, tables) == naive_points(c)
                    for c in [[rng.randrange(P) for _ in MON] for _ in range(4)] + [list(coeff)]))
        line = [0] * 28
        line[0], line[1], line[7] = P - 1, 1, 1
        control("the line x+y=1 has 29 smooth affine points", len(affine_points(line, tables)[1]) == 29)
        control("rank and determinant routines", rank_mod([[1, 2], [2, 4]], P) == 1 and det_mod([[2, 1], [1, 2]]) == 3
                and solve_mod([[1, 1], [1, 2]], [3, 5], P) == [1, 2] and solve_mod([[1, 1], [2, 2]], [1, 3], P) is None)
        planar = planar_family()
        control("the planar family has 441 members", len(planar) == 441)
        split = [0] * 28
        split[COLUMN[(6, 0)]], split[COLUMN[(0, 6)]] = 1, P - 1
        control("a reducible sextic has no irreducible line restriction",
                irreducible_restriction(split) is None and irreducible_restriction(min(planar)) is not None)
        survivors = {c for t, s in expand_survivors(records).items() for c in s}
        control("the planar family lies in the sieve output with complement 147",
                len(survivors) == 588 and planar <= survivors and len(survivors - planar) == 147)

        # custody and checkpoint controls
        name, (path, _) = "report", CUSTODY["report"]
        data = (REPO_ROOT / path).read_bytes()
        check_digest(name, data)
        control("a modified audited file is rejected", rejects(lambda: check_digest(name, data + b" ")))
        checkpoint = folder / "checkpoint.json"
        quiet = lambda message: None
        first = run("counts", checkpoint, False, quiet)
        log = []
        again = run("counts", checkpoint, True, log.append)
        control("checkpoint round trip", first == again and log == ["counts reused"])
        control("an existing checkpoint is not overwritten", rejects(lambda: run("counts", checkpoint, False, quiet)))
        saved = json.loads(checkpoint.read_text())
        saved["results"]["counts"]["search_space"] += 1
        checkpoint.write_text(json.dumps(saved))
        control("a tampered checkpoint is rejected", rejects(lambda: run("counts", checkpoint, True, quiet)))
        saved["results"]["counts"]["search_space"] -= 1
        saved["token"]["base"] = "0" * 40
        checkpoint.write_text(json.dumps(saved))
        control("a checkpoint of another base is rejected", rejects(lambda: run("counts", checkpoint, True, quiet)))
    print(f"selftest ok: {len(passed)} controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--stage", choices=("all",) + STAGES, default="all")
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()

    def timeout(signum, frame):
        raise TimeoutError("15-second verifier alarm")

    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(15)
    print(f"ground={GROUND_TYPES} sympy={sp.__version__}")
    if args.selftest:
        require(not (args.checkpoint or args.resume) and args.stage == "all", "--selftest takes no other option")
        selftest()
    else:
        require(not args.resume or args.checkpoint, "missing checkpoint")
        results = run(args.stage, args.checkpoint, args.resume)
        print("results_sha256=" + digest(canonical(results)))
    signal.alarm(0)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TimeoutError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
