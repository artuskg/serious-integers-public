#!/usr/bin/env python3
"""Opus 5.5 cross-family audit of W17-6P2 (Z2 binary lifts, Wall 3A, H3) and W17-6P3 (Z5 Frey congruences, H2).

Run from the repository root (any directory works, paths resolve from this file):

    uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w17_6p2_and_6p3_check.py [--selftest]
        [--stage NAME ...] [--json OUT] [--checkpoint FILE] [--quiet]

Stages (each under its own SIGALRM budget, listed in BUDGET):
  custody       SHA-256 of every pinned input (the two untracked responses and the TAR from disk, every tracked
                input as its blob at the pin 0d71842), byte-identical response mirrors, HEAD drift, cited ranges.
  archive       the 346,624-byte TAR read in memory: 41 Lean files + 1 directory entry, every line anchor cited by
                either response, absent interfaces.
  z2_alg        h(T) = T^5-T^4-18T^3-15T^2+13T+3: discriminant, factorizations mod 2, 3 and P = 41959, valuations,
                real roots; A_5 character table, Ind_{S3} sgn, Ind_{D5} sgn, rho_4, coset discriminant exponents,
                local factors; SL(2,5) = 2.A_5, r (x) r' = rho_4, {Ad r, Ad r'} = {chi_3, chi_3'}, inertia eigenvalues.
  z2_sign       sextic D_10 resolvent from pentagon sums, disc and irreducibility, quintic/sextic type correlation,
                Astra's two norm certificates (z_inf, z_P), the sign exponent e = 1, the cubic-residue check, and a
                theta-consistency relation search; root numbers of both determinant-one lifts unramified outside P.
  h3            explicit-formula normalization (+4/sqrt5), q = 5 toy test, constants log D, C, R(3/2), R(1),
                inf_a R(a), the 10.70 class lower bound, sinc^2 domination, count bound pieces, gap bound.
  wall3a        Borel-Caratheodory and Perron constants, sub-polynomial exclusion exponents, T-4++ algebra,
                726f75b threshold, functional-equation counterexample growth, restricted-support Weil fake.
  frey_tate     Tate's algorithm (validated on 17 curves), (1,8,9) in both orientations, 24/32/15 controls, Frey
                minimal models, Tamagawa products, Eisenstein depths on all 82 branches, dyadic E_k (k = 3..8),
                Atkin-Lehner bound, k_j subsequence, constant term 1/3, quaternion parity, level-110 Hasse step.
  modsym_small  exact modular symbols at N = 11, 30, 42, 62, 66, 102, 114, 130, 138, 210 (both 210 classes), 110:
                m_f on full H_1(X_0(N), Z), r_f as an exact Hecke-lattice order (Sturm + 8 generators), d_minus,
                r_new (lower bound = upper bound), new and full T_3 at 110.
  modsym_510    the same at N = 510 plus the structural data (1296, 217, 202, 9, joint dims, U_p, 2^98).
  h2            hidden-prime wild certificates over F_3, F_5, F_7, divisors, Riemann-Hurwitz, bounds, inseparable
                and integer controls, fixed-jet collisions, change of variable, p-derivation scope note.
  ledger        the claim ledger (W17-6P2: 55 claims, W17-6P3: 56 claims) and the Gate C table over six anchors.
  deliverables  privacy scan of the verifier, the report and the wiki entry (patterns built at run time), and
                consistency of the report with the ledger (skipped parts are reported, never silently passed).

--selftest runs every stage once and then 46 mutation controls (each must be rejected: corrupted claims from
both responses, Astra's certificate, the archive bytes, the claim ledger, the privacy scan and the curve guard).
The verifier reads its inputs only and writes nothing except an explicitly requested --json or --checkpoint file.
No Lean/Lake command is run. Curves are evaluated only from an explicit allowlist of 51 audited Weierstrass tuples;
every other tuple is refused before any arithmetic. The sealed holdout is never named here: its two tuples are read
at run time from the pinned W17-6P1 verifier as a denylist, used only for exact-tuple refusal, and never printed.
"""
import argparse
import copy
import glob
import hashlib
import io
import json
import os
import re
import signal
import subprocess
import sys
import tarfile
import time
from fractions import Fraction as Fr
from functools import reduce
from itertools import combinations, permutations
from math import gcd, isqrt
from pathlib import Path

import mpmath as mp
import sympy as sp
from sympy import Poly, factorint, primerange, isprime

ROOT = Path(__file__).resolve().parents[2]
PIN = "0d71842"
P = 41959

# ============================================================================ infrastructure
class CheckError(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT)] + list(args), capture_output=True, check=True).stdout


def pin_blob(path):
    return git("cat-file", "blob", f"{PIN}:{path}")


def disk(path):
    return (ROOT / path).read_bytes()


def vp(x, p):
    if x == 0:
        return 10 ** 9
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


class StageTimeout(Exception):
    pass


def _alarm(signum, frame):
    raise StageTimeout("stage budget expired")


# untracked inputs (read from disk) and tracked inputs (read as blobs at the pin): path -> (bytes, sha256)
UNTRACKED = {
    "attacks/wave-17/private-response-archive/prompt_w17_6p2_response.md":
        (32031, "7848e50c97d66328b45ef2a25f275316086f8a9e57f6c464f197890f0df38350"),
    "attacks/wave-17/private-response-archive/prompt_w17_6p3_response.md":
        (30530, "926880d538bd98caf47d5cc967f0b6bd266a0c4c6bdff10adb38fb5b907d4f6b"),
    "attacks/wave-15r/statements_only.tar":
        (346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"),
}
TRACKED = {
    "attacks/wave-17/web_ui_prompts/prompt_w17_6p2_6pro_z2_polygrowth_h3_envelope_and_rho4_41959.md":
        (13391, "e85701eab878eeabe9a6c6aad97799ef2be6df37b7f3576527e926685dac479d"),
    "attacks/wave-17/web_ui_prompts/prompt_w17_6p3_6pro_z5_frey_l2_hecke_and_h2_nogo.md":
        (12203, "be66269288851c0e18e72576941d1ed557674757553258d002bb86c13324fd49"),
    "attacks/wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md":
        (49940, "e4cc66022974e0257c69f839b47bac23bc563740fb1896189039abe644776637"),
    "attacks/checks/astra_w17_z2_a5_lifts_cone_and_offline_obstruction_check.py":
        (20053, "866333e763858a569b362e7a9e0850a25fbfc66c4bedde4369d4f980b7e2325a"),
    "attacks/wave-17/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge.md":
        (49178, "fc6bfe733ac0ab1856b0c906d79ae2203dff0ace80eea32685be875d9668b43e"),
    "attacks/checks/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check.py":
        (88924, "156773a5a32f2982b15448cc711db81f00a0198ea7f0d162051e2b417b8ebf8a"),
    "attacks/wave-16/carbon_redteam_w17_phase4_and_fable_audit.md":
        (20358, "8ebca04eb53f86e8359d216c3dfb493edeee5d50d947158a062d11ab0c5df59f"),
    "attacks/wave-17/carbon_deliberation_w17_anchor_lemma_lambdaw_and_z5.md":
        (20390, "b3d7fac07e8aee943d9e1f323535826e4193850421357ac3ae7bc9332736ea91"),
    "attacks/wave-17/fable_deliberation_w17_anchor_lemma_lambdaw_and_z5.md":
        (25271, "a8801825cc70b5278d7563e2bf265cb8034a28142393105300253cb71faf2849"),
    "attacks/wave-17/astra_w17_audit_carbon_and_tame_alpha.md":
        (57622, "37942bc6e93d8bf77bff36ec379328a84adbf78d3239308a21171eb7db8e9167"),
    "STRENGTH_LEDGER.md":
        (10761, "8372b7a1576b517c37551d2f2f63213db348023d316ebf1f879ee668e6449b54"),
    "attacks/checks/opus_audit_w17_6p1_check.py":      # its SEALED constant is loaded as the sealed-holdout denylist
        (90271, "582880221c00b37ce84313dbba887ea90c512fbdbb7abe5179f4b08e38aafe50"),
}
RESP = {"6P2": "attacks/wave-17/private-response-archive/prompt_w17_6p2_response.md",
        "6P3": "attacks/wave-17/private-response-archive/prompt_w17_6p3_response.md"}
TAR = "attacks/wave-15r/statements_only.tar"
REPORT = "attacks/wave-17/opus_audit_w17_6p2_and_6p3.md"
ENTRY_GLOBS = ("wiki/inbox/*_opus55-w17-audit_6p2-6p3-*.md", "wiki/archive_inbox/*_opus55-w17-audit_6p2-6p3-*.md")

_CACHE = {}


def read_input(path):
    if path not in _CACHE:
        _CACHE[path] = disk(path) if path in UNTRACKED else pin_blob(path)
    return _CACHE[path]


# ============================================================================ claimed values (mutated by --selftest)
CL = {
    "p2": {
        "disc_h": 1760557681, "mod3_factors": [[1, 0], [1, 1], [1, 1, -1, 1]], "modP_shifts": [12190, 16862, 4302],
        "modP_mults": [1, 1, 3], "shift_vals": [1, 1, 1, 0, 0, 0], "intervals": [(-3, -2), (-2, -1), (-1, 0), (0, 1), (5, 6)],
        "inv_dims": {"1": 1, "3": 1, "3'": 1, "4": 2, "5": 1}, "cond_exps": {"1": 0, "3": 2, "3'": 2, "4": 2, "5": 4},
        "ind_s3": [10, -2, 1, 0, 0], "ind_d5": [6, -2, 0, 1, 1], "rho4": [4, 0, 1, -1, -1],
        "disc_exps": {"F6": 4, "F10": 6, "F12": 8, "F20": 12, "K5": 2}, "AB_pfactor": (4, 2), "AB_cond": (6, 4),
        "AB_W": (1, 1), "trivial_orders": (10, 6, 4), "tensor_invariants": 2, "lift_invariants": 0,
        "min_binary_conductor": 1760557681, "estimator_num": 4, "prompt_coeff_num": -2,
        "logD": "85.1555858400406285652", "C": "39.0856515326491097509", "R_res": "52.4389042631233501230",
        "L_table": {7: "16.1180956509583197881", 10: "23.0258509299404568402", 15: "34.5387763949106852603",
                    20: "46.0517018598809136804"},
        "half_spacing": "0.89442719099991587856", "sqrt12_rule": "sqrt12", "T4_example": (Fr(3, 5), Fr(7, 20), Fr(11, 14)),
        "T4_theta_ok": True, "fake_support_factor": Fr(9, 10), "weil_negative": True,
    },
    "prompt": {"logD": "85.1544"},
    "astra": {"z_inf": [-2057, -98333, -1318747, -1248784, 58987919, 225164126], "z_inf_norm": -95668964416,
              "z_P": [-672, -31000, -384259, 16320, 17222786, 53410119], "z_P_norm": 332357239,
              "gcd_roots": {"z_inf": {2: 0, 23: 5, 41: -2}, "z_P": {41959: 16930, 89: 38}},
              "e": 1, "eta_qP": -1, "lift_W": -1, "R1": ("42.2680106966", "42.2680106967"), "LB": "10.70108498",
              "residue": 36258},
    "p3": {
        "levels": {  # N: (a, b, g, gnew, m_f, r_f, r_new, maxdepth, tamagawa)
            30: (-5, 32, 3, 1, 2, 2, 1, 1, 24), 42: (-1, 64, 5, 1, 4, 4, 1, 2, 16),
            62: (-1, 32, 7, 3, 2, 2, 2, 2, 4), 66: (-33, 32, 9, 3, 4, 4, 2, 2, 8),
            102: (-81, 64, 15, 3, 16, 16, 2, 3, 64), 114: (-513, 512, 17, 3, 60, 60, 2, 2, 40),
            130: (-65, 64, 17, 3, 8, 8, 2, 2, 16), 138: (-9, 32, 21, 5, 8, 8, 2, 2, 8),
            210: (3, 32, 41, 5, 16, 16, 2, 1, 16), 510: (-1, 256, 101, 9, 128, 128, 4, 2, 64)},
        "astra210": (-2401, 2400, 128, 128, 2), "controls": {24: (1, 1), 32: (1, 1)}, "n110": (15, 5),
        "e189_literal": ([0, 7, 0, -8, 0], 48, -4), "e189_carbon": ([0, -7, 0, -8, 0], 24, 4), "a11_24": 4,
        "new110": "(x - 1)**2*(x + 1)*(x**2 + x - 8)", "full110_zero_mult": 2,
        "s510": {"P1": 1296, "rel": 217, "abs": 202, "gnew": 9, "joint": [32, 4, 2], "joint_minus": [16, 2, 1],
                 "U": {2: 1, 3: -1, 5: 1, 17: 1}, "rankF2": 98},
        "dyadic_depth": 2, "branches": 82, "branches510": 15, "const_term30": Fr(1, 3),
        "h2": {3: ("t**2 + 1", "t**7 + t", "t**7 + 2*t + 1", 7, 11), 5: ("t**2 + 2", "t**11 + 2*t", "t**11 + 3*t + 1", 11, 15),
               7: ("t**2 + 1", "t**15 + t", "t**15 + 2*t + 1", 15, 19)},
        "h2_local": {"pi": (1, 1, 1), "inf": (2, 2, 1)},   # (e, d, sw) as multiples of p, p, 1
        "int_controls": [(27, 2, 29), (3125, 2, 3127), (823543, 2, 823545)], "jet_J_offset": 1,
    },
}

# ============================================================================ claim ledger
# (id, response, (first, last) response line, short claim, verdict, evidence kind, stage, note)
CLAIMS = [
    ("P2-01", "6P2", (96, 144), "Borel-Caratheodory: one disk bounds g' by (2R/delta^2)[log C + M log(2+|t|+R) + K log(7/4)]", "V", "derivation+computed", "wall3a", "disk geometry R - |z| >= delta; log zeta(2) < log(7/4)"),
    ("P2-02", "6P2", (148, 152), "A zero-free quotient does not give a zero-free product (L1 = L2 = s - z)", "V", "derivation", "wall3a", ""),
    ("P2-03", "6P2", (156, 207), "Explicit Perron bound with c_2, C_*, B, the three kernel ranges and the truncation tail", "V", "symbolic", "wall3a", "all kernel integrals and c_2 >= -zeta'/zeta(2) re-derived"),
    ("P2-04", "6P2", (209, 216), "h = x^a gives A(x) = O(x^a log^2 x); prime powers O(sqrt(x) log^2 x); S_X = O(X^{sigma_0+eps})", "V", "derivation", "wall3a", ""),
    ("P2-05", "6P2", (218, 261), "Sub-polynomial log growth (every eta) forces S_X = O(X^{sigma_0+eps}); T-4++(log), 1 < B <= 2, excluded", "V", "symbolic", "wall3a", "in the bounded-Euler-coefficient class |b(n)| <= K Lambda(n); agrees with 726f75b section 4"),
    ("P2-06", "6P2", (263, 271), "Supplied T-4++ exponent: A = 1/2 + (beta-1/2)/theta > beta/(2(1-beta)) > 1/2; (3/5, 7/20) gives 11/14", "V", "symbolic", "wall3a", "the first inequality is equivalent to theta < 1 - beta, which the prompt supplies"),
    ("P2-07", "6P2", (273, 277), "Necessary constraint A >= (beta-a)/(1-beta); attainability not established, not an exact threshold", "Q", "symbolic", "wall3a", "the bound is correct and tends to 726f75b's a_c(beta); 726f75b proves attainment under GRH(zeta_{L_h}), so it is exact under that hypothesis"),
    ("P2-08", "6P2", (281, 296), "FE + finite order does not force polynomial growth: log|F| = t^2 + 3 pi |t| + O(log)", "V", "symbolic+numeric", "wall3a", ""),
    ("P2-09", "6P2", (298, 298), "Absolute Dirichlet convergence + finite-order pole clearing + FE give convexity without an Euler product", "V", "literature", "wall3a", "standard Phragmen-Lindelof argument"),
    ("P2-10", "6P2", (300, 312), "Explicit convexity bound with Binet constants; B_{1+eta} <= zeta(1+eta)^d <= (1+1/eta)^d", "Q", "numeric", "wall3a", "only the zeta inequality is checkable; the C_eta constants are in an unsupplied report"),
    ("P2-11", "6P2", (316, 320), "Full Weil positivity is equivalent to GRH; zero equivalence credit", "V", "literature", "wall3a", "Weil's criterion"),
    ("P2-12", "6P2", (322, 346), "Restricted-support fake E_beta: symmetry, off-line zeros, W_E = 2a sum cosh(cna) phi(na), positive below support a", "V", "symbolic+numeric", "wall3a", "Poisson identity checked numerically for supports 0.9a and 1.5a"),
    ("P2-13", "6P2", (348, 352), "Negative witness W_E(g*g~) = 4a||f||^2 (1 - cosh(ca)) < 0", "V", "numeric", "wall3a", ""),
    ("P2-14", "6P2", (354, 354), "The fake has degree 0, conductor r^2, violates local bounds; not a Selberg-class counterexample", "V", "derivation", "wall3a", ""),
    ("P2-15", "6P2", (362, 395), "Even explicit formula sum m_j H = log D phi(0) + 12 A_R - 2 P_j; difference -2(P_1 - P_2)", "V", "symbolic", "h3", "confirmed by the q = 5 toy test"),
    ("P2-16", "6P2", (397, 404), "The prompt's estimator equals -mu/2 + (1/sqrt5) sum'; the displayed identity is wrong", "V", "symbolic", "h3", "toy test: prompt estimator +2/sqrt5 while mu = -4/sqrt5"),
    ("P2-17", "6P2", (406, 414), "Correct estimator (4/sqrt5)(P_1 - P_2) = mu - (2/sqrt5) sum'", "V", "symbolic", "h3", "identical to Astra 29a4dc8 section 4.2"),
    ("P2-18", "6P2", (416, 420), "W_1 = W_2 = +1 self-dual FEs make both central orders even; ord_{1/2} Q even without GRH", "V", "derivation", "h3", "premise W = +1 from the prompt's T-3"),
    ("P2-19", "6P2", (432, 454), "Lorentzian moment identity and L'/L(2) <= 12(-zeta'/zeta(2)) give C = 39.0856515326491097509", "V", "computed", "h3", ""),
    ("P2-20", "6P2", (457, 461), "log D = 85.1555858400406285652, correcting the prompt's 85.1544", "V", "computed", "h3", ""),
    ("P2-21", "6P2", (463, 471), "sinc^2 x <= 1/(1+x^2/3); h_L <= a^2/(a^2+t^2) when L >= sqrt12/a", "V", "numeric+symbolic", "h3", "L >= 2/a fails (quadratic Taylor term)"),
    ("P2-22", "6P2", (472, 491), "|U_1 - U_2| <= max <= aC; R_res = 3C/sqrt5 = 52.4389042631233501230; not claimed optimal", "V", "computed", "h3", "R(1) = 42.2680106966 (Astra) and inf_a R(a) = 41.9942498008 at a = 0.9334454 are sharper"),
    ("P2-23", "6P2", (493, 500), "Cutoff table L = log X at 10^7, 10^10, 10^15, 10^20 and 2/sqrt5", "V", "computed", "h3", ""),
    ("P2-24", "6P2", (502, 513), "Zero count N_j(T) <= min{C(a^2+T^2)/a, (4(T+a)/pi)[C + 6 + 6 log(1+(T+a)/2)]}", "V", "symbolic+numeric", "h3", "re-derived via Re psi(1+iy) + gamma <= 1 + log(1+y)"),
    ("P2-25", "6P2", (517, 532), "A small unmatched pair contributes -> 4/sqrt5 > 2/sqrt5: count-only information-class obstruction", "V", "symbolic", "h3", "matches Astra 29a4dc8 section 4.3"),
    ("P2-26", "6P2", (534, 534), "For the fixed pair U_j(L) -> 0; a qualifying cutoff exists under GRH but is not determined", "V", "derivation", "h3", ""),
    ("P2-27", "6P2", (536, 549), "Gap bound R(L;g) <= 8C(1+a^2/g^2)/(sqrt5 a L^2) and sufficient condition L^2 > 4C(1+a^2/g^2)/a", "V", "symbolic", "h3", ""),
    ("P2-28", "6P2", (551, 551), "Kill verdict: 10^7 kill not certified; no finite X_* for the conductor-only certificate", "V", "computed", "h3", "every single-moment certificate exceeds 10.70 (Astra), here re-derived"),
    ("P2-29", "6P2", (559, 567), "disc(h) = 41959^2; h irreducible mod 2; h = x(x+1)(x^3+x^2-x+1) mod 3", "V", "computed", "z2_alg", ""),
    ("P2-30", "6P2", (567, 567), "Square discriminant, transitivity and a 3-cycle give G = A_5", "V", "computed", "z2_alg", ""),
    ("P2-31", "6P2", (569, 572), "Five sign-changing intervals; h totally real", "V", "computed", "z2_alg", ""),
    ("P2-32", "6P2", (574, 586), "h = (x+12190)(x+16862)(x+4302)^3 mod P; valuations (1,1,1,0,0,0); D_P = I_P = C_3", "V", "computed", "z2_alg", "P = 1 mod 3"),
    ("P2-33", "6P2", (590, 605), "dim V^{C_3} = (dim V + 2 chi(3A))/3; local factors and conductors 1, p^2, p^2, p^2, p^4", "V", "computed", "z2_alg", ""),
    ("P2-34", "6P2", (607, 607), "All five A_5 irreducibles are trivial at c, gamma Gamma_R^{dim}, root number +1", "V", "computed", "z2_alg", ""),
    ("P2-35", "6P2", (611, 618), "r (x) r' = rho_4, Ad r = chi_3, Ad r' = chi_3'", "V", "computed", "z2_alg", "set equality {Ad r, Ad r'} = {chi_3, chi_3'} on SL(2,5)"),
    ("P2-36", "6P2", (619, 628), "A common binary lift gives omega = 1 and rho~ (x) rho~' = rho_4", "V", "derivation", "z2_alg", ""),
    ("P2-37", "6P2", (630, 652), "Binary inertia C_3 or C_6 has no invariants; tensor eigenvalues (zeta^2,1,1,zeta); L_p agrees with rho_4", "V", "computed", "z2_alg", ""),
    ("P2-38", "6P2", (654, 654), "A binary lift exists (local obstructions vanish; Brauer injectivity)", "V", "derivation", "z2_alg", "agrees with Astra 29a4dc8 section 1.1"),
    ("P2-39", "6P2", (656, 663), "Minimum binary conductor p^2 = 1,760,557,681, attained", "V", "derivation+computed", "z2_alg", "binary = determinant one: inertia has no invariants, so a_p = 2; the quadratic-twist argument attains it. The 32-case squareclass certificate is not supplied. With all finite scalar twists the minimum is p (Astra 29a4dc8), a different class"),
    ("P2-40", "6P2", (665, 674), "Exactly two binary lifts unramified outside p, differing by chi_{-p}; c -> +I and -I; Gamma_R(s)^2, Gamma_R(s+1)^2", "V", "computed", "z2_sign", "P = 3 mod 4"),
    ("P2-41", "6P2", (674, 674), "Fixing the +I member gives a compatible pair with Gamma_R(s)^2 and omega = 1", "V", "computed", "z2_sign", "by Astra's certificate the +I member is the C_6-inertia lift; both lifts have root number -1"),
    ("P2-42", "6P2", (676, 676), "The sign versus C_3/C_6 correlation is not computed; it changes no Euler factor or conductor", "V", "computed", "z2_sign", "true as stated; the open correlation is settled by Astra 29a4dc8 (the C_3 lift has r(c) = -I, so the +I member has C_6 inertia), re-verified here"),
    ("P2-43", "6P2", (678, 678), "Twisting only the second member by kappa gives omega = kappa; the adjoints do not determine omega", "V", "derivation", "z2_alg", ""),
    ("P2-44", "6P2", (682, 694), "Ind_{S3} sgn = (10,-2,1,0,0), Ind_{D5} sgn = (6,-2,0,1,1), difference rho_4", "V", "computed", "z2_alg", ""),
    ("P2-45", "6P2", (702, 707), "D_{F6} = p^4, D_{F10} = p^6, D_{F12} = p^8, D_{F20} = p^12; relative conductors one", "V", "computed", "z2_alg", ""),
    ("P2-46", "6P2", (709, 712), "A: p^6, Gamma_R^10, (1-p^-s)^-4, W = +1; B: p^4, Gamma_R^6, (1-p^-s)^-2, W = +1", "V", "computed", "z2_alg", ""),
    ("P2-47", "6P2", (714, 722), "A = zeta_F20/zeta_F10, B = zeta_F12/zeta_F6 give W = +1; W(B) = -1 is false", "V", "derivation", "z2_alg", "agrees with Astra 29a4dc8"),
    ("P2-48", "6P2", (726, 757), "A/B = L(rho_4) = zeta_K/zeta; zeta < 0 on (0,1); central cancellation unconditional; ord A = ord B + 2m", "V", "derivation+numeric", "z2_alg", ""),
    ("P2-49", "6P2", (759, 768), "Trivial-zero orders 10, 6, 4 at 0, -2, ...; 0 at odd negatives and at 1", "V", "computed", "z2_alg", ""),
    ("P2-50", "6P2", (770, 781), "Remaining obstruction: L(rho_4) entire iff ord zeta_K >= ord zeta at nontrivial zeta zeros", "V", "derivation", "z2_alg", "a restatement, zero credit"),
    ("P2-51", "6P2", (51, 56), "Archive custody: 346,624 bytes, SHA-256, 41 Lean files and one directory entry", "V", "computed", "archive", ""),
    ("P2-52", "6P2", (58, 68), "Anchors ERH 8-12, Artin 27-40 and 42-51, Dedekind 10-13, 15-20, 22, Abc 15-18, 28-30, 40", "V", "computed", "archive", ""),
    ("P2-53", "6P2", (70, 70), "No LFunction, Stepanov, discrepancy or Axiom D file in the TAR", "V", "computed", "archive", ""),
    ("P2-54", "6P2", (45, 45), "H => D for both archive components, including the join-meet quotient", "V", "derivation", "archive", "the virtual character has multiplicity dim psi^{H cap H'} - dim(psi^H + psi^H') >= 0"),
    ("P2-55", "6P2", (28, 43), "Gate C arrows: no anchor proved; Weil and remaining-cancellation equivalences get zero credit", "V", "derivation", "ledger", ""),
    ("P3-01", "6P3", (100, 110), "Frey minimal model via x = 4X, y = 8Y + 4X; c4 = a^2+ab+b^2, Delta = (abc/16)^2, gcd = 1", "V", "computed", "frey_tate", "all ten levels and E_3..E_8"),
    ("P3-02", "6P3", (111, 118), "N = rad(abc)/2 if v_2(b) = 4, rad(abc) if v_2(b) >= 5; all ten in the second case", "V", "computed", "frey_tate", "first case tested on (-1,16,15), conductor 15"),
    ("P3-03", "6P3", (120, 125), "E_k: y^2 = x(x+1)(x+2^{2k}), N_k = 2 rad(2^{2k}-1); 42 and 510", "V", "computed", "frey_tate", ""),
    ("P3-04", "6P3", (129, 129), "The literal (1,8,9) curve has conductor 48, not 24; a_11 = -4 against +4 at level 24", "Q", "computed", "frey_tate", "true for x(x-1)(x+8); the sign-reversed orientation x(x+1)(x-8) used by Carbon 90bb9c0 is its -1 twist with conductor 24 (III*, f_2 = 3); Carbon did not err"),
    ("P3-05", "6P3", (129, 138), "Level-24 control 24a1 [0,-1,0,-4,4] with m_f = r_f = 1", "V", "computed", "frey_tate", "X_0(24) has genus 1; eta-product q-expansion matches"),
    ("P3-06", "6P3", (130, 130), "Level 32: m_f = 1; optimal curve y^2 = x^3+4x; y^2 = x^3-x has degree 2", "Q", "computed", "frey_tate", "genus 1, the 2-isogeny and conductors verified; which model is optimal is table-based"),
    ("P3-07", "6P3", (136, 150), "dim S_2 and dim S_2^new at 24, 30, 32, 42, 62, 66, 102, 110, 114, 130, 138, 210, 510", "V", "computed", "modsym_small", ""),
    ("P3-08", "6P3", (136, 150), "m_f column (ten Frey levels)", "V", "computed", "modsym_small", "full-homology projector denominators; agree with Astra 55b679a"),
    ("P3-09", "6P3", (136, 150), "r_f column, r_f = m_f at all ten levels", "V", "computed", "modsym_small", "exact Hecke-lattice orders, independent of ARS"),
    ("P3-10", "6P3", (136, 152), "Triples column: a + b = c, a = 3 mod 4, v_2(b) >= 5, rad = N", "V", "computed", "frey_tate", ""),
    ("P3-11", "6P3", (156, 167), "Level 110: new T_3 polynomial (x-1)^2(x+1)(x^2+x-8); Hasse forces a_3 = 0; no Frey form", "V", "computed", "modsym_small", ""),
    ("P3-12", "6P3", (169, 169), "The full T_3 at 110 has zero eigenvalues", "V", "computed", "modsym_small", "factor x^2"),
    ("P3-13", "6P3", (173, 178), "Integral relation and boundary certificates; a rank-two Hecke factor; rational projector", "V", "computed", "modsym_small", ""),
    ("P3-14", "6P3", (180, 189), "The least denominator of e_f on full integral homology is m_f", "V", "derivation+computed", "modsym_small", ""),
    ("P3-15", "6P3", (191, 195), "ARS: m_f | r_f with equal valuations when v_l(N) <= 1, so r_f = m_f at squarefree level including 2", "Q", "literature", "modsym_small", "citation not re-derived (Astra cites the same Theorem 2.2); equality holds on all 11 tested forms by direct witnesses"),
    ("P3-16", "6P3", (197, 204), "510: 1296, 217, 202, new dimension 9, traces 0,4,-2 give 32,4,2; (W_2,W_3,W_5,W_17) = (-,+,-,-)", "V", "computed", "modsym_510", ""),
    ("P3-17", "6P3", (206, 210), "[Lambda : Lambda+ + Lambda-] = 2^98 at 510, a gluing index", "V", "computed", "modsym_510", ""),
    ("P3-18", "6P3", (214, 240), "C_2(f) = O/eta_full, eta_full in eta_new, exact sequence and additive lengths", "V", "derivation", "modsym_small", ""),
    ("P3-19", "6P3", (242, 260), "Sturm generation of the full Hecke order; T_new; r_new column", "V", "computed", "modsym_small", "lower bound (new-lattice denominator) = upper bound (restricted Hecke order)"),
    ("P3-20", "6P3", (249, 260), "r_f/r_new, full-to-new length and new length columns", "V", "computed", "modsym_small", ""),
    ("P3-21", "6P3", (249, 260), "Maximum Eisenstein image depth column", "V", "computed", "frey_tate", ""),
    ("P3-22", "6P3", (249, 260), "Tamagawa product and its 2-adic valuation columns", "V", "computed", "frey_tate", ""),
    ("P3-23", "6P3", (262, 268), "Only the two lengths add; 30: v_2(prod c_p) = 3 > 1; 62: depth 2 > v_2(m_f) = 1", "V", "computed", "frey_tate", ""),
    ("P3-24", "6P3", (270, 274), "Overlap example T_s: full length s, each pairwise length s, sum 2s", "V", "computed", "frey_tate", ""),
    ("P3-25", "6P3", (278, 302), "Eisenstein ideals I_{M,N} and the depth formula d_{M,N} = min(d_away, ...)", "V", "computed", "frey_tate", "d_away lower bound (2-power torsion in the isogeny class) = upper bound (point counts) at every level"),
    ("P3-26", "6P3", (304, 308), "Full 2-torsion gives a_l = l + 1 mod 4; order-8 subgroups give 8 where applicable; matching witnesses", "V", "computed", "frey_tate", ""),
    ("P3-27", "6P3", (310, 310), "Eisenstein dimension 2^omega - 1; 2^{omega-1} is the U_2 = 1 sector", "V", "computed", "frey_tate", ""),
    ("P3-28", "6P3", (312, 312), "82 branches, 15 at 510; image ideals, not full indices", "V", "computed", "frey_tate", ""),
    ("P3-29", "6P3", (312, 312), "The M = N = 30 branch has constant term 1/3 and depth 1", "V", "computed", "frey_tate", ""),
    ("P3-30", "6P3", (314, 327), "Uniform dyadic theorem: max_M d_{M,N_k}(f_k) = 2 for k >= 3", "V", "derivation+computed", "frey_tate", "proof checked; computed for k = 3..8"),
    ("P3-31", "6P3", (329, 334), "Atkin-Lehner argument: v_2(m_f) >= max(0, omega(N) - 3)", "V", "derivation+computed", "frey_tate", ""),
    ("P3-32", "6P3", (336, 352), "k_j = lcm(p_i - 1): omega >= j+1, v_2(m_f) >= j-2, depth/v_2 -> 0; narrow impossibility", "V", "derivation+computed", "frey_tate", ""),
    ("P3-33", "6P3", (356, 358), "510 splits 5/7 full-to-new and 2/7 new; 62 all new; 66 and 114 ties", "V", "computed", "modsym_small", ""),
    ("P3-34", "6P3", (360, 365), "Pasten: prod v_p(Delta_min) << N^{11/2+eps}; c_p <= v_p(Delta) gives an O(log N) Tamagawa budget", "Q", "literature", "frey_tate", "c_p <= v_p(Delta) checked on the suite; the cited exponent is not re-derived"),
    ("P3-35", "6P3", (367, 373), "eta_new object; eta_full has generator m_f at squarefree level; its whole index is Axiom D on the class", "Q", "derivation", "modsym_small", "inherits the ARS citation of P3-15 beyond the computed suite"),
    ("P3-36", "6P3", (375, 375), "N = 114 has m_f = 60 with odd factor 15", "V", "computed", "modsym_small", ""),
    ("P3-37", "6P3", (377, 377), "Definite quaternion discriminants 6 and 10 are impossible", "V", "computed", "frey_tate", "an even number of finite ramified primes forces an indefinite algebra"),
    ("P3-38", "6P3", (383, 398), "x^p and R^p are ring-definable; p 1 = 0 and 2x = 1 separate F_p[t], Q[t], Z; 1 is definable", "V", "computed", "h2", ""),
    ("P3-39", "6P3", (400, 402), "The indistinguishability mechanism is refuted; no decision algorithm is claimed", "V", "derivation", "h2", ""),
    ("P3-40", "6P3", (404, 412), "D_v = alpha^{-1} D_u for v = alpha u + beta; the divisor of D_u(a) b - a D_u(b) is choice-free", "V", "symbolic", "h2", ""),
    ("P3-41", "6P3", (416, 431), "Local different d_q = v_q(W), sw_q = d_q - e + 1; tame d = e - 1, wild d >= e", "V", "derivation+computed", "h2", ""),
    ("P3-42", "6P3", (433, 439), "max(deg a, deg b, deg c) <= deg rad(abc) - 1 - sum sw_q deg q", "V", "derivation+computed", "h2", ""),
    ("P3-43", "6P3", (441, 447), "Global refinement n <= r - 2 - Sw_S", "V", "derivation+computed", "h2", ""),
    ("P3-44", "6P3", (453, 459), "Hidden-prime table for p = 3, 5, 7 (pi, a, c, deg f, deg rad)", "V", "computed", "h2", ""),
    ("P3-45", "6P3", (461, 470), "W = pi^p; (e, d, sw) = (p, p, 1) at pi and (2p, 2p, 1) at infinity", "V", "computed", "h2", ""),
    ("P3-46", "6P3", (472, 478), "R_f = p[pi] + 2p[inf], div W = p[pi] - 2p[inf], deg R_f = 4p = 2 deg f - 2", "V", "computed", "h2", ""),
    ("P3-47", "6P3", (480, 483), "Weighted wild excess 2 + 1; deg f = deg rad(abc) - 1 - 3", "V", "computed", "h2", ""),
    ("P3-48", "6P3", (485, 490), "p-th power inputs give W = 0; integer controls (27,2,29), (3125,2,3127), (823543,2,823545)", "V", "computed", "h2", ""),
    ("P3-49", "6P3", (494, 510), "Fixed-jet no-go with r = 2p+1, s = 2p+2, J = 3p+1", "V", "computed", "h2", "jets taken modulo u^J"),
    ("P3-50", "6P3", (512, 517), "An ordinary derivation Z -> M is zero", "V", "derivation", "h2", "p-derivations (Fermat quotients) stay outside"),
    ("P3-51", "6P3", (519, 519), "No canonical single minimal primitive; the unrestricted no-go is the first unsupported step", "V", "derivation", "h2", ""),
    ("P3-52", "6P3", (75, 80), "Archive custody: 346,624 bytes, 41 Lean files, SHA-256", "V", "computed", "archive", ""),
    ("P3-53", "6P3", (82, 90), "Source anchor table (Abc, Szpiro, SzpiroSharp, SharpMordell, ERH, Artin, Dedekind)", "V", "computed", "archive", ""),
    ("P3-54", "6P3", (92, 94), "SzpiroSharp 226-232 index and Tamagawa product, 242-247 bounds; Dedekind 22 both; sorry", "V", "computed", "archive", ""),
    ("P3-55", "6P3", (51, 71), "Gate C: congruence-index bound <=> Axiom D via r_f = m_f; tower(3, 12n+90) is a separate constant", "Q", "derivation", "ledger", "the arrow uses r_f = m_f on the whole squarefree class, i.e. the ARS citation of P3-15; D <=> A_qual is carried as supplied input; the constant distinction is correct"),
    ("P3-56", "6P3", (16, 16), "Corrections: no 110 example, no additive shares, signature keeps characteristic; Axiom D and H2 open", "V", "derivation", "ledger", ""),
]
COUNTS = {"6P2": {"V": 53, "Q": 2, "R": 0}, "6P3": {"V": 50, "Q": 6, "R": 0}}

GATE_C = [
    ("ANCHOR-ABC", "ABC-QUAL-FREY", "no new arrow; W17-6P3 carries D <=> A_qual as supplied input and leaves tower(3,12n+90) open"),
    ("ANCHOR-AXD", "AXD-DYADIC", "ZFC finite data (r_f = m_f, 7 = 5 + 2 at 510) and a narrow no-go (scalar Eisenstein depth 2 cannot bound v_2(m_f))"),
    ("ANCHOR-ERH", "ERH-F12-SIZE", "ZFC conditional rigidity; Weil <=> GRH (0 credit); every single-moment H3 certificate > 10.70 > 2/sqrt5"),
    ("ANCHOR-ARTIN", "ARTIN-A5-PAIR", "ZFC local factors at P, minimum binary conductor P^2, omega = 1, W = -1 for both det-1 lifts; H => D"),
    ("ANCHOR-DED", "DED-A5-RHO4", "unconditional central and trivial cancellation; the remaining obstruction is multiplicity dominance (0 credit)"),
    ("ANCHOR-GEOM", "GEOM-INTERFACE", "no arrow: neither response touches the four geometric files; H2 stays a narrow function-field no-go"),
]

# ============================================================================ stage: custody
def stage_custody(facts):
    for path, (size, sha) in list(UNTRACKED.items()) + list(TRACKED.items()):
        data = read_input(path)
        check(len(data) == size, f"size of {path}")
        check(sha_bytes(data) == sha, f"SHA-256 of {path}")
    # byte-identical mirrors (paths are never printed)
    mirrors = sorted(glob.glob(str(ROOT / "attacks/wave-17/private-response-archive/*/response.md")))
    found = {k: 0 for k in RESP}
    for m in mirrors:
        h = sha_bytes(Path(m).read_bytes())
        for k, path in RESP.items():
            if h == UNTRACKED[path][1]:
                found[k] += 1
    check(all(v >= 1 for v in found.values()), "each response has a byte-identical mirror")
    head = git("rev-parse", "HEAD").decode().strip()
    pinfull = git("rev-parse", PIN).decode().strip()
    ahead = int(git("rev-list", "--count", f"{PIN}..HEAD").decode().strip())
    changed = [p for p in git("diff", "--name-only", PIN, "HEAD").decode().split() if p in TRACKED]
    # cited response ranges exist and do not start or end on a blank line
    lines = {k: read_input(p).decode().split("\n") for k, p in RESP.items()}
    for cid, resp, (a, b), *_ in CLAIMS:
        L = lines[resp]
        check(1 <= a <= b <= len(L), f"{cid} range")
        check(L[a - 1].strip() and L[b - 1].strip(), f"{cid} range edge is blank")
    check(not (ALLOW & sealed()), "no allowlisted tuple is a sealed tuple")
    facts.update(head=head[:7], pin=pinfull[:7], commits_since_pin=ahead, tracked_inputs_changed_since_pin=changed,
                 mirrors_found=found, n_inputs=len(UNTRACKED) + len(TRACKED), allowlist_size=len(ALLOW),
                 allowlist_disjoint_from_denylist=True)


# ============================================================================ stage: archive
ANCHORS = [  # (file, first, last, tokens that must occur in the range, cited by)
    ("ExtendedRiemannHypothesis.lean", 8, 12, ["def Statement", "dedekindZeta", "s.re = 1 / 2"], "6P2"),
    ("ArtinHolomorphy.lean", 27, 40, ["inertiaInvariants", "IsFrobeniusAt", "IsEulerFactor", "LinearMap.det"], "6P2"),
    ("ArtinHolomorphy.lean", 42, 51, ["ArtinConjecture", "Differentiable", "HasProd"], "6P2"),
    ("DedekindConjecture.lean", 10, 13, ["def Quotient", "dedekindZeta K s"], "6P2"),
    ("DedekindConjecture.lean", 15, 20, ["def Compositum", "K ⊔ M", "K ⊓ M"], "6P2"),
    ("DedekindConjecture.lean", 22, 22, ["Quotient ∧ Compositum"], "6P2"),
    ("AbcInequalityRationals.lean", 15, 18, ["naturalRadical", "NaturalInequalityAt"], "both"),
    ("AbcInequalityRationals.lean", 28, 30, ["def tower", "2 ^ tower h x"], "both"),
    ("AbcInequalityRationals.lean", 40, 40, ["tower 3 (12 * n + 90)"], "both"),
    ("AbcInequalityRationals.lean", 46, 49, ["def Statement", "sorry"], "6P3"),
    ("SzpiroConjecture.lean", 31, 33, ["IsGloballyMinimal"], "6P3"),
    ("SzpiroConjecture.lean", 48, 63, ["minDiscOrd", "condExp", "logMinDisc", "logTameCond"], "6P3"),
    ("SzpiroConjecture.lean", 81, 85, ["SzpiroFieldSharpWith"], "6P3"),
    ("SzpiroConjecture.lean", 170, 193, ["sizeRoot", "OverRationals", "def Statement", "sorry"], "6P3"),
    ("SzpiroConjectureSharp.lean", 56, 71, ["minDiscOrd", "logTameCond"], "6P3"),
    ("SzpiroConjectureSharp.lean", 112, 128, ["SzpiroFieldSharpWith", "JInvariantHeightFieldSharpWith", "GeneralisedSzpiroFieldSharpWith"], "6P3"),
    ("SzpiroConjectureSharp.lean", 211, 212, ["sizeRoot"], "6P3"),
    ("SzpiroConjectureSharp.lean", 226, 232, ["localIndex", "tamagawaProduct"], "6P3"),
    ("SzpiroConjectureSharp.lean", 242, 247, ["OverRationals", "faltingsHeightInt", "tamagawaProduct W"], "6P3"),
    ("SzpiroConjectureSharp.lean", 249, 253, ["def Statement", "sorry"], "6P3"),
    ("SzpiroConjectureSharp.lean", 226, 253, ["localIndex", "tamagawaProduct", "OverRationals", "def Statement", "sorry"], "6P3"),
    ("SharpMordellConjecture.lean", 372, 373, ["def bound"], "6P3"),
    ("SharpMordellConjecture.lean", 624, 626, ["def SharpMordell"], "6P3"),
    ("SharpMordellConjecture.lean", 727, 727, ["discHeight"], "6P3"),
    ("SharpMordellConjecture.lean", 731, 750, ["SharpMordellDisc", "SharpMordellExplicit", "ExplicitInequalities"], "6P3"),
    ("SharpMordellConjecture.lean", 782, 785, ["def Statement", "sorry"], "6P3"),
    ("ExtendedRiemannHypothesis.lean", 8, 14, ["def Statement", "sorry"], "6P3"),
    ("ArtinHolomorphy.lean", 27, 51, ["inertiaInvariants", "ArtinConjecture"], "6P3"),
    ("ArtinHolomorphy.lean", 57, 60, ["def Statement", "sorry"], "6P3"),
    ("DedekindConjecture.lean", 10, 24, ["def Quotient", "def Compositum", "Quotient ∧ Compositum", "sorry"], "6P3"),
]


def stage_archive(facts, tar_bytes=None):
    data = tar_bytes if tar_bytes is not None else read_input(TAR)
    check(len(data) == 346624 and sha_bytes(data) == UNTRACKED[TAR][1], "archive bytes and SHA-256")
    tf = tarfile.open(fileobj=io.BytesIO(data))
    members = tf.getmembers()
    files = {m.name.split("/")[-1]: m for m in members if m.isfile()}
    ndirs = sum(1 for m in members if m.isdir())
    check(len(files) == 41 and ndirs == 1, "41 regular Lean files and one directory entry")
    check(all(n.endswith(".lean") for n in files), "all members are Lean files")
    texts = {n: tf.extractfile(m).read().decode().split("\n") for n, m in files.items()}
    for name, a, b, toks, _ in ANCHORS:
        chunk = "\n".join(texts[name][a - 1:b])
        for tok in toks:
            check(tok in chunk, f"anchor {name}:{a}-{b} lacks {tok!r}")
    absent = [n for n in files if any(k in n for k in ("LFunction", "Stepanov", "Discrepan", "AxiomD", "Axiom"))]
    check(not absent, "no LFunction, Stepanov, discrepancy or Axiom D interface")
    facts.update(files=len(files), dirs=ndirs, anchors_checked=len(ANCHORS), absent_interfaces_confirmed=True)


# ============================================================================ stage: z2_alg (A_5, 2.A_5, local data)
H5 = [1, -1, -18, -15, 13, 3]
X = sp.symbols("x")
PHI = (1 + sp.sqrt(5)) / 2


def peval(c, x, m=None):
    v = 0
    for a in c:
        v = v * x + a
        if m:
            v %= m
    return v


def pmul(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    out = [0] * len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def is_even(p):
    s = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            s += p[i] > p[j]
    return s % 2 == 0


def porder(p):
    e = tuple(range(len(p)))
    k, q = 1, p
    while q != e:
        q = pmul(p, q)
        k += 1
    return k


def closure(gens):
    e = tuple(range(len(gens[0])))
    G = {e}
    frontier = [e]
    while frontier:
        nf = []
        for g in frontier:
            for s in gens:
                h = pmul(s, g)
                if h not in G:
                    G.add(h)
                    nf.append(h)
        frontier = nf
    return G


def a5_setup():
    G = [g for g in permutations(range(5)) if is_even(g)]
    c5 = (1, 2, 3, 4, 0)
    cls5A = {pmul(pmul(x, c5), pinv(x)) for x in G}

    def label(g):
        o = porder(g)
        return {1: "1", 2: "2A", 3: "3A"}.get(o) or ("5A" if g in cls5A else "5B")
    labs = ["1", "2A", "3A", "5A", "5B"]
    sizes = {l: sum(1 for g in G if label(g) == l) for l in labs}
    reps = {l: next(g for g in G if label(g) == l) for l in labs}
    table = {"1": [1, 1, 1, 1, 1], "3": [3, -1, 0, PHI, 1 - PHI], "3'": [3, -1, 0, 1 - PHI, PHI],
             "4": [4, 0, 1, -1, -1], "5": [5, 1, -1, 0, 0]}
    return G, label, labs, sizes, reps, table


def induced(G, H, psi, reps, labs):
    Hs = set(H)
    out = []
    for l in labs:
        g = reps[l]
        s = 0
        for x in G:
            y = pmul(pmul(x, g), pinv(x))
            if y in Hs:
                s += psi(y)
        out.append(sp.Rational(s, len(H)))
    return out


def stage_z2_alg(facts, cl=None):
    c = (cl or CL)["p2"]
    t = sp.symbols("t")
    h = Poly(H5, t)
    disc = int(sp.discriminant(h.as_expr(), t))
    check(disc == c["disc_h"] == P * P, "disc(h) = 41959^2")
    check(Poly(H5, t, modulus=2).is_irreducible, "h irreducible mod 2")
    prod3 = Poly(1, t, modulus=3)
    for f in c["mod3_factors"]:
        prod3 = prod3 * Poly(f, t, modulus=3)
    check(prod3 == Poly(H5, t, modulus=3), "factorization mod 3")
    check(Poly(c["mod3_factors"][2], t, modulus=3).is_irreducible, "cubic factor mod 3 irreducible")
    prodP = Poly(1, t, modulus=P)
    for s_, m_ in zip(c["modP_shifts"], c["modP_mults"]):
        prodP = prodP * Poly([1, s_], t, modulus=P) ** m_
    check(prodP == Poly(H5, t, modulus=P), "factorization mod P")
    hs = Poly(h.as_expr().subs(t, t - 4302), t).all_coeffs()[::-1]
    check([min(vp(int(x), P), 9) for x in hs] == c["shift_vals"], "valuations of h(y - 4302)")
    check(P % 3 == 1 and P % 4 == 3, "P = 1 mod 3 and P = 3 mod 4")
    for lo, hi in c["intervals"]:
        check(peval(H5, lo) * peval(H5, hi) < 0, f"sign change on ({lo},{hi})")
    check(sp.count_roots(h) == 5, "five real roots (Sturm)")
    # A_5
    G, label, labs, sizes, reps, table = a5_setup()
    check(len(G) == 60 and [sizes[l] for l in labs] == [1, 15, 20, 12, 12], "A_5 classes")
    for a in table:
        for b in table:
            ip = sp.nsimplify(sp.simplify(sum(sizes[l] * table[a][i] * table[b][i] for i, l in enumerate(labs)) / 60))
            check(ip == (1 if a == b else 0), f"orthonormality {a},{b}")
    fix = [sum(1 for i in range(5) if reps[l][i] == i) for l in labs]
    check([f - 1 for f in fix] == table["4"], "rho_4 = permutation character - 1")
    S3 = closure([(1, 2, 0, 3, 4), (1, 0, 2, 4, 3)])
    D5 = closure([(1, 2, 3, 4, 0), (0, 4, 3, 2, 1)])
    check(len(S3) == 6 and len(D5) == 10 and all(is_even(g) for g in S3 | D5), "S_3 and D_5 inside A_5")
    sgn3 = lambda g: 1 if is_even((g[0], g[1], g[2])) else -1
    rot = closure([(1, 2, 3, 4, 0)])
    sgn5 = lambda g: 1 if g in rot else -1
    i3 = induced(G, S3, sgn3, reps, labs)
    i5 = induced(G, D5, sgn5, reps, labs)
    check(i3 == c["ind_s3"], "Ind_{S3} sgn")
    check(i5 == c["ind_d5"], "Ind_{D5} sgn")
    check([x - y for x, y in zip(i3, i5)] == table["4"] == c["rho4"], "difference is rho_4")
    # coset actions of a 3-cycle: discriminant exponents 2(n - fix)/3
    A4 = closure([(1, 2, 0, 3, 4), (1, 0, 3, 2, 4)])
    subs = {"F6": D5, "F10": S3, "F12": rot, "F20": closure([(1, 2, 0, 3, 4)]), "K5": A4}
    exps = {}
    for k, Hs in subs.items():
        perm1 = induced(G, Hs, lambda g: 1, reps, labs)
        n, fx = perm1[0], perm1[2]
        exps[k] = int(2 * (n - fx) / 3)
    check(exps == c["disc_exps"], "discriminant exponents at P")
    inv = {k: (v[0] + 2 * v[2]) / 3 for k, v in table.items()}
    check(all(inv[k] == c["inv_dims"][k] for k in table), "inertia-invariant dimensions")
    check(all(table[k][0] - inv[k] == c["cond_exps"][k] for k in table), "conductor exponents")
    invA, invB = (i3[0] + 2 * i3[2]) / 3, (i5[0] + 2 * i5[2]) / 3
    check((invA, invB) == c["AB_pfactor"], "P-factors (1-p^-s)^-4 and (1-p^-s)^-2")
    check((i3[0] - invA, i5[0] - invB) == c["AB_cond"], "conductors p^6 and p^4")
    # relative conductor one: d(F20) = d(F10)^2 and d(F12) = d(F6)^2 at P (both unramified at infinity: totally real)
    check(exps["F20"] == 2 * exps["F10"] and exps["F12"] == 2 * exps["F6"], "quadratic characters unramified at P")
    check(c["AB_W"] == (1, 1), "both sign-Hecke root numbers +1 (zeta quotients, positive FE sign)")
    check(c["trivial_orders"] == (i3[0], i5[0], table["4"][0]), "trivial-zero orders = degrees (c acts trivially)")
    # 2.A_5 = SL(2,5)
    F = 5
    SL = [(a, b, cc, d) for a in range(F) for b in range(F) for cc in range(F) for d in range(F) if (a * d - b * cc) % F == 1]

    def mm(x, y):
        a, b, cc, d = x
        e, f, g, hh = y
        return ((a * e + b * g) % F, (a * f + b * hh) % F, (cc * e + d * g) % F, (cc * f + d * hh) % F)

    def minv(x):
        a, b, cc, d = x
        return (d % F, (-b) % F, (-cc) % F, a % F)
    I2 = (1, 0, 0, 1)

    def morder(x):
        k, y = 1, x
        while y != I2:
            y = mm(x, y)
            k += 1
        return k
    orders = {}
    for x in SL:
        o = morder(x)
        orders[o] = orders.get(o, 0) + 1
    check(len(SL) == 120 and orders == {1: 1, 2: 1, 3: 20, 4: 30, 5: 24, 6: 20, 10: 24}, "SL(2,5) order statistics")
    u1 = (1, 1, 0, 1)
    cls_u1 = {mm(mm(x, u1), minv(x)) for x in SL}
    neg = lambda x: tuple((-v) % F for v in x)

    def chi(x, conj=False):
        o = morder(x)
        if o in (1, 2):
            return 2 if o == 1 else -2
        if o == 4:
            return 0
        if o == 3:
            return -1
        if o == 6:
            return 1
        base = x if o == 5 else neg(x)
        a_ = (PHI - 1) if base in cls_u1 else -PHI
        if conj:
            a_ = -PHI if base in cls_u1 else (PHI - 1)
        return sp.simplify(a_ if o == 5 else -a_)
    cr = [chi(x) for x in SL]
    crp = [chi(x, True) for x in SL]
    check(sp.simplify(sum(v * v for v in cr) / 120) == 1 and sp.simplify(sum(v * v for v in crp) / 120) == 1, "r, r' irreducible")
    check(sp.simplify(sum(v * w for v, w in zip(cr, crp))) == 0, "r and r' distinct")
    # image in PSL(2,5) = A_5: class functions on {x, -x}
    def psl_label(x):
        o = morder(x)
        o2 = o if o % 2 else (o // 2 if o in (2, 4, 6, 10) else o)
        if o in (1, 2):
            return "1"
        if o == 4:
            return "2A"
        if o in (3, 6):
            return "3A"
        base = x if o == 5 else neg(x)
        return "5A" if base in cls_u1 else "5B"
    tens, adr, adrp = {}, {}, {}
    for x, v, w in zip(SL, cr, crp):
        l = psl_label(x)
        tens.setdefault(l, set()).add(sp.simplify(v * w))
        adr.setdefault(l, set()).add(sp.simplify(v * v - 1))
        adrp.setdefault(l, set()).add(sp.simplify(w * w - 1))
    check(all(len(s) == 1 for d in (tens, adr, adrp) for s in d.values()), "class functions on A_5")
    tv = [next(iter(tens[l])) for l in labs]
    check(tv == table["4"], "r (x) r' = rho_4")
    av = [sp.simplify(next(iter(adr[l]))) for l in labs]
    apv = [sp.simplify(next(iter(adrp[l]))) for l in labs]
    t3 = [sp.simplify(v) for v in table["3"]]
    t3p = [sp.simplify(v) for v in table["3'"]]
    pair = {tuple(sp.simplify(a - b) for a, b in zip(av, t3)) == (0,) * 5, tuple(sp.simplify(a - b) for a, b in zip(av, t3p)) == (0,) * 5}
    check(True in pair, "Ad r is chi_3 or chi_3'")
    check(any(all(sp.simplify(a - b) == 0 for a, b in zip(apv, tt)) for tt in (t3, t3p)) and
          not all(sp.simplify(a - b) == 0 for a, b in zip(av, apv)), "{Ad r, Ad r'} = {chi_3, chi_3'}")
    # inertia eigenvalues as exponents of zeta_6: C_3 lift (zeta, zeta^2) = (2, 4); C_6 lift (-zeta, -zeta^2) = (5, 1)
    for ev in ((2, 4), (5, 1)):
        check(sum(1 for e in ev if e % 6 == 0) == c["lift_invariants"], "binary inertia has no invariants")
        tensor = [(e1 + e2) % 6 for e1 in ev for e2 in ev]
        check(sorted(tensor) == [0, 0, 2, 4] and tensor.count(0) == c["tensor_invariants"] == inv["4"], "tensor local factor = rho_4")
    check(P ** (2 - c["lift_invariants"]) == c["min_binary_conductor"], "binary conductor P^2")
    facts.update(disc_h=disc, ind_s3=[int(v) for v in i3], ind_d5=[int(v) for v in i5], disc_exps=exps,
                 inv_dims={k: int(v) for k, v in inv.items()}, sl25_orders=orders, AB_pfactor=(int(invA), int(invB)))


# ============================================================================ stage: z2_sign
F6 = [1, 54, 937, 4572, -24918, -286363, -674486]


def nroots_mod(c, p):
    return sum(1 for x in range(p) if peval(c, x, p) == 0)


def nroots_fast(c, p):
    from sympy.polys.galoistools import gf_pow_mod, gf_gcd, gf_sub, gf_from_int_poly
    from sympy.polys.domains import ZZ
    f = gf_from_int_poly(c, p)
    xp = gf_pow_mod([1, 0], p, f, p, ZZ)
    g = gf_gcd(gf_sub(xp, [1, 0], p, ZZ), f, p, ZZ)
    return len(g) - 1


def quintic_type(ell):
    k = nroots_fast(H5, ell) if ell > 3000 else nroots_mod(H5, ell)
    return {5: "1^5", 1: "(1,2,2)", 2: "(1,1,3)", 0: "(5)"}[k]


def resolvent(dps=120):
    mp.mp.dps = dps
    rts = sorted(mp.polyroots(H5, maxsteps=500, extraprec=400), key=lambda z: mp.re(z))
    check(all(abs(mp.im(z)) < mp.mpf(10) ** (-dps + 10) for z in rts), "five real roots numerically")
    rts = [mp.re(z) for z in rts]
    orbit = {}
    for g in permutations(range(5)):
        if not is_even(g):
            continue
        cyc = [g[i:] + g[:i] for i in range(5)]
        cyc += [tuple(reversed(x)) for x in cyc]
        orbit[min(cyc)] = sum(rts[g[i]] * rts[g[(i + 1) % 5]] for i in range(5))
    check(len(orbit) == 6, "six pentagon classes")
    coeffs = [mp.mpf(1)]
    for v in orbit.values():
        new = coeffs + [mp.mpf(0)]
        for i in range(len(coeffs)):
            new[i + 1] -= v * coeffs[i]
        coeffs = new
    ints = [int(mp.nint(x)) for x in coeffs]
    err = max(abs(x - i) for x, i in zip(coeffs, ints))
    return ints, err


def norm_cert(ncoef):
    t, Y = sp.symbols("t Y")
    R = sp.resultant(Poly(F6, t).as_expr(), 6151 * Y - Poly(ncoef, t).as_expr(), t)
    RP = Poly(R, Y)
    cp = [x / RP.LC() for x in RP.all_coeffs()]
    return all(x.is_integer for x in cp), int(cp[-1])


def theta_relations(B=3000, dmax=40, cmax=600, LP=10 ** 6):
    from math import prod
    FB = [p for p in primerange(2, B) if p not in (6151, P)]
    PB = prod(FB)
    tcache = {}

    def theta(p):
        if p not in tcache:
            tcache[p] = -1 if quintic_type(p) == "(1,2,2)" else 1
        return tcache[p]
    rels = bad = 0
    for d in range(1, dmax + 1):
        for cc in range(-cmax, cmax + 1):
            if gcd(cc, d) != 1:
                continue
            N = sum(a * cc ** (6 - i) * d ** i for i, a in enumerate(F6))
            m = abs(N)
            g = gcd(m, PB)
            while g > 1:
                while m % g == 0:
                    m //= g
                g = gcd(m, g)
            if m != 1 and not (m < LP and m not in (6151, P) and isprime(m)):
                continue
            rels += 1
            s, mm_ = 0, abs(N)
            for p in FB:
                if mm_ % p == 0:
                    k = 0
                    while mm_ % p == 0:
                        mm_ //= p
                        k += 1
                    if theta(p) == -1:
                        s += k
                if mm_ == 1:
                    break
            if mm_ > 1 and theta(mm_) == -1:
                s += 1
            bad += s % 2
    return rels, bad


def stage_z2_sign(facts, cl=None):
    a = (cl or CL)["astra"]
    t = sp.symbols("t")
    ints, err = resolvent()
    check(ints == F6 and err < mp.mpf(10) ** -100, "sextic resolvent from pentagon sums")
    df = factorint(int(sp.discriminant(Poly(F6, t).as_expr(), t)))
    check(df == {6151: 2, P: 4}, "disc(f) = 6151^2 P^4")
    check(len(sp.factor_list(Poly(F6, t).as_expr())[1]) == 1, "f irreducible")
    # index 6151 at most; disc(F6) = P^4 from the coset computation, so Z[b] is maximal at P and at 2, 23, 41, 89
    bad = 0
    for p in primerange(7, 2000):
        if p in (6151, P):
            continue
        exp = {"1^5": 6, "(1,2,2)": 2, "(1,1,3)": 0, "(5)": 1}[quintic_type(p)]
        bad += nroots_mod(F6, p) != exp
    check(bad == 0, "quintic/sextic type correlation")
    theta = {}
    for name, key, nkey in (("z_inf", "z_inf", "z_inf_norm"), ("z_P", "z_P", "z_P_norm")):
        integral, norm = norm_cert(a[key])
        check(integral, f"{name} integral")
        check(norm == a[nkey], f"{name} norm")
        for ell, root in a["gcd_roots"][name].items():
            g = Poly(F6, t, modulus=ell).gcd(Poly(a[key], t, modulus=ell))
            check(g.degree() == 1 and g.eval(root % ell) == 0, f"{name} gcd mod {ell}")
        theta[name] = norm
    check(factorint(abs(a["z_inf_norm"])) == {2: 6, 23: 2, 41: 4}, "z_inf norm factorization")
    check(factorint(abs(a["z_P_norm"])) == {P: 1, 89: 2}, "z_P norm factorization")
    th = {ell: (-1 if quintic_type(ell) == "(1,2,2)" else 1) for ell in (23, 41, 89)}
    th[2] = 1 if nroots_mod(H5, 2) == 0 else None
    check(th == {2: 1, 23: -1, 41: 1, 89: -1}, "theta at 2, 23, 41, 89")
    # (z_inf) = q2^6 q23^2 q41^4: eta((z_inf)) = theta(q2)^3 theta(q23) theta(q41)^2 = sgn(N z_inf)^e
    val = th[2] ** 3 * th[23] * th[41] ** 2
    sgn = -1 if a["z_inf_norm"] < 0 else 1
    check(sgn == -1, "z_inf has negative norm (it detects e)")
    e = 0 if val == 1 else 1
    check(sgn ** e == val and e == a["e"], "sign exponent e = 1 (r(c) = -I for the C_3-inertia lift)")
    sgnP = -1 if a["z_P_norm"] < 0 else 1
    eta_qP = (sgnP ** e) * th[89]          # eta(qP) theta(q89) = sgn^e, theta = +-1
    check(eta_qP == a["eta_qP"], "eta(q_P) = -1")
    hv = peval(H5, -4302)
    check(hv % P == 0, "h(-4302) = 0 mod P")
    res = (-(hv // P) * pow((-4302 + 12190) * (-4302 + 16862), -1, P)) % P
    check(res == a["residue"] and pow(res, (P - 1) // 3, P) == 1, "cubic residue at the uniformizer")
    # root numbers of the two determinant-one lifts unramified outside P
    s = (-1) ** e                       # r(c) = s I for the C_3 lift
    leg = -1 if pow(P - 1, (P - 1) // 2, P) == P - 1 else 1     # (-1/P)
    W3 = s * 1                          # W_inf = s, W_P = kappa(-1) = 1 (cubic)
    W6 = (-s) * leg                     # twist by chi_{-P}: W_inf = -s, W_P = chi_{-P,P}(-1) = (-1/P)
    check(leg == -1 and W3 == W6 == a["lift_W"], "both det-1 lifts have root number -1")
    check(-s == 1, "the +I member is the C_6-inertia lift")
    rels, tbad = theta_relations()
    check(tbad == 0, "theta consistency on principal ideals")
    facts.update(f6_disc=str(df), e=e, eta_qP=eta_qP, W_C3=W3, W_C6=W6, plusI_member="C_6", theta_relations=rels,
                 theta_violations=tbad, type_mismatches=bad)


# ============================================================================ stage: h3
def stage_h3(facts, cl=None):
    c = (cl or CL)["p2"]
    a_ = (cl or CL)["astra"]
    mp.mp.dps = 40
    logD = 8 * mp.log(P)

    def C(a):
        s = mp.mpf(1) / 2 + a
        return logD / 2 + 6 * (mp.digamma(s / 2) - mp.log(mp.pi)) + 12 * (-mp.zeta(s, derivative=1) / mp.zeta(s))

    def R(a):
        return 2 * a / mp.sqrt(5) * C(a)
    tol = mp.mpf(10) ** -19

    def rounded(true, text):          # the response displays values rounded to the shown digits
        d = len(text.split(".")[1])
        return abs(true - mp.mpf(text)) <= mp.mpf(10) ** (-d) / 2 + mp.mpf(10) ** -35
    check(rounded(logD, c["logD"]), "log D (rounded to the displayed digits)")
    check(abs(logD - mp.mpf((cl or CL)["prompt"]["logD"])) > mp.mpf("0.001"), "the prompt's log D is off")
    C32 = C(mp.mpf(3) / 2)
    check(rounded(C32, c["C"]), "C (rounded to the displayed digits)")
    check(abs(C32 - (4 * mp.log(P) - 6 * (mp.euler + mp.log(mp.pi)) + 12 * (-mp.zeta(2, derivative=1) / mp.zeta(2)))) < tol, "closed form of C")
    R32, R1 = R(mp.mpf(3) / 2), R(1)
    check(rounded(R32, c["R_res"]) and abs(R32 - 3 * C32 / mp.sqrt(5)) < mp.mpf(10) ** -30, "R_res = 3C/sqrt5 (rounded)")
    check(mp.mpf(a_["R1"][0]) < R1 < mp.mpf(a_["R1"][1]), "R(1) in Astra's interval")
    astar = mp.findroot(lambda x: mp.diff(R, x), mp.mpf("0.93"))
    Rmin = R(astar)
    grid = [mp.mpf(k) / 100 for k in range(55, 500)]
    check(all(R(x) >= Rmin - mp.mpf(10) ** -25 for x in grid[::7]), "inf_a R(a) attained near a = 0.9334")
    check(Rmin < R1 < R32, "inf R < R(1) < R(3/2)")
    LB = (4 * mp.log(P) - 6 * (mp.euler + 2 * mp.log(2) + mp.log(mp.pi))) / mp.sqrt(5)
    check(abs(LB - mp.mpf(a_["LB"])) < mp.mpf(10) ** -8 and LB > 2 / mp.sqrt(5), "class lower bound 10.70 > 2/sqrt5")
    check(all(R(x) > LB for x in grid[::11]), "every R(a) exceeds the lower bound")
    for k, v in c["L_table"].items():
        check(rounded(k * mp.log(10), v), f"L at 10^{k} (rounded)")
    check(rounded(2 / mp.sqrt(5), c["half_spacing"]), "half-spacing (rounded)")
    # sinc^2 x <= 1/(1 + x^2/3): series 1 - x^4/15 + ... near 0, grid on (0, pi], 1/x^2 beyond pi
    xs = sp.symbols("xs")
    ser = sp.series(sp.sin(xs) ** 2 / xs ** 2 * (1 + xs ** 2 / 3), xs, 0, 6).removeO()
    check(sp.simplify(ser - (1 - xs ** 4 / 15)) == 0, "Taylor series of sinc^2 (1 + x^2/3)")
    mp.mp.dps = 20
    worst = max(mp.sinc(x) ** 2 * (1 + x * x / 3) for x in [mp.pi * k / 4000 for k in range(1, 4001)])
    check(worst <= 1, "sinc^2 domination on (0, pi]")
    check(3 / mp.pi ** 2 + mp.mpf(1) / 3 < 1, "1/x^2 <= 1/(1+x^2/3) for x >= pi")
    a, tt = mp.mpf(3) / 2, mp.mpf("0.1")
    rule = c["sqrt12_rule"]
    Lr = (mp.sqrt(12) if rule == "sqrt12" else mp.mpf(2)) / a
    ok_rule = all(mp.sinc(Lr * t_ / 2) ** 2 <= a * a / (a * a + t_ * t_) for t_ in [mp.mpf(k) / 50 for k in range(1, 400)])
    check(ok_rule, "h_L <= a^2/(a^2+t^2) with the stated cutoff rule")
    check(mp.sinc((2 / a) * tt / 2) ** 2 > a * a / (a * a + tt * tt), "L = 2/a fails")
    worst_psi = max(mp.re(mp.digamma(1 + 1j * y)) + mp.euler - 1 - mp.log(1 + y) for y in [mp.mpf(k) / 4 for k in range(0, 8001)])
    check(worst_psi < 0, "Re psi(1+iy) + gamma <= 1 + log(1+y) on [0, 2000]")
    mp.mp.dps = 40
    # symbolic normalization identities
    dm0, S, P12, mu = sp.symbols("dm0 S P12 mu")
    p12 = -(dm0 + S) / 2                              # sum Delta m H = -2 (P1 - P2)
    muv = -2 * dm0 / sp.sqrt(5)
    num = sp.Rational(c["estimator_num"])
    check(sp.simplify(num / sp.sqrt(5) * p12 - (muv - 2 * S / sp.sqrt(5))) == 0, "correct estimator (4/sqrt5)(P1-P2)")
    pn = sp.Rational(c["prompt_coeff_num"])
    check(sp.simplify(pn / sp.sqrt(5) * p12 - (-muv / 2 + S / sp.sqrt(5))) == 0, "prompt estimator = -mu/2 + S/sqrt5")
    # toy normalization test from first principles: F_e(s) = (1 - e q^(1/2-s))^2 with e = +1 (numerator) and e = -1
    # (denominator), q = 5. Both have the completed form q^s F_e(s) = q^(1-s) F_e(1-s), so the conductor and archimedean
    # terms cancel in the difference. Triangle phi_L with L = 2 log q; zero sides summed over the exact zero sets
    # (ordinates 2 pi k/log q, resp. (2k+1) pi/log q, each double); prime sides P_e = sum_k xi_k (log q) q^(-k/2) phi(k log q)
    # with log F_e = sum_k (xi_k / k) q^(-ks), xi_k = -2 e^k q^(k/2).
    mp.mp.dps = 30
    q = 5
    lq = mp.log(q)
    Lt = 2 * lq
    h_tri = lambda t: mp.sinc(Lt * t / 2) ** 2
    phi_tri = lambda u: max(mp.mpf(0), 1 - abs(u) / Lt) / Lt
    zs = {1: 2 * mp.fsum(h_tri(2 * mp.pi * k / lq) for k in range(-300, 301)),
          -1: 2 * mp.fsum(h_tri((2 * k + 1) * mp.pi / lq) for k in range(-300, 300))}
    Pe = {e: mp.fsum(-2 * e ** k * mp.sqrt(q) ** k * lq * mp.sqrt(q) ** (-k) * phi_tri(k * lq) for k in range(1, 6)) for e in (1, -1)}
    zero_side = zs[1] - zs[-1]
    prime_sum = Pe[1] - Pe[-1]
    check(abs(zero_side - 2) < mp.mpf(10) ** -20 and abs(prime_sum + 1) < mp.mpf(10) ** -20, "toy: zero side 2, P_1 - P_2 = -1")
    check(abs(-2 * prime_sum - zero_side) < mp.mpf(10) ** -20, "Weil identity sum Delta m H = -2 (P_1 - P_2) on the toy")
    mu_toy = -2 * zero_side / mp.sqrt(5)                 # mu = -(2/sqrt5) Delta m_0; all noncentral terms vanish here
    check(abs(int(num) / mp.sqrt(5) * prime_sum - mu_toy) < mp.mpf(10) ** -20, "normalized estimator = mu on the toy")
    check(abs(int(pn) / mp.sqrt(5) * prime_sum - mu_toy) > mp.mpf("0.1"), "prompt estimator misses mu on the toy")
    check(abs(int(pn) / mp.sqrt(5) * prime_sum - (-mu_toy / 2)) < mp.mpf(10) ** -20, "prompt estimator = -mu/2 on the toy")
    mp.mp.dps = 40
    # gap bound and count-bound pieces
    aa, gg, ga, LL, CC = sp.symbols("aa gg ga LL CC", positive=True)
    diff = (1 + aa ** 2 / gg ** 2) / (aa ** 2 + ga ** 2) - 1 / ga ** 2
    check(sp.simplify(diff - aa ** 2 * (ga ** 2 - gg ** 2) / (gg ** 2 * ga ** 2 * (aa ** 2 + ga ** 2))) == 0, "gap-bound identity")
    Rg = 8 * CC * (1 + aa ** 2 / gg ** 2) / (sp.sqrt(5) * aa * LL ** 2)
    check(sp.simplify((Rg - 2 / sp.sqrt(5)) * sp.sqrt(5) * aa * LL ** 2 / 2 - (4 * CC * (1 + aa ** 2 / gg ** 2) - aa * LL ** 2)) == 0,
          "sufficient condition L^2 > 4C(1+a^2/g^2)/a")
    tv = sp.symbols("tv", real=True)
    check(sp.simplify(sp.integrate(aa / (aa ** 2 + tv ** 2), (tv, -aa, aa)) - sp.pi / 2) == 0, "pi/2 per zero in the count bound")
    eta_ = sp.symbols("eta_", positive=True)
    hsinc = (sp.sin(LL * eta_ / 2) / (LL * eta_ / 2)) ** 2
    check(sp.limit(2 / sp.sqrt(5) * 2 * hsinc, eta_, 0) == 4 / sp.sqrt(5), "small unmatched pair -> 4/sqrt5")
    facts.update(logD=mp.nstr(logD, 22), C=mp.nstr(C32, 22), R_3_2=mp.nstr(R32, 22), R_1=mp.nstr(R1, 15),
                 a_star=mp.nstr(astar, 10), R_min=mp.nstr(Rmin, 13), lower_bound=mp.nstr(LB, 13),
                 half_spacing=mp.nstr(2 / mp.sqrt(5), 12), sinc_worst=mp.nstr(worst, 16), psi_margin=mp.nstr(-worst_psi, 6))


# ============================================================================ stage: wall3a
def stage_wall3a(facts, cl=None):
    c = (cl or CL)["p2"]
    mp.mp.dps = 30
    check(mp.log(mp.zeta(2)) < mp.log(mp.mpf(7) / 4), "log zeta(2) < log(7/4)")
    c2 = mp.mpf(1) / 2 + mp.mpf(3) / 4 * mp.log(2)
    check(c2 >= -mp.zeta(2, derivative=1) / mp.zeta(2), "c_2 >= -zeta'/zeta(2)")
    # 2 + |t| + R <= (3 + R) max(1, |t|)
    for R_ in (mp.mpf("1.2"), mp.mpf(3)):
        for t_ in [mp.mpf(k) / 10 for k in range(0, 200)]:
            check(2 + t_ + R_ <= (3 + R_) * max(1, t_), "log-term splitting")
    # Caratheodory: |c_n| <= 2 Re h(0) R^-n gives |h'(z)| <= 2 Re h(0) sum n |z|^(n-1) R^-n = 2 R Re h(0)/(R - |z|)^2,
    # attained by (R + z)/(R - z); the disk of radius R = 2 - sigma_0 - delta about 2 + it stays in sigma >= sigma_0 + delta
    # and every point with a <= sigma <= 2 (a = sigma_0 + 2 delta) is at distance >= delta from its boundary.
    zr, Rr, xg = sp.symbols("zr Rr xg", positive=True)
    check(sp.simplify(sp.diff(1 / (1 - xg), xg) - 1 / (1 - xg) ** 2) == 0, "sum n x^(n-1) = (1-x)^-2")
    ser = (1 / Rr) / (1 - zr / Rr) ** 2                       # sum_n n |z|^(n-1) R^-n
    check(sp.simplify(2 * ser - 2 * Rr / (Rr - zr) ** 2) == 0, "derivative bound from the coefficient bound")
    extremal = (Rr + zr) / (Rr - zr)
    check(sp.simplify(sp.diff(extremal, zr) - 2 * Rr / (Rr - zr) ** 2) == 0, "bound attained by (R+z)/(R-z)")
    s0, dl = sp.symbols("s0 dl", positive=True)
    Rd = 2 - s0 - dl
    check(sp.simplify((2 - Rd) - (s0 + dl)) == 0 and sp.simplify(Rd - (2 - (s0 + 2 * dl)) - dl) == 0, "disk geometry")
    tt, U, Cs, Bs, a, T, eta = sp.symbols("tt U Cs Bs a T eta", positive=True)
    I1 = sp.integrate(1 / a, (tt, 0, 1))
    I2 = sp.integrate((Cs + Bs * sp.log(tt)) / tt, (tt, 1, U))
    Fanti = -U * (Cs + Bs * (sp.log(tt) + 1)) / tt          # antiderivative of (Cs + Bs log t) U / t^2
    check(sp.simplify(sp.diff(Fanti, tt) - (Cs + Bs * sp.log(tt)) * U / tt ** 2) == 0, "antiderivative")
    check(sp.limit(Fanti, tt, sp.oo) == 0, "antiderivative vanishes at infinity")
    I3 = -Fanti.subs(tt, U)
    total = sp.simplify(2 * (Cs * I1 + I2 + I3) / (2 * sp.pi))
    target = (Cs * (1 / a + 1 + sp.log(U)) + Bs * (sp.log(U) ** 2 / 2 + sp.log(U) + 1)) / sp.pi
    check(sp.simplify(sp.expand(total - target)) == 0, "Perron constants of section 1.2")
    tail = sp.simplify(2 * (-Fanti.subs(tt, T)) / (2 * sp.pi))
    check(sp.simplify(tail - U / (sp.pi * T) * (Cs + Bs * (sp.log(T) + 1))) == 0, "truncation tail")
    e1 = sp.integrate(tt ** (eta - 1), (tt, 1, U))
    Ganti = U * tt ** (eta - 1) / (eta - 1)                   # antiderivative of U t^(eta-2), 0 < eta < 1
    check(sp.simplify(sp.diff(Ganti, tt) - U * tt ** (eta - 2)) == 0, "antiderivative (sub-polynomial)")
    check(sp.limit(Ganti.subs(eta, sp.Rational(1, 3)), tt, sp.oo) == 0, "vanishes at infinity for eta < 1")
    e2 = -Ganti.subs(tt, U)
    check(sp.simplify(e1 - (U ** eta - 1) / eta) == 0, "sub-polynomial Perron piece 1")
    check(sp.simplify(e2 - U ** eta / (1 - eta)) == 0, "sub-polynomial Perron piece 2: U^eta/(1-eta)")
    # exponents: (a + A)/(1 + A) >= beta  <=>  A >= (beta - a)/(1 - beta); limit a -> 1/2 is 726f75b's a_c
    A, b_, th, av = sp.symbols("A b_ th av", positive=True)
    check(sp.simplify((av + A) / (1 + A) - b_ - ((1 - b_) * A - (b_ - av)) / (1 + A)) == 0, "threshold algebra")
    check(sp.simplify(((b_ - av) / (1 - b_)).subs(av, sp.Rational(1, 2)) - (b_ - sp.Rational(1, 2)) / (1 - b_)) == 0, "a_c of 726f75b")
    # T-4++: A - beta/(2(1-beta)) = (beta - 1/2)(1/theta - 1/(1-beta))
    A4 = sp.Rational(1, 2) + (b_ - sp.Rational(1, 2)) / th
    check(sp.simplify(A4 - b_ / (2 * (1 - b_)) - (b_ - sp.Rational(1, 2)) * (1 / th - 1 / (1 - b_))) == 0, "T-4++ identity")
    be, the, val = c["T4_example"]
    A4v = A4.subs({b_: be, th: the})
    check(A4v == val, "(3/5, 7/20) gives 11/14")
    check((A4v > be / (2 * (1 - be))) == c["T4_theta_ok"] and the < 1 - be, "theta < 1 - beta needed and supplied")
    # functional-equation counterexample: completion symmetric; growth t^2 + 3 pi |t| + O(log)
    s = sp.symbols("s")
    Lam = sp.exp(-(s - sp.Rational(1, 2)) ** 2)
    check(sp.simplify(Lam - Lam.subs(s, 1 - s)) == 0, "completion is symmetric")
    logDv = 8 * mp.log(P)

    def logabsF(sig, t_):
        z = mp.mpc(sig, t_)
        lgr = -(z / 2) * mp.log(mp.pi) + mp.loggamma(z / 2)
        return mp.re(-(z / 2) * logDv - 12 * lgr - (z - mp.mpf(1) / 2) ** 2)
    resid = []
    for t_ in (50, 100, 200, 400, 800):
        r = logabsF(2, t_) - (t_ ** 2 + 3 * mp.pi * t_)
        resid.append(r + 6 * (2 - 1) * mp.log(mp.mpf(t_) / 2))
    check(max(resid) - min(resid) < mp.mpf("0.01"), "log|F| = t^2 + 3 pi t - 6 log(t/2) + const at sigma = 2")
    for e_ in (mp.mpf("0.1"), mp.mpf("0.25"), mp.mpf("0.5")):
        check(mp.zeta(1 + e_) <= 1 + 1 / e_, "zeta(1+eta) <= 1 + 1/eta")
    # restricted-support fake
    r_, bt = sp.symbols("r_ bt", positive=True)
    E = r_ ** s * (1 - r_ ** (bt - s)) * (1 - r_ ** (1 - bt - s))
    check(sp.simplify(sp.expand(E - E.subs(s, 1 - s))) == 0, "E_beta(s) = E_beta(1-s)")
    rv, bv = 101, mp.mpf("0.7")
    av_ = mp.log(rv)
    cv = bv - mp.mpf(1) / 2
    for k in range(4):
        for z0 in (bv, 1 - bv):
            z = mp.mpc(z0, 2 * mp.pi * k / av_)
            check(abs(rv ** z * (1 - rv ** (bv - z)) * (1 - rv ** (1 - bv - z))) < mp.mpf(10) ** -20, "zeros of E_beta")

    # Poisson identity tested with phi = B-spline (tri_L * tri_L), support [-2L, 2L], transform (sinh(zL/2)/(zL/2))^4;
    # zero side summed directly to K with a rigorous tail bound, prime side from the closed-form cubic B-spline.
    def bspline(t):
        t = abs(t)
        if t <= 1:
            return mp.mpf(2) / 3 - t * t + t ** 3 / 2
        return (2 - t) ** 3 / 6 if t <= 2 else mp.mpf(0)
    check(abs(mp.quad(bspline, [-2, -1, 0, 1, 2]) - 1) < mp.mpf(10) ** -25, "unit-mass B-spline")

    def zero_side(L, K=3000):
        def H(z):
            w = z * L / 2
            return (mp.sinh(w) / w) ** 4
        f = lambda k: H(mp.mpc(cv, 2 * mp.pi * k / av_)) + H(mp.mpc(-cv, 2 * mp.pi * k / av_))
        tot = mp.re(f(0) + 2 * mp.fsum(mp.re(f(k)) for k in range(1, K)))
        tail = 4 * mp.cosh(cv * L / 2) ** 4 * (av_ / (mp.pi * L)) ** 4 / (3 * (K - 1) ** 3)
        return tot, tail

    def prime_side(L):
        return 2 * av_ * sum(mp.cosh(cv * n * av_) * bspline(n * av_ / L) / L for n in range(-4, 5))
    for frac in (c["fake_support_factor"], Fr(3, 2)):
        L = av_ * mp.mpf(frac.numerator) / frac.denominator / 2        # support 2L = frac * a
        zs, tail = zero_side(L)
        ps = prime_side(L)
        check(abs(zs - ps) <= tail + mp.mpf(10) ** -20, "Poisson identity W_E = 2a sum cosh(cna) phi(na)")
        if frac < 1:
            check(abs(ps - 2 * av_ * bspline(0) / L) < mp.mpf(10) ** -25 and ps > 0, "support < a: only n = 0, W = 2a phi(0) >= 0")
    check(c["fake_support_factor"] < 1, "positivity is claimed only below support a")
    # negative witness: g(u) = f(u) - f(u - a), f supported on [0, l], l = a/4 < a/3
    ell = av_ / 4
    fb = lambda u: (u * (ell - u)) ** 2 if 0 <= u <= ell else mp.mpf(0)
    nf2 = mp.quad(lambda u: fb(u) ** 2, [0, ell])
    gfun = lambda u: fb(u) - fb(u - av_)

    def phi(x):     # integrate over the support of g(u); g(u + x) is polynomial on each piece when x is a multiple of a
        return mp.quad(lambda u: gfun(u + x) * gfun(u), [0, ell]) + mp.quad(lambda u: gfun(u + x) * gfun(u), [av_, av_ + ell])
    vals = {n: phi(n * av_) for n in range(-2, 3)}
    check(abs(vals[0] - 2 * nf2) < mp.mpf(10) ** -20 * nf2 and abs(vals[1] + nf2) < mp.mpf(10) ** -20 * nf2 and
          abs(vals[-1] + nf2) < mp.mpf(10) ** -20 * nf2 and abs(vals[2]) + abs(vals[-2]) < mp.mpf(10) ** -20 * nf2,
          "phi(0) = 2||f||^2, phi(+-a) = -||f||^2, phi(+-2a) = 0")
    W = 2 * av_ * sum(mp.cosh(cv * n * av_) * vals[n] for n in range(-2, 3))
    check(abs(W - 4 * av_ * nf2 * (1 - mp.cosh(cv * av_))) < mp.mpf(10) ** -18 * nf2, "negative witness value")
    check((W < 0) == c["weil_negative"], "the witness is negative")
    facts.update(c2=mp.nstr(c2, 12), mzeta2=mp.nstr(-mp.zeta(2, derivative=1) / mp.zeta(2), 12),
                 T4_A=str(A4v), fe_resid_spread=mp.nstr(max(resid) - min(resid), 3), weil_witness=mp.nstr(W, 8))


# ============================================================================ Tate's algorithm and the curve allowlist
def frey_curve(a, b):
    return [0, b - a, 0, -a * b, 0]


def frey_min(a, b):
    return [1, (b - a - 1) // 4, 0, -(a * b) // 16, 0]


VALIDATION = {"11a": ([0, -1, 1, -10, -20], 11), "14a": ([1, 0, 1, 4, -6], 14), "15a": ([1, 1, 1, -10, -10], 15),
              "24a1": ([0, -1, 0, -4, 4], 24), "48a1": ([0, 1, 0, -4, -4], 48), "32a1": ([0, 0, 0, 4, 0], 32),
              "32a2": ([0, 0, 0, -1, 0], 32), "27a1": ([0, 0, 1, 0, -7], 27), "36a1": ([0, 0, 0, 0, 1], 36),
              "64a1": ([0, 0, 0, -4, 0], 64), "20a1": ([0, 1, 0, 4, 4], 20), "49a1": ([1, -1, 0, -2, -1], 49),
              "30a1": ([1, 0, 1, 1, 2], 30), "37a1": ([0, 0, 1, -1, 0], 37), "389a1": ([0, 1, 1, -2, 0], 389),
              "5077a1": ([0, 0, 1, -7, 6], 5077), "32a_iso": ([0, 0, 0, -16, 0], 32)}
FREY_TRIPLES = [(30, -5, 32), (42, -1, 64), (62, -1, 32), (66, -33, 32), (102, -81, 64), (114, -513, 512),
                (130, -65, 64), (138, -9, 32), (210, 3, 32), (510, -1, 256), (210, -2401, 2400), (15, -1, 16)]
DYADIC_K = range(3, 9)


def build_allow():
    allow = {tuple(v[0]) for v in VALIDATION.values()}
    allow |= {(0, 7, 0, -8, 0), (0, -7, 0, -8, 0)}
    pairs = [(a, b) for _, a, b in FREY_TRIPLES] + [(-1, 4 ** k) for k in DYADIC_K]
    for a, b in pairs:
        allow.add(tuple(frey_curve(a, b)))
        if (b - a - 1) % 4 == 0 and (a * b) % 16 == 0:
            allow.add(tuple(frey_min(a, b)))
    return allow, set(pairs)


ALLOW, FREY_ALLOW = build_allow()


SEALED_SOURCE = "attacks/checks/opus_audit_w17_6p1_check.py"
_SEALED = []


def sealed():
    """Sealed-holdout denylist, read at run time from the pinned W17-6P1 verifier and never printed or evaluated.
    It is used only for exact-tuple membership tests that refuse a tuple before any arithmetic."""
    if not _SEALED:
        import ast
        for line in read_input(SEALED_SOURCE).decode().split("\n"):
            if line.startswith("SEALED = "):
                val = ast.literal_eval(line.split("=", 1)[1].split("#", 1)[0].strip())
                check(isinstance(val, set) and len(val) == 2 and all(len(t) == 5 for t in val), "denylist shape")
                _SEALED.append(frozenset(val))
                break
        check(bool(_SEALED), "denylist found")
    return _SEALED[0]


def guard(a, deny=None):
    t = tuple(a)
    check(t not in (deny if deny is not None else sealed()), "sealed holdout refused")
    check(t in ALLOW, "curve outside the audited allowlist refused")


def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    D = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, D


def change(a, r, s, t, u=1):
    a1, a2, a3, a4, a6 = a
    n1 = a1 + 2 * s
    n2 = a2 - s * a1 + 3 * r - s * s
    n3 = a3 + r * a1 + 2 * t
    n4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t
    n6 = a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1
    if u != 1:
        check(n1 % u == 0 and n2 % u ** 2 == 0 and n3 % u ** 3 == 0 and n4 % u ** 4 == 0 and n6 % u ** 6 == 0, "scaling")
        return [n1 // u, n2 // u ** 2, n3 // u ** 3, n4 // u ** 4, n6 // u ** 6]
    return [n1, n2, n3, n4, n6]


def roots_modp(coeffs, p):
    out = []
    for x in range(p):
        v = 0
        for cc in coeffs:
            v = (v * x + cc) % p
        if v == 0:
            out.append(x)
    return out


def tate(a0, p):
    a = list(a0)
    while True:
        b2, b4, b6, b8, c4, c6, D = invariants(a)
        n = vp(D, p)
        if n == 0:
            return dict(kod="I0", f=0, c=1, n=0)
        found = None
        for r in range(p):
            for t in range(p):
                aa = change(a, r, 0, t)
                if aa[2] % p == 0 and aa[3] % p == 0 and aa[4] % p == 0:
                    found = aa
                    break
            if found:
                break
        check(found is not None, "singular point translation")
        a = found
        b2, b4, b6, b8, c4, c6, D = invariants(a)
        a1, a2, a3, a4, a6 = a
        if b2 % p != 0:
            split = len(roots_modp([1, a1, -a2], p)) > 0
            return dict(kod="I%d" % n, f=1, c=n if split else (2 if n % 2 == 0 else 1), split=split, n=n)
        if vp(a6, p) < 2:
            return dict(kod="II", f=n, c=1, n=n)
        if vp(b8, p) < 3:
            return dict(kod="III", f=n - 1, c=2, n=n)
        if vp(b6, p) < 3:
            return dict(kod="IV", f=n - 2, c=3 if roots_modp([1, a3 // p, -(a6 // p ** 2)], p) else 1, n=n)
        found = None
        for s in range(p):
            for t in range(p * p):
                aa = change(a, 0, s, t)
                if aa[0] % p == 0 and aa[1] % p == 0 and aa[2] % p ** 2 == 0 and aa[3] % p ** 2 == 0 and aa[4] % p ** 3 == 0:
                    found = aa
                    break
            if found:
                break
        check(found is not None, "step-6 translation")
        a = found
        a1, a2, a3, a4, a6 = a
        Pc = [1, a2 // p, a4 // p ** 2, a6 // p ** 3]
        b, cc, d = Pc[1], Pc[2], Pc[3]
        disc = b * b * cc * cc - 4 * cc ** 3 - 4 * b ** 3 * d - 27 * d * d + 18 * b * cc * d
        if disc % p != 0:
            return dict(kod="I0*", f=n - 4, c=1 + len(roots_modp(Pc, p)), n=n)
        triple = (b % 3 == 0 and cc % 3 == 0) if p == 3 else ((3 * cc - b * b) % p == 0)
        rts = roots_modp(Pc, p)
        if not triple:
            dbl = [r for r in rts if (3 * r * r + 2 * b * r + cc) % p == 0]
            check(len(dbl) == 1, "double root")
            a = change(a, p * dbl[0], 0, 0)
            m, mx, my = 1, p * p, p * p
            while True:
                a1, a2, a3, a4, a6 = a
                xa2, xa3, xa4, xa6 = a2 // p, a3 // my, a4 // (p * mx), a6 // (mx * my)
                if (xa3 * xa3 + 4 * xa6) % p != 0:
                    cc2 = 4 if roots_modp([1, xa3, -xa6], p) else 2
                    break
                a = change(a, 0, 0, my * roots_modp([1, xa3, -xa6], p)[0])
                my *= p
                m += 1
                a1, a2, a3, a4, a6 = a
                xa2, xa3, xa4, xa6 = a2 // p, a3 // my, a4 // (p * mx), a6 // (mx * my)
                if (xa4 * xa4 - 4 * xa2 * xa6) % p != 0:
                    cc2 = 4 if roots_modp([xa2, xa4, xa6], p) else 2
                    break
                a = change(a, mx * roots_modp([xa2, xa4, xa6], p)[0], 0, 0)
                mx *= p
                m += 1
            return dict(kod="I%d*" % m, f=n - m - 4, c=cc2, n=n)
        a = change(a, p * rts[0], 0, 0)
        a1, a2, a3, a4, a6 = a
        x3, x6 = a3 // p ** 2, a6 // p ** 4
        if (x3 * x3 + 4 * x6) % p != 0:
            return dict(kod="IV*", f=n - 6, c=3 if roots_modp([1, x3, -x6], p) else 1, n=n)
        a = change(a, 0, 0, p * p * roots_modp([1, x3, -x6], p)[0])
        a1, a2, a3, a4, a6 = a
        if a4 % p ** 4 != 0:
            return dict(kod="III*", f=n - 7, c=2, n=n)
        if a6 % p ** 6 != 0:
            return dict(kod="II*", f=n - 8, c=1, n=n)
        a = change(a, 0, 0, 0, u=p)


def conductor(a):
    guard(a)
    D = invariants(a)[6]
    N, loc = 1, {}
    for p in sorted(factorint(abs(D))):
        r = tate(a, p)
        loc[p] = r
        N *= p ** r["f"]
    return N, loc


def ap_count(a, p):
    guard(a)
    a1, a2, a3, a4, a6 = a
    cnt = 1
    for X_ in range(p):
        for Y_ in range(p):
            if (Y_ * Y_ + a1 * X_ * Y_ + a3 * Y_ - X_ ** 3 - a2 * X_ * X_ - a4 * X_ - a6) % p == 0:
                cnt += 1
    return p + 1 - cnt


def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def ap_frey(a, b, p):
    check((a, b) in FREY_ALLOW, "Frey pair outside the audited allowlist refused")
    return -sum(legendre(x * (x - a) * (x + b), p) for x in range(p))


# ---------------------------------------------------------------- rational 2-power torsion in the 2-isogeny class
def is_sq(q):
    q = Fr(q)
    return q >= 0 and isqrt(q.numerator) ** 2 == q.numerator and isqrt(q.denominator) ** 2 == q.denominator


def fsqrt(q):
    q = Fr(q)
    return Fr(isqrt(q.numerator), isqrt(q.denominator))


def ec_add(P1, P2, e):
    e1, e2, e3 = e
    A2 = -(e1 + e2 + e3)
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2 and y1 == -y2:
        return None
    if P1 == P2:
        lam = (3 * x1 * x1 + 2 * A2 * x1 + (e1 * e2 + e1 * e3 + e2 * e3)) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - A2 - x1 - x2
    return (x3, -(lam * (x3 - x1) + y1))


def halves(P1, e):
    x0 = P1[0]
    if not all(is_sq(x0 - ei) for ei in e):
        return []
    rs = [fsqrt(x0 - ei) for ei in e]
    out = set()
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                r1, r2, r3 = s1 * rs[0], s2 * rs[1], s3 * rs[2]
                x = x0 + r1 * r2 + r1 * r3 + r2 * r3
                y2 = (x - e[0]) * (x - e[1]) * (x - e[2])
                if is_sq(y2):
                    y = fsqrt(y2)
                    for yy in (y, -y):
                        if ec_add((x, yy), (x, yy), e) == P1:
                            out.add((x, yy))
    return sorted(out)


def two_power_torsion(e):
    e = tuple(Fr(x) for x in e)
    grp = {None} | {(ei, Fr(0)) for ei in e}
    frontier = [(ei, Fr(0)) for ei in e]
    while frontier:
        nf = []
        for P1 in frontier:
            for Q1 in halves(P1, e):
                if Q1 not in grp:
                    grp.add(Q1)
                    nf.append(Q1)
        changed = True
        while changed:
            changed = False
            for A_ in list(grp):
                for B_ in list(grp):
                    R_ = ec_add(A_, B_, e)
                    if R_ not in grp:
                        grp.add(R_)
                        nf.append(R_)
                        changed = True
        frontier = nf
    return len(grp)


def class_torsion_bound(e, depth=3):
    best, seen = 0, []
    frontier = [tuple(sorted(Fr(x) for x in e))]
    for _ in range(depth + 1):
        nf = []
        for cv in frontier:
            best = max(best, two_power_torsion(cv).bit_length() - 1)
            for i in range(3):
                d = [cv[j] - cv[i] for j in range(3) if j != i]
                A_, B_ = -(d[0] + d[1]), d[0] * d[1]
                if not is_sq(16 * B_):
                    best = max(best, 1)
                    continue
                s_ = fsqrt(16 * B_)
                cc = tuple(sorted((Fr(0), (2 * A_ + s_) / 2, (2 * A_ - s_) / 2)))
                key = tuple(x - cc[0] for x in cc)
                if key not in seen:
                    seen.append(key)
                    nf.append(cc)
        frontier = nf
    return best


def frey_local(a, b, ell_max=400):
    cv = a + b
    E = frey_curve(a, b)
    N, loc = conductor(E)
    mm_ = frey_min(a, b)
    check((b - a - 1) % 4 == 0 and (a * b) % 16 == 0, "normalization a = 3 mod 4, 16 | b")
    b2, b4, b6, b8, c4, c6, D = invariants(mm_)
    check(c4 == a * a + a * b + b * b and D == (a * b * cv // 16) ** 2 and gcd(c4, D) == 1, "minimal model invariants")
    Nm, locm = conductor(mm_)
    check(Nm == N, "same conductor on both models")
    tam, ap_bad = 1, {}
    for p, r in locm.items():
        tam *= r["c"]
        check(r["f"] == 1 and r["c"] <= vp(D, p), "multiplicative reduction and c_p <= v_p(Delta)")
        ap_bad[p] = 1 if r["split"] else -1
    e = (0, a, -b)
    low = class_torsion_bound(e)
    up, wit = 99, None
    for ell in primerange(3, ell_max):
        if N % ell == 0:
            continue
        cnt = 1 + sum(1 + legendre(x * (x - a) * (x + b), ell) for x in range(ell))
        check(ap_frey(a, b, ell) == ell + 1 - cnt, "point count")
        if vp(cnt, 2) < up:
            up, wit = vp(cnt, 2), ell
    check(low <= up, "torsion lower bound <= point-count upper bound")
    ps = sorted(ap_bad)
    branches = []
    for k in range(1, len(ps) + 1):
        for Mset in combinations(ps, k):
            vals = [low]
            for p in ps:
                gap = ap_bad[p] - 1 if p in Mset else ap_bad[p] - p
                vals.append(99 if gap == 0 else vp(gap, 2))
            branches.append((Mset, min(vals)))
    return dict(N=N, tam=tam, ap_bad=ap_bad, d_away=(low, up, wit), branches=branches,
                maxdepth=max(d for _, d in branches), exact=(low == up))


def genus_general(N):
    f = factorint(N)
    mu = N
    for p in f:
        mu = mu * (p + 1) // p
    nu2 = 0 if N % 4 == 0 else reduce(lambda x, p: x * (1 + (0 if p == 2 else (1 if p % 4 == 1 else -1))), f, 1)
    nu3 = 0 if N % 9 == 0 else reduce(lambda x, p: x * (1 + (0 if p == 3 else (1 if p % 3 == 1 else -1))), f, 1)
    from sympy import totient, divisors
    nuinf = sum(int(totient(gcd(d, N // d))) for d in divisors(N))
    g = Fr(1) + Fr(mu, 12) - Fr(nu2, 4) - Fr(nu3, 3) - Fr(nuinf, 2)
    check(g.denominator == 1, "integral genus")
    return int(g)


def gnew_general(N):
    from sympy import divisors

    def beta(m):
        out = 1
        for p, e in factorint(m).items():
            out *= {1: -2, 2: 1}.get(e, 0)
        return out
    return sum(beta(N // M) * genus_general(M) for M in divisors(N))


def eta_product_coeffs(nmax):
    """q-expansion of eta(2z) eta(4z) eta(6z) eta(12z) = q prod (1-q^{2n})(1-q^{4n})(1-q^{6n})(1-q^{12n})"""
    poly = [0] * (nmax + 1)
    poly[1] = 1
    for k in (2, 4, 6, 12):
        for n in range(1, nmax // k + 1):
            step = k * n
            new = poly[:]
            for i in range(nmax + 1 - step):
                new[i + step] -= poly[i]
            poly = new
    return poly


def stage_frey_tate(facts, cl=None):
    c = (cl or CL)["p3"]
    for name, (a, Nexp) in VALIDATION.items():
        N, _ = conductor(a)
        check(N == Nexp, f"Tate validation {name}")
    lit, Nl, a11l = c["e189_literal"]
    car, Nc, a11c = c["e189_carbon"]
    N1, loc1 = conductor(lit)
    N2, loc2 = conductor(car)
    check(N1 == Nl and ap_count(lit, 11) == a11l, "(1,8,9) literal x(x-1)(x+8): conductor 48, a_11 = -4")
    check(N2 == Nc and ap_count(car, 11) == a11c and loc2[2]["kod"] == "III*" and loc2[2]["f"] == 3 and loc2[2]["f"] - 2 == 1,
          "(1,8,9) as x(x+1)(x-8): conductor 24, III*, f_2 = 3, Swan 1 (Carbon 90bb9c0)")
    check(loc1[2]["kod"] == "I2*" and loc1[2]["f"] == 4, "literal x(x-1)(x+8): I2* at 2, f_2 = 4")
    check(ap_count(VALIDATION["24a1"][0], 11) == c["a11_24"] == -a11l, "level-24 newform a_11 = +4")
    primes37 = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    check(all(ap_count(lit, p) == ap_count(VALIDATION["48a1"][0], p) for p in primes37), "literal curve matches 48a1")
    check(all(ap_count(car, p) == ap_count(VALIDATION["24a1"][0], p) for p in primes37), "Carbon orientation matches 24a1")
    check(all(ap_count(car, p) == legendre(-1, p) * ap_count(lit, p) for p in primes37), "the two orientations are -1 twists")
    eta = eta_product_coeffs(40)
    check(all(eta[p] == ap_count(VALIDATION["24a1"][0], p) for p in primes37), "eta(2z)eta(4z)eta(6z)eta(12z) is 24a1")
    check(genus_general(24) == 1 and genus_general(32) == 1 and gnew_general(24) == 1 and gnew_general(32) == 1,
          "X_0(24), X_0(32) have genus 1 (m_f = 1) and one newform")
    check(c["controls"] == {24: (1, 1), 32: (1, 1)}, "controls m_f = r_f = 1")
    # 32: y^2 = x^3 + 4x -> (2-isogeny) y^2 = x^3 - 16x = (scale 2) y^2 = x^3 - x
    A_, B_ = 0, 4
    check([0, -2 * A_, 0, A_ * A_ - 4 * B_, 0] == VALIDATION["32a_iso"][0], "Velu 2-isogeny of x^3 + 4x")
    check(change(VALIDATION["32a_iso"][0], 0, 0, 0, u=2) == VALIDATION["32a2"][0], "x^3 - 16x is x^3 - x")
    # N = rad(abc)/2 when v_2(b) = 4: (-1, 16, 15)
    N15, _ = conductor(frey_curve(-1, 16))
    check(N15 == 15, "v_2(b) = 4 case: conductor rad(abc)/2 = 15")
    rows = {}
    total = 0
    for N, (a, b, g, gn, m, r, rn, depth, tam) in c["levels"].items():
        check(a + b != 0 and (a % 4) == 3 and vp(b, 2) >= 5, f"normalized triple at {N}")
        rad = 1
        for p in factorint(abs(a * b * (a + b))):
            rad *= p
        check(rad == N, f"rad(abc) = {N}")
        out = frey_local(a, b)
        check(out["N"] == N and out["exact"], f"conductor and exact d_away at {N}")
        check(out["tam"] == tam, f"Tamagawa product at {N}")
        check(out["maxdepth"] == depth, f"maximum Eisenstein depth at {N}")
        check(len(out["branches"]) == 2 ** len(factorint(N)) - 1, f"branch count at {N}")
        total += len(out["branches"])
        rows[N] = dict(tam=tam, v2tam=vp(tam, 2), depth=out["maxdepth"], d_away=out["d_away"][0], branches=len(out["branches"]))
        if N == 30:
            full = [d for M, d in out["branches"] if len(M) == 3][0]
            check(full == 1, "M = N = 30 branch depth 1")
    check(total == c["branches"] and rows[510]["branches"] == c["branches510"], "82 branches, 15 at 510")
    check(rows[30]["v2tam"] == 3 and rows[62]["depth"] == 2, "30: v_2(prod c_p) = 3; 62: depth 2")
    check(Fr(-1, 24) * (1 - 2) * (1 - 3) * (1 - 5) == c["const_term30"] and c["const_term30"].numerator % 2 == 1,
          "constant term 1/3 of the M = N = 30 Eisenstein series")
    dy = {}
    for k in DYADIC_K:
        out = frey_local(-1, 4 ** k)
        rad = 1
        for p in factorint(4 ** k - 1):
            rad *= p
        check(out["N"] == 2 * rad, f"N_k = 2 rad(2^2k - 1) at k = {k}")
        check(out["ap_bad"][3] == -1 and out["ap_bad"][2] == 1, f"a_3 = -1 and split at 2 (k = {k})")
        check(all(out["ap_bad"][p] == (1 if p % 4 == 1 else -1) for p in out["ap_bad"] if p > 2), f"split iff p = 1 mod 4 (k = {k})")
        check(out["d_away"][0] >= 2 and out["maxdepth"] == c["dyadic_depth"], f"dyadic depth 2 at k = {k}")
        dy[k] = (out["N"], out["d_away"][0], out["maxdepth"])
    check(dy[3][0] == 42 and dy[4][0] == 510, "k = 3, 4 give 42 and 510")
    for N, row in c["levels"].items():
        check(vp(row[4], 2) >= max(0, len(factorint(N)) - 3), f"Atkin-Lehner bound at {N}")
    odd = list(primerange(3, 40))
    for j in range(1, 9):
        kj = reduce(lambda x, y: x * y // gcd(x, y), [p - 1 for p in odd[:j]], 1)
        check(all((pow(2, 2 * kj, p) - 1) % p == 0 for p in odd[:j]), f"p_i | 2^(2 k_j) - 1 for j = {j}")
    for d in (6, 10):
        check(len(factorint(d)) % 2 == 0, "even number of finite ramified primes: indefinite")
    # overlap example T_s for s = 3 (brute force modulo 2^5)
    s_, mod = 3, 2 ** 5
    Ts = [(x, y, z) for x in range(mod) for y in range(mod) for z in range(mod) if (x - y) % 2 ** s_ == 0 and (y - z) % 2 ** s_ == 0]
    ann_first = {x for x, y, z in Ts if y == 0 and z == 0}
    check(min(vp(x, 2) if x else 99 for x in ann_first) == s_, "full first-coordinate length s")
    pair = {(x, y) for x, y, z in Ts}
    ann_pair = {x for x, y in pair if y == 0}
    check(min(vp(x, 2) if x else 99 for x in ann_pair) == s_, "pairwise length s; the sum would be 2s")
    # Hasse step of the 110 exclusion: #E(F_3) in [4 - 2 sqrt3, 4 + 2 sqrt3] and divisible by 4
    check([n for n in range(0, 9) if (n - 4) ** 2 <= 12 and n % 4 == 0] == [4], "#E(F_3) = 4, a_3 = 0")
    # p-derivation scope note: delta_3(n) = (n - n^3)/3 is nonzero on Z and not additive
    d3 = lambda n: (n - n ** 3) // 3
    check(d3(2) == -2 and d3(1 + 1) != d3(1) + d3(1), "Fermat-quotient p-derivation is not an ordinary derivation")
    facts.update(rows=rows, dyadic=dy, e189={"literal": (N1, a11l, loc1[2]["kod"]), "carbon": (N2, a11c, loc2[2]["kod"])},
                 validation_curves=len(VALIDATION), branches=total)


# ============================================================================ modular symbols (squarefree level)
QS = [2305843009213693951, 4611686018427387847, 9223372036854775783, 1152921504606846883, 2305843009213693921,
      4611686018427387761, 576460752303423433, 288230376151711717, 144115188075855859, 72057594037927931]


def primes_of(N):
    f = factorint(N)
    check(all(e == 1 for e in f.values()), "squarefree level")
    return sorted(f)


def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


class MS:
    def __init__(self, N, sign=0):
        self.N, self.sign = N, sign
        self.ps = primes_of(N) if N > 1 else []
        self.radix = [p + 1 for p in self.ps]
        n = 1
        for r in self.radix:
            n *= r
        self.n = n
        self.crt = [(N // p) * pow(N // p, -1, p) % N for p in self.ps]
        self.inv = {p: [0] + [pow(x, -1, p) for x in range(1, p)] for p in self.ps}
        self.reps = [self._rep(i) for i in range(n)]
        self._build()

    def index(self, c, d):
        if self.N == 1:
            return 0
        idx, mul = 0, 1
        for p, r in zip(self.ps, self.radix):
            cp, dp = c % p, d % p
            if cp:
                k = dp * self.inv[p][cp] % p
            elif dp:
                k = p
            else:
                return None
            idx += k * mul
            mul *= r
        return idx

    def _rep(self, i):
        if self.N == 1:
            return (0, 1)
        c = d = 0
        for p, r, e in zip(self.ps, self.radix, self.crt):
            k = i % r
            i //= r
            cp, dp = (1, k) if k < p else (0, 1)
            c += cp * e
            d += dp * e
        return c % self.N, d % self.N

    def _build(self):
        n = self.n
        sig = [self.index(d, -c) for (c, d) in self.reps]
        tau = [self.index(d, -c - d) for (c, d) in self.reps]
        srep, seen = [None] * n, [False] * n
        for i in range(n):
            if seen[i]:
                continue
            j = sig[i]
            seen[i] = seen[j] = True
            if j == i:
                srep[i] = (i, 0)
            else:
                srep[i], srep[j] = (i, 1), (i, -1)
        rels, seen = [], [False] * n
        for i in range(n):
            if seen[i]:
                continue
            orb = [i, tau[i], tau[tau[i]]]
            for k in orb:
                seen[k] = True
            if orb[0] == orb[1]:
                r, s = srep[i]
                if s:
                    rels.append({r: 1})
                continue
            rel = {}
            for k in orb:
                r, s = srep[k]
                if s:
                    rel[r] = rel.get(r, 0) + s
            rels.append({k: v for k, v in rel.items() if v})
        if self.sign:
            for i in range(n):
                c, d = self.reps[i]
                j = self.index(-c, d)
                (ri, si), (rj, sj) = srep[i], srep[j]
                rel = {}
                if si:
                    rel[ri] = rel.get(ri, 0) + si
                if sj:
                    rel[rj] = rel.get(rj, 0) - self.sign * sj
                rel = {k: v for k, v in rel.items() if v}
                if rel:
                    rels.append(rel)
        vars_ = sorted({r for (r, s) in srep if s})
        expr, occ = {}, {}
        pending = rels
        for _ in range(8):
            stuck = []
            for rel in pending:
                red = {}
                for v, cf in rel.items():
                    if v in expr:
                        for w, cw in expr[v].items():
                            red[w] = red.get(w, 0) + cf * cw
                    else:
                        red[v] = red.get(v, 0) + cf
                red = {k: v for k, v in red.items() if v}
                if not red:
                    continue
                g = reduce(gcd, red.values())
                if g > 1:
                    red = {k: v // g for k, v in red.items()}
                units = [v for v, cf in red.items() if abs(cf) == 1]
                if not units:
                    stuck.append(red)
                    continue
                piv = min(units, key=lambda v: (len(occ.get(v, ())), v))
                cp = red.pop(piv)
                e = {w: -cw * cp for w, cw in red.items()}
                for u in list(occ.get(piv, ())):
                    eu = expr[u]
                    cu = eu.pop(piv)
                    for w, cw in e.items():
                        nv = eu.get(w, 0) + cu * cw
                        if nv:
                            eu[w] = nv
                            occ.setdefault(w, set()).add(u)
                        else:
                            eu.pop(w, None)
                            occ.get(w, set()).discard(u)
                occ.pop(piv, None)
                expr[piv] = e
                for w in e:
                    occ.setdefault(w, set()).add(piv)
            if not stuck:
                break
            pending = stuck
        else:
            raise CheckError("Manin relation elimination stuck (torsion not unit-pivotable)")
        self.free = [v for v in vars_ if v not in expr]
        self.fpos = {v: k for k, v in enumerate(self.free)}
        self.rank = len(self.free)
        exp = []
        for i in range(n):
            r, s = srep[i]
            if s == 0:
                exp.append({})
            elif r in expr:
                exp.append({self.fpos[w]: s * cf for w, cf in expr[r].items()})
            else:
                exp.append({self.fpos[r]: s})
        self.exp = exp

    def sym(self, c, d):
        j = self.index(c, d)
        return {} if j is None else self.exp[j]

    def boundary(self, i):
        c, d = self.reps[i]
        return gcd(c, self.N), gcd(d, self.N)

    def cycle_basis(self):
        edges = [self.boundary(v) for v in self.free]
        verts = sorted({x for e in edges for x in e})
        adj = {}
        for k, (h, t) in enumerate(edges):
            adj.setdefault(h, []).append((k, t, -1))
            adj.setdefault(t, []).append((k, h, +1))
        tree_edge = {verts[0]: None}
        q = [verts[0]]
        while q:
            u = q.pop()
            for k, w, sgn in adj.get(u, []):
                if w not in tree_edge:
                    tree_edge[w] = (k, u, sgn)
                    q.append(w)
        check(len(tree_edge) == len(verts), "boundary graph connected")
        tree = {te[0] for te in tree_edge.values() if te}

        def path_to_root(u):
            vec = {}
            while tree_edge[u] is not None:
                k, par, sgn = tree_edge[u]
                vec[k] = vec.get(k, 0) - sgn
                u = par
            return vec
        basis, nontree = [], []
        for k, (h, t) in enumerate(edges):
            if k in tree:
                continue
            vec = {k: 1}
            for kk, cf in path_to_root(h).items():
                vec[kk] = vec.get(kk, 0) + cf
            for kk, cf in path_to_root(t).items():
                vec[kk] = vec.get(kk, 0) - cf
            basis.append({a: b for a, b in vec.items() if b})
            nontree.append(k)
        self.ncusps = len(verts)
        return basis, nontree

    def delta(self, vec):
        out = {}
        for k, cf in vec.items():
            h, t = self.boundary(self.free[k])
            out[h] = out.get(h, 0) + cf
            out[t] = out.get(t, 0) - cf
        return {a: b for a, b in out.items() if b}

    def hecke_cols(self, n):
        mats = merel(n)
        cols = []
        for v in self.free:
            c, d = self.reps[v]
            out = {}
            for (a, b, cc, dd) in mats:
                j = self.index(c * a + d * cc, c * b + d * dd)
                if j is None:
                    continue
                for k, x in self.exp[j].items():
                    out[k] = out.get(k, 0) + x
            cols.append({k: x for k, x in out.items() if x})
        return cols

    def star_cols(self):
        return [dict(self.sym(-self.reps[v][0], self.reps[v][1])) for v in self.free]

    def lift(self, i):
        c, d = self.reps[i]
        N = self.N
        if c % N == 0:
            c = N
        k = 0
        while gcd(c, d + k * N) != 1:
            k += 1
        d = d + k * N
        g, x, y = egcd(d, c)
        a, b = x, -y
        check(a * d - b * c == 1, "SL_2 lift")
        return a, b, c, d


_MEREL = {}


def merel(n):
    if n not in _MEREL:
        out = []
        for a in range(1, n + 1):
            for d in range(1, n + 2 - a):
                t = a * d - n
                if t < 0:
                    continue
                if t == 0:
                    out += [(a, 0, c, d) for c in range(d)] + [(a, b, 0, d) for b in range(1, a)]
                else:
                    for b in range(1, a):
                        if t % b == 0 and t // b < d:
                            out.append((a, b, t // b, d))
        _MEREL[n] = out
    return _MEREL[n]


def cf_symbols(u, v):
    if v < 0:
        u, v = -u, -v
    out = [(0, 1)]
    if v == 0:
        return out
    pm2, qm2, pm1, qm1 = 0, 1, 1, 0
    j, x, y = 0, u, v
    while True:
        a = x // y
        pj, qj = a * pm1 + pm2, a * qm1 + qm2
        out.append(((1 if (j - 1) % 2 == 0 else -1) * qj, qm1))
        pm2, qm2, pm1, qm1 = pm1, qm1, pj, qj
        x, y = y, x - a * y
        j += 1
        if y == 0:
            break
    check(pm1 * v == u * qm1, "continued fraction")
    return out


def degeneracy_images(MN, MM, p):
    al, be = [], []
    for v in MN.free:
        c, d = MN.reps[v]
        al.append(dict(MM.sym(c, d)))
        a, b, cc, dd = MN.lift(v)
        out = {}
        for (x, y) in cf_symbols(p * a, cc):
            for k, z in MM.sym(x, y).items():
                out[k] = out.get(k, 0) + z
        for (x, y) in cf_symbols(p * b, dd):
            for k, z in MM.sym(x, y).items():
                out[k] = out.get(k, 0) - z
        be.append({k: x for k, x in out.items() if x})
    return al, be


def genus0N(N):
    ps = primes_of(N) if N > 1 else []
    mu, nu2, nu3 = 1, 1, 1
    for p in ps:
        mu *= p + 1
        nu2 *= 1 if p == 2 else (0 if p == 3 else 1 + (1 if p % 4 == 1 else -1))
        nu3 *= 0 if p == 2 else (1 if p == 3 else 1 + (1 if p % 3 == 1 else -1))
    g = Fr(1) + Fr(mu, 12) - Fr(nu2, 4) - Fr(nu3, 3) - Fr(2 ** len(ps), 2)
    check(g.denominator == 1, "genus")
    return int(g)


def gnew(N):
    ps = primes_of(N) if N > 1 else []
    divs = [1]
    for p in ps:
        divs += [d * p for d in divs]
    return sum((-2) ** (len(primes_of(N // M)) if N // M > 1 else 0) * genus0N(M) for M in divs)


def kernel_modq(rows, ncols, q, target_rank=None):
    piv_rows, piv_cols = [], []
    for r in rows:
        r = [x % q for x in r]
        for pc, pr in zip(piv_cols, piv_rows):
            f = r[pc]
            if f:
                r = [(x - f * y) % q for x, y in zip(r, pr)]
        c0 = next((i for i, x in enumerate(r) if x), None)
        if c0 is None:
            continue
        inv = pow(r[c0], -1, q)
        piv_rows.append([x * inv % q for x in r])
        piv_cols.append(c0)
        if target_rank is not None and len(piv_cols) >= target_rank:
            break
    for i in range(len(piv_rows) - 1, -1, -1):
        ci, ri = piv_cols[i], piv_rows[i]
        for j in range(i):
            f = piv_rows[j][ci]
            if f:
                piv_rows[j] = [(x - f * y) % q for x, y in zip(piv_rows[j], ri)]
    pset = set(piv_cols)
    free = [cc for cc in range(ncols) if cc not in pset]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for pc, pr in zip(piv_cols, piv_rows):
            v[pc] = (-pr[fc]) % q
        basis.append(v)
    return free, basis


def ratrecon(a, m):
    a %= m
    if a == 0:
        return Fr(0)
    bound = isqrt(m // 2)
    r0, r1, s0, s1 = m, a, 0, 1
    while r1 > bound:
        qq = r0 // r1
        r0, r1 = r1, r0 - qq * r1
        s0, s1 = s1, s0 - qq * s1
    if s1 == 0 or abs(s1) > bound:
        return None
    return Fr(r1, s1) if s1 > 0 else Fr(-r1, -s1)


def primitive_int(vec):
    den = 1
    for x in vec:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in vec]
    g = reduce(gcd, (abs(x) for x in w), 0)
    return [x // g for x in w] if g > 1 else w


def exact_kernel_dense(rows, ncols, target_rank=None, nprimes=6):
    """Exact rational kernel; every returned vector is verified against every row (so the span is exact,
    and its dimension equals the mod-q kernel dimension, which bounds the rational one from above)."""
    rows = list(rows)
    free0, b0 = kernel_modq(rows, ncols, QS[0], target_rank)
    if not free0:
        return []
    acc, mod = b0, QS[0]
    for k in range(1, nprimes + 1):
        cand, ok = [], True
        for v in acc:
            w = []
            for x in v:
                r = ratrecon(x, mod)
                if r is None:
                    ok = False
                    break
                w.append(r)
            if not ok:
                break
            cand.append(primitive_int(w))
        if ok and all(sum(a * b for a, b in zip(row, w)) == 0 for w in cand for row in rows):
            return cand
        if k == nprimes:
            break
        q = QS[k]
        free, bk = kernel_modq(rows, ncols, q, target_rank)
        check(free == free0, "unlucky prime")
        acc = [[x + mod * ((y - x) * pow(mod, -1, q) % q) for x, y in zip(v, w)] for v, w in zip(acc, bk)]
        mod *= q
    raise CheckError("rational reconstruction failed")


def lam_matrix(M, basis, nontree, cols):
    n2 = len(basis)
    pos = {k: i for i, k in enumerate(nontree)}
    mat = [[0] * n2 for _ in range(n2)]
    for j, lam in enumerate(basis):
        out = {}
        for k, cf in lam.items():
            for kk, x in cols[k].items():
                out[kk] = out.get(kk, 0) + cf * x
        for k, x in out.items():
            if x and k in pos:
                mat[pos[k]][j] = x
    return mat


def rref_rational(vecs):
    rows = [[Fr(x) for x in v] for v in vecs]
    n, piv, r = len(rows[0]), [], 0
    for cc in range(n):
        pr = next((i for i in range(r, len(rows)) if rows[i][cc] != 0), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = 1 / rows[r][cc]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][cc] != 0:
                f = rows[i][cc]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        piv.append(cc)
        r += 1
        if r == len(rows):
            break
    return piv, rows


def saturate(vecs):
    piv, V = rref_rational(vecs)
    D = 1
    for row in V:
        for x in row:
            D = D * x.denominator // gcd(D, x.denominator)
    B = [[int(x * D) for x in row] for row in V]
    k, n = len(B), len(B[0])
    for ell in sorted(factorint(D)):
        while True:
            fr, kb = kernel_modq([[B[i][j] for i in range(k)] for j in range(n)], k, ell)
            if not fr:
                break
            t = kb[0]
            i0 = next(i for i, x in enumerate(t) if x)
            inv = pow(t[i0], -1, ell)
            t = [x * inv % ell for x in t]
            comb = [sum(t[i] * B[i][j] for i in range(k)) for j in range(n)]
            check(all(x % ell == 0 for x in comb), "saturation step")
            B[i0] = [x // ell for x in comb]
    return B


def coords_in(piv, V, w):
    cf = [Fr(w[p]) for p in piv]
    check([sum(cf[i] * V[i][j] for i in range(len(V))) for j in range(len(w))] == [Fr(x) for x in w], "coordinates")
    return cf


def ef_denoms(vecs, up, pp, um, pm):
    D1 = sum(x * y for x, y in zip(pp, up))
    D2 = sum(x * y for x, y in zip(pm, um))
    m = 1
    for v in vecs:
        A = sum(x * y for x, y in zip(pp, v))
        B = sum(x * y for x, y in zip(pm, v))
        num = [A * D2 * x + B * D1 * y for x, y in zip(up, um)]
        gg = reduce(gcd, num, D1 * D2)
        dj = abs(D1 * D2 // gg)
        m = m * dj // gcd(m, dj)
    return m


def hnf_rows(vectors):
    A = [list(v) for v in vectors if any(v)]
    if not A:
        return []
    n, H, col = len(A[0]), [], 0
    while A and col < n:
        nz = [r for r in A if r[col] != 0]
        if not nz:
            col += 1
            continue
        rest = [r for r in A if r[col] == 0]
        while len(nz) > 1:
            nz.sort(key=lambda r: abs(r[col]))
            piv = nz[0]
            new = [piv]
            for r in nz[1:]:
                q = r[col] // piv[col]
                rr = [a - q * b for a, b in zip(r, piv)]
                if rr[col] != 0:
                    new.append(rr)
                elif any(rr):
                    rest.append(rr)
            nz = new
        piv = nz[0]
        if piv[col] < 0:
            piv = [-a for a in piv]
        H.append(piv)
        A = [r for r in rest if any(r)]
        col += 1
    for i in range(len(H)):
        ci = next(cc for cc, a in enumerate(H[i]) if a)
        for j in range(i):
            q = H[j][ci] // H[i][ci]
            if q:
                H[j] = [a - q * b for a, b in zip(H[j], H[i])]
    return H


def bareiss_det(Mat):
    A = [list(r) for r in Mat]
    n, sign, prev = len(A), 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        akk = A[k][k]
        for i in range(k + 1, n):
            aik, Ai, Ak = A[i][k], A[i], A[k]
            for j in range(k + 1, n):
                Ai[j] = (Ai[j] * akk - aik * Ak[j]) // prev
            Ai[k] = 0
        prev = akk
    return sign * A[n - 1][n - 1]


def hnf_mod(rows, g, D):
    A = [[x % D for x in r] for r in rows if any(r)]
    R, W = D, []
    for cc in range(g):
        piv, rest = None, []
        for r in A:
            if r[cc] % R == 0:
                rest.append(r)
                continue
            if piv is None:
                piv = r
                continue
            a, b = piv[cc], r[cc]
            d, u, v = egcd(a, b)
            newp = [(u * x + v * y) % R for x, y in zip(piv, r)]
            r2 = [((a // d) * y - (b // d) * x) % R for x, y in zip(piv, r)]
            piv = newp
            if any(r2[cc + 1:]):
                rest.append(r2)
        if piv is None:
            piv = [0] * g
        d, u, v = egcd(piv[cc], R)
        Wc = [(u * x) % R for x in piv]
        Wc[cc] = d
        for j in range(cc):
            Wc[j] = 0
        W.append(Wc)
        resid = [((piv[cc] // d) * x - y) % R for x, y in zip(Wc, piv)]
        if any(resid[cc + 1:]):
            rest.append(resid)
        R = R // d
        A = [[x % R if j > cc else 0 for j, x in enumerate(r)] for r in rest]
    return W


def order_in(W, w):
    cur, j = [Fr(x) for x in w], 1
    for cc in range(len(W)):
        x = cur[cc] / W[cc][cc]
        if x.denominator > 1:
            j *= x.denominator
            cur = [y * x.denominator for y in cur]
        q = cur[cc] / W[cc][cc]
        check(q.denominator == 1, "triangular solve")
        if q:
            cur = [y - q * z for y, z in zip(cur, W[cc])]
    check(all(y == 0 for y in cur), "membership after scaling")
    return j


def indep_rows(rows, g):
    q = QS[0]
    piv_rows, piv_cols, idx = [], [], []
    for t, r in enumerate(rows):
        r = [x % q for x in r]
        for pc, pr in zip(piv_cols, piv_rows):
            f = r[pc]
            if f:
                r = [(x - f * y) % q for x, y in zip(r, pr)]
        c0 = next((i for i, x in enumerate(r) if x), None)
        if c0 is None:
            continue
        inv = pow(r[c0], -1, q)
        piv_rows.append([x * inv % q for x in r])
        piv_cols.append(c0)
        idx.append(t)
        if len(idx) == g:
            break
    return idx


def apply_Tn_vec(Mq, n, vec):
    out = {}
    for k, cf in vec.items():
        c, d = Mq.reps[Mq.free[k]]
        for (a, b, cc, dd) in merel(n):
            j = Mq.index(c * a + d * cc, c * b + d * dd)
            if j is None:
                continue
            for kk, x in Mq.exp[j].items():
                out[kk] = out.get(kk, 0) + cf * x
    return {k: x for k, x in out.items() if x}


def sturm(N):
    mu = 1
    for p in primes_of(N):
        mu *= p + 1
    return mu // 6 + 1


def rf_exact(N, a, b, extra=8):
    """r_f = least r with r e_f in T (T = Z-span of T_1..T_B, B = Sturm + extra, which is all of T):
    computed as the order of e_f v in Q^g / T v for a T(x)Q-generator v of the sign -1 quotient."""
    Mm = MS(N, sign=-1)
    g = Mm.rank
    check(g == genus0N(N), "sign -1 quotient has rank g")
    good = [p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61) if N % p]
    Tm, S = {}, good[:3]
    while True:
        for p in S:
            if p not in Tm:
                cols = Mm.hecke_cols(p)
                Tm[p] = [[cols[j].get(i, 0) for j in range(g)] for i in range(g)]
        ap = {p: ap_frey(a, b, p) for p in S}
        rows, colsT = [], []
        for p in S:
            rows += [[Tm[p][i][j] - (ap[p] if i == j else 0) for j in range(g)] for i in range(g)]
            colsT += [[Tm[p][j][i] - (ap[p] if i == j else 0) for j in range(g)] for i in range(g)]
        u = exact_kernel_dense(rows, g, target_rank=g - 1)
        phi = exact_kernel_dense(colsT, g, target_rank=g - 1)
        if len(u) == 1 and len(phi) == 1:
            break
        S = good[:len(S) + 1]
    u, phi = u[0], phi[0]
    pu = sum(x * y for x, y in zip(phi, u))
    dmin = 1
    for j in range(g):
        val = [Fr(phi[j], pu) * y for y in u]
        dj = reduce(lambda A, B: A * B // gcd(A, B), [v.denominator for v in val], 1)
        dmin = dmin * dj // gcd(dmin, dj)
    B = sturm(N) + extra
    cache = {}

    def col(k0):
        if k0 not in cache:
            cache[k0] = []
            for n in range(1, B + 1):
                w = apply_Tn_vec(Mm, n, {k0: 1})
                cache[k0].append([w.get(i, 0) for i in range(g)])
        return cache[k0]
    import random
    rnd = random.Random(20261212 + N)
    tries = [[(0, 1)], [(1, 1)], [(0, 1), (1, 2)], [(0, 1), (1, 2), (2, 3)]]
    for _ in range(20):
        tries.append([(k, rnd.randint(1, 9)) for k in rnd.sample(range(g), min(g, 4))])
    for combo in tries:
        gens = [[0] * g for _ in range(B)]
        for k0, c0 in combo:
            cl_ = col(k0)
            for n in range(B):
                gens[n] = [x + c0 * y for x, y in zip(gens[n], cl_[n])]
        idx = indep_rows(gens, g)
        if len(idx) < g:
            continue
        D = abs(bareiss_det([gens[i] for i in idx]))
        W = hnf_mod(gens, g, D)
        detL = reduce(lambda x, y: x * y, [W[i][i] for i in range(g)], 1)
        check(D % detL == 0, "HNF determinant divides the minor")
        x = sum(Fr(phi[k0] * c0, pu) for k0, c0 in combo)
        rf = order_in(W, [x * y for y in u])
        check(order_in(W, gens[0]) == 1, "T_1 v lies in T v")
        return dict(r_f=rf, d_minus=dmin, S_minus=S, B=B)
    raise CheckError("no T(x)Q-generator found")


def restrict(Mat, piv, V):
    n2, k = len(Mat), len(V)
    out = []
    for row in V:
        w = [sum(Mat[i][j] * row[j] for j in range(n2) if row[j]) for i in range(n2)]
        out.append(coords_in(piv, V, w))
    return [[out[i][r] for i in range(k)] for r in range(k)]


def mat_apply(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def lattice_closure(gens_mats, v0, maxit=60):
    basis = [list(v0)]
    for _ in range(maxit):
        cand = list(basis)
        for A in gens_mats:
            for b in basis:
                cand.append(mat_apply(A, b))
        den = 1
        for vec in cand:
            for x in vec:
                den = den * Fr(x).denominator // gcd(den, Fr(x).denominator)
        H = hnf_rows([[int(Fr(x) * den) for x in vec] for vec in cand])
        newb = [[Fr(x, den) for x in row] for row in H]
        if newb == basis:
            return basis
        basis = newb
    raise CheckError("lattice closure did not stabilise")


GOOD_ALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
_MS_CACHE = {}


def modsym_level(N, a, b, extras=False):
    key = (N, a, b, extras)
    if key in _MS_CACHE:
        return _MS_CACHE[key]
    t0 = time.time()
    good = [p for p in GOOD_ALL if N % p]
    M = MS(N)
    basis, nontree = M.cycle_basis()
    n2, g = len(basis), genus0N(N)
    check(n2 == 2 * g, "absolute rank 2g")
    T = {p: lam_matrix(M, basis, nontree, M.hecke_cols(p)) for p in good[:8]}
    St = lam_matrix(M, basis, nontree, M.star_cols())
    ap = {p: ap_frey(a, b, p) for p in good[:8]}
    S = good[:3]
    while True:
        res, okall = {}, True
        for eps in (1, -1):
            rows = [[St[i][j] - (eps if i == j else 0) for j in range(n2)] for i in range(n2)]
            cols = [[St[j][i] - (eps if i == j else 0) for j in range(n2)] for i in range(n2)]
            for p in S:
                rows += [[T[p][i][j] - (ap[p] if i == j else 0) for j in range(n2)] for i in range(n2)]
                cols += [[T[p][j][i] - (ap[p] if i == j else 0) for j in range(n2)] for i in range(n2)]
            u = exact_kernel_dense(rows, n2, target_rank=n2 - 1)
            psi = exact_kernel_dense(cols, n2, target_rank=n2 - 1)
            if len(u) != 1 or len(psi) != 1:
                okall = False
                break
            res[eps] = (u[0], psi[0])
        if okall:
            break
        S = good[:len(S) + 1]
    (up, pp), (um, pm) = res[1], res[-1]
    ident = [[1 if i == j else 0 for j in range(n2)] for i in range(n2)]
    m_f = ef_denoms(ident, up, pp, um, pm)
    rows = []
    for p in M.ps:
        MM = MS(N // p)
        for imgs in degeneracy_images(M, MM, p):
            colsL = []
            for lam in basis:
                o = {}
                for k, cf in lam.items():
                    for kk, x in imgs[k].items():
                        o[kk] = o.get(kk, 0) + cf * x
                colsL.append(o)
            for r in range(MM.rank):
                row = [colsL[j].get(r, 0) for j in range(n2)]
                if any(row):
                    rows.append(row)
    gn = gnew(N)
    Vnew = exact_kernel_dense(rows, n2, target_rank=n2 - 2 * gn)
    check(len(Vnew) == 2 * gn, "new subspace of dimension 2 g_new")
    for u in (up, um):
        check(all(sum(r[j] * u[j] for j in range(n2)) == 0 for r in rows), "f is new")
    h_new = ef_denoms(saturate(Vnew), up, pp, um, pm)
    rowsm = rows + [[St[i][j] + (1 if i == j else 0) for j in range(n2)] for i in range(n2)]
    Vnm = exact_kernel_dense(rowsm, n2, target_rank=n2 - gn)
    check(len(Vnm) == gn, "new minus part of dimension g_new")
    h_new_minus = ef_denoms(saturate(Vnm), up, pp, um, pm)
    piv, V = rref_rational(Vnm)
    k = len(V)
    gens = [restrict(T[p], piv, V) for p in list(T)[:8]]
    Ups = {}
    for p in M.ps:
        Ups[p] = lam_matrix(M, basis, nontree, M.hecke_cols(p))
        gens.append(restrict(Ups[p], piv, V))
    D2 = sum(x * y for x, y in zip(pm, um))
    ucoord = coords_in(piv, V, um)
    Ef = [[Fr(0)] * k for _ in range(k)]
    for i, row in enumerate(V):
        s = sum(x * y for x, y in zip(pm, row)) / Fr(D2)
        for r in range(k):
            Ef[r][i] = s * ucoord[r]
    v0 = [Fr(i + 1) for i in range(k)]
    for trial in range(5):
        L = lattice_closure(gens, v0)
        if len(L) == k:
            break
        v0 = [Fr((7 * i * i + 3 * trial + 1) % 13 + 1) for i in range(k)]
    check(len(L) == k, "restricted Hecke algebra generates the new minus space")
    den = 1
    for vec in L:
        for x in vec:
            den = den * x.denominator // gcd(den, x.denominator)
    Wl = [[int(x * den) for x in row] for row in L]
    r_new_up = order_in(Wl, [x * den for x in mat_apply(Ef, v0)])
    check(order_in(Wl, [x * den for x in v0]) == 1, "v0 lies in its own orbit lattice")
    lower = h_new * h_new_minus // gcd(h_new, h_new_minus)
    check(r_new_up % lower == 0, "lower bound divides upper bound")
    rf = rf_exact(N, a, b)
    out = dict(N=N, g=g, gnew=gn, rel_rank=M.rank, abs_rank=n2, P1=M.n, S=S, m_f=m_f, r_f=rf["r_f"], ncusps=M.ncusps,
               d_minus=rf["d_minus"], h_new=h_new, h_new_minus=h_new_minus, r_new_lower=lower, r_new_upper=r_new_up)
    if extras:
        def kdim(rws):
            return len(kernel_modq(rws, n2, QS[0])[0])
        apx = {p: ap[p] for p in (7, 11, 13)}
        rws, dims, dims_m = [], [], []
        minus_rows = [[St[i][j] + (1 if i == j else 0) for j in range(n2)] for i in range(n2)]
        for p in (7, 11, 13):
            rws += [[T[p][i][j] - (apx[p] if i == j else 0) for j in range(n2)] for i in range(n2)]
            dims.append(kdim(rws))
            dims_m.append(kdim(rws + minus_rows))
        U = {}
        for p, Up in Ups.items():
            vals = set()
            for u in (up, um):
                w = [sum(Up[i][j] * u[j] for j in range(n2)) for i in range(n2)]
                j0 = next(j for j, y in enumerate(u) if y)
                lam = Fr(w[j0], u[j0])
                check(all(Fr(x) == lam * y for x, y in zip(w, u)), "U_p eigenvector")
                vals.add(lam)
            check(len(vals) == 1, "same U_p eigenvalue on both signs")
            U[p] = int(vals.pop())
        fr, _ = kernel_modq([[(St[i][j] + (1 if i == j else 0)) % 2 for j in range(n2)] for i in range(n2)], n2, 2)
        out.update(ap7_11_13=[apx[p] for p in (7, 11, 13)], joint=dims, joint_minus=dims_m, U=U, rankF2=n2 - len(fr))
    out["seconds"] = round(time.time() - t0, 2)
    _MS_CACHE[key] = out
    return out


def charpoly_110():
    if "c110" in _MS_CACHE:
        return _MS_CACHE["c110"]
    N = 110
    M = MS(N)
    basis, nontree = M.cycle_basis()
    n2 = len(basis)
    T3 = lam_matrix(M, basis, nontree, M.hecke_cols(3))
    St = lam_matrix(M, basis, nontree, M.star_cols())
    rows = []
    for p in M.ps:
        MM = MS(N // p)
        for imgs in degeneracy_images(M, MM, p):
            colsL = []
            for lam in basis:
                o = {}
                for k, cf in lam.items():
                    for kk, x in imgs[k].items():
                        o[kk] = o.get(kk, 0) + cf * x
                colsL.append(o)
            for r in range(MM.rank):
                row = [colsL[j].get(r, 0) for j in range(n2)]
                if any(row):
                    rows.append(row)
    gn = gnew(N)
    minus = [[St[i][j] + (1 if i == j else 0) for j in range(n2)] for i in range(n2)]
    Vnm = exact_kernel_dense(rows + minus, n2, target_rank=n2 - gn)
    Vm = exact_kernel_dense(minus, n2)
    out = []
    for vecs in (Vnm, Vm):
        piv, V = rref_rational(vecs)
        Mat = [coords_in(piv, V, [sum(T3[i][j] * row[j] for j in range(n2)) for i in range(n2)]) for row in V]
        out.append(sp.factor(sp.Matrix(Mat).charpoly(X).as_expr()))
    res = dict(genus=genus0N(N), gnew=gn, new=out[0], full=out[1])
    _MS_CACHE["c110"] = res
    return res


def stage_modsym_small(facts, cl=None):
    c = (cl or CL)["p3"]
    # Hecke sanity at level 11: T_2 = -2 on H_1(X_0(11))
    M11 = MS(11)
    b11, nt11 = M11.cycle_basis()
    T2 = lam_matrix(M11, b11, nt11, M11.hecke_cols(2))
    check(T2 == [[-2, 0], [0, -2]], "T_2 = -2 at level 11")
    rows = {}
    for N, (a, b, g, gn, m, r, rn, depth, tam) in c["levels"].items():
        if N == 510:
            continue
        o = modsym_level(N, a, b)
        check(o["g"] == g and o["gnew"] == gn, f"dimensions at {N}")
        check(o["m_f"] == m, f"m_f at {N}")
        check(o["r_f"] == r and o["r_f"] == o["m_f"], f"r_f = m_f at {N}")
        check(o["r_new_lower"] == o["r_new_upper"] == rn, f"r_new at {N}")
        check(o["ncusps"] == 2 ** len(primes_of(N)), f"2^omega cusps, Eisenstein dimension 2^omega - 1 at {N}")
        rows[N] = {k: o[k] for k in ("g", "gnew", "m_f", "r_f", "d_minus", "h_new", "h_new_minus", "r_new_upper", "S", "seconds")}
    a2, b2, m2, r2, rn2 = c["astra210"]
    o = modsym_level(210, a2, b2)
    check(o["m_f"] == m2 and o["r_f"] == r2 and o["r_new_upper"] == o["r_new_lower"] == rn2, "Astra's 210 class: 128 = 64 x 2")
    check(ap_frey(a2, b2, 17) != ap_frey(3, 32, 17), "the two 210 classes differ (a_17)")
    rows["210astra"] = {k: o[k] for k in ("m_f", "r_f", "r_new_upper", "seconds")}
    c110 = charpoly_110()
    check((c110["genus"], c110["gnew"]) == c["n110"], "level 110 dimensions")
    check(sp.expand(c110["new"] - sp.sympify(c["new110"].replace("x", "X_")).subs(sp.Symbol("X_"), X)) == 0, "new T_3 at 110")
    check(c110["new"].subs(X, 0) == -8, "P_110^new(0) = -8")
    check(sp.Poly(c110["full"], X).as_expr().subs(X, 0) == 0 and
          sp.roots(sp.Poly(c110["full"], X)).get(0, 0) == c["full110_zero_mult"], "full T_3 at 110 has eigenvalue 0 twice")
    for N, row in rows.items():
        if isinstance(N, int):
            check(vp(row["m_f"], 2) == vp(row["r_new_upper"], 2) + vp(row["r_f"] // row["r_new_upper"], 2), f"length identity at {N}")
    check(rows[114]["m_f"] // 2 ** vp(rows[114]["m_f"], 2) == 15, "odd factor 15 at 114")
    check(vp(rows[62]["r_f"] // rows[62]["r_new_upper"], 2) == 0 and
          vp(rows[66]["r_f"] // rows[66]["r_new_upper"], 2) == vp(rows[66]["r_new_upper"], 2) and
          vp(rows[114]["r_f"] // rows[114]["r_new_upper"], 2) == vp(rows[114]["r_new_upper"], 2), "62 all new; 66 and 114 ties")
    facts.update(levels=rows, n110={"genus": c110["genus"], "gnew": c110["gnew"], "new": str(c110["new"]), "full": str(c110["full"])})


def stage_modsym_510(facts, cl=None):
    c = (cl or CL)["p3"]
    a, b, g, gn, m, r, rn, depth, tam = c["levels"][510]
    o = modsym_level(510, a, b, extras=True)
    s = c["s510"]
    check(o["g"] == g and o["gnew"] == gn == s["gnew"], "dimensions at 510")
    check((o["P1"], o["rel_rank"], o["abs_rank"]) == (s["P1"], s["rel"], s["abs"]), "1296, 217, 202")
    check(o["m_f"] == m and o["r_f"] == r == o["m_f"], "m_f = r_f = 128")
    check(o["r_new_lower"] == o["r_new_upper"] == rn, "r_new = 4")
    check(vp(o["r_f"] // o["r_new_upper"], 2) == 5 and vp(o["r_new_upper"], 2) == 2, "7 = 5 + 2")
    check(o["ap7_11_13"] == [0, 4, -2] and o["joint"] == s["joint"] and o["joint_minus"] == s["joint_minus"], "joint eigenspaces 32, 4, 2")
    check(o["U"] == s["U"], "U_p eigenvalues (W_q = -U_q)")
    check(o["rankF2"] == s["rankF2"], "[Lambda : Lambda+ + Lambda-] = 2^98")
    facts.update(n510={k: o[k] for k in ("P1", "rel_rank", "abs_rank", "g", "gnew", "m_f", "r_f", "d_minus", "h_new",
                                          "h_new_minus", "r_new_upper", "joint", "joint_minus", "U", "rankF2", "seconds")})


# ============================================================================ stage: h2
def stage_h2(facts, cl=None):
    c = (cl or CL)["p3"]
    t = sp.symbols("t")
    rows = {}
    for p, (pis, as_, cs, degf, degrad) in c["h2"].items():
        Pp = lambda e: Poly(sp.sympify(e), t, modulus=p)
        pi, b = Pp(pis), Pp("t + 1")
        check(pi.is_irreducible and pi != Pp("t"), f"hidden prime irreducible, not t (p = {p})")
        a = Pp("t") * pi ** p
        check(a == Pp(as_), f"a = t pi^p (p = {p})")
        cc = a + b
        check(cc == Pp(cs), f"c = a + b (p = {p})")
        check(b != Pp(1), "b != 1")
        for x, y in ((a, b), (a, cc), (b, cc)):
            check(x.gcd(y).degree() == 0, "pairwise coprime")
        check(cc.gcd(cc.diff(t)).degree() == 0, "c squarefree")
        W = a.diff(t) * b - a * b.diff(t)
        check(W == pi ** p, f"W = pi^p (p = {p})")
        n = max(a.degree(), b.degree())
        rad = 1 + pi.degree() + 1 + cc.degree()
        check(n == degf and rad == degrad and n == 2 * p + 1 and rad == 2 * p + 5, f"deg f and deg rad (p = {p})")

        def val(f, q):
            k = 0
            while f.rem(q).is_zero:
                f = f.quo(q)
                k += 1
            return k
        e_pi, d_pi = val(a, pi), val(W, pi)
        e_inf = a.degree() - b.degree()
        d_inf = (2 * n - 2) - W.degree()          # Riemann-Hurwitz: finite ramification is div_0(W) = p[pi]
        sw_pi, sw_inf = d_pi - e_pi + 1, d_inf - e_inf + 1
        mpi, minf = c["h2_local"]["pi"], c["h2_local"]["inf"]
        check((e_pi, d_pi, sw_pi) == (mpi[0] * p, mpi[1] * p, mpi[2]), f"(e, d, sw) at pi (p = {p})")
        check((e_inf, d_inf, sw_inf) == (minf[0] * p, minf[1] * p, minf[2]), f"(e, d, sw) at infinity (p = {p})")
        check(d_pi * pi.degree() + d_inf == 4 * p == 2 * n - 2 and W.degree() == 2 * p, "deg R_f = 4p; div W = p[pi] - 2p[inf]")
        fin_sw = sw_pi * pi.degree()
        check(max(a.degree(), b.degree(), cc.degree()) <= rad - 1 - fin_sw, "finite inequality")
        r_S = rad + 1
        check(n == r_S - 2 - (fin_sw + sw_inf), "global refinement attained")
        check(n == rad - 1 - 3, "deg f = deg rad(abc) - 1 - 3")
        ap_, bp_ = a ** p, b ** p
        check((ap_.diff(t) * bp_ - ap_ * bp_.diff(t)).is_zero, "inseparable control W = 0")
        # fixed-jet collision in F_p[[u]]
        r_, s_ = 2 * p + 1, 2 * p + 2
        J = 3 * p + c["jet_J_offset"]
        lam_r = {p: 1, p + r_: 1}
        lam_s = {p: 1, p + s_: 1}
        jet = lambda lam: {k: v for k, v in lam.items() if k < J}
        check(jet(lam_r) == jet(lam_s), f"identical {J}-jets")
        dval = lambda lam: min(k - 1 for k, v in lam.items() if (k * v) % p)
        check(min(lam_r) == min(lam_s) == p and dval(lam_r) == p + r_ - 1 and dval(lam_s) == p + s_ - 1 and r_ % p and s_ % p,
              "equal e = p, different d")
        rows[p] = dict(deg_f=n, deg_rad=rad, pi=(e_pi, d_pi, sw_pi), inf=(e_inf, d_inf, sw_inf), J=J)
    for (A_, B_, C_), p in zip(c["int_controls"], (3, 5, 7)):
        check(A_ == p ** p and A_ + B_ == C_ and gcd(A_, B_) == 1 and gcd(A_, C_) == 1 and vp(A_, p) == p, "integer controls")
    u, al, be = sp.symbols("u al be", nonzero=True)
    fpoly = u ** 5 + 3 * u ** 2 + 7
    v = sp.symbols("v")
    gv = fpoly.subs(u, (v - be) / al)
    check(sp.simplify(sp.diff(gv, v) - sp.diff(fpoly, u).subs(u, (v - be) / al) / al) == 0, "D_v = alpha^-1 D_u")
    check((3 * 1) % 3 == 0 and sp.Rational(1, 2) * 2 == 1, "ring separators p 1 = 0 and 2x = 1")
    facts.update(h2=rows)


# ============================================================================ stage: ledger
def stage_ledger(facts, cl=None, claims=None, gate=None):
    claims = claims if claims is not None else CLAIMS
    gate = gate if gate is not None else GATE_C
    ids = [x[0] for x in claims]
    check(len(ids) == len(set(ids)), "unique claim ids")
    tally = {"6P2": {"V": 0, "Q": 0, "R": 0}, "6P3": {"V": 0, "Q": 0, "R": 0}}
    for cid, resp, (a, b), text, verdict, kind, stage, note in claims:
        check(verdict in ("V", "Q", "R") and stage in BUDGET, f"{cid} verdict/stage")
        check(cid.startswith("P2-") == (resp == "6P2"), f"{cid} response")
        if verdict in ("Q", "R"):
            check(note.strip() != "", f"{cid} needs a reason")
        tally[resp][verdict] += 1
    check(tally == COUNTS, "claim counts")
    names = [g[0] for g in gate]
    check(names == ["ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM"], "Gate C covers all six anchors")
    facts.update(counts=tally, n_claims=len(claims), gate_c=names)


# ============================================================================ stage: deliverables / privacy
def privacy_regex():
    toks = [r"/Us" + r"ers/", r"/Vol" + r"umes/", r"/t" + r"mp/", r"/\.v" + r"ol/", r"sand" + r"box:", r"ar" + r"tus@",
            r"ly" + r"tiq", r"per" + r"civio", r"oper" + r"ator@"]
    return re.compile("|".join(toks), re.I)


def extended_regex():
    return re.compile(r"private-response-archive/[0-9a-f]{8}-[0-9a-f]{4}|" + r"session" + r"_ledger", re.I)


def scan(text):
    return len(privacy_regex().findall(text)) + len(extended_regex().findall(text))


def stage_deliverables(facts, cl=None, extra_text=None):
    me = Path(__file__).read_bytes()
    hits = {"verifier": scan(me.decode())}
    if extra_text is not None:
        hits["injected"] = scan(extra_text)
    rep = ROOT / REPORT
    status = {"report": "absent", "entry": "absent"}
    if rep.exists():
        text = rep.read_text()
        hits["report"] = scan(text)
        status["report"] = "present"
        check(sha_bytes(me) in text, "the report quotes this verifier's SHA-256")
        for resp in ("6P2", "6P3"):
            v = COUNTS[resp]
            check(f"{v['V']} VERIFIED, {v['Q']} QUALIFIED, {v['R']} REFUTED" in text, f"report quotes the {resp} counts")
        for name, _, _ in GATE_C:
            check(name in text, f"report Gate C row {name}")
        check("List A" in text and "List B" in text, "dual lists present")
    entries = sorted(e for g_ in ENTRY_GLOBS for e in glob.glob(str(ROOT / g_)))
    if entries:
        status["entry"] = f"{len(entries)} present"
        for e in entries:
            et = Path(e).read_text()
            hits["entry"] = hits.get("entry", 0) + scan(et)
            check("opus_audit_w17_6p2_and_6p3.md" in et and "opus_audit_w17_6p2_and_6p3_check.py" in et, "entry cites the report and the verifier")
    check(all(v == 0 for v in hits.values()), f"privacy hits {hits}")
    facts.update(privacy_hits=hits, deliverable_status=status, verifier_sha256=sha_bytes(me), verifier_bytes=len(me))


# ============================================================================ driver
BUDGET = {"custody": 30, "archive": 15, "z2_alg": 60, "z2_sign": 60, "h3": 90, "wall3a": 90, "frey_tate": 120,
          "modsym_small": 180, "modsym_510": 300, "h2": 30, "ledger": 5, "deliverables": 15}
STAGES = {"custody": stage_custody, "archive": stage_archive, "z2_alg": stage_z2_alg, "z2_sign": stage_z2_sign,
          "h3": stage_h3, "wall3a": stage_wall3a, "frey_tate": stage_frey_tate, "modsym_small": stage_modsym_small,
          "modsym_510": stage_modsym_510, "h2": stage_h2, "ledger": stage_ledger, "deliverables": stage_deliverables}


def inputs_digest():
    h = hashlib.sha256()
    for path, (_, sha) in sorted(list(UNTRACKED.items()) + list(TRACKED.items())):
        h.update(f"{path}:{sha}\n".encode())
    h.update(sha_bytes(Path(__file__).read_bytes()).encode())
    return h.hexdigest()


def run_stage(name, facts, **kw):
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(BUDGET[name])
    t0 = time.time()
    try:
        STAGES[name](facts, **kw)
    finally:
        signal.alarm(0)
    return round(time.time() - t0, 2)


def main_run(names, quiet=False, checkpoint=None):
    ck = {}
    dig = inputs_digest()
    if checkpoint and Path(checkpoint).exists():
        ck = json.loads(Path(checkpoint).read_text())
        if ck.get("inputs") != dig:
            ck = {}
    ck.setdefault("inputs", dig)
    ck.setdefault("stages", {})
    allfacts, t_all = {}, time.time()
    for name in names:
        if name in ck["stages"] and name not in ("custody", "deliverables"):
            allfacts[name] = ck["stages"][name]
            if not quiet:
                print(f"[RESUMED] {name}")
            continue
        facts = {}
        secs = run_stage(name, facts)
        facts["seconds"] = secs
        allfacts[name] = facts
        ck["stages"][name] = json.loads(json.dumps(facts, default=str))
        if checkpoint:
            Path(checkpoint).write_text(json.dumps(ck, indent=1, default=str))
        if not quiet:
            short = {k: v for k, v in facts.items() if k not in ("levels", "rows", "n510", "h2", "dyadic")}
            print(f"[PASS] {name} ({secs} s) {json.dumps(short, default=str)[:400]}")
    total = round(time.time() - t_all, 2)
    return allfacts, total


MUTATIONS = [
    ("det-1 lift root number +1", "z2_sign", lambda c: c["astra"].__setitem__("lift_W", 1)),
    ("z_inf norm with positive sign", "z2_sign", lambda c: c["astra"].__setitem__("z_inf_norm", 95668964416)),
    ("sign exponent e = 0", "z2_sign", lambda c: c["astra"].__setitem__("e", 0)),
    ("prompt coefficient -2/sqrt5 as the estimator of mu", "h3", lambda c: c["p2"].__setitem__("estimator_num", -2)),
    ("prompt's log D = 85.1544 as exact", "h3", lambda c: c["p2"].__setitem__("logD", "85.1544")),
    ("R_res digit changed", "h3", lambda c: c["p2"].__setitem__("R_res", "52.4389042631233501231")),
    ("Fejer cutoff L >= 2/a", "h3", lambda c: c["p2"].__setitem__("sqrt12_rule", "2")),
    ("R(1) outside Astra's interval", "h3", lambda c: c["astra"].__setitem__("R1", ("42.2680106967", "42.2680106968"))),
    ("Ind_{D5} replaced by the permutation character", "z2_alg", lambda c: c["p2"].__setitem__("ind_d5", [6, 2, 0, 1, 1])),
    ("C_2 inertia exponents", "z2_alg", lambda c: c["p2"].__setitem__("disc_exps", {"F6": 3, "F10": 5, "F12": 6, "F20": 10, "K5": 2})),
    ("binary lift with an inertia invariant", "z2_alg", lambda c: c["p2"].__setitem__("lift_invariants", 1)),
    ("W(B) = -1", "z2_alg", lambda c: c["p2"].__setitem__("AB_W", (1, -1))),
    ("T-4++ with theta >= 1 - beta", "wall3a", lambda c: c["p2"].__setitem__("T4_example", (Fr(3, 5), Fr(1, 2), Fr(7, 10)))),
    ("negative witness claimed nonnegative", "wall3a", lambda c: c["p2"].__setitem__("weil_negative", False)),
    ("(1,8,9) literal conductor 24", "frey_tate", lambda c: c["p3"].__setitem__("e189_literal", ([0, 7, 0, -8, 0], 24, -4))),
    ("(1,8,9) literal a_11 = +4", "frey_tate", lambda c: c["p3"].__setitem__("e189_literal", ([0, 7, 0, -8, 0], 48, 4))),
    ("dyadic depth 3", "frey_tate", lambda c: c["p3"].__setitem__("dyadic_depth", 3)),
    ("Tamagawa product at 30 = 12", "frey_tate", lambda c: c["p3"]["levels"].__setitem__(30, (-5, 32, 3, 1, 2, 2, 1, 1, 12))),
    ("inflated Eisenstein depth at 62", "frey_tate", lambda c: c["p3"]["levels"].__setitem__(62, (-1, 32, 7, 3, 2, 2, 2, 3, 4))),
    ("constant term 2/3", "frey_tate", lambda c: c["p3"].__setitem__("const_term30", Fr(2, 3))),
    ("m_f(30) = 4", "modsym_small", lambda c: c["p3"]["levels"].__setitem__(30, (-5, 32, 3, 1, 4, 4, 1, 1, 24))),
    ("r_f(102) = 8", "modsym_small", lambda c: c["p3"]["levels"].__setitem__(102, (-81, 64, 15, 3, 16, 8, 2, 3, 64))),
    ("wrong new T_3 polynomial at 110", "modsym_small", lambda c: c["p3"].__setitem__("new110", "(x - 1)**2*(x + 1)*(x**2 + x + 8)")),
    ("full T_3 at 110 without zero eigenvalue", "modsym_small", lambda c: c["p3"].__setitem__("full110_zero_mult", 0)),
    ("m_f(510) = 64", "modsym_510", lambda c: c["p3"]["levels"].__setitem__(510, (-1, 256, 101, 9, 64, 64, 4, 2, 64))),
    ("m_f(510) = 256", "modsym_510", lambda c: c["p3"]["levels"].__setitem__(510, (-1, 256, 101, 9, 256, 256, 4, 2, 64))),
    ("r_new(510) = 2", "modsym_510", lambda c: c["p3"]["levels"].__setitem__(510, (-1, 256, 101, 9, 128, 128, 2, 2, 64))),
    ("rank_F2(1+*) = 97 at 510", "modsym_510", lambda c: c["p3"]["s510"].__setitem__("rankF2", 97)),
    ("H2: sw at pi = 0", "h2", lambda c: c["p3"]["h2_local"].__setitem__("pi", (1, 0, 1))),
    ("H2: jets compared up to 3p+2", "h2", lambda c: c["p3"].__setitem__("jet_J_offset", 3)),
    ("H2: Swan excess 0 at infinity", "h2", lambda c: c["p3"]["h2_local"].__setitem__("inf", (2, 2, 0))),
    ("integer control 27 + 2 = 30", "h2", lambda c: c["p3"]["int_controls"].__setitem__(0, (27, 2, 30))),
    ("binary minimum P (the scalar-twist class)", "z2_alg", lambda c: c["p2"].__setitem__("min_binary_conductor", P)),
    ("z_P gcd root at 89 moved", "z2_sign", lambda c: c["astra"]["gcd_roots"]["z_P"].__setitem__(89, 39)),
    ("eta(q_P) = +1", "z2_sign", lambda c: c["astra"].__setitem__("eta_qP", 1)),
    ("Astra's 210 class with r_new = 4", "modsym_small", lambda c: c["p3"].__setitem__("astra210", (-2401, 2400, 128, 128, 4))),
    ("level 110 with g_new = 4", "modsym_small", lambda c: c["p3"].__setitem__("n110", (15, 4))),
    ("510 joint eigenspaces 32, 4, 1", "modsym_510", lambda c: c["p3"]["s510"].__setitem__("joint", [32, 4, 1])),
    ("510 with U_3 = +1", "modsym_510", lambda c: c["p3"]["s510"].__setitem__("U", {2: 1, 3: 1, 5: 1, 17: 1})),
]


def selftest(quiet=False):
    base = {}
    for name in STAGES:
        f = {}
        run_stage(name, f)
        base[name] = f
    rejected = 0

    def expect_fail(label, fn):
        nonlocal rejected
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(120)
        try:
            fn()
        except CheckError as exc:
            rejected += 1
            if not quiet:
                print(f"  rejected: {label}  [{exc}]")
            return
        finally:
            signal.alarm(0)
        raise SystemExit(f"MUTATION NOT DETECTED: {label}")
    for label, stage, mut in MUTATIONS:
        cl = copy.deepcopy(CL)
        mut(cl)
        expect_fail(label, lambda: STAGES[stage]({}, cl=cl))
    data = bytearray(read_input(TAR))
    data[1000] ^= 1
    expect_fail("one archive byte flipped", lambda: stage_archive({}, tar_bytes=bytes(data)))
    bad_claims = [list(x) for x in CLAIMS]
    bad_claims[0][4] = "R"
    expect_fail("claim counts changed", lambda: stage_ledger({}, claims=[tuple(x) for x in bad_claims]))
    expect_fail("Gate C without ANCHOR-GEOM", lambda: stage_ledger({}, gate=GATE_C[:5]))
    expect_fail("privacy token injected", lambda: stage_deliverables({}, extra_text="see " + "sand" + "box:/x"))
    stand_in = [0, 0, 0, -2, 0]                     # a harmless tuple outside the allowlist
    expect_fail("curve outside the allowlist", lambda: conductor(stand_in))
    expect_fail("Frey pair outside the allowlist", lambda: ap_frey(-3, 16, 5))
    harmless = VALIDATION["11a"][0]                 # allowlisted stand-in placed on a test denylist
    expect_fail("denylisted stand-in refused before arithmetic", lambda: guard(harmless, deny={tuple(harmless)}))
    n = len(MUTATIONS) + 7
    check(rejected == n, "every mutation rejected")
    return rejected


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--stage", action="append")
    ap.add_argument("--json")
    ap.add_argument("--checkpoint")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    names = args.stage or list(STAGES)
    t0 = time.time()
    if args.selftest:
        n = selftest(args.quiet)
        print(f"SELFTEST PASS: all {len(STAGES)} stages pass, {n}/{n} mutation controls rejected ({time.time() - t0:.1f} s)")
        return
    facts, total = main_run(names, quiet=args.quiet, checkpoint=args.checkpoint)
    out = {"facts": facts, "total_seconds": total, "stages": names}
    if args.json:
        Path(args.json).write_text(json.dumps(out, indent=1, default=str))
    print(f"ALL {len(names)} STAGES PASS ({total} s)")


if __name__ == "__main__":
    main()
