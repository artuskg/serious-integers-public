#!/usr/bin/env python3
"""Opus 5.5 cross-family audit of W18-6P1 (Z2 A_5 tensor stabilization, ClassGroupsAndFields) and W18-6P2
(global positivity, BMY/SharpMordell, Frames, EffectiveSubspace => Skolem), adjudicated against the blind Astra
commits 29a4dc8 (Z2 cone), b29a276 (ClassGroupsAndFields/BMY), f34eafd (EffectiveSubspace => Skolem*) and 0d71842.

Run from the repository root (paths resolve from this file):

    uv run --offline --with sympy python3 -B attacks/checks/opus_audit_w18_6p1_and_6p2_check.py [--selftest]
        [--stage NAME ...] [--json OUT] [--checkpoint FILE] [--quiet]

Stages (each under its own SIGALRM budget, listed in BUDGET):
  custody          SHA-256 of every pinned input (the two untracked responses and the TAR from disk, tracked inputs as
                   blobs at the pin 6f2c713), Astra commits are ancestors of the pin with unchanged blobs, byte-identical
                   response mirrors, HEAD drift, prior-art theorem names, every claim range has non-blank edges.
  archive          the 346,624-byte TAR read in memory: 41 Lean files + 1 directory, every line anchor either response
                   or this audit relies on (EffectiveSubspace R = number of forms, MalleUpper 0 < a, IsCriticalClass 7 ...).
  a5               A_5 from the 60 even permutations: character table, ten tensor products, closed forms (2)-(4) for
                   d <= 300, Sym^d via Newton identities, Euler cone (6), all 59 subgroups and 159 inductions
                   (58/158/16 proper), exact facets of the monomial cones (W18-6P1 with e_0, Astra proper-only, both
                   7+2 augmentations), thresholds 4,4,2,1, decomposition (9), witnesses of both sides, Heilbronn (14)
                   on the cyclic cone, pole bounds (15), (16), conductor example, (28).
  analytic         2(1+cos)^2 identity, eta/zeta on (0,1), Weil explicit formula (17) replayed over Q against 40 zeta
                   zeros, Plancherel, H_phi identity, the finite-Gram spectral countermodel, D_m series identity.
  classfields      five-to-six domination, tower shift, Hom/HCF torsion identity on random abelian groups, padding,
                   radical-sum U => M, a-full counts and 4^a, tau_d sums, compositum index lifting, different bound.
  local_global     (x^2-13)(x^2-17)(x^2-221): quadratic residues for all odd p < 10^4, the three special places.
  bmy_frames       Jacobian derivation and cokernel R/(pi^m), Gauss norm, pole boundary, determinant vs evaluation,
                   self-intersection, scaling, eta_A = +-det(A) Omega / prod l (r = 2, 3), Frames identity, blowup,
                   SharpMordell specialization on random coprime triples, Vojta/Ridout arithmetic, ES Roth frame.
  subspace_skolem  exact unit-equation frame identity (LHS = H^-(r+1)), one-place sum frame, moving support weight,
                   height growth, log(k+1) <= sqrt k, phi(q)^2 >= q/2, period divisibility, Mahler coefficient bound,
                   one-sided return lemma with 2 pi < 7, count-6/7 parity, f34eafd tower margins in log space.
  spectral         P_n projectors, A_5 isotypic projectors on 12 cosets, Hilbert-Schmidt trace identity, Q(i) at 3,
                   no all-prime Frobenius lift, Artin => Dedekind characters on all subgroup pairs of A_5 and S_4.
  fourterm         literal HeightLe composition H_0 = ack(13,30) + (ack(13,28)+1) log 3, {-1,0,1}^4 brute force, 3-adic
                   step, Ackermann vs T_6(421).
  ledger           the claim ledger (W18-6P1: 64 claims, W18-6P2: 53 claims) and the Gate C table over six anchors.
  deliverables     privacy scan of this verifier, the report and the wiki entry (patterns built at run time), and
                   consistency of the report with the ledger (absent parts are reported, never silently passed).

--selftest runs every stage once and then the mutation controls (each must be rejected): corrupted claims from both
responses and from Astra, one flipped archive byte, the claim ledger, Gate C and the privacy scan.
The verifier reads its inputs only and writes nothing except an explicitly requested --json or --checkpoint file.
No Lean, Lake or leanchecker command is run. No elliptic curve is evaluated (the sealed holdout is out of scope).
"""
import argparse
import cmath
import copy
import glob
import hashlib
import io
import json
import math
import random
import re
import signal
import subprocess
import tarfile
import time
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, log, log2, pi
from pathlib import Path

import mpmath as mp
import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
PIN = "6f2c713"


# ============================================================================ infrastructure
class CheckError(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, ok=False):
    res = subprocess.run(["git", "-C", str(ROOT)] + list(args), capture_output=True)
    if ok:
        return res.returncode == 0
    if res.returncode != 0:
        raise CheckError(f"git {' '.join(args)} failed")
    return res.stdout


def pin_blob(path, rev=PIN):
    return git("cat-file", "blob", f"{rev}:{path}")


def disk(path):
    return (ROOT / path).read_bytes()


def vp(x, p):
    x = abs(x)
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


R1 = "attacks/wave-18/private-response-archive/prompt_w18_6p1_response.md"
R2 = "attacks/wave-18/private-response-archive/prompt_w18_6p2_response.md"
TAR = "attacks/wave-15r/statements_only.tar"
A_Z2 = "attacks/wave-17/astra_w17_z2_a5_lifts_cone_and_offline_obstruction.md"
A_BMY = "attacks/wave-17/astra_w17_bmy_slope1_sharpmordell_abc_and_isdualising_unification.md"
A_SKO = "attacks/wave-17/astra_w17_41file_deep_reduction_web.md"
A_DAG = "attacks/wave-17/astra_w17_41file_root_dag_bmy_and_tower_forensics.md"
W10 = "attacks/lean_direct/DirectArrow_W10_ClassGroups_PolynomialValues_Collapse.lean"
UNTRACKED = {
    R1: (45980, "5c8845adcfc4c4d0d380ad83c9b06dbcc0467abdefb0632dab34757d53e83147"),
    R2: (43399, "5d62731bf42876a4c9893f5dd6c39cff9b3230241623e74687fd2a0139852b52"),
    TAR: (346624, "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"),
}
TRACKED = {
    "attacks/wave-18/web_ui_prompts/prompt_w18_6p1_z2_tensor_positivity_and_classfields.md":
        (10506, "4b59a2c526536c3289c398f5e62af1611ad0f059ca90a25142cbe67af207f492"),
    "attacks/wave-18/web_ui_prompts/prompt_w18_6p2_global_positivity_bmy_subspace_and_three_walls.md":
        (12056, "763f7415a9e11b934b6e426c455188d7348bf052a9cb6102cbbca092bf3077de"),
    A_Z2: (49940, "e4cc66022974e0257c69f839b47bac23bc563740fb1896189039abe644776637"),
    A_BMY: (69172, "bf9483af89a658bb500f54e811fe5c0dc9a8da3c0c90a8fe249285c70f1257b5"),
    A_SKO: (74356, "81de2368731471f57db761bd19ce3be1b5bc60d68dae157108220ae6b07d69ae"),
    A_DAG: (97130, "36d8c1af8dd1140ff578e1373a03c89ba19a621df911621c722ff19712adba8e"),
    "STRENGTH_LEDGER.md": (14319, "a16da98fb81ba736f37cb24163740814f44b17dbb2ed2bab289c2df370bc0d24"),
    W10: (48901, "42610a9f2a642f597e79625ceb3fe03ce8858872dee52ac43104def006700b40"),
}
COMMITS = {"29a4dc8": A_Z2, "b29a276": A_BMY, "f34eafd": A_SKO, "0d71842": A_DAG,
           "c320d89": "attacks/wave-18/web_ui_prompts/prompt_w18_6p1_z2_tensor_positivity_and_classfields.md",
           "9059708": "attacks/wave-18/web_ui_prompts/prompt_w18_6p2_global_positivity_bmy_subspace_and_three_walls.md"}
RESP = {"6P1": R1, "6P2": R2}
REPORT = "attacks/wave-18/opus_audit_w18_6p1_and_6p2.md"
ENTRY_GLOBS = ("wiki/inbox/*_opus55-w18-audit_6p1-6p2-*.md", "wiki/archive_inbox/*_opus55-w18-audit_6p1-6p2-*.md")

_CACHE = {}


def read_input(path):
    if path not in _CACHE:
        _CACHE[path] = disk(path) if path in UNTRACKED else pin_blob(path)
    return _CACHE[path]


# ============================================================================ claimed values (mutated by --selftest)
def _m3(d):
    e, n = (-1) ** d, 3 ** d
    return (n + 15 * e + 12 * lucas(d), 3 * n - 15 * e + 12 * lucas(d + 1), 3 * n - 15 * e - 12 * lucas(d - 1),
            4 * n - 12 * lucas(d), 5 * n + 15 * e)


def _m4(d):
    e, n = (-1) ** d, 4 ** d
    return (n + 20 + 24 * e, 3 * n + 12 * e, 3 * n + 12 * e, 4 * n + 20 - 24 * e, 5 * n - 20)


def _m5(d):
    e, n = (-1) ** d, 5 ** d
    return (n + 15 + 20 * e, 3 * n - 15, 3 * n - 15, 4 * n + 20 * e, 5 * n + 15 - 20 * e)


CL = {
    "p1": {
        "sizes": [1, 15, 20, 12, 12],
        "tensor": {("3", "3"): (1, 1, 0, 0, 1), ("3", "3'"): (0, 0, 0, 1, 1), ("3", "4"): (0, 0, 1, 1, 1),
                   ("3", "5"): (0, 1, 1, 1, 1), ("3'", "3'"): (1, 0, 1, 0, 1), ("3'", "4"): (0, 1, 0, 1, 1),
                   ("3'", "5"): (0, 1, 1, 1, 1), ("4", "4"): (1, 1, 1, 1, 1), ("4", "5"): (0, 1, 1, 1, 2),
                   ("5", "5"): (1, 1, 1, 2, 2)},
        "closed": {"3": _m3, "4": _m4, "5": _m5},
        "m3_examples": {2: (1, 1, 0, 0, 1), 3: (1, 3, 1, 1, 2), 4: (3, 6, 3, 4, 7)},
        "sym2": {"3": (1, 0, 0, 0, 1), "4": (1, 0, 0, 1, 1), "5": (1, 0, 0, 1, 2)},
        "euler_rows": [("1", "3", "3", "4", "5"), ("1", "-1", "-1", "0", "1"), ("1", "0", "0", "1", "-1"),
                       ("1", "phi", "psi", "-1", "0"), ("1", "psi", "phi", "-1", "0")],
        "induction": {("A4", "1"): (1, 0, 0, 1, 0), ("A4", "w"): (0, 0, 0, 0, 1), ("D10", "1"): (1, 0, 0, 0, 1),
                      ("D10", "sgn"): (0, 1, 1, 0, 0), ("S3", "1"): (1, 0, 0, 1, 1), ("S3", "sgn"): (0, 1, 1, 1, 0),
                      ("C5", "1"): (1, 1, 1, 0, 1), ("C5", "l1"): (0, 1, 0, 1, 1), ("C5", "l2"): (0, 0, 1, 1, 1),
                      ("C3", "1"): (1, 1, 1, 2, 1), ("C3", "l"): (0, 1, 1, 1, 2), ("C2", "1"): (1, 1, 1, 2, 3),
                      ("C2", "sgn"): (0, 2, 2, 2, 2), ("V4", "1"): (1, 0, 0, 1, 2), ("V4", "nt"): (0, 1, 1, 1, 1)},
        "gens": [(1, 0, 0, 0, 0), (0, 0, 0, 0, 1), (1, 0, 0, 1, 0), (0, 1, 1, 0, 0), (0, 1, 1, 1, 0), (0, 1, 0, 1, 1),
                 (0, 0, 1, 1, 1)],
        "aug": [(1, 1, 0, 0, 1), (1, 0, 1, 0, 1)],
        "thresholds": {"3": 4, "3'": 4, "4": 2, "5": 1},
        "delta14": (-1, -1, -1, 1),
        "z3": (0, -1, 1, 1, 0), "z4": (1, 1, 1, -1, 0), "w3": (0, -1, 1, 1, 1), "w4": (1, 1, 1, -1, 1),
        "pole_bounds": {"3": (4, 1), "4": (5, 2)},           # m >= ceil(num*k/den)
        "heilbronn_power": 2,
        "fields": {"F5": (1, 0, 0, 1, 0), "F6": (1, 0, 0, 0, 1), "F12": (1, 1, 1, 0, 1)},
        "cond_example": {3: (8, 2), 5: (8, 4)},
        "tensor_cond": {"3": lambda d: (3 ** d - (-1) ** d) // 2, "4": lambda d: 4 ** d // 2,
                        "5": lambda d: (5 ** d - 1) // 2},
        "weil_pole_sign": 1, "gram_B_indefinite": True, "Dm_shift": 1,
    },
    "cg": {"six_exp": 27, "reach_exp": 11, "Ad_exp2": lambda d: d * (d + 1) // 2, "pad": lambda d, l: (d + 1) * l, "hom_phi": True, "afull_base": 4,
           "rad_exp": lambda a: Fr(1, a)},
    "lg": {"radicands": (13, 17, 221)},
    "p2": {"coker": lambda m: m, "delta_sign": -1, "pole_finite": lambda r, m: r < m, "det_norm": 0,
           "eval_norm": 1, "selfint": (1, 2), "blowup_mult": 3, "diff_scale": "t(1-t)c", "vojta_eps": lambda n: Fr(1, n + 2),
           "lhs_exp": 1, "roth_const": 144, "eta_det": True, "one_place_exp": 0, "Pn_index": lambda n: 1 + n * n,
           "frob3": (1, 1), "log_root": Fr(1, 2), "dim_H1_inv": 0},
    "sk": {"phi_half": Fr(1, 2), "q_bound": lambda d: 2 * d * d, "two_pi_margin": 7, "parity_free_counts": None},
    "astra": {"rays": [(1, 0, 0, 1, 0), (1, 0, 0, 0, 1), (0, 1, 1, 0, 0), (0, 1, 1, 1, 0), (0, 1, 0, 1, 1),
                       (0, 0, 1, 1, 1), (0, 0, 0, 0, 1)],
              "tstar": [(1, 0, 0, 1, 0), (1, 0, 0, 0, 1), (0, 1, 1, 0, 0), (0, 1, 1, 1, 0), (0, 1, 0, 1, 1),
                        (0, 0, 1, 1, 1), (0, 0, 0, 0, 1), (1, 1, 0, 0, 1), (1, 0, 1, 0, 1)],
              "witnesses": [(0, -1, 1, 0, 1), (3, -1, 1, 0, 1), (2, 1, 1, -1, 1)],
              "pointwise": [(3, -1, 1, 0, 1), (2, 1, 1, -1, 1)],
              "counts": (59, 159, 17, 58, 158, 16),
              "power4": (3, 3, 2, 1, 2)},                    # 3^4 = 3E + 3C + 2B + A + 2G
    "ft": {"ack_args": (13, 30), "count_args": (13, 28)},
}


# ============================================================================ claim ledger and Gate C
# (id, response, (first, last line), claim, verdict V/Q/R, stage, evidence / adjudication note)
CLAIMS = [
    ("P1-01", "6P1", (78, 88), "A_5 character table on 1, 2A, 3A, 5A, 5B (sizes 1, 15, 20, 12, 12) is orthonormal and complete", "V", "a5",
     "Rebuilt from the 60 even permutations; chi_4 = fix - 1; sum of squared degrees 60. Same table as Astra 29a4dc8."),
    ("P1-02", "6P1", (90, 105), "All ten nontrivial tensor products of A_5 irreducibles", "V", "a5", "Weighted inner products."),
    ("P1-03", "6P1", (109, 117), "Spectral formula (1) for tensor-power multiplicities", "V", "a5", "Exact in Z[phi] for d <= 300."),
    ("P1-04", "6P1", (119, 153), "Closed forms (2)-(4) for m(3,d), m(4,d), m(5,d); 3' by exchange", "V", "a5",
     "Equal to the direct computation for 1 <= d <= 300; the same table as Astra 29a4dc8 section 2.1."),
    ("P1-05", "6P1", (155, 160), "m(3,2), m(3,3), m(3,4) = (1,1,0,0,1), (1,3,1,1,2), (3,6,3,4,7)", "V", "a5",
     "Matches Astra's 3^4 = 3E + 3C + 2B + A + 2G."),
    ("P1-06", "6P1", (162, 171), "Symmetric-power generating function (5)", "V", "a5",
     "Newton-identity determinants; Sym^d multiplicities are nonnegative integers for d <= 12; Sym^2 checked."),
    ("P1-07", "6P1", (175, 204), "Euler-coefficient positivity cone (6), including ramified inertia averages", "V", "a5",
     "Rows are the class columns of the table; the same five inequalities as Astra's pointwise cone."),
    ("P1-08", "6P1", (206, 211), "Cone (6) is simplicial with class indicators 1_C as extremal functions", "V", "a5", "Column orthogonality."),
    ("P1-09", "6P1", (215, 235), "Induction table from A_4, D_10, S_3, C_5, C_3, C_2 and V_4", "V", "a5",
     "All 59 subgroups and 159 inductions enumerated; every row reproduced (convention chi_3(5A) = phi, lambda(g) = zeta_5 for g in 5A)."),
    ("P1-10", "6P1", (237, 246), "The monomial cone is generated exactly by e_0, e_5, u, v, w, r, r'", "V", "a5",
     "Cone of all 159 induced characters equals the cone of these 7, each extreme. Astra's proper-only cone uses B = e_0 + e_5 instead of e_0 (wiki B392)."),
    ("P1-11", "6P1", (248, 263), "Exact dual (8)", "V", "a5", "The seven pairings with the generators (bipolar theorem)."),
    ("P1-12", "6P1", (265, 271), "Farkas: an order inequality follows iff its vector lies in cone(a_j)", "V", "a5",
     "Finite-dimensional Farkas; the same statement as Astra section 2.2."),
    ("P1-13", "6P1", (275, 285), "Decomposition (9) into 1, 5, 3+3', 3+4+5, 3'+4+5", "V", "a5", "Exact symbolic identity."),
    ("P1-14", "6P1", (287, 306), "rho_3: b-c = F_d, v = a+u, u_d = (3^d-3L_d)/15, delta recursion, delta_1..4 = -1,-1,-1,1; threshold 4", "V", "a5",
     "All identities for d <= 300; the (9) coefficients are nonnegative exactly for d >= 4."),
    ("P1-15", "6P1", (308, 320), "rho_4 and rho_5 coefficient formulas; thresholds 2 and 1", "V", "a5", "d <= 300."),
    ("P1-16", "6P1", (322, 330), "2 theta_d is a nonnegative sum of inductions of nontrivial linear characters, so L(s, theta_d) is entire", "V", "a5",
     "5, 3+3', 3+4+5, 3'+4+5 are Ind of nontrivial characters of A_4, D_10, C_5, C_5; a meromorphic function with entire square is entire."),
    ("P1-17", "6P1", (332, 336), "Sharpness: z_3 = (0,-1,1,1,0), z_4 = (1,1,1,-1,0) lie in M* and pair to -1", "V", "a5",
     "z_3 pairs to -1 with chi_3^d for d = 1, 2, 3; z_4 with chi_4."),
    ("P1-18", "6P1", (340, 352), "chi_3^3 = chi_3^2 + v + r; cone(M, all pure powers d >= 2) = M + cone(chi_3^2, chi_3'^2)", "V", "a5",
     "Every pure power d <= 300 lies in the augmented cone; both new rays are needed. Astra's T = M + cone(U, V) (wiki B392)."),
    ("P1-19", "6P1", (355, 369), "Augmented dual (8)+(11); w_3 = (0,-1,1,1,1), w_4 = (1,1,1,-1,1) satisfy all nine", "V", "a5",
     "They also pass Astra's nine T* tests, and Astra's three witnesses pass these nine. Unlike Astra's (3,-1,1,0,1) and (2,1,1,-1,1), w_3 and w_4 are not pointwise nonnegative (negative at 5A and 3A)."),
    ("P1-20", "6P1", (371, 371), "Zero exclusion fails: n = e_i pairs nonnegatively with every honest character", "V", "a5", "Immediate."),
    ("P1-21", "6P1", (373, 381), "Finite-list dual witness; every nontrivial irreducible square contains 5", "V", "a5",
     "The same as Astra section 2.2, last bullet."),
    ("P1-22", "6P1", (383, 391), "(N 1 + 3)^2 for all N with n_0 = 0 gives (2N+1) n_3 + n_5 >= 0", "V", "a5", "Astra's (k1+i)^2 argument."),
    ("P1-23", "6P1", (393, 401), "m_i(rho,d)/(dim rho)^d tends to dim chi_i / 60", "V", "a5", "At d = 200 the ratios agree to 1e-12."),
    ("P1-24", "6P1", (409, 417), "Literal audit of ArtinHolomorphy 27-51, DedekindConjecture 10-20, ERH 8-12", "V", "archive", "Line tokens."),
    ("P1-25", "6P1", (421, 449), "Artin implies both Dedekind clauses via U_{H cap J}/(U_H + U_J)", "V", "spectral",
     "The virtual character is genuine with no trivial part for all 3,481 subgroup pairs of A_5 and all 900 of S_4. Prior art: R6 (Lean); agrees with the 3,481-pair census in the wiki (m_1 = 0)."),
    ("P1-26", "6P1", (453, 471), "Nontrivial irreducible Artin L-functions are holomorphic and nonzero on Re s = 1", "V", "analytic",
     "3 + 4 cos t + cos 2t = 2(1 + cos t)^2; Hecke plus Brauer, classical."),
    ("P1-27", "6P1", (475, 489), "ERH implies Artin holomorphy and nonvanishing off Re s = 1/2 in the open strip (13)", "V", "analytic",
     "Abelian factorization plus Brauer; critical-line poles remain."),
    ("P1-28", "6P1", (493, 512), "Heilbronn: sum n_chi^2 <= m^2", "V", "a5",
     "Checked on every integer vector in [-3,4]^5 obeying A_5 cyclic-subgroup positivity."),
    ("P1-29", "6P1", (514, 548), "n_3 = -k forces m >= 4k, n_4 = -k forces m >= ceil(5k/2), both sharp; m <= 2 excludes poles", "V", "a5",
     "Exact LP certificates on all of M* (reg + 4e_3 = e_0 + e_5 + 3v + 4r, 2 reg + 5e_4 = 2u + w + 5r + 5r'); box minimisation for k <= 3; witnesses for k <= 60."),
    ("P1-30", "6P1", (552, 566), "zeta_F5 = zeta L_4, zeta_F6 = zeta L_5, zeta_F12 = zeta L_3 L_3' L_5; no rho_4 in degree 12", "V", "a5", ""),
    ("P1-31", "6P1", (568, 578), "eta > 0 and zeta < 0 on (0,1), so L_4 is holomorphic near every real point of (0,1)", "V", "analytic",
     "The same real-axis result as Astra 29a4dc8."),
    ("P1-32", "6P1", (580, 582), "w_4 has n_0 = 1; z_3 has total order 0 in zeta_F12", "V", "a5", ""),
    ("P1-33", "6P1", (586, 625), "Centered Weil explicit formula (17)", "V", "analytic",
     "Replayed over Q with Gaussian tests against 40 and 25 zeta zeros: both sides agree to 1e-14 with nonzero prime terms; the log|D| term by Plancherel."),
    ("P1-34", "6P1", (627, 638), "Discriminant term 8 log 41959 ||g||^2; (18) for all g is equivalent to RH for zeta_F12", "V", "analytic",
     "D_F12 = 41959^8 as supplied (order-3 inertia gives exponent 8); Weil's criterion is classical."),
    ("P1-35", "6P1", (640, 650), "An off-line real pair contributes the indefinite form [[0,m],[m,0]]", "V", "analytic", "Eigenvalues m and -m."),
    ("P1-36", "6P1", (652, 652), "Order-3 and order-5 tame inertia both give exponent 8 in disc F_12 but rho_4 exponents 2 and 4", "V", "a5",
     "Orbit counts on the 12 cosets of C_5."),
    ("P1-37", "6P1", (656, 674), "Finite Gram tests cannot exclude an off-line zero (spectral countermodel)", "V", "analytic",
     "Three Gaussians: quartet form indefinite, MA + B positive semidefinite, P(1 - s) = P(s)."),
    ("P1-38", "6P1", (678, 696), "D_m^m = L e^{m C_m}; D_m continues iff every divisor order is divisible by m", "V", "analytic",
     "Series identity checked numerically; the k = 1 term cancels."),
    ("P1-39", "6P1", (698, 698), "Attribution of the D_m route to Gun-Hazra-Sahu, Theorem 5 and Corollary 6", "Q", "analytic",
     "The consequence for unbounded m is immediate; the citation and theorem numbers were not checked offline."),
    ("P1-40", "6P1", (702, 706), "Ordinary order zero is incompatible with a positive-degree gamma factor", "V", "analytic",
     "Trivial zeros at the gamma poles force order >= 1 (Jensen)."),
    ("P1-41", "6P1", (714, 728), "ClassGroupsAndFields: own tower, eps_g = 1/(g+1), g bounds degree and torsion order in the six-tower block", "V", "archive", ""),
    ("P1-42", "6P1", (733, 750), "Five-to-six domination F(n,g) <= C(g) for n <= g(g+1); exponent 11 suffices", "V", "classfields",
     "Exact for g <= 200. Prior art: Gate-B #74 fiveExp_le_towerConst; b29a276 step 4."),
    ("P1-43", "6P1", (754, 766), "U_C => D_C => N_C and M_C => N_C at the same constant", "V", "classfields", "Prior art: #74."),
    ("P1-44", "6P1", (770, 778), "|A[l]| = |Hom(A, C_l)| = sum over e | l of phi(e) c_e", "V", "classfields", "Direct counts on random finite abelian groups."),
    ("P1-45", "6P1", (780, 800), "U_F => T_F: |Cl[l]| <= l F(dl,g) D^theta <= F((d+1)l,g) D^theta", "V", "classfields",
     "The same chain as b29a276 section 4 step 3."),
    ("P1-46", "6P1", (802, 809), "ClassGroupsAndFields.Statement <=> U_F and M_F", "V", "classfields",
     "True but not minimal: U_F => M_F at the printed constant (radical sum, b29a276 step 2), so Statement <=> U_F."),
    ("P1-47", "6P1", (821, 839), "D => M with constants via a-full discriminants and #{a-full <= X} <= 4^a X^(1/a)", "V", "classfields",
     "Counts for a <= 6, X <= 10^5; prod zeta(j/a) <= C(2a-1, a) <= 4^a."),
    ("P1-48", "6P1", (841, 862), "M in all degrees => U by compositum amplification", "Q", "classfields",
     "Index lifting index_E >= n/d verified on S_4, S_5 pair and triple actions; the tame/different discriminant bound and the fibre count are sketched only."),
    ("P1-49", "6P1", (868, 872), "v_p(D_K) <= d(1 + floor(log_2 d)), so |D| <= m^(B_d)", "V", "classfields", "Serre's different bound; checked for d <= 500."),
    ("P1-50", "6P1", (874, 885), "N_d(X) <= A_d X^(d(d+1)/4) with the explicit A_d of (25)", "Q", "classfields",
     "A_d has exactly the form that coefficient counting gives when every conjugate of a primitive integral element is at most 2^(d+1) d^3 sqrt X (checked for d <= 8); that Minkowski/grid bound is sketched, not proved."),
    ("P1-51", "6P1", (887, 899), "|Cl(K)[l]| <= 2^d sqrt(D) (1 + log(2^d sqrt D))^(d-1) (26)", "V", "classfields",
     "Minkowski constant <= 1; tau_d sum bound for d <= 5, Y <= 3000."),
    ("P1-52", "6P1", (901, 910), "Ellenberg-Venkatesh GRH bound (27)", "Q", "classfields", "External theorem, not checked offline."),
    ("P1-53", "6P1", (912, 921), "Information-loss examples C_{l^r} versus C_l^r and a_{j^2} = j", "V", "classfields", ""),
    ("P1-54", "6P1", (931, 952), "Tame C_2 conductors of rho^{(x)d} are (3^d-(-1)^d)/2, 4^d/2, (5^d-1)/2; none eventually ds", "V", "a5", ""),
    ("P1-55", "6P1", (956, 967), "(x^2-13)(x^2-17)(x^2-221) is everywhere locally soluble with no rational point", "V", "local_global",
     "Quadratic residues for all odd p < 10^4."),
    ("P1-56", "6P1", (971, 973), "No polynomial L^2 -> L is injective over a characteristic-zero local field", "V", "local_global",
     "Implicit-function argument (Poonen)."),
    ("P1-57", "6P1", (977, 1001), "Adelic degree additivity (30) and the cited height interfaces", "V", "archive", "Product formula; line tokens."),
    ("P1-58", "6P1", (1005, 1030), "FourTermEquation => x^N + 3y^N injective on Q^2 for odd N >= 7 with N log 2 > H_0", "V", "fourterm",
     "H_0 from the literal HeightLe 29; brute force on {-1,0,1}^4. Gives no T_6(421) threshold; R10 (#78) already reaches FueterPolyaExplicit."),
    ("P1-59", "6P1", (1034, 1034), "PolynomialValues.FewValues => FueterPolyaConjecture.NotOntoNat", "V", "archive",
     "Prior art: #74 polynomialValues_implies_notOntoNat."),
    ("P1-60", "6P1", (1035, 1038), "Computable SkolemBound => SkolemDecidable; thresholds give the zero-set and simple-class decisions", "V", "archive",
     "Finite search; IsSimpleRecurrence and IsSimpleList encodings."),
    ("P1-61", "6P1", (1039, 1039), "Relative ABC specializes to the field-ABC component over Q", "V", "archive", "Prior art: R1 (Lean-direct)."),
    ("P1-62", "6P1", (1040, 1040), "EffectiveMordell and MordellPlaneCurves plane-height components agree", "V", "archive",
     "Prior art: the only two-file SCC of R1-R9."),
    ("P1-63", "6P1", (1042, 1042), "ErdosSzemeredi 43-54 and 60-61 are separate sum-product inequalities", "V", "archive", ""),
    ("P1-64", "6P1", (1052, 1067), "Gate C ledger; Axiom D is not defined in the archive", "V", "archive", "No archive declaration named Axiom D."),
    # ------------------------------------------------------------------ W18-6P2
    ("P2-01", "6P2", (69, 89), "Predicate comparison table for BMY, Sharp, Height and Lang; the four lattices differ", "V", "archive",
     "Every cited line carries the named declaration."),
    ("P2-02", "6P2", (93, 117), "Common normalization: mass scales by |a|^(2/m), squared norm by |a|^2, multiplier ideal by a^-1", "V", "bmy_frames",
     "Product formula on random rationals."),
    ("P2-03", "6P2", (121, 129), "Mass finite iff r < m, logarithmic divergence at r = m", "V", "bmy_frames", ""),
    ("P2-04", "6P2", (133, 159), "delta = u d_u - v d_v; image (u,v) theta; cokernel R/(pi^m) of length m; node weight m log Np", "V", "bmy_frames",
     "Converges with b29a276 (length m) and 0d71842 section 3 (wiki B395)."),
    ("P2-05", "6P2", (161, 167), "du/u is logarithmic with coefficient one for every m (Gauss valuation)", "V", "bmy_frames", ""),
    ("P2-06", "6P2", (171, 181), "Fixed determinant norm 1 but evaluation norm e^T", "V", "bmy_frames", ""),
    ("P2-07", "6P2", (183, 188), "BMY wedgeNorm/detDegree versus Sharp CanonicalLe evaluation", "V", "archive", ""),
    ("P2-08", "6P2", (190, 196), "(L + pi* N_c)^2 = L^2 + 2cd; rescaling keeps curvature and nefness", "V", "bmy_frames", ""),
    ("P2-09", "6P2", (200, 204), "Sharp Mordell contains DiscMordell with G(s) = ack(19, s+5)", "V", "archive", ""),
    ("P2-10", "6P2", (206, 213), "The marked line (t; 0, 1, oo) is good off abc; conductor <= log rad(abc)", "V", "bmy_frames", ""),
    ("P2-11", "6P2", (216, 222), "u = 1/(z-t) and f(U) = U(U+1/t)(U-1/(1-t)) satisfy IsPolynomial", "V", "bmy_frames", ""),
    ("P2-12", "6P2", (224, 234), "diffHeight(alpha) = log c via the primitive vector (-b, a, c)", "V", "bmy_frames", ""),
    ("P2-13", "6P2", (236, 251), "c <= exp(ack(19, max(3,n)+5)) rad(abc)^(1+1/(n+1))", "V", "bmy_frames",
     "Prior art: Gate-B #90 (Sharp Mordell => all-eps rational abc)."),
    ("P2-14", "6P2", (253, 257), "This does not give tower_3(12n+90) of AbcInequalityRationals:40", "V", "archive", ""),
    ("P2-15", "6P2", (261, 267), "Height and LangSilverman have clauses beyond a shared degree formula", "V", "archive", ""),
    ("P2-16", "6P2", (275, 291), "ES conclusion h(y) <= 4^r (r+1)^2 (1 + listHeight) is independent of T; the cutoff sees T only via sum log Nv", "V", "archive",
     "singleBound r R d n has R = number of forms (Fin R -> Fin r -> K), not |T|."),
    ("P2-17", "6P2", (293, 295), "Vojta.Statement is the conjunction of its explicit and qualitative forms", "V", "archive",
     "Literal reading; prior art (Fable, lean-direct) shows the conjunction is equivalent to vojtaExplicit alone."),
    ("P2-18", "6P2", (299, 314), "Frames proximity identity", "V", "bmy_frames", ""),
    ("P2-19", "6P2", (316, 335), "eta_A = +-det(A) Omega_x / prod l_i(x)", "V", "bmy_frames", "Symbolic for r = 2, 3."),
    ("P2-20", "6P2", (339, 343), "Replacing X by X/N divides LHS by N", "V", "bmy_frames", ""),
    ("P2-21", "6P2", (345, 365), "Concurrent-line blowup K_Y + D' = pi*(K + D) - E and h_E([1:2:N]) = log N + O(1)", "V", "bmy_frames", ""),
    ("P2-22", "6P2", (369, 386), "Vojta gives qualitative abc with slope 1 + 1/(n+1)", "V", "bmy_frames",
     "truncatedCount uses min(l, logNorm) (Vojta 186); b29a276 records the same specialization with a free constant."),
    ("P2-23", "6P2", (388, 420), "Vojta gives qualitative Roth and Ridout, with the exterior estimate rho/(|alpha|+rho) q^-2", "V", "bmy_frames", ""),
    ("P2-24", "6P2", (424, 440), "ES gives computable Roth/Ridout cutoffs via conjugate row selection", "V", "bmy_frames",
     "Q(sqrt 2) replay of LHS_oo = (|alpha - p/q| q^2/M^2)^[K:Q]. Rediscovers the conjugate selection of R7 (EffectiveSubspace => printed Ridout, lean-direct); b29a276 section 4 shows the printed EffectiveRoth comparison fails."),
    ("P2-25", "6P2", (444, 446), "ES implies computable zero sets for all integer recurrences (SkolemDecidable, SkolemZeroSet)", "V", "subspace_skolem",
     "Converges with the first two conjuncts of f34eafd R11."),
    ("P2-26", "6P2", (450, 464), "Base cases N = 1, 2; height zero means root of unity; log(k+1) <= sqrt k", "V", "subspace_skolem", ""),
    ("P2-27", "6P2", (466, 480), "Unit-equation frames give LHS = H_K(x)^-(r+1) exactly, so n = 0 is admissible", "V", "subspace_skolem",
     "Exact rational replay; frames have det +-1 and list height 0. A variant of f34eafd section 1.1."),
    ("P2-28", "6P2", (482, 491), "Moving support has weight <= 2[K:Q] h(z), so sum over T_k of log Nv = O(log k)", "V", "subspace_skolem",
     "Admissible because the literal cutoff is linear in sum log Nv."),
    ("P2-29", "6P2", (493, 503), "h(x(k)) >= ak - A_1 log(k+1) - B_1", "V", "subspace_skolem", ""),
    ("P2-30", "6P2", (505, 516), "Bounded-height annihilators form a finite effective list", "V", "subspace_skolem", "Mahler bound 2^d M checked."),
    ("P2-31", "6P2", (518, 524), "Induction on the number of roots and the final recurrence reduction", "V", "subspace_skolem", ""),
    ("P2-32", "6P2", (528, 546), "The printed skolemPeriod kills every root-of-unity ratio", "V", "subspace_skolem",
     "phi(q)^2 >= q/2 for q <= 10^5; the same argument as f34eafd section 1.2."),
    ("P2-33", "6P2", (548, 548), "skolemExplicit comparison left unproved", "V", "subspace_skolem",
     "Correctly scoped; f34eafd later claims it (QUALIFIED in this audit)."),
    ("P2-34", "6P2", (552, 566), "One-place sum frame: LHS = (|D(k)|/max|c_i lambda_i^k|)^mult H^-r", "V", "subspace_skolem",
     "Exact rational replay; the same frame as f34eafd section 1.3."),
    ("P2-35", "6P2", (569, 579), "|D(k)| > C R^k e^(-eta k) after a computable index", "V", "subspace_skolem", ""),
    ("P2-36", "6P2", (581, 585), "Sign decision on the orbit closure by Ouaknine-Worrell ingredients; not signsExplicit", "Q", "subspace_skolem",
     "Relation lattice, orbit closure and quantifier elimination are cited, not proved; f34eafd section 1.3 supplies them with bounds."),
    ("P2-37", "6P2", (589, 597), "ErdosSzemeredi needs degree-only constants; {P, ..., P^m} blocks deleting the prime weight", "V", "archive", ""),
    ("P2-38", "6P2", (605, 611), "Arithmetic Hodge index theorem", "Q", "spectral", "External citation, not checked offline."),
    ("P2-39", "6P2", (613, 621), "Arithmetic Siu inequality", "Q", "spectral", "External citation, not checked offline."),
    ("P2-40", "6P2", (627, 647), "P_n is an orthogonal projector of trace and norm 1 with gluing index 1 + n^2", "V", "spectral", ""),
    ("P2-41", "6P2", (651, 663), "Closed-annulus skeleton length m log Np", "V", "spectral", ""),
    ("P2-42", "6P2", (665, 673), "Order-k diagonal pole costs k log|D_ij|", "V", "spectral", ""),
    ("P2-43", "6P2", (675, 679), "Cone witnesses survive positive combinations and limits", "V", "spectral", ""),
    ("P2-44", "6P2", (683, 687), "Tr R(f * f^*) = ||R(f)||_HS^2 >= 0 on a compact quotient", "V", "spectral", "Finite-group analogue checked."),
    ("P2-45", "6P2", (689, 701), "Isotypic projectors P_chi and Tr(P_chi T*T) = ||T P_chi||_HS^2", "V", "spectral",
     "On the 12-point A_5 module: idempotent, symmetric, traces 1, 3, 3, 0, 5."),
    ("P2-46", "6P2", (703, 711), "Q(i)/Q at 3: det(1 - zA) = 1 + z with negative first log coefficient", "V", "spectral", ""),
    ("P2-47", "6P2", (713, 713), "No F in Z[T] reduces to T^p for every prime p", "V", "spectral", ""),
    ("P2-48", "6P2", (731, 742), "L(s, C[G/H]) = zeta_F(s) including ramified primes; Artin entirety without trivial constituents", "V", "spectral",
     "det(1 - T C_f) = 1 - T^f."),
    ("P2-49", "6P2", (744, 751), "Extension quotient via ker(C[G/H] -> C)", "V", "spectral", ""),
    ("P2-50", "6P2", (753, 777), "Graph homology: dim H_1^G = 0 and L(s,U) zeta_K zeta_M = zeta_KM zeta_{K cap M}", "V", "spectral",
     "All subgroup pairs of A_5 and S_4. Prior art: R6; agrees with the 3,481-pair census in the wiki."),
    ("P2-51", "6P2", (798, 808), "A conjunction is one axiom, so an unrestricted no-single-axiom theorem is false", "V", "archive", "Logic."),
    ("P2-52", "6P2", (812, 841), "A Hodge-Weil identity plus Hodge index would give RH over Q; none constructed", "V", "analytic",
     "Conditional logic; the Weil criterion is classical."),
    ("P2-53", "6P2", (847, 869), "Gate C ledger; Axiom D absent from the TAR", "V", "archive", ""),
]
COUNTS = {"6P1": {"V": 60, "Q": 4, "R": 0}, "6P2": {"V": 50, "Q": 3, "R": 0}}
GATE_C = [
    ("ANCHOR-ABC", "ABC-QUAL-FREY",
     "None to abc. FourTerm => eventual injectivity of x^N + 3y^N on Q^2 (odd N, N log 2 > H_0) is a four-term input, not an abc arrow",
     "Sharp Mordell => all-eps rational abc with intercept exp(ack(19, max(3,n)+5)), rediscovering Gate-B #90; Vojta => qualitative abc with slope 1 + 1/(n+1) and a free constant",
     "Both conditional arrows VERIFIED. Neither reaches the archive constant tower 3 (12n+90); no credit beyond #90"),
    ("ANCHOR-AXD", "AXD-DYADIC", "None. Axiom D is not defined in the archive, as the response says",
     "Narrow class impossibility: orthogonal projectors P_n of trace 1 and norm 1 have gluing index 1 + n^2, so positivity, trace and norm alone bound no gluing index",
     "No arrow to the benchmark. The obstruction is VERIFIED and inherits only its stated hypotheses"),
    ("ANCHOR-ERH", "ERH-F12-SIZE",
     "Weil formula (17) (normalization replayed over Q); (18) for all g <=> RH for zeta_F12 (renaming, no credit); narrow impossibility: no finite Gram test excludes an off-line zero; ERH => Artin holomorphy and nonvanishing off the critical line",
     "Proposal only: a Hodge-Weil identity plus arithmetic Hodge index would give RH over Q; no such identity is constructed",
     "VERIFIED as stated. The benchmark is untouched and earns zero gap credit"),
    ("ANCHOR-ARTIN", "ARTIN-A5-PAIR",
     "ZFC => L(s, rho^(x)d)/zeta(s)^a entire for d >= 4, 4, 2, 1 (rho_3, rho_3', rho_4, rho_5); the 7+2 cone witnesses show these constraints cannot isolate chi_3 or chi_4; ord_{s_0} zeta_E <= 2 excludes every A_5 pole",
     "Narrow obstructions: at 3 in Q(i)/Q, det(1 - zA) = 1 + z has a negative first log coefficient; no F in Z[T] reduces to T^p at every p; isotypic projectors give Tr(P_chi T*T) >= 0 but no pole bound",
     "Unconditional partial sub-theorem VERIFIED; it agrees with 29a4dc8 (wiki B392) and adds exact thresholds. Entirety of L(s, chi_3) remains open"),
    ("ANCHOR-DED", "DED-A5-RHO4",
     "Artin => both Dedekind clauses via a genuine join-meet character (R6 prior art); L_4 holomorphic on real (0,1) (29a4dc8 prior art); w_4 needs n_0 = 1",
     "Artin => Dedekind via graph homology, dim H_1^G = 0 (R6 prior art); extension quotient via ker(C[G/H] -> C)",
     "Arrows VERIFIED; no new credit. The rho_4 benchmark remains open"),
    ("ANCHOR-GEOM", "GEOM-INTERFACE",
     "Adelic degree additivity (30); tame tensor conductors (28) grow exponentially, so the cone stabilization has no isomorphism with a geometric law alpha(E^d) = ds",
     "Normalization of mass and multiplier ideals; node cokernel of length m against the log threshold 0; determinant versus evaluation norm; Frames log form with det A; -E correction for non-SNC unions",
     "Interface identities VERIFIED (the cokernel agrees with 0d71842, b29a276 and wiki B395). No height inequality is proved and no InLogLattice/ZilberPink comparison is reached"),
]


# ============================================================================ stage: custody
PRIOR_ART_TOKENS = ["theorem classGroups_statement_iff_three_leaves", "theorem fiveExp_le_towerConst",
                    "theorem fiveExponentials_implies_sixExponentials", "theorem polynomialValues_implies_notOntoNat",
                    "theorem five_unramified_implies_discriminantMultiplicity", "theorem five_malleUpper_implies_nearlyLinear"]


def stage_custody(facts, cl=None):
    for path, (size, sha) in list(UNTRACKED.items()) + list(TRACKED.items()):
        data = read_input(path)
        check(len(data) == size, f"size of {path}")
        check(sha_bytes(data) == sha, f"SHA-256 of {path}")
    times = {}
    for c, path in COMMITS.items():
        check(git("merge-base", "--is-ancestor", c, PIN, ok=True), f"{c} is an ancestor of the pin")
        check(sha_bytes(pin_blob(path, c)) == TRACKED[path][1], f"{path} unchanged from {c} to the pin")
        times[c] = int(git("log", "-1", "--format=%ct", c).decode().strip())
    mtimes = {k: int((ROOT / p).stat().st_mtime) for k, p in RESP.items()}
    mirrors = sorted(glob.glob(str(ROOT / "attacks/wave-18/private-response-archive/*/response.md")))
    found = {k: 0 for k in RESP}
    for m in mirrors:
        h = sha_bytes(Path(m).read_bytes())
        for k, path in RESP.items():
            if h == UNTRACKED[path][1]:
                found[k] += 1
    check(all(v >= 1 for v in found.values()), "each response has a byte-identical mirror")
    head = git("rev-parse", "HEAD").decode().strip()
    ahead = int(git("rev-list", "--count", f"{PIN}..HEAD").decode().strip())
    changed = [p for p in git("diff", "--name-only", PIN, "HEAD").decode().split() if p in TRACKED or p in UNTRACKED]
    w10 = read_input(W10).decode()
    for tok in PRIOR_ART_TOKENS:
        check(tok in w10, f"prior-art theorem {tok}")
    lines = {k: read_input(p).decode().split("\n") for k, p in RESP.items()}
    for cid, resp, (a, b), *_ in CLAIMS:
        L = lines[resp]
        check(1 <= a <= b <= len(L), f"{cid} range")
        check(L[a - 1].strip() and L[b - 1].strip(), f"{cid} range edge is blank")
    facts.update(head=head[:7], pin=PIN, commits_since_pin=ahead, inputs_changed_since_pin=changed,
                 mirrors_found=found, n_inputs=len(UNTRACKED) + len(TRACKED),
                 response_mtime_before={"6P1<29a4dc8": mtimes["6P1"] < times["29a4dc8"],
                                        "6P1<b29a276": mtimes["6P1"] < times["b29a276"],
                                        "6P2<f34eafd": mtimes["6P2"] < times["f34eafd"]},
                 prompt2_after_29a4dc8=times["9059708"] > times["29a4dc8"])


# ============================================================================ stage: archive
ANCHORS = [  # (file, first, last, tokens that must occur in the range)
    ("ClassGroupsAndFields.lean", 1, 1, ["import Mathlib"]),
    ("ClassGroupsAndFields.lean", 12, 16, ["def tower", "2 ^ tower"]),
    ("ClassGroupsAndFields.lean", 30, 34, ["IntermediateField ℚ (AlgebraicClosure ℚ)", "S.Finite ∧ (S.ncard : ℝ) ≤ x"]),
    ("ClassGroupsAndFields.lean", 37, 39, ["def index", "cycleType"]),
    ("ClassGroupsAndFields.lean", 53, 54, ["def UnramifiedOutsideWith (C : ℕ → ℕ)", "d ≤ g →", "(1 / (g + 1) : ℝ)"]),
    ("ClassGroupsAndFields.lean", 62, 64, ["def MalleUpperWith (C : ℕ → ℕ)", "d ≤ g → 0 < a", "index K σ = 0 ∨ a ≤ index K σ"]),
    ("ClassGroupsAndFields.lean", 66, 68, ["def ClassGroupTorsionWith", "0 < l → l ≤ g", "finrank ℚ K ≤ g"]),
    ("ClassGroupsAndFields.lean", 90, 90, ["tower 6 ((g + 2) ^ 27)"]),
    ("ClassGroupsAndFields.lean", 104, 106, ["∀ d g m : ℕ, 0 < m", "p ∣ m", "(C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))"]),
    ("ClassGroupsAndFields.lean", 114, 116, ["∀ d a g : ℕ, 0 < a", "X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ))"]),
    ("ClassGroupsAndFields.lean", 118, 120, ["∀ d l g : ℕ, 0 < l", "finrank ℚ K = d"]),
    ("ClassGroupsAndFields.lean", 129, 133, ["tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)", "fiveExponentialsConstant ((d + 1) * l) g"]),
    ("ClassGroupsAndFields.lean", 137, 138, ["CountsFiveExponentials ∧", "countsSixExponentials"]),
    ("EffectiveSubspace.lean", 33, 36, ["def leftHandSide", "/ infiniteNorm w x) ^ w.mult", "/ finiteNorm v x"]),
    ("EffectiveSubspace.lean", 50, 51, ["def singleBound (n R d t : ℕ)", "(16 * (n + R + 1)) ^ (3 * n + 70)"]),
    ("EffectiveSubspace.lean", 61, 68, ["(L : Fin R → Fin r → K) (T : Finset (FinitePlace K))", "(hr : 2 ≤ r)",
                                        "leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x)",
                                        "singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +",
                                        "∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x",
                                        "affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)"]),
    ("EffectiveSubspace.lean", 24, 31, ["def relativeLogHeight", "def affineHeight", "def formHeight", "Fin.cons 1 l", "def listHeight"]),
    ("SkolemProblem.lean", 33, 37, ["def SkolemDecidable", "def SkolemZeroSet"]),
    ("SkolemProblem.lean", 57, 57, ["def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)"]),
    ("SkolemProblem.lean", 72, 72, ["def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial"]),
    ("SkolemProblem.lean", 94, 100, ["def skolemExplicit", "((2 * F) ^ (F + 1)).factorial", "(M + 1) ^ P",
                                     "2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)", "+ R + 1"]),
    ("SkolemProblem.lean", 124, 130, ["def PositivityThresholdWith", "def PositivityFiniteWith", "(∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m"]),
    ("SkolemProblem.lean", 156, 158, ["def positivityDecision", "IsSimpleList a init"]),
    ("SkolemProblem.lean", 166, 166, ["(fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)"]),
    ("SkolemProblem.lean", 172, 179, ["SkolemDecidable ∧", "SkolemZeroSet ∧", "positivity_explicit"]),
    ("SkolemPositivity.lean", 93, 94, ["def dominantCount", "((Q i).natDegree + 1)"]),
    ("SkolemPositivity.lean", 102, 109, ["def IsCriticalClass", "|B| < c * A", "(A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im",
                                         "dominantCount β Q = 7", "¬IsCriticalClass 7 β Q"]),
    ("SkolemPositivity.lean", 111, 118, ["IsClassForm u (skolemPeriod k) r β Q", "def ClassFormExists"]),
    ("SkolemPositivity.lean", 201, 211, ["ClassFormExists ∧", "PositivityTame ∧", "ultimatePositivitySimple"]),
    ("ArtinHolomorphy.lean", 27, 40, ["inertiaInvariants", "IsFrobeniusAt", "IsEulerFactor"]),
    ("ArtinHolomorphy.lean", 42, 51, ["ArtinConjecture"]),
    ("DedekindConjecture.lean", 10, 22, ["def Quotient", "def Compositum", "Quotient ∧ Compositum"]),
    ("ExtendedRiemannHypothesis.lean", 8, 12, ["def Statement"]),
    ("BogomolovMiyaokaYau.lean", 68, 84, ["def power", "def pluriformsOn", "def pluriforms", "def mass", "^ (2 / m : ℝ)"]),
    ("BogomolovMiyaokaYau.lean", 108, 109, ["def IsDualising", "jacobianWith P.relation p"]),
    ("BogomolovMiyaokaYau.lean", 166, 167, ["def wedgeNorm", "γ.det = 1"]),
    ("BogomolovMiyaokaYau.lean", 185, 187, ["def detDegree", "wedgeIndex"]),
    ("BogomolovMiyaokaYau.lean", 250, 251, ["def nodeSum", "q.1.2 * Real.log (Ideal.absNorm P.asIdeal)"]),
    ("SharpMordellConjecture.lean", 27, 27, ["def diffHeight", "y p.1 - y p.2"]),
    ("SharpMordellConjecture.lean", 91, 93, ["def IsIntegralForm", "LaurentSeries.derivative"]),
    ("SharpMordellConjecture.lean", 342, 342, ["def degree", "residueDegree"]),
    ("SharpMordellConjecture.lean", 349, 350, ["def IsPolynomial", "f.Monic", "VanishesAt y (aeval u p)"]),
    ("SharpMordellConjecture.lean", 407, 427, ["def power", "def IsLogarithmic", "def pluriforms", "def mass"]),
    ("SharpMordellConjecture.lean", 436, 441, ["def CanonicalLe", "IsLogarithmic"]),
    ("SharpMordellConjecture.lean", 465, 466, ["def IsDualising", "jacobianWith"]),
    ("SharpMordellConjecture.lean", 619, 620, ["def Pair.conductor", "Real.log |(discr F : ℝ)|) / finrank ℚ F"]),
    ("SharpMordellConjecture.lean", 638, 642, ["def Pair.DiscLe", "diffHeight α ≤ finrank ℚ E * h"]),
    ("SharpMordellConjecture.lean", 653, 654, ["def DiscMordell", "P.C.genus + P.degree ≤ s", "(1 + 1 / (s + 1)) * P.conductor + G s"]),
    ("SharpMordellConjecture.lean", 768, 768, ["DiscMordell fun s => ack 19 (s + 5)"]),
    ("VojtaConjecture.lean", 186, 186, ["def truncatedCount", "min (l F P w) w.logNorm"]),
    ("VojtaConjecture.lean", 252, 262, ["def fiveExponentials", "def threeFold"]),
    ("VojtaConjecture.lean", 334, 347, ["def VojtaExplicitWith", "IsModulus", "def VojtaBothDegrees"]),
    ("VojtaConjecture.lean", 384, 386, ["vojtaExplicit ∧", "vojtaBothDegrees"]),
    ("FourTermEquation.lean", 14, 15, ["def count", "Real.log (Ideal.absNorm v.asIdeal)"]),
    ("FourTermEquation.lean", 22, 24, ["def HeightLe", "logHeight c⁻¹ + (ack 13 28 *", "ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|)"]),
    ("FourTermEquation.lean", 26, 27, ["7 ≤ N → N ≠ 8", "c i * x i ^ N + c j * x j ^ N ≠ 0", "HeightLe 29 N c x"]),
    ("FueterPolyaExplicit.lean", 11, 17, ["(fun x : ℕ => 2 ^ x)^[6] z ≤ n", "p.1 ^ n + 3 * p.2 ^ n", "InjectiveFrom 421"]),
    ("AbcInequalityRationals.lean", 40, 40, ["tower 3 (12 * n + 90)"]),
    ("ErdosSzemeredi.lean", 43, 61, ["def"]),
    ("HeightConjecture.lean", 30, 35, ["def"]), ("HeightConjecture.lean", 279, 297, ["def bounds"]),
    ("LangSilvermanConjecture.lean", 327, 342, ["def Embedding.height"]), ("LangSilvermanConjecture.lean", 352, 377, ["def ForAllData"]),
    ("SharpMordellConjecture.lean", 56, 64, ["def HeightLe"]), ("SharpMordellConjecture.lean", 727, 744, ["def discHeight"]),
    ("AbcInequalityFields.lean", 17, 21, ["def absoluteLogHeight"]), ("AbcInequalityFields.lean", 45, 47, ["def SharpInequalityAt"]),
]


def stage_archive(facts, cl=None, tar_bytes=None, anchors=None):
    data = tar_bytes if tar_bytes is not None else read_input(TAR)
    check(len(data) == 346624 and sha_bytes(data) == UNTRACKED[TAR][1], "archive bytes and SHA-256")
    tf = tarfile.open(fileobj=io.BytesIO(data))
    members = tf.getmembers()
    files = {m.name.split("/")[-1]: m for m in members if m.isfile()}
    ndirs = sum(1 for m in members if m.isdir())
    check(len(files) == 41 and ndirs == 1, "41 regular Lean files and one directory entry")
    texts = {n: tf.extractfile(m).read().decode().split("\n") for n, m in files.items()}
    for name, a, b, toks in (anchors if anchors is not None else ANCHORS):
        chunk = "\n".join(texts[name][a - 1:b])
        for tok in toks:
            check(tok in chunk, f"anchor {name}:{a}-{b} lacks {tok!r}")
    alltext = "\n".join("\n".join(t) for t in texts.values())
    check(not re.search(r"Axiom\s*D|AxiomD", alltext), "no Axiom D declaration in the archive")
    cg = "\n".join(texts["ClassGroupsAndFields.lean"])
    check(cg.count("import ") == 1, "ClassGroupsAndFields imports only Mathlib")
    facts.update(files=len(files), dirs=ndirs, anchors_checked=len(anchors if anchors is not None else ANCHORS),
                 axiom_d_absent=True)


# ============================================================================ stage: a5
class Z5:
    """p + q*phi with phi^2 = phi + 1 (integer or Fraction coefficients)."""
    __slots__ = ("p", "q")

    def __init__(self, p, q=0):
        self.p, self.q = p, q

    def __add__(self, o):
        o = z5(o)
        return Z5(self.p + o.p, self.q + o.q)
    __radd__ = __add__

    def __sub__(self, o):
        o = z5(o)
        return Z5(self.p - o.p, self.q - o.q)

    def __rsub__(self, o):
        return z5(o) - self

    def __neg__(self):
        return Z5(-self.p, -self.q)

    def __mul__(self, o):
        o = z5(o)
        return Z5(self.p * o.p + self.q * o.q, self.p * o.q + self.q * o.p + self.q * o.q)
    __rmul__ = __mul__

    def __eq__(self, o):
        o = z5(o)
        return self.p == o.p and self.q == o.q

    def __hash__(self):
        return hash((self.p, self.q))

    def __float__(self):
        return float(self.p) + float(self.q) * (1 + 5 ** 0.5) / 2

    def div(self, n):
        return Z5(Fr(self.p, 1) / n, Fr(self.q, 1) / n)


def z5(x):
    return x if isinstance(x, Z5) else Z5(x, 0)


PHI, PSI = Z5(0, 1), Z5(1, -1)
IRR = ["1", "3", "3'", "4", "5"]
CHI = {"1": [Z5(1)] * 5, "3": [Z5(3), Z5(-1), Z5(0), PHI, PSI], "3'": [Z5(3), Z5(-1), Z5(0), PSI, PHI],
       "4": [Z5(4), Z5(0), Z5(1), Z5(-1), Z5(-1)], "5": [Z5(5), Z5(1), Z5(-1), Z5(0), Z5(0)]}
ID5 = (0, 1, 2, 3, 4)


def compose(p, q):
    return tuple(p[i] for i in q)


def pinv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def is_even(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0


def porder(p):
    k, x, e = 1, p, tuple(range(len(p)))
    while x != e:
        x = compose(x, p)
        k += 1
    return k


def closure(gens, e):
    S, frontier = {e}, [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = compose(x, g)
                if y not in S:
                    S.add(y)
                    new.append(y)
        frontier = new
    return frozenset(S)


def subgroups_of(G, e):
    found = {}
    Gl = sorted(G)
    for i, a in enumerate(Gl):
        for b in Gl[i:]:
            H = closure((a, b), e)
            if H not in found:
                found[H] = (a, b)
    return found


_A5 = {}


def a5_data():
    if _A5:
        return _A5
    G = [p for p in permutations(range(5)) if is_even(p)]
    g5 = (1, 2, 3, 4, 0)
    cls5a = {compose(compose(h, g5), pinv(h)) for h in G}
    cls = {}
    for x in G:
        o = porder(x)
        cls[x] = {1: 0, 2: 1, 3: 2}.get(o, 3 if x in cls5a else 4)
    subs = subgroups_of(G, ID5)
    _A5.update(G=G, cls=cls, subs=subs, g5=g5)
    return _A5


def chi_val(i, x, cls):
    return CHI[i][cls[x]]


def mult_vector(classvals, sizes):
    """multiplicities of a class function given as Z5 values on the 5 classes"""
    out = []
    for i in IRR:
        s = Z5(0)
        for c in range(5):
            s = s + sizes[c] * classvals[c] * CHI[i][c]
        check(s.q == 0 and s.p % 60 == 0, "integral multiplicity")
        out.append(s.p // 60)
    return tuple(out)


def lucas(n):
    a, b = 2, 1
    if n < 0:
        return lucas(-n) * (-1) ** (-n)
    for _ in range(n):
        a, b = b, a + b
    return a


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def det(M):
    M = [[Fr(x) for x in row] for row in M]
    n, d = len(M), Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n):
                M[r][k] -= f * M[c][k]
    return d


def rank(vs):
    M = [[Fr(x) for x in v] for v in vs]
    rk, cols = 0, len(M[0]) if M else 0
    for c in range(cols):
        piv = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


def normal(vs):
    n = [(-1) ** j * det([[v[k] for k in range(5) if k != j] for v in vs]) for j in range(5)]
    n = [int(x) for x in n]
    g = reduce_gcd(n)
    return tuple(x // g for x in n) if g else tuple(n)


def reduce_gcd(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    return g


def facets(gens):
    F = set()
    for sub in combinations(gens, 4):
        if rank(list(sub)) < 4:
            continue
        n = normal(sub)
        vals = [dot(n, g) for g in gens]
        if all(v >= 0 for v in vals):
            F.add(n)
        elif all(v <= 0 for v in vals):
            F.add(tuple(-x for x in n))
    return F


def in_cone(x, F):
    return all(dot(n, x) >= 0 for n in F)


def extreme_rays(gens, F):
    return [g for g in gens if rank([n for n in F if dot(n, g) == 0] or [(0,) * 5]) == 4]


def in_dual(x, gens):
    return all(dot(x, g) >= 0 for g in gens)


def class_eval(x):
    return [float(sum((CHI[i][c] * x[k] for k, i in enumerate(IRR)), Z5(0))) for c in range(5)]


def stage_a5(facts, cl=None):
    cl = cl or CL
    c1, ca = cl["p1"], cl["astra"]
    D = a5_data()
    G, cls, subs = D["G"], D["cls"], D["subs"]
    sizes = [sum(1 for x in G if cls[x] == c) for c in range(5)]
    check(len(G) == 60 and sizes == c1["sizes"], "class sizes 1, 15, 20, 12, 12")
    for x in G:
        check(CHI["4"][cls[x]] == Z5(sum(1 for i in range(5) if x[i] == i) - 1), "chi_4 = fix - 1")
    for i in IRR:
        for j in IRR:
            s = sum((sizes[c] * CHI[i][c] * CHI[j][c] for c in range(5)), Z5(0))
            check(s == Z5(60 if i == j else 0), f"orthonormality {i},{j}")
    check(sum(CHI[i][0].p ** 2 for i in IRR) == 60, "sum of squared degrees")
    # tensor products
    for (i, j), vec in c1["tensor"].items():
        check(mult_vector([CHI[i][c] * CHI[j][c] for c in range(5)], sizes) == vec, f"tensor {i} x {j}")
    # tensor powers d <= DMAX: direct vs closed forms
    DMAX = 300
    mult = {}
    for rho in ("3", "3'", "4", "5"):
        pw = [Z5(1)] * 5
        for d in range(1, DMAX + 1):
            pw = [pw[c] * CHI[rho][c] for c in range(5)]
            mult[(rho, d)] = mult_vector(pw, sizes)
    for d in range(1, DMAX + 1):
        for rho, key in (("3", "3"), ("4", "4"), ("5", "5")):
            v = c1["closed"][key](d)
            check(all(x % 60 == 0 for x in v) and tuple(x // 60 for x in v) == mult[(rho, d)], f"closed form m({rho},{d})")
        a, b, c, u, w = mult[("3", d)]
        check(mult[("3'", d)] == (a, c, b, u, w), f"3' exchange at {d}")
    for d, vec in c1["m3_examples"].items():
        check(mult[("3", d)] == vec, f"m(3,{d})")
    # Sym^d via Newton identities on class powers
    gpow = {}
    for c in range(5):
        rep = next(x for x in G if cls[x] == c)
        y, out = ID5, []
        for k in range(1, 6):
            y = compose(y, rep)
            out.append(cls[y])
        gpow[c] = out
    for rho in ("3", "4", "5"):
        dim = CHI[rho][0].p
        series = {}
        for c in range(5):
            p_k = [CHI[rho][gpow[c][k - 1]] for k in range(1, dim + 1)]
            e = [Z5(Fr(1))]
            for j in range(1, dim + 1):
                s = Z5(Fr(0))
                for i in range(1, j + 1):
                    s = s + ((-1) ** (i - 1)) * e[j - i] * p_k[i - 1]
                e.append(s.div(j))
            coef = [((-1) ** j) * e[j] for j in range(dim + 1)]
            a = [Z5(Fr(1))]
            for n in range(1, 13):
                s = Z5(Fr(0))
                for j in range(1, min(n, dim) + 1):
                    s = s - coef[j] * a[n - j]
                a.append(s)
            series[c] = a
        for n in range(1, 13):
            vec = []
            for i in IRR:
                s = sum((sizes[c] * series[c][n] * CHI[i][c] for c in range(5)), Z5(Fr(0)))
                check(s.q == 0 and Fr(s.p) / 60 == int(Fr(s.p) / 60) and s.p >= 0, f"Sym^{n} {rho} integral")
                vec.append(int(Fr(s.p) / 60))
            if n == 2:
                check(tuple(vec) == c1["sym2"][rho], f"Sym^2 {rho}")
    # Euler cone rows are class evaluations
    tok = {"1": Z5(1), "3": Z5(3), "4": Z5(4), "5": Z5(5), "0": Z5(0), "-1": Z5(-1), "phi": PHI, "psi": PSI}
    for c, row in enumerate(c1["euler_rows"]):
        check([tok[t] for t in row] == [CHI[i][c] for i in IRR], f"Euler row {c}")
    for c in range(5):
        for c2 in range(5):
            s = sum((CHI[i][c] * CHI[i][c2] for i in IRR), Z5(0)) * sizes[c]
            check(s == Z5(60 if c == c2 else 0), "class indicators 1_C")
    # subgroups, linear characters and inductions
    check(len(subs) == ca["counts"][0], "59 subgroups")
    rows, proper_rows, n_ind, n_ind_proper, typed = [], [], 0, 0, {}
    for H, (a, b) in subs.items():
        oa, ob = porder(a), porder(b)
        chars = []
        for ja in range(oa):
            for jb in range(ob):
                ta, tb = Fr(ja, oa), Fr(jb, ob)
                val, okh = {ID5: Fr(0)}, True
                order = [ID5]
                for x in order:
                    for g, t in ((a, ta), (b, tb)):
                        y = compose(x, g)
                        v = (val[x] + t) % 1
                        if y in val:
                            if val[y] != v:
                                okh = False
                        else:
                            val[y] = v
                            order.append(y)
                if okh and len(val) == len(H):
                    chars.append(val)
        uniq = []
        for v in chars:
            if v not in uniq:
                uniq.append(v)
        for val in uniq:
            vec = []
            for i in IRR:
                s = sum(float(CHI[i][cls[h]]) * cmath.exp(-2j * pi * float(val[h])) for h in H) / len(H)
                check(abs(s.imag) < 1e-9 and abs(s.real - round(s.real)) < 1e-9, "integral induction")
                vec.append(int(round(s.real)))
            vec = tuple(vec)
            n_ind += 1
            rows.append(vec)
            if len(H) < 60:
                n_ind_proper += 1
                proper_rows.append(vec)
            typ = {1: "C1", 2: "C2", 3: "C3", 4: "V4", 5: "C5", 6: "S3", 10: "D10", 12: "A4", 60: "A5"}[len(H)]
            if all(v == 0 for v in val.values()):
                lab = "1"
            elif typ == "C5":
                g = next(h for h in H if cls[h] == 3)
                lab = "l1" if val[g] in (Fr(1, 5), Fr(4, 5)) else "l2"
            else:
                lab = {"A4": "w", "C3": "l", "V4": "nt"}.get(typ, "sgn")
            typed.setdefault((typ, lab), set()).add(vec)
    distinct, distinct_p = set(rows), set(proper_rows)
    check((len(subs), n_ind, len(distinct), len(subs) - 1, n_ind_proper, len(distinct_p)) == ca["counts"], "59/159/17 and 58/158/16")
    for key, vec in c1["induction"].items():
        check(typed.get(key) == {vec}, f"induction row {key}")
    # monomial cone with e_0 (W18-6P1) and proper-only (Astra)
    gens = [tuple(g) for g in c1["gens"]]
    F = facets(gens)
    check(all(in_cone(r, F) for r in distinct) and all(g in distinct for g in gens), "cone(159 inductions) = cone(7 gens)")
    check(len(extreme_rays(gens, F)) == 7, "all seven W18-6P1 generators extreme")
    rays = [tuple(r) for r in ca["rays"]]
    Fp = facets(rays)
    check(all(in_cone(r, Fp) for r in distinct_p) and all(r in distinct_p for r in rays), "proper cone = cone(Astra rays)")
    check(len(extreme_rays(rays, Fp)) == 7, "all seven Astra rays extreme")
    check(rays[1] == (1, 0, 0, 0, 1) and in_cone(rays[1], F), "B = e_0 + e_5 lies in the W18-6P1 cone")
    # decomposition (9) and thresholds
    a_, b_, c_, u_, v_ = sp.symbols("a b c u v")
    comb9 = [a_ * sp.Matrix([1, 0, 0, 0, 0]), (v_ - u_) * sp.Matrix([0, 0, 0, 0, 1]), (b_ + c_ - u_) / 2 * sp.Matrix([0, 1, 1, 0, 0]),
             (b_ - c_ + u_) / 2 * sp.Matrix([0, 1, 0, 1, 1]), (c_ - b_ + u_) / 2 * sp.Matrix([0, 0, 1, 1, 1])]
    check(sp.simplify(sum(comb9, sp.zeros(5, 1)) - sp.Matrix([a_, b_, c_, u_, v_])) == sp.zeros(5, 1), "decomposition (9)")

    def coeffs9(m):
        a, b, c, u, v = m
        return (a, v - u, Fr(b + c - u, 2), Fr(b - c + u, 2), Fr(c - b + u, 2))
    for rho in ("3", "3'", "4", "5"):
        th = c1["thresholds"][rho]
        for d in range(1, DMAX + 1):
            m = mult[(rho, d)]
            nonneg = all(x >= 0 for x in coeffs9(m))
            check(nonneg == (d >= th), f"(9) coefficients for {rho} at d = {d}")
            check(in_cone(m, F) == (d >= th), f"membership of {rho}^{d} in M")
            check(all((2 * x).denominator == 1 for x in coeffs9(m)), "2 theta_d integral")
    delta = []
    for d in range(1, DMAX + 1):
        a, b, c, u, v = mult[("3", d)]
        L, Fd, e = lucas(d), fib(d), (-1) ** d
        check(b - c == Fd and v == a + u and 15 * u == 3 ** d - 3 * L and 30 * (b + c - u) == 3 ** d + 12 * L - 15 * e, f"rho_3 identities {d}")
        delta.append(u - Fd)
        if d >= 2:
            check(15 * u == 3 * (3 ** (d - 1) - 3 * lucas(d - 1)) + 15 * fib(d - 2), f"u recursion {d}")
            check(delta[-1] == 3 * delta[-2] + 2 * fib(d - 1), f"delta recursion {d}")
        a, b, c, u, v = mult[("4", d)]
        check(b == c and 60 * (v - u) == 4 ** d - 40 + 24 * e and 60 * (b + c - u) == 2 * 4 ** d - 20 + 48 * e, f"rho_4 identities {d}")
        a, b, c, u, v = mult[("5", d)]
        check(b == c and 60 * (v - u) == 5 ** d + 15 - 40 * e and 30 * (b + c - u) == 5 ** d - 15 - 10 * e, f"rho_5 identities {d}")
    check(tuple(delta[:4]) == c1["delta14"], "delta_1..4")
    # witnesses
    z3, z4 = c1["z3"], c1["z4"]
    check(in_dual(z3, gens) and in_dual(z4, gens), "z_3, z_4 in M*")
    check(all(dot(z3, mult[("3", d)]) == -1 for d in (1, 2, 3)) and dot(z4, mult[("4", 1)]) == -1, "z pairings -1")
    aug = gens + [tuple(x) for x in c1["aug"]]
    Fa = facets(aug)
    check(mult[("3", 2)] == tuple(c1["aug"][0]) and mult[("3'", 2)] == tuple(c1["aug"][1]), "aug rays are the squares")
    m33 = tuple(x + y + z for x, y, z in zip(mult[("3", 2)], gens[3], gens[5]))
    check(m33 == mult[("3", 3)], "chi_3^3 = chi_3^2 + v + r")
    m33p = tuple(x + y + z for x, y, z in zip(mult[("3'", 2)], gens[3], gens[6]))
    check(m33p == mult[("3'", 3)], "chi_3'^3 = chi_3'^2 + v + r'")
    for rho in ("3", "3'", "4", "5"):
        for d in range(2, DMAX + 1):
            check(in_cone(mult[(rho, d)], Fa), f"{rho}^{d} in the augmented cone")
    check(not in_cone(tuple(c1["aug"][0]), facets(gens + [tuple(c1["aug"][1])])), "chi_3^2 needed")
    check(not in_cone(tuple(c1["aug"][1]), facets(gens + [tuple(c1["aug"][0])])), "chi_3'^2 needed")
    w3, w4 = c1["w3"], c1["w4"]
    check(in_dual(w3, aug) and in_dual(w4, aug) and w3[1] == -1 and w4[3] == -1, "w_3, w_4 in T*")
    # Astra T* tests and witnesses, both directions
    raysT = rays + [tuple(x) for x in c1["aug"]]
    check(sorted(map(tuple, ca["tstar"])) == sorted(raysT), "Astra's nine T* tests are the ray pairings")
    for wv in ca["witnesses"]:
        check(in_dual(wv, raysT) and in_dual(wv, aug), f"Astra witness {wv} in both T*")
    check(in_dual(w3, raysT) and in_dual(w4, raysT), "W18-6P1 witnesses pass Astra's T*")
    for wv in ca["pointwise"]:
        check(min(class_eval(wv)) >= -1e-12, f"Astra witness {wv} pointwise nonnegative")
    pw3, pw4 = class_eval(w3), class_eval(w4)
    check(pw3[3] < 0 and pw4[2] < 0, "w_3 negative at 5A, w_4 negative at 3A")
    A_, B_, C_, D_, E_, J_, G_ = rays
    k = ca["power4"]
    combo = tuple(k[0] * e + k[1] * c + k[2] * b + k[3] * a + k[4] * g for e, c, b, a, g in zip(E_, C_, B_, A_, G_))
    check(combo == mult[("3", 4)], "Astra 3^4 = 3E + 3C + 2B + A + 2G")
    # squares contain 5; reducible squares; limit ratios
    for i in ("3", "3'", "4", "5"):
        check(c1["tensor"][(i, i)][4] >= 1, f"{i}^2 contains 5")
    for N in range(0, 6):
        sq = [N * N + 1, 2 * N + 1, 0, 0, 1]
        vals = [(N + CHI["3"][c]) * (N + CHI["3"][c]) for c in range(5)]
        check(list(mult_vector(vals, sizes)) == sq, "(N1+3)^2")
    for rho in ("3", "4", "5"):
        dim = CHI[rho][0].p
        for t, i in enumerate(IRR):
            check(abs(mult[(rho, 200)][t] / dim ** 200 - CHI[i][0].p / 60) < 1e-12, "limit ratio")
    # Heilbronn (14) on the cyclic cone
    zc = [cmath.exp(2j * pi * j / 5) for j in range(5)]
    passed = 0
    p_h = c1["heilbronn_power"]
    for n in product(range(-3, 5), repeat=5):
        th = class_eval(n)
        m = th[0]
        if m < -1e-9:
            continue
        conds = [m + th[1], m - th[1], m + 2 * th[2], m - th[2]]
        conds += [m + 2 * th[3] * zc[j].real + 2 * th[4] * (zc[j] ** 2).real for j in range(5)]
        if min(conds) < -1e-9:
            continue
        passed += 1
        check(sum(x * x for x in n) <= round(m) ** p_h + 1e-9, f"Heilbronn at {n}")
    # pole bounds (15)
    W18w = {"3": lambda k: (0, -k, k, k, 0), "4": lambda k: (k, (k + 1) // 2, (k + 1) // 2, -k, k // 2)}
    reg = (1, 3, 3, 4, 5)
    for key, pos in (("3", 1), ("4", 3)):
        num, den = c1["pole_bounds"][key]
        for kk in range(1, 4):
            best = None
            rng = range(-4 * kk, 4 * kk + 1)
            for rest in product(range(0, 4 * kk + 1), rng, rng, range(0, 4 * kk + 1)):
                x = list(rest[:pos]) + [-kk] + list(rest[pos:])
                if pos == 1:
                    x = [rest[0], -kk, rest[1], rest[2], rest[3]]
                else:
                    x = [rest[0], rest[1], rest[2], -kk, rest[3]]
                if in_dual(x, gens):
                    mm = dot(x, reg)
                    best = mm if best is None or mm < best else best
            check(best == -(-num * kk // den), f"minimal m for n_{key} = -{kk}")
        for kk in range(1, 61):
            wv = W18w[key](kk)
            check(in_dual(wv, gens) and dot(wv, reg) == -(-num * kk // den), f"sharp witness {key} {kk}")
    # exact LP certificates on all of M*: den*reg + num*e_i is a nonnegative integer combination of the generators
    e0, e5, ug, vg, wg, rg, rpg = gens
    cert = {"3": (1, [(1, e0), (1, e5), (3, vg), (4, rg)], 1),
            "4": (2, [(2, ug), (1, wg), (5, rg), (5, rpg)], 3)}
    for key, (den, combo_, pos) in cert.items():
        num, den_claim = c1["pole_bounds"][key]
        target = [den_claim * x for x in reg]
        target[pos] += num
        lhs = [sum(cf * g[i] for cf, g in combo_) for i in range(5)]
        check(den == den_claim and lhs == target, f"LP certificate for n_{key} = -k gives m >= {num}k/{den_claim}")
    for x in product(range(-3, 4), repeat=5):
        if min(x) < 0 and in_dual(x, gens):
            check(dot(x, reg) >= 3, "m <= 2 excludes poles")
    # (16), z_3 in zeta_F12, w_4 n_0
    f = c1["fields"]
    check(typed[("A4", "1")] == {f["F5"]} and typed[("D10", "1")] == {f["F6"]} and typed[("C5", "1")] == {f["F12"]}, "(16)")
    check(f["F12"][3] == 0 and dot(z3, f["F12"]) == 0 and w4[0] == 1, "no rho_4 in F12; z_3 total order 0; w_4 n_0 = 1")
    # conductor example on cosets of C5 and (28)
    C5 = closure((D["g5"],), ID5)
    cosets = {frozenset(compose(x, h) for h in C5) for x in G}
    check(len(cosets) == 12, "12 cosets")
    for ordr in (3, 5):
        for g in (x for x in G if porder(x) == ordr and cls[x] in (2, 3, 4)):
            seen, orbits = set(), 0
            for cs in cosets:
                if cs in seen:
                    continue
                orbits += 1
                y = cs
                while y not in seen:
                    seen.add(y)
                    y = frozenset(compose(g, z) for z in y)
            inv = Fr(0)
            y = ID5
            for _ in range(ordr):
                inv += Fr(CHI["4"][cls[y]].p)
                y = compose(y, g)
            check((12 - orbits, 4 - int(inv / ordr)) == c1["cond_example"][ordr], f"conductor example order {ordr}")
    for rho in ("3", "4", "5"):
        n_, ct = CHI[rho][0].p, CHI[rho][1].p
        for d in range(1, 31):
            inv = (n_ ** d + ct ** d) // 2
            check(n_ ** d - inv == c1["tensor_cond"][rho](d), f"(28) {rho} d = {d}")
    facts.update(subgroups=len(subs), inductions=n_ind, distinct=len(distinct), proper=(len(subs) - 1, n_ind_proper, len(distinct_p)),
                 facets_M=len(F), facets_aug=len(Fa), facets_proper=len(Fp), thresholds=c1["thresholds"], dmax=DMAX,
                 heilbronn_vectors=passed)


# ============================================================================ stage: analytic
def weil_q(sig, nz, pole_sign=1):
    mp.mp.dps = 30
    sig = mp.mpf(sig)
    half = mp.mpf(1) / 2

    def Hg(s):
        return sig * mp.sqrt(2 * mp.pi) * mp.e ** (sig ** 2 * (s - half) ** 2 / 2)
    Z = mp.mpf(0)
    for n in range(1, nz + 1):
        g = mp.im(mp.zetazero(n))
        for rho in (half + 1j * g, half - 1j * g):
            Z += Hg(rho) * mp.conj(Hg(1 - mp.conj(rho)))
    pole = pole_sign * 2 * mp.re(Hg(0) * mp.conj(Hg(1)))
    gam = (1 / mp.pi) * mp.quad(lambda t: abs(Hg(half + 1j * t)) ** 2 *
                                mp.re(-mp.log(mp.pi) / 2 + mp.digamma((half + 1j * t) / 2) / 2), [-mp.inf, 0, mp.inf])
    prim = mp.mpf(0)
    for n in range(2, 200):
        fa = sp.factorint(n)
        if len(fa) == 1:
            p = list(fa)[0]
            prim += mp.log(p) / mp.sqrt(n) * sig * mp.sqrt(mp.pi) * mp.e ** (-mp.log(n) ** 2 / (4 * sig ** 2))
    return mp.re(Z), pole + gam - 2 * prim, 2 * prim


def stage_analytic(facts, cl=None):
    cl = cl or CL
    c1 = cl["p1"]
    t = sp.symbols("t", real=True)
    check(sp.simplify(sp.expand_trig(3 + 4 * sp.cos(t) + sp.cos(2 * t) - 2 * (1 + sp.cos(t)) ** 2)) == 0, "3+4cos+cos2 = 2(1+cos)^2")
    mp.mp.dps = 30
    for s in ("0.05", "0.25", "0.5", "0.75", "0.95"):
        s = mp.mpf(s)
        eta = mp.altzeta(s)
        check(eta > 0 and mp.zeta(s) < 0 and abs(mp.zeta(s) - eta / (1 - 2 ** (1 - s))) < mp.mpf(10) ** -25, f"eta/zeta at {s}")
    res = {}
    for sig, nz in (("0.1", 40), ("0.2", 25)):
        z, rhs, prim = weil_q(sig, nz, c1["weil_pole_sign"])
        check(abs(z - rhs) < mp.mpf(10) ** -14, f"Weil formula over Q at sigma {sig}")
        res[sig] = (mp.nstr(z, 12), mp.nstr(prim, 6))
    sig = mp.mpf("0.3")
    Hg = lambda s: sig * mp.sqrt(2 * mp.pi) * mp.e ** (sig ** 2 * (s - mp.mpf(1) / 2) ** 2 / 2)
    plan = mp.quad(lambda tt: abs(Hg(mp.mpf(1) / 2 + 1j * tt)) ** 2, [-mp.inf, mp.inf]) / (2 * mp.pi)
    check(abs(plan - mp.quad(lambda u: mp.e ** (-u ** 2 / sig ** 2), [-mp.inf, mp.inf])) < mp.mpf(10) ** -20, "Plancherel D-term")
    # H_phi = H_g(s) conj(H_g(1 - conj s)) for a shifted Gaussian
    cshift = mp.mpf("0.7")
    g = lambda u: mp.e ** (-(u - cshift) ** 2)
    phi = lambda u: mp.quad(lambda v: g(u - v) * g(-v), [-mp.inf, mp.inf])
    H = lambda fn, s: mp.quad(lambda u: fn(u) * mp.e ** ((s - mp.mpf(1) / 2) * u), [-mp.inf, 0, mp.inf])
    for s in (mp.mpc("0.3", "1.7"), mp.mpc("0.9", "-0.4")):
        lhs = mp.pi * mp.e ** ((s - mp.mpf(1) / 2) ** 2 / 2)
        rhs = H(g, s) * mp.conj(H(g, 1 - mp.conj(s)))
        check(abs(lhs - rhs) < mp.mpf(10) ** -15, "H_phi identity")
    mm = sp.symbols("m", positive=True)
    check(set(sp.Matrix([[0, mm], [mm, 0]]).eigenvals()) == {mm, -mm}, "off-line pair eigenvalues")
    # finite Gram test countermodel
    mp.mp.dps = 30
    cs = [mp.mpf(-1), mp.mpf(0), mp.mpf(1)]
    h = lambda s: [mp.sqrt(mp.pi) * mp.e ** ((s - mp.mpf(1) / 2) * c + (s - mp.mpf(1) / 2) ** 2 / 4) for c in cs]
    z0 = mp.mpc("0.8", "2")
    quartet = [z0, mp.conj(z0), 1 - z0, 1 - mp.conj(z0)]
    B = mp.matrix(3, 3)
    for rho in quartet:
        hr, hs = h(rho), h(1 - mp.conj(rho))
        for k in range(3):
            for l in range(3):
                B[k, l] += mp.conj(hs[k]) * hr[l]
    check(mp.norm(B - B.H) < mp.mpf(10) ** -20, "quartet form Hermitian")
    eb = mp.eighe(B, eigvals_only=True)
    check(min(eb) < 0 < max(eb) if c1["gram_B_indefinite"] else min(eb) >= 0, "quartet form indefinite")
    ts = [mp.mpf("0.4"), mp.mpf("1.3"), mp.mpf("2.2")]
    A = mp.matrix(3, 3)
    for tt in ts:
        for sgn in (1, -1):
            hv = h(mp.mpf(1) / 2 + sgn * 1j * tt)
            for k in range(3):
                for l in range(3):
                    A[k, l] += mp.conj(hv[k]) * hv[l]
    ea = mp.eighe(A, eigvals_only=True)
    check(min(ea) > 0, "A positive definite")
    M = int(mp.ceil(max(abs(x) for x in eb) / min(ea)))
    em = mp.eighe(M * A + B, eigvals_only=True)
    check(min(em) > -mp.mpf(10) ** -20, "MA + B positive semidefinite")
    atoms = quartet + [mp.mpf(1) / 2 + sgn * 1j * tt for tt in ts for sgn in (1, -1) for _ in range(M)]
    P = lambda s: mp.fprod([s - r for r in atoms])
    for s in (mp.mpc("0.17", "0.9"), mp.mpc("2.3", "-1.1")):
        check(abs(P(1 - s) - P(s)) < mp.mpf(10) ** -18 * abs(P(s)) and abs(P(mp.conj(s)) - mp.conj(P(s))) < mp.mpf(10) ** -18 * abs(P(s)),
              "P(1-s) = P(s) and real")
    # D_m identity
    alpha = [cmath.exp(0.7j), cmath.exp(-1.9j)]
    x, m = 0.35, 3
    lhs = sum(-cmath.log(1 - a * x / m) for a in alpha) - sum(-cmath.log(1 - a * x) for a in alpha) / m
    rhs = sum((m ** (-k) - m ** (-c1["Dm_shift"])) * sum(a ** k for a in alpha) * x ** k / k for k in range(2, 400))
    check(abs(lhs - rhs) < 1e-13, "C_m series")
    facts.update(weil=res, gram_multiplier=M, quartet_eigs=[mp.nstr(e, 4) for e in eb])


# ============================================================================ stage: classfields
def tower(h, x):
    for _ in range(h):
        x = 2 ** x
    return x


def stage_classfields(facts, cl=None):
    cl = cl or CL
    cg = cl["cg"]
    E = cg["six_exp"]
    for g in range(1, 201):
        for n in {g, g * (g + 1)}:
            ex = (g + 2) ** E - 7 * (n + 4) ** 4
            check(ex >= 0 and ((g + 1) ** 6).bit_length() <= ex, f"F({n},{g}) <= C({g})")
        check((g * (g + 1) + 4) ** 4 <= (g + 2) ** 8 and 7 * (g + 2) ** 8 + 6 * g <= 8 * (g + 2) ** 8 <= (g + 2) ** cg["reach_exp"],
              f"domination chain at {g}")
    for h in (1, 2, 3):
        for x in range(0, 4):
            for t in range(0, 4):
                if h == 3 and x + t > 4:
                    continue
                check(tower(h, x + t) >= 2 ** t * tower(h, x), "T_h(x+t) >= 2^t T_h(x)")
    # padding: l * F(dl) <= F(pad(d, l)) through T_5(seed + l) >= 2^l T_5(seed); seeds strictly increase
    for d in range(1, 6):
        for l in range(1, 6):
            p_ = cg["pad"](d, l)
            check(p_ - d * l >= l or l == 1 and p_ >= d * l + 1, f"padding increment at d={d}, l={l}")
            check(2 ** (p_ - d * l) >= l, "2^increment >= l")
    # Hom and Hilbert class field identity on random abelian groups
    rng = random.Random(18)
    for _ in range(60):
        inv = [rng.randint(1, 12) for _ in range(rng.randint(1, 3))]
        elems = list(product(*[range(n) for n in inv]))
        for l in range(1, 13):
            direct = sum(1 for e in elems if all((l * x) % n == 0 for x, n in zip(e, inv)))
            tot = 0
            for e_ in [e for e in range(1, l + 1) if l % e == 0]:
                imgs = [[y for y in range(e_) if (n * y) % e_ == 0] for n in inv]
                surj = sum(1 for ys in product(*imgs) if reduce_gcd(list(ys) + [e_]) == 1)
                ph = sum(1 for y in range(1, e_ + 1) if gcd(y, e_) == 1)
                check(surj % ph == 0, "c_e integral")
                tot += (ph if cg["hom_phi"] else 1) * (surj // ph)
            check(direct == tot, f"|A[l]| identity for {inv}, l = {l}")
    # a-full counts, radical bound and U => M exponent
    N = 10 ** 5
    spf = list(range(N + 1))
    for i in range(2, isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    minexp, rad = [0] * (N + 1), [1] * (N + 1)
    for n in range(2, N + 1):
        x, mexp, r = n, 10 ** 9, 1
        while x > 1:
            p, k = spf[x], 0
            while x % p == 0:
                x //= p
                k += 1
            mexp, r = min(mexp, k), r * p
        minexp[n], rad[n] = mexp, r
    mp.mp.dps = 20
    for a in range(2, 7):
        prodz = mp.fprod([mp.zeta(mp.mpf(j) / a) for j in range(a + 1, 2 * a)])
        check(prodz <= comb(2 * a - 1, a) <= cg["afull_base"] ** a, f"prod zeta(j/a) <= 4^a at a = {a}")
        for X in (10 ** 3, 10 ** 4, 10 ** 5):
            cnt = 1 + sum(1 for n in range(2, X + 1) if minexp[n] >= a)
            check(cnt <= X ** (1 / a) * prodz, f"a-full count a={a}, X={X}")
        for n in range(2, N + 1):
            if minexp[n] >= a:
                e = cg["rad_exp"](a)
                check(rad[n] ** e.denominator <= n ** e.numerator, "rad(n) <= n^(1/a)")
    for a in range(1, 8):
        for gg in range(0, 8):
            th = Fr(1, gg + 1)
            check((1 + th) / a <= Fr(1, a) + th, "U => M exponent")
    for Y in (10, 100, 1000):
        for th in (0.5, 0.25, 0.1):
            check(sum(m ** th for m in range(1, Y + 1)) <= Y ** (1 + th), "sum m^theta <= Y^(1+theta)")
    # tau_d sums
    Y = 3000
    tau = {1: [0] + [1] * Y}
    for d in range(2, 6):
        t = [0] * (Y + 1)
        for a in range(1, Y + 1):
            for b in range(a, Y + 1, a):
                t[b] += tau[d - 1][b // a]
        tau[d] = t
        for y in (10, 100, 1000, 3000):
            check(sum(t[1:y + 1]) <= y * (1 + log(y)) ** (d - 1), f"tau_{d} sum at {y}")
    for d in range(1, 30):
        for r2 in range(0, d // 2 + 1):
            check(math.factorial(d) / d ** d * (4 / pi) ** r2 <= 1, "Minkowski constant <= 1")
    for d in range(1, 501):
        for p in sp.primerange(2, d + 1):
            check(d - 1 + d * int(math.floor(log(d) / log(p) + 1e-12)) <= d * (1 + int(math.floor(log2(d) + 1e-12))), "different bound")
    # compositum index lifting on ordered pairs and triples
    for d, kk in ((4, 2), (5, 2), (5, 3)):
        tuples = [t for t in permutations(range(d), kk)]
        n = len(tuples)
        for s in permutations(range(d)):
            if s == tuple(range(d)):
                continue
            img = {t: tuple(s[i] for i in t) for t in tuples}
            seen, cyc = set(), 0
            for t in tuples:
                if t in seen:
                    continue
                cyc += 1
                y = t
                while y not in seen:
                    seen.add(y)
                    y = img[y]
            check(n - cyc >= Fr(n, d), f"index lifting S_{d} on {kk}-tuples")
    # (25): with every conjugate of a primitive integral element bounded by B = 2^(d+1) d^3 sqrt(X), counting minimal
    # polynomials (|a_j| <= C(d,j) B^j) and d conjugate fields per polynomial gives at most A_d X^(d(d+1)/4) fields
    for d in range(2, 9):
        Bc = 2 ** (d + 1) * d ** 3
        Ad = d * 3 ** d * math.prod(comb(d, j) for j in range(1, d + 1)) * Bc ** (d * (d + 1) // 2)
        for s in (1, 2, 10, 1000):                                  # X = s^2
            cnt = d * math.prod(2 * comb(d, j) * (Bc * s) ** j + 1 for j in range(1, d + 1))
            check(cnt <= Ad * s ** cg["Ad_exp2"](d), f"(25) coefficient count at d = {d}")
    X = 10 ** 5
    check(sum(j for j in range(1, isqrt(X) + 1)) <= X, "a_{j^2} = j summatory bound")
    facts.update(domination_g_max=200, abelian_groups=60, afull_max_a=6, tau_max_d=5)


# ============================================================================ stage: local_global
def stage_local_global(facts, cl=None):
    cl = cl or CL
    a, b, c = cl["lg"]["radicands"]
    check(a * b == c, "third radicand is the product")
    for p in sp.primerange(3, 10 ** 4):
        if c % p == 0:
            continue
        check(any(pow(x, (p - 1) // 2, p) == 1 for x in (a, b, c)), f"a residue mod {p}")
    check(17 % 13 == 4 and (8 * 8) % 17 == 13 and 17 % 8 == 1, "special places 13, 17, 2")
    check(all(isqrt(x) ** 2 != x for x in (a, b, c)), "no rational root")
    # nonconstant polynomial over Q_p has a nonzero partial derivative at some point (implicit-function step)
    X, Y = sp.symbols("X Y")
    for f in (X ** 2 + Y ** 3, X * Y - 1, 3 * X + 7 * Y ** 5):
        check(sp.diff(f, X) != 0 or sp.diff(f, Y) != 0, "nonzero partial derivative")
    facts.update(primes_checked=len(list(sp.primerange(3, 10 ** 4))))


# ============================================================================ stage: bmy_frames
def padic_abs(x, p):
    x = Fr(x)
    if x == 0:
        return Fr(0)
    v = vp(x.numerator, p) - vp(x.denominator, p)
    return Fr(1, p ** v) if v >= 0 else Fr(p ** (-v))


def proj_height(vec):
    vec = [Fr(x) for x in vec]
    den = 1
    for x in vec:
        den = den * x.denominator // gcd(den, x.denominator)
    ints = [int(x * den) for x in vec]
    g = reduce_gcd(ints)
    return max(abs(x) // g for x in ints)


def stage_bmy_frames(facts, cl=None):
    cl = cl or CL
    c2 = cl["p2"]
    u, v, p, z, t = sp.symbols("u v pi z t")
    hpoly = 3 * u ** 3 * v + 5 * u * v ** 2 - 7 * v ** 4 + u ** 2 + 11
    delta = lambda f: u * sp.diff(f, u) + c2["delta_sign"] * v * sp.diff(f, v)
    for m in range(1, 7):
        rel = u * v - p ** m
        check(sp.expand(delta(rel)) == 0, "delta kills the relation")
        jac = sp.diff(rel, u) * sp.diff(hpoly, v) - sp.diff(rel, v) * sp.diff(hpoly, u)
        check(sp.expand(jac + delta(hpoly)) == 0, "Jacobian derivation = -delta")
        gb = sp.groebner([rel, u, v], u, v, p, order="lex")
        check(set(gb.exprs) == {u, v, p ** m}, "ideal (u, v, pi^m)")
        length = sum(1 for k in range(0, 3 * m) if not gb.contains(p ** k))
        check(length == c2["coker"](m), f"cokernel length at m = {m}")
    check(sp.expand(sp.diff(hpoly, u) * u - sp.diff(hpoly, v) * v - delta(hpoly)) == 0, "dh = delta(h) theta")
    rng = random.Random(6)
    for _ in range(50):
        coeffs = [rng.randint(-50, 50) * 3 ** rng.randint(0, 3) for _ in range(6)]
        vP = min((vp(c, 3) for c in coeffs if c), default=10 ** 9)
        vD = min((vp(i * c, 3) for i, c in enumerate(coeffs) if i * c), default=10 ** 9)
        check(vD >= vP, "Gauss norm |u P'| <= |P|")
    rho = sp.symbols("rho", positive=True)
    for r, m in ((1, 2), (2, 3), (1, 1), (3, 3), (4, 3), (5, 7)):
        e = 1 - sp.Rational(2 * r, m)
        anti = sp.log(rho) if e == -1 else rho ** (e + 1) / (e + 1)
        finite = sp.limit(anti, rho, 0, "+").is_finite
        check(bool(finite) == c2["pole_finite"](r, m), f"pole boundary r={r}, m={m}")
    T = sp.symbols("T", real=True)
    Gm = sp.diag(sp.exp(-2 * T), sp.exp(2 * T))
    check(sp.simplify(sp.sqrt(Gm.det())) == sp.exp(c2["det_norm"] * T), "determinant norm 1")
    check(sp.simplify(sp.sqrt((sp.Matrix([[1, 0]]) * Gm.inv() * sp.Matrix([[1], [0]]))[0])) == sp.exp(c2["eval_norm"] * T), "evaluation norm e^T")
    Lq, cc, dd = sp.symbols("L2 c d")
    a_, b_ = c2["selfint"]
    check(sp.expand(Lq + 2 * cc * dd * 1 + cc ** 2 * 0) == sp.expand(a_ * Lq + b_ * cc * dd), "(L + pi*N_c)^2 = L^2 + 2cd")
    for _ in range(20):
        aa = Fr(rng.randint(1, 999), rng.randint(1, 999)) * rng.choice((1, -1))
        prodf = abs(aa)
        for q in sp.primefactors(aa.numerator * aa.denominator):
            prodf *= padic_abs(aa, q)
        check(prodf == 1, "product formula")
    mval = 4
    mp.mp.dps = 20
    sfun = lambda rr: 1 + rr * rr
    base = mp.quad(lambda rr: abs(sfun(rr)) ** (mp.mpf(2) / mval) * rr, [0, 1])
    scl = mp.quad(lambda rr: abs(3 * sfun(rr)) ** (mp.mpf(2) / mval) * rr, [0, 1])
    check(abs(scl - mp.mpf(3) ** (mp.mpf(2) / mval) * base) < mp.mpf(10) ** -15, "mass scaling |a|^(2/m)")
    # eta_A = +- det(A) Omega / prod l_i for r = 2, 3
    for r in (2, 3):
        xs = sp.symbols(f"x1:{r + 1}")
        A = sp.Matrix(r, r, lambda i, j: rng.randint(-4, 4))
        while A.det() == 0:
            A = sp.Matrix(r, r, lambda i, j: rng.randint(-4, 4))
        y = A * sp.Matrix(xs)
        sub = {xs[-1]: 1}
        logs = [sp.log(y[i] / y[r - 1]) for i in range(r - 1)]
        J = sp.Matrix(r - 1, r - 1, lambda i, j: sp.diff(logs[i], xs[j])).det()
        omega = (-1) ** (r - 1) * xs[-1]                     # coefficient of dx_1 ^ ... ^ dx_{r-1} in Omega_x
        rhs = (A.det() if c2["eta_det"] else 1) * omega / sp.prod(list(y))
        ratio = sp.simplify((J / rhs).subs(sub))
        check(ratio in (1, -1), f"eta_A identity r = {r}")
    # Frames proximity identity on S = {oo, 2, 3, 5}: archive LHS (exact) versus the Weil-function form
    places = ["inf", 2, 3, 5]
    done = 0
    while done < 30:
        x = [rng.randint(-60, 60) for _ in range(3)]
        frames = {pl: [[rng.randint(-6, 6) * rng.choice((1, 2, 3, 5)) for _ in range(3)] for _ in range(3)] for pl in places}
        if not any(x) or any(rank(fr) < 3 or any(dot(rw, x) == 0 for rw in fr) for fr in frames.values()):
            continue
        absv = (lambda t, pl: abs(Fr(t)) if pl == "inf" else padic_abs(t, pl))
        lhs, lam_sum, norm_sum = Fr(1), 0.0, 0.0
        for pl, fr in frames.items():
            nx = max(absv(t, pl) for t in x)
            for rw in fr:
                nl = max(absv(t, pl) for t in rw)
                val = absv(dot(rw, x), pl)
                lhs *= val / nx
                lam = log(nl * nx / val)
                check(lam >= -1e-12 if pl != "inf" else lam >= -log(3) - 1e-12, "Weil function lower bound")
                lam_sum += lam
                norm_sum += log(nl)
        check(abs(-log(lhs) - (lam_sum - norm_sum)) < 1e-9, "Frames identity -log LHS = sum lambda - sum log||l||")
        done += 1
    X_, Y_, Nn = Fr(7), Fr(3), 11
    lhs1 = abs(X_) * abs(Y_) / max(abs(X_), abs(Y_)) ** 2
    lhs2 = abs(X_ / Nn) * abs(Y_) / max(abs(X_), abs(Y_)) ** 2
    check(lhs2 == lhs1 / Nn, "coefficient loss")
    # blowup at a triple point: classes (H, E) with H^2 = 1, E^2 = -1
    H, Ecl = (1, 0), (0, 1)
    KY = (-3, 1)
    Dt = (4, -3)
    Dp = (Dt[0], Dt[1] + 1)
    check((Dt[0] + 0, Dt[1] + c2["blowup_mult"]) == (4, 0), "pi*D = D~ + 3E")
    check((KY[0] + Dp[0], KY[1] + Dp[1]) == (1, -1), "K_Y + D' = pi*(K + D) - E")
    for N in (2, 10, 977, 10 ** 3, 10 ** 6, 10 ** 12):              # E ~ H - L, L the pencil [X:Y] through [0:0:1]
        hE = log(proj_height([1, 2, N])) - log(proj_height([1, 2]))
        check(log(N) - log(2) - 1e-12 <= hE <= log(N) + 1e-12, "h_E([1:2:N]) = log N + O(1)")
    # Sharp Mordell specialization
    triples = 0
    while triples < 40:
        a = rng.randint(1, 10 ** 6)
        b = rng.randint(1, 10 ** 6)
        if gcd(a, b) != 1:
            continue
        triples += 1
        c = a + b
        tt = Fr(a, c)
        alpha = [Fr(0), -1 / tt, 1 / (1 - tt)]
        diffs = [alpha[i] - alpha[j] for i in range(3) for j in range(3)]
        scale = tt * (1 - tt) * c if c2["diff_scale"] == "t(1-t)c" else tt * c
        ints = [x * scale for x in diffs]
        check(all(x.denominator == 1 for x in ints), "scaled differences integral")
        check({abs(int(x)) for x in ints} <= {0, a, b, c} and reduce_gcd([int(x) for x in ints]) == 1, "primitive (-b, a, c)")
        check(proj_height(diffs) == c, "diffHeight = log c")
        U = sp.symbols("U")
        f = U * (U + 1 / sp.Rational(a, c)) * (U - 1 / (1 - sp.Rational(a, c)))
        for zval, uval in ((0, -1 / tt), (1, 1 / (1 - tt))):
            check(Fr(1) / (zval - tt) == uval and f.subs(U, sp.Rational(uval.numerator, uval.denominator)) == 0, "boundary values are roots")
    for a in range(1, 30):
        for b in range(1, 30):
            if gcd(a, b) != 1:
                continue
            c = a + b
            for q in sp.primerange(2, 60):
                bad = (a % q == 0) or (b % q == 0) or (c % q == 0)
                tq = None if c % q == 0 else (a * pow(c, -1, q)) % q
                check(bad == (tq is None or tq in (0, 1)), "bad primes divide abc")
    for n in range(0, 40):
        s = max(3, n)
        check(1 + Fr(1, s + 1) <= 1 + Fr(1, n + 1), "slope at s = max(3, n)")
        eps = c2["vojta_eps"](n)
        check((1 - eps) * (1 + Fr(1, n + 1)) == 1, "Vojta eps = 1/(n+2) gives slope 1 + 1/(n+1)")
    # Vojta local function on P^1 with D = [0] + [1] + [oo]: sum_v lambda_v(a/c) = 3 h, truncated finite count = log rad(abc)
    vtriples = 0
    while vtriples < 200:
        a, b = rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6)
        if gcd(a, b) != 1:
            continue
        vtriples += 1
        c = a + b
        tt = Fr(a, c)
        total, trunc = 0.0, 0.0
        for q in sp.primefactors(a * b * c):
            v1 = vp(tt.numerator, q) - vp(tt.denominator, q)
            v2 = vp((tt - 1).numerator, q) - vp((tt - 1).denominator, q)
            lam = 3 * max(0, -v1) + v1 + v2                       # coefficient of log q
            check(lam > 0, "every prime of abc has positive local height")
            total += lam * log(q)
            trunc += log(q)
        total += 3 * log(max(1.0, a / c)) - log(a / c) - log(abs(a / c - 1))
        check(abs(total - 3 * log(c)) < 1e-9 * log(c), "sum of local heights = 3 h(t)")
        check(abs(trunc - sum(log(q) for q in sp.primefactors(a * b * c))) < 1e-12, "truncated count = log rad(abc)")
    for _ in range(300):
        al = rng.uniform(-5, 5)
        rr = rng.uniform(0.01, 1)
        q = rng.randint(1, 1000)
        pnum = rng.randint(-5000, 5000)
        if pnum == 0 or abs(al - pnum / q) < rr:
            continue
        check(abs(al - pnum / q) / (abs(pnum) * q) >= rr / ((abs(al) + rr) * q * q) - 1e-15, "Ridout exterior estimate")
    # ES Roth frame over Q(sqrt 2)
    mp.mp.dps = 30
    s2 = mp.sqrt(2)
    for pq in ((99, 70), (577, 408), (3363, 2378)):
        pn, qn = pq
        M = max(abs(pn), qn)
        loc = []
        for sgn in (1, -1):
            conj_root = sgn * s2                 # sigma(alpha_j) = alpha requires alpha_j = sgn * sqrt 2 at this place
            loc.append(abs(pn - conj_root * sgn * qn) * qn / M ** 2)
        check(abs(mp.fprod(loc) - (abs(s2 - mp.mpf(pn) / qn) * qn ** 2 / M ** 2) ** 2) < mp.mpf(10) ** -25, "conjugate row selection")
        fixed = abs(pn - s2 * qn) * qn / M ** 2 * abs(pn + s2 * qn) * qn / M ** 2
        check(fixed > mp.fprod(loc) * 10, "fixed rows lose the second place")
        check(proj_height([qn, -pn]) == M, "h(y) = log M")
    check(4 ** 2 * 3 ** 2 == c2["roth_const"], "4^r (r+1)^2 = 144 at r = 2")
    facts.update(coker_lengths=[c2["coker"](m) for m in range(1, 7)], eta_ranks=[2, 3])


# ============================================================================ stage: subspace_skolem
def stage_subspace_skolem(facts, cl=None):
    cl = cl or CL
    c2, sk = cl["p2"], cl["sk"]
    rng = random.Random(25)
    done = 0
    while done < 40:
        r = rng.randint(2, 4)
        x = [Fr(rng.randint(1, 60), rng.randint(1, 60)) * rng.choice((1, -1)) for _ in range(r - 1)]
        last = 1 - sum(x)
        if last == 0:
            continue
        x.append(last)
        primes = set()
        for xi in x:
            primes |= set(sp.primefactors(xi.numerator * xi.denominator))
        places = ["inf"] + sorted(primes)
        lhs, H = Fr(1), Fr(1)
        for pl in places:
            av = [abs(xi) if pl == "inf" else padic_abs(xi, pl) for xi in x]
            nrm = max(av)
            imax = av.index(nrm)
            prod_ = Fr(1)
            for i in range(r):
                if i != imax:
                    prod_ *= av[i]
            lhs *= prod_ / nrm ** r                  # |sum x|_v = 1 replaces the maximal coordinate
            H *= nrm
        check(lhs == H ** (-(r + c2["lhs_exp"])), "unit-equation frame LHS = H^-(r+1)")
        frame = [[1 if j == i else 0 for j in range(r)] for i in range(r)]
        frame[0] = [1] * r
        check(abs(det(frame)) == 1, "frame determinant +-1")
        # one-place sum frame: sum form only at the infinite place
        Dk = sum(x)
        lhs2 = Fr(1)
        for pl in places:
            av = [abs(xi) if pl == "inf" else padic_abs(xi, pl) for xi in x]
            nrm = max(av)
            if pl == "inf":
                imax = av.index(nrm)
                prod_ = abs(Dk)
                for i in range(r):
                    if i != imax:
                        prod_ *= av[i]
            else:
                prod_ = Fr(1)
                for i in range(r):
                    prod_ *= av[i]
            lhs2 *= prod_ / nrm ** r
        check(lhs2 == abs(Dk) / max(abs(xi) for xi in x) * H ** (-(r + c2["one_place_exp"])), "one-place sum frame")
        done += 1
    for _ in range(300):
        zq = Fr(rng.randint(1, 10 ** 6), rng.randint(1, 10 ** 6))
        supp = sum(log(q) for q in sp.primefactors(zq.numerator * zq.denominator))
        hz = log(max(zq.numerator, zq.denominator))
        check(supp <= log(zq.numerator) + log(zq.denominator) + 1e-9 <= 2 * hz + 1e-9, "support weight <= 2h")
    for k in range(1, 400):
        Pk = 3 * k * k + 7 * k + 5
        supp = sum(log(q) for q in sp.primefactors(Pk))
        check(supp <= 2 * log(k + 1) + log(15) + 1e-9, "polynomial support O(log k)")
        zq = Fr(k + 1, 2 * k + 3) * Fr(3, 2) ** k
        hz = log(max(abs(zq.numerator), zq.denominator))
        check(hz >= k * log(3) - log(2 * k + 3) - log(k + 1) - 1e-9, "height growth")
    for k in list(range(0, 2000)) + [10 ** 6, 10 ** 9]:
        check(log(k + 1) <= k ** c2["log_root"] + 1e-15, "log(k+1) <= sqrt k")
    # Mahler coefficient bound 2^d M
    mp.mp.dps = 30
    for _ in range(30):
        deg = rng.randint(2, 6)
        coeffs = [rng.randint(-9, 9) for _ in range(deg)] + [rng.randint(1, 9)]
        roots = mp.polyroots(coeffs[::-1], maxsteps=200, extraprec=60)
        Mm = abs(coeffs[-1]) * mp.fprod([max(1, abs(z)) for z in roots])
        check(all(abs(c) <= comb(deg, i) * Mm + 1e-9 for i, c in enumerate(coeffs)) and comb(deg, deg // 2) <= 2 ** deg, "Mahler bound")
    # phi(q)^2 >= q/2, q <= 2 d^2, period divisibility
    N = 10 ** 5
    ph = list(range(N + 1))
    for i in range(2, N + 1):
        if ph[i] == i:
            for j in range(i, N + 1, i):
                ph[j] -= ph[j] // i
    worst = min(Fr(ph[q] ** 2, q) for q in range(1, N + 1))
    check(worst >= sk["phi_half"] and Fr(ph[2] ** 2, 2) == Fr(1, 2), "phi(q)^2 >= q/2, equality at q = 2")
    maxq = {}
    for q in range(1, N + 1):
        if ph[q] <= 200:
            maxq[ph[q]] = max(maxq.get(ph[q], 0), q)
    for d in range(1, 201):
        best = max((maxq[e] for e in maxq if e <= d), default=1)
        check(best <= sk["q_bound"](d) and 2 * d * d <= (2 * d) ** (d + 1), f"q <= 2d^2 at d = {d}")
    for Nn in range(1, 6):
        F_ = math.factorial(Nn)
        check(2 * F_ * F_ <= (2 * F_) ** (F_ + 1), "2 (N!)^2 <= torsionBound(N!)")
        check(F_ == 1 or 4 * F_ * F_ <= (2 * F_) ** (F_ + 1), "2j | P for j <= 2F^2")
    # one-sided returns and the 2 pi < 7 margin
    check(2 * pi < sk["two_pi_margin"], "2 pi < 7")
    for alpha in ((5 ** 0.5 - 1) / 2, 2 ** 0.5 - 1, math.e - 2):
        for beta in (0.3, 0.71):
            ups, downs, neg = [], [], []
            for m in range(1, 200001):
                fpart = (m * alpha - beta) % 1.0
                if 0 < fpart < 2 / m:
                    ups.append(m)
                if 0 < 1 - fpart < 2 / m:
                    downs.append(m)
                th = 2 * pi * fpart
                if m * (1 - math.cos(th)) - 7 * math.sin(th) < 0 and m > 1000:
                    neg.append(m)
            check(len([m for m in ups if m > 1000]) >= 3 and len([m for m in downs if m > 1000]) >= 3, "returns from both sides")
            check(len(neg) >= 3, "|B| = 7A critical form negative infinitely often")
    # count-6/7 parity: residual shapes cost (D+1) + 2 sum(deg+1) with a pair at degree D
    def residual_counts(allow_negative):
        out = set()
        for D in range(1, 4):
            for npairs in range(1, 4):
                for degs in product(range(0, D + 1), repeat=npairs):
                    if D not in degs:
                        continue
                    base = (D + 1) + 2 * sum(dg + 1 for dg in degs)
                    out.add(base)
                    if allow_negative:
                        for dneg in range(0, D + 1):
                            out.add(base + dneg + 1)
        return {c for c in out if c <= 9}
    free = residual_counts(False)
    check(6 in free and 7 not in free and min(free) == 6, "non-torsion classes: no residual count 7, count 6 is the critical shape")
    check(7 in residual_counts(True), "with a -rho root a residual count 7 exists (period divisibility is needed)")
    # f34eafd tower margins: log2 log2 singleBound(k, k+1, F, 0) (archive EffectiveSubspace 50-51) and the Cauchy step
    for k in range(2, 9):
        F_ = math.factorial(k)
        s = 2 * k + F_ + 440
        nlog = ((F_ + 1) * 1).bit_length() - 1                     # Nat.log 2 ((d + 1) * (t + 1)) at d = F, t = 0
        loglog_S = (3 * k + 70) * log2(16 * (k + (k + 1) + 1)) + 7 * log2(F_ + 1) + 7 * log2(nlog + 1)
        check(loglog_S <= (3 * k + 70) * log2(32 * (k + 1)) + 14 * log2(F_ + 1) + 7 < s ** 3, "log log S < s^3")
        J = (2 * F_) ** (F_ + 1)                                     # P = J!
        C = (10 * (k + 1)) ** 12
        check(J >= 64, "J! >= (J/2)^32")
        check(J >= 8 * F_ ** 3, "(J/2) >= 4 F^3")
        check((4 * F_ ** 3) ** 32 > 8 * F_ * (15 * F_) ** 12, "(4F^3)^32 > 8F(15F)^12")
        check(all(10 * (kk + 1) <= 15 * F_ for kk in range(2, k + 1)) and 8 * F_ * C <= 8 * F_ * (15 * F_) ** 12, "8 F C <= P")
    for b in (492, 500, 10 ** 4):
        check(16 * log2(b) < 2 ** min(b, 1000), "b^16 < 2^(2^b)")
    facts.update(frames_checked=40, phi_min=str(worst), parity_free=sorted(free))


# ============================================================================ stage: spectral
S4_CLASSES = {(1, 1, 1, 1): 0, (2, 1, 1): 1, (2, 2): 2, (3, 1): 3, (4,): 4}
S4_SIZES = [1, 6, 3, 8, 6]
S4_CHI = [[1, 1, 1, 1, 1], [1, -1, 1, 1, -1], [2, 0, 2, -1, 0], [3, 1, -1, 0, -1], [3, -1, -1, 0, 1]]


def cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        L, j = 0, i
        while j not in seen:
            seen.add(j)
            j = p[j]
            L += 1
        out.append(L)
    return tuple(sorted(out, reverse=True))


def perm_char(X, cls_of, sizes, ncls, order):
    cnt = [0] * ncls
    for x in X:
        cnt[cls_of(x)] += 1
    return [Fr(cnt[c] * order, sizes[c] * len(X)) for c in range(ncls)]


def dedekind_pairs(G, e, subs, cls_of, sizes, chis, order, dim_h1_inv_claim):
    items = list(subs.items())
    gen = {H: ab for H, ab in items}
    n_pairs = 0
    pc = {H: perm_char(H, cls_of, sizes, len(sizes), order) for H, _ in items}
    for H, abH in items:
        for J, abJ in items:
            meet = H & J
            join = closure(abH + abJ, e)
            check(meet in pc and join in pc, "meet and join are subgroups")
            psi = [pc[meet][c] + pc[join][c] - pc[H][c] - pc[J][c] for c in range(len(sizes))]
            mults = [sum(sizes[c] * psi[c] * chi[c] for c in range(len(sizes))) / order for chi in chis]
            check(all(m_.denominator == 1 and m_ >= 0 for m_ in mults), "genuine character")
            check(mults[0] == dim_h1_inv_claim, "no trivial constituent")
            n_pairs += 1
    return n_pairs


def stage_spectral(facts, cl=None):
    cl = cl or CL
    c2 = cl["p2"]
    for n in range(1, 51):
        P = sp.Matrix([[1, n], [n, n * n]]) / (1 + n * n)
        check(P == P.T and P * P == P and P.trace() == 1 and max(P.eigenvals()) == 1, "P_n projector")
        idx = abs(sp.Matrix([[1, n], [-n, 1]]).det())
        check(idx == c2["Pn_index"](n), "gluing index 1 + n^2")
        den = reduce_gcd([1 + n * n] + [int(x * (1 + n * n)) for x in P])
        check(den == 1, "denominator exactly 1 + n^2")
    D = a5_data()
    G, cls = D["G"], D["cls"]
    C5 = closure((D["g5"],), ID5)
    cosets = sorted({frozenset(compose(x, h) for h in C5) for x in G}, key=lambda s: min(s))
    idx = {c: i for i, c in enumerate(cosets)}
    mats = {}
    for g in G:
        Mg = [[0] * 12 for _ in range(12)]
        for c in cosets:
            Mg[idx[frozenset(compose(g, z) for z in c)]][idx[c]] = 1
        mats[g] = Mg
    traces = {}
    for i in IRR:
        Pm = [[Z5(Fr(0)) for _ in range(12)] for _ in range(12)]
        for g in G:
            cv = CHI[i][cls[g]]
            Mg = mats[g]
            for r in range(12):
                for c in range(12):
                    if Mg[r][c]:
                        Pm[r][c] = Pm[r][c] + cv
        dim = CHI[i][0].p
        Pm = [[x.div(Fr(60, dim)) for x in row] for row in Pm]
        P2 = [[sum((Pm[r][k] * Pm[k][c] for k in range(12)), Z5(Fr(0))) for c in range(12)] for r in range(12)]
        check(P2 == Pm and all(Pm[r][c] == Pm[c][r] for r in range(12) for c in range(12)), f"P_{i} idempotent and symmetric")
        traces[i] = sum((Pm[r][r] for r in range(12)), Z5(Fr(0)))
    check([traces[i] for i in IRR] == [Z5(1), Z5(3), Z5(3), Z5(0), Z5(5)], "isotypic traces 1, 3, 3, 0, 5")
    rng = random.Random(4)
    S3 = list(permutations(range(3)))
    reg = {g: [[1 if compose(g, h) == k else 0 for h in S3] for k in S3] for g in S3}
    f = {g: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for g in S3}
    Rf = [[sum(f[g] * reg[g][r][c] for g in S3) for c in range(6)] for r in range(6)]
    fstar = {g: f[pinv(g)].conjugate() for g in S3}
    conv = {g: sum(f[h] * fstar[compose(pinv(h), g)] for h in S3) for g in S3}
    Rc = [[sum(conv[g] * reg[g][r][c] for g in S3) for c in range(6)] for r in range(6)]
    hs = sum(abs(Rf[r][c]) ** 2 for r in range(6) for c in range(6))
    check(abs(sum(Rc[i][i] for i in range(6)) - hs) < 1e-12, "Tr R(f*f^*) = ||R(f)||_HS^2")
    Tm = [[complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(6)] for _ in range(6)]
    sgn = {g: (1 if is_even(g) else -1) for g in S3}
    Pchi = [[sum(sgn[g] * reg[g][r][c] for g in S3) / 6 for c in range(6)] for r in range(6)]
    TT = [[sum(Tm[k][r].conjugate() * Tm[k][c] for k in range(6)) for c in range(6)] for r in range(6)]
    lhs = sum(Pchi[r][k] * TT[k][r] for r in range(6) for k in range(6))
    TP = [[sum(Tm[r][k] * Pchi[k][c] for k in range(6)) for c in range(6)] for r in range(6)]
    check(abs(lhs - sum(abs(x) ** 2 for row in TP for x in row)) < 1e-12, "Tr(P T*T) = ||TP||_HS^2")
    zz = sp.symbols("z")
    for q in sp.primerange(3, 200):
        inert = q % 4 == 3
        check(inert == (not any((x * x + 1) % q == 0 for x in range(q))), "inert primes of Q(i)")
    A3 = -1
    detp = sp.expand(1 - zz * A3)
    check(sp.Poly(detp, zz).all_coeffs()[::-1] == list(c2["frob3"]), "det(1 - zA) = 1 + z at 3")
    check(sp.series(-sp.log(detp), zz, 0, 3).removeO().coeff(zz, 1) == -1, "first log coefficient -1")
    for deg in range(1, 8):
        p = sp.nextprime(deg)
        F = sp.Poly([rng.randint(-5, 5) for _ in range(deg)] + [rng.randint(1, 5)], zz)
        check(sp.Poly(F.as_expr(), zz, modulus=p) != sp.Poly(zz ** p, zz, modulus=p), "no all-prime Frobenius lift")
    for fl in range(1, 7):
        Cf = sp.Matrix(fl, fl, lambda i, j: 1 if i == (j + 1) % fl else 0)
        check(sp.expand((sp.eye(fl) - zz * Cf).det()) == sp.expand(1 - zz ** fl), "det(1 - T C_f) = 1 - T^f")
    # A_5 with exact Z5 arithmetic
    subs = D["subs"]
    items = list(subs.items())
    pc = {}
    for H, _ in items:
        cnt = [0] * 5
        for x in H:
            cnt[cls[x]] += 1
        pc[H] = [Fr(cnt[c] * 60, [1, 15, 20, 12, 12][c] * len(H)) for c in range(5)]
    n5 = 0
    for H, abH in items:
        for J, abJ in items:
            meet, join = H & J, closure(abH + abJ, ID5)
            check(meet in pc and join in pc, "meet and join are subgroups")
            psi = [pc[meet][c] + pc[join][c] - pc[H][c] - pc[J][c] for c in range(5)]
            for k, i in enumerate(IRR):
                s = sum((Z5(Fr([1, 15, 20, 12, 12][c]) * psi[c]) * CHI[i][c] for c in range(5)), Z5(Fr(0)))
                check(s.q == 0 and (s.p / 60).denominator == 1 and s.p >= 0, "genuine character on A_5")
                if k == 0:
                    check(s.p == c2["dim_H1_inv"], "no trivial constituent on A_5")
            n5 += 1
    S4 = list(permutations(range(4)))
    subs4 = subgroups_of(S4, (0, 1, 2, 3))
    n4 = dedekind_pairs(S4, (0, 1, 2, 3), subs4, lambda x: S4_CLASSES[cycle_type(x)], S4_SIZES, S4_CHI, 24, c2["dim_H1_inv"])
    check(len(subs4) == 30 and n5 == 3481 and n4 == 900, "pair counts")
    facts.update(a5_pairs=n5, s4_pairs=n4, s4_subgroups=len(subs4), isotypic_traces=[str(traces[i].p) for i in IRR])


# ============================================================================ stage: fourterm
def ack_small(m, n):
    if m == 0:
        return n + 1
    if n == 0:
        return ack_small(m - 1, 1)
    return ack_small(m - 1, ack_small(m, n - 1))


def stage_fourterm(facts, cl=None):
    cl = cl or CL
    ft = cl["ft"]
    nlit, finrank = 29, 1
    check((13, finrank + nlit) == tuple(ft["ack_args"]) and (13, 28) == tuple(ft["count_args"]), "H_0 Ackermann arguments")
    c = [Fr(1), Fr(3), Fr(-1), Fr(-3)]
    cinv = [1 / x for x in c]
    check(proj_height(cinv) == 3, "logHeight c^-1 = log 3")
    nonunit = {q for x in c for q in sp.primefactors(abs(x.numerator) * x.denominator)}
    check(nonunit == {3}, "count = log 3")
    for a, b, cc, d in product((-1, 0, 1), repeat=4):
        if a + 3 * b == cc + 3 * d:
            check((a, b) == (cc, d), "{-1,0,1}^4 collision forces equality")
    for N in range(2, 50):
        check(all(N * k != 1 for k in range(-5, 6)), "3-adic step")
    for n in range(0, 6):
        check(ack_small(1, n) == n + 2 and ack_small(2, n) == 2 * n + 3 and ack_small(3, n) == 2 ** (n + 3) - 3, "Ackermann closed forms")
    check(ack_small(4, 0) == 13, "ack(4,0) = 13")
    check(421 <= tower(4, 1) and tower(4, 1) == 65536, "T_6(421) <= T_10(1) = 2^^10 = ack(4,7) + 3 <= ack(13,30)")
    facts.update(H0="ack(13,30) + (ack(13,28) + 1) log 3")


# ============================================================================ stage: ledger
def stage_ledger(facts, cl=None, claims=None, gate=None):
    claims = claims if claims is not None else CLAIMS
    gate = gate if gate is not None else GATE_C
    ids = [x[0] for x in claims]
    check(len(ids) == len(set(ids)), "unique claim ids")
    tally = {"6P1": {"V": 0, "Q": 0, "R": 0}, "6P2": {"V": 0, "Q": 0, "R": 0}}
    for cid, resp, (a, b), text, verdict, stage, note in claims:
        check(verdict in ("V", "Q", "R") and stage in BUDGET, f"{cid} verdict/stage")
        check(cid.startswith("P1-") == (resp == "6P1"), f"{cid} response")
        if verdict in ("Q", "R"):
            check(note.strip() != "", f"{cid} needs a reason")
        tally[resp][verdict] += 1
    check(tally == COUNTS, "claim counts")
    names = [g[0] for g in gate]
    check(names == ["ANCHOR-ABC", "ANCHOR-AXD", "ANCHOR-ERH", "ANCHOR-ARTIN", "ANCHOR-DED", "ANCHOR-GEOM"], "Gate C covers all six anchors")
    ledger = read_input("STRENGTH_LEDGER.md").decode()
    for anchor, bench, *_ in gate:
        check(anchor in ledger and bench in ledger, f"{anchor}/{bench} in STRENGTH_LEDGER.md")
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
        for resp in ("6P1", "6P2"):
            v = COUNTS[resp]
            check(f"{v['V']} VERIFIED, {v['Q']} QUALIFIED, {v['R']} REFUTED" in text, f"report quotes the {resp} counts")
        for name, *_ in GATE_C:
            check(name in text, f"report Gate C row {name}")
        for cid, *_ in CLAIMS:
            check(f"| {cid} |" in text, f"report row {cid}")
        check("List A" in text and "List B" in text, "dual lists present")
    entries = sorted(e for g_ in ENTRY_GLOBS for e in glob.glob(str(ROOT / g_)))
    if entries:
        status["entry"] = f"{len(entries)} present"
        for e in entries:
            et = Path(e).read_text()
            hits["entry"] = hits.get("entry", 0) + scan(et)
            check("opus_audit_w18_6p1_and_6p2.md" in et and "opus_audit_w18_6p1_and_6p2_check.py" in et, "entry cites the report and the verifier")
    check(all(v == 0 for v in hits.values()), f"privacy hits {hits}")
    facts.update(privacy_hits=hits, deliverable_status=status, verifier_sha256=sha_bytes(me), verifier_bytes=len(me))


# ============================================================================ driver
BUDGET = {"custody": 30, "archive": 15, "a5": 120, "analytic": 120, "classfields": 120, "local_global": 30,
          "bmy_frames": 120, "subspace_skolem": 120, "spectral": 180, "fourterm": 15, "ledger": 5, "deliverables": 15}
STAGES = {"custody": stage_custody, "archive": stage_archive, "a5": stage_a5, "analytic": stage_analytic,
          "classfields": stage_classfields, "local_global": stage_local_global, "bmy_frames": stage_bmy_frames,
          "subspace_skolem": stage_subspace_skolem, "spectral": stage_spectral, "fourterm": stage_fourterm,
          "ledger": stage_ledger, "deliverables": stage_deliverables}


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
            print(f"[PASS] {name} ({secs} s) {json.dumps(facts, default=str)[:400]}")
    total = round(time.time() - t_all, 2)
    return allfacts, total


def _set(path, value):
    def mut(c):
        d = c
        for k in path[:-1]:
            d = d[k]
        d[path[-1]] = value
    return mut


def _setsub(path, key, value):
    def mut(c):
        d = c
        for k in path:
            d = d[k]
        d[key] = value
    return mut


MUTATIONS = [
    # W18-6P1
    ("rho_3 threshold 3", "a5", _setsub(("p1", "thresholds"), "3", 3)),
    ("rho_4 threshold 1", "a5", _setsub(("p1", "thresholds"), "4", 1)),
    ("z_3 = (0,-1,1,0,0) claimed in M*", "a5", _set(("p1", "z3"), (0, -1, 1, 0, 0))),
    ("w_3 replaced by z_3 in the augmented dual", "a5", _set(("p1", "w3"), (0, -1, 1, 1, 0))),
    ("S_3 sign induces to 3+3'+5", "a5", _setsub(("p1", "induction"), ("S3", "sgn"), (0, 1, 1, 0, 1))),
    ("m(3,4) = (3,6,3,4,6)", "a5", _setsub(("p1", "m3_examples"), 4, (3, 6, 3, 4, 6))),
    ("4 x 5 without the second 5", "a5", _setsub(("p1", "tensor"), ("4", "5"), (0, 1, 1, 1, 1))),
    ("n_4 pole bound m >= 3k", "a5", _setsub(("p1", "pole_bounds"), "4", (3, 1))),
    ("Heilbronn with m instead of m^2", "a5", _set(("p1", "heilbronn_power"), 1)),
    ("F_12 contains rho_4", "a5", _setsub(("p1", "fields"), "F12", (1, 1, 1, 1, 1))),
    ("order-5 inertia gives rho_4 exponent 2", "a5", _setsub(("p1", "cond_example"), 5, (8, 2))),
    ("tame conductor of rho_4^d = (4^d - 1)/2", "a5", _setsub(("p1", "tensor_cond"), "4", lambda d: (4 ** d - 1) // 2)),
    ("Euler row at 3A with +c_5", "a5", lambda c: c["p1"]["euler_rows"].__setitem__(2, ("1", "0", "0", "1", "1"))),
    ("Sym^2 rho_4 = 1 + 5", "a5", _setsub(("p1", "sym2"), "4", (1, 0, 0, 0, 1))),
    ("delta_4 = -1", "a5", _set(("p1", "delta14"), (-1, -1, -1, -1))),
    ("closed form m(5,d) with -15 in the 4 coordinate", "a5", _setsub(("p1", "closed"), "5",
        lambda d: ((5 ** d + 15 + 20 * (-1) ** d), 3 * 5 ** d - 15, 3 * 5 ** d - 15, 4 * 5 ** d - 15, 5 ** (d + 1) + 15 - 20 * (-1) ** d))),
    ("Weil pole term with the wrong sign", "analytic", _setsub(("p1",), "weil_pole_sign", -1)),
    ("finite Gram: quartet form claimed positive", "analytic", _setsub(("p1",), "gram_B_indefinite", False)),
    ("C_m with m^-2 in place of m^-1", "analytic", _setsub(("p1",), "Dm_shift", 2)),
    ("six-tower exponent 7", "classfields", _setsub(("cg",), "six_exp", 7)),
    ("torsion padding d*l", "classfields", _setsub(("cg",), "pad", lambda d, l: d * l)),
    ("|A[l]| without phi(e)", "classfields", _setsub(("cg",), "hom_phi", False)),
    ("a-full constant 2^a", "classfields", _setsub(("cg",), "afull_base", 2)),
    ("(25) exponent d(d-1)/4", "classfields", _setsub(("cg",), "Ad_exp2", lambda d: d * (d - 1) // 2)),
    ("rad(n) <= n^(1/(a+1)) for a-full n", "classfields", _setsub(("cg",), "rad_exp", lambda a: Fr(1, a + 1))),
    ("221 replaced by 247", "local_global", _setsub(("lg",), "radicands", (13, 17, 247))),
    # W18-6P2
    ("cokernel length 2m", "bmy_frames", _setsub(("p2",), "coker", lambda m: 2 * m)),
    ("delta = u d_u + v d_v", "bmy_frames", _setsub(("p2",), "delta_sign", 1)),
    ("mass finite at r = m", "bmy_frames", _setsub(("p2",), "pole_finite", lambda r, m: r <= m)),
    ("determinant norm e^T", "bmy_frames", _setsub(("p2",), "det_norm", 1)),
    ("self-intersection L^2 + cd", "bmy_frames", _setsub(("p2",), "selfint", (1, 1))),
    ("pi*D = D~ + 2E", "bmy_frames", _setsub(("p2",), "blowup_mult", 2)),
    ("differences scaled by tc only", "bmy_frames", _setsub(("p2",), "diff_scale", "tc")),
    ("Vojta eps = 1/(n+1)", "bmy_frames", _setsub(("p2",), "vojta_eps", lambda n: Fr(1, n + 1))),
    ("Roth constant 48", "bmy_frames", _setsub(("p2",), "roth_const", 48)),
    ("eta_A without det A", "bmy_frames", _setsub(("p2",), "eta_det", False)),
    ("unit frame LHS = H^-(r+2)", "subspace_skolem", _setsub(("p2",), "lhs_exp", 2)),
    ("one-place frame with H^-(r+1)", "subspace_skolem", _setsub(("p2",), "one_place_exp", 1)),
    ("log(k+1) <= k^(1/4)", "subspace_skolem", _setsub(("p2",), "log_root", Fr(1, 4))),
    ("phi(q)^2 >= q", "subspace_skolem", _setsub(("sk",), "phi_half", Fr(1))),
    ("q <= d^2", "subspace_skolem", _setsub(("sk",), "q_bound", lambda d: d * d)),
    ("margin 2 pi < 6", "subspace_skolem", _setsub(("sk",), "two_pi_margin", 6)),
    ("P_n index n^2", "spectral", _setsub(("p2",), "Pn_index", lambda n: n * n)),
    ("Frobenius at 3 gives 1 - z", "spectral", _setsub(("p2",), "frob3", (1, -1))),
    ("graph homology with one trivial constituent", "spectral", _setsub(("p2",), "dim_H1_inv", 1)),
    # Astra and archive
    ("Astra T* without a+e", "a5", lambda c: c["astra"]["tstar"].__setitem__(1, (1, 0, 0, 0, 0))),
    ("59/158/17", "a5", _set(("astra", "counts"), (59, 158, 17, 58, 158, 16))),
    ("Astra witness (3,-1,1,-1,1)", "a5", lambda c: c["astra"]["witnesses"].__setitem__(1, (3, -1, 1, -1, 1))),
    ("Astra 3^4 with 3B", "a5", _set(("astra", "power4"), (3, 3, 3, 1, 2))),
    ("H_0 with ack(13,29)", "fourterm", _set(("ft", "ack_args"), (13, 29))),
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
        signal.alarm(300)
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
    bad_anchor = [("EffectiveSubspace.lean", 61, 68, ["singleBound r T.card (finrank ℚ K) n"])]
    expect_fail("singleBound read as depending on |T|", lambda: stage_archive({}, anchors=bad_anchor))
    bad_anchor2 = [("ClassGroupsAndFields.lean", 114, 116, ["∀ d a g : ℕ, ∀ X : ℝ"])]
    expect_fail("MalleUpper without 0 < a", lambda: stage_archive({}, anchors=bad_anchor2))
    bad_claims = [list(x) for x in CLAIMS]
    bad_claims[0][4] = "R"
    expect_fail("claim counts changed", lambda: stage_ledger({}, claims=[tuple(x) for x in bad_claims]))
    expect_fail("Gate C without ANCHOR-GEOM", lambda: stage_ledger({}, gate=GATE_C[:5]))
    expect_fail("privacy token injected", lambda: stage_deliverables({}, extra_text="see " + "sand" + "box:/x"))
    n = len(MUTATIONS) + 6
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
