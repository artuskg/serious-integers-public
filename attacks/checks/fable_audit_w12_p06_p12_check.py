#!/usr/bin/env python3
"""Fable cross-family audit verifier for the Wave 12 5.6 Pro swarm, batch D (W12-P06 and W12-P12).

Companion to attacks/wave-12/fable_audit_w12_p06_p12_swarm.md.
Standalone and exact: integers, fractions.Fraction and sympy's sparse polynomial ring over QQ.
Floats appear only in the printed summary, never in a decision. Resumable, about eleven
seconds in total.

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/fable_audit_w12_p06_p12_check.py
    ... --stage p12_census --checkpoint CKPT.json     (run one stage, save it)
    ... --stage all --checkpoint CKPT.json --resume   (reuse saved stages)
    ... --selftest   (checkpoint/resume round trip in a TemporaryDirectory, then mutation controls)

Stages
  custody         SHA-256 and size of the two audited responses, digests of their prompts and of
                  the three Wave 11 baselines, literal anchors of every audited claim with line
                  numbers, and the attachment links that were never collected
  p06_series      the Weierstrass series behind W12-P06: the coefficient recursion against the
                  differential equation, Y^2 = X^3 - 5 alpha X - 7 beta, the printed series for
                  t = -x/y and its inverse, the E0 expansion
  p06_identities  the formal coefficient model through weight 12; the printed relations of orders
                  3, 5 and 6; 240 alpha = Q4 with norm 481; the unprinted Q6 reconstructed with
                  norm 14385 and 54 integer monomials; exact dual certificates that 481 and 14385
                  are the least l1 norms at weights 4 and 6
  p06_ceiling     new certificates: the least norm at weight 8 (ceiling 454.795), an integer
                  identity at weight 12 (ceiling below 438.14) and an integer identity for E0
                  (alpha^3 below 73/20, radius below 77/20); the monomial counts 3,675 and 1,940;
                  an exact feasible point of the order-four relaxation at 21/5
  p06_lower       the infinite disc at 6751/2500: 1,053 coefficient inequalities in ball arithmetic,
                  an exact Sturm chain for |P| > 17/25 on |s| = 51/50, the coefficient sum, the
                  all-n envelope, the three boundary bounds and the Cauchy tail
  p06_table       the four-curve table, the discriminant bound, and explicit discs behind the three
                  weak lower endpoints (with the larger radii the same discs give)
  p12_lattice     the 147 lines: exact incidence in Z[zeta_7] and at 29, 71, 113; the quartic
                  identity, spectrum, Smith form at 7 and ranks at 2 and 3; a two-sided membership
                  test for G Z^147; the projected code, 15 joint checks and six functionals modulo
                  49; the translate identity and the square formula as matrix identities
  p12_census      every 7 x 7 matrix with margins 7 in the projected code (260,184), the subset
                  with T <= 36 against the response's digest, degrees 1 to 6, an explicit family as
                  a completeness control, and the invariant-stabilizer strata
  p12_join        the degree-six control, the response's degree-seven table row by row, the monomial
                  orbits, and the complete join without any bound on T (its keys proved necessary on
                  the 147 generators): the only nonnegative vector of G Z^147 with plane sums 7 and
                  nonnegative arithmetic genus is the plane class
  p12_arith       genus, stabilizer, Riemann-Hurwitz, quadric and cone tables of W12-P12

Every assertion goes through require(); nothing depends on `assert`.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import resource
import signal
import sys
import tempfile
import time
import zlib
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import permutations
from math import comb, gcd, isqrt
from operator import itemgetter
from pathlib import Path

import sympy as sp
from sympy import QQ, ring

SCRIPT_NAME = "fable_audit_w12_p06_p12_check.py"
ROOT = Path(__file__).resolve().parents[2]
W12 = ROOT / "attacks" / "wave-12"
W11 = ROOT / "attacks" / "wave-11"
MUT = {}   # mutation switches; empty in a normal run, set one at a time by --selftest
MEMO = {}  # results shared between stages of one process; cleared around every mutation


class CheckFailure(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def fs(q):
    """Fraction to a short string."""
    q = Fr(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def to_fr(v):
    return Fr(int(v.numerator), int(v.denominator))


def sqrt_up(n, scale=10 ** 30):
    """A rational upper bound for the square root of a nonnegative integer or Fraction."""
    q = Fr(n)
    return Fr(isqrt(q.numerator * q.denominator * scale * scale) + 1, q.denominator * scale)


def unpack(blob):
    return [int(x) for x in zlib.decompress(base64.b85decode(blob)).decode().split(",")]


# --------------------------------------------------------------------------
# custody
# --------------------------------------------------------------------------
INPUTS = {
    "p06": ("private-response-archive/prompt_w12_p06_response.md", 9887,
            "9066257fffa90666c35becc0300850429600f5bcc6373b0a942b8b76284918f8"),
    "p12": ("private-response-archive/prompt_w12_p12_response.md", 17844,
            "79fa38a2bd5a3ba037efc6ce478fbc38693d7ce464c75259d4c658f559cb0fcb"),
}
PROMPTS = {
    "p06": ("web_ui_prompts/prompt_w12_p06_56pro_genus1_isdisc_ceiling_below_495.md",
            "83c4698ac1dab76e97b03df62c239a9ec0045c580a0b0e6095d93873d90c9dec"),
    "p12": ("web_ui_prompts/prompt_w12_p12_56pro_x7_elliptic_and_genus2_sextics_f29.md",
            "418a20485a6a4b24a9af5b9c9ef50e7cdf25135645012d981c17c2d5c9c5991d"),
}
# Wave 11 baselines the two prompts point to: (file, SHA-256, anchors).
BASELINES = {
    "w11_core": ("fable_w11_core_hybrid_shtukas_and_t1.md",
                 "6897b442ea42d3e64ac71e2807bc64e12fb8fa606e98b5cdee705410db58d797",
                 [(217, r"$6751/2500\le\mu_{\mathbb C}(E_0,O)^4\le2.7190$"),
                  (231, r"with $\mu^4=6751/2500$, in which $u$ is a polynomial of degree 20"),
                  (231, r"$u_1=(19630-103239i)/10^6$"),
                  (241, r"has $\mu^4\le165/32$"),
                  (241, r"$|\mu|_v^4|c_4|_v\le495$ at infinite places, which improves the constant $529$ of Wave 10"),
                  (255, r"$M=(73+14\sqrt3)/24=4.0520$")]),
    "w11_x7": ("fable_w11_x7_nodal_sextics.md",
               "a64a34f2327269cc7865acecc375652417d8c456b554416fe1be3d6a8b02c417",
               [(40, "agrees with exact incidence of Plücker coordinates"),
                (43, "These relations span $\\ker G$, of rank 56."),
                (137, "sends the Hermitian surface $\\sum y_i^{14}=0$ onto $X_7$ with degree 8"),
                (139, r"Hence $\operatorname{Num}(X_{7,\overline{\mathbb Q}})=S$.")]),
    "w11_x7_audit": ("astra_audit_fable_x7_d6_classification.md",
                     "9adb608cd8c03206331df619adad2027f8d3976ac10c168852373e52c58aaaf9",
                     [(7, r"The displayed differences have index \(7^4=2,401\) in the full integer relation lattice."),
                      (10, "Saturation persists.")]),
}
# (1-based line, literal substring) pairs; the report cites these lines.
ANCHORS = {
    "p06": [
        (4, "`ed8da1c9bb3d568ee0130a4d6146730f3139a6deba9504d7822274782d96dc23`"),
        (13, r"Every complex genus-one disc satisfies \(\lvert\mu\rvert^4\lvert c_4\rvert\le 481\)."),
        (14, r"\(\lvert\mu\rvert^6\lvert c_6\rvert\le14385\)."),
        (15, r"\(R(E_0)<77/20=3.85<81/20\)."),
        (16, r"\(R(E_0)\ge6751/2500=2.7004>8/3\)."),
        (17, r"It has an exact complex feasible point at \(\lvert\mu\rvert^4=21/5=4.2\)."),
        (22, "The cited Wave-11 Markdown was not present in the uploaded TAR"),
        (34, r"t=z+\frac{g_2}{10}z^5+\frac{3g_3}{28}z^7+\frac{g_2^2}{120}z^9+O(z^{11}),"),
        (38, r"z=t-\frac{g_2}{10}t^5-\frac{3g_3}{28}t^7+\frac{g_2^2}{24}t^9+O(t^{11})."),
        (47, r"\alpha=\frac{\mu^4c_4}{240},\qquad"),
        (55, r"Y^2=X^3-5\alpha X-7\beta."),
        (60, r"z^2\wp(z)=1+\frac25z^4+\frac4{75}z^8+\cdots,"),
        (84, "2A_3=A_1^3-2A_1^2B_1+A_1B_1C_1+2A_1B_2-A_1C_2-B_2C_1+C_3."),
        (88, r"B_5=-\frac12(A_1B_4-2A_4B_1-3A_5-B_2A_3),"),
        (92, "C_5={}&-A_1^2A_3+2A_1A_4+2A_1B_1A_3-2A_1B_4+2A_5"),
        (99, r"C_6=-\frac12(&2A_1^2A_4-2A_1^2B_4+2A_1A_5+2A_1B_2A_3"),
        (117, "Q_4={}&A_1^4-8A_1^2B_1C_1+8A_1^2B_2+8A_1^2C_2"),
        (121, "+80B_1A_3+16B_2^2+144A_4-96B_4 ."),
        (126, r"\|Q_4\|_1=481."),
        (138, r"6048\beta+M_4R_4-288A_1R_{5B}"),
        (139, "+(108A_1-104B_1)R_{5C}=Q_6,"),
        (141, "has 54 integer monomials and"),
        (143, r"\|Q_6\|_1=14385."),
        (160, "There are 3,675 bounded coefficient monomials of cleared weight 12, spanning 1,940 jet monomials."),
        (165, r"\|c_0\|_1=3.644529319708833\ldots,"),
        (185, r"<3.644788<\frac{73}{20}."),
        (193, r"\frac{73}{20}<\left(\frac{77}{50}\right)^3,"),
        (208, r"\mu^4=\frac{6751}{2500},\qquad E=\mathbf Q(i,\mu)."),
        (212, r"10^5(P-1)=\sum_{k=1}^{15}(a_k+ib_k)s^k"),
        (218, "(-2061,10072),(-10113,-11115),(8937,-1270),"),
        (219, "&(-3924,-263),(-3736,609),(4084,4263),(15227,-5206),"),
        (220, "&(785,3917),(417,-2407),(-966,1476),(-3343,-1063),"),
        (221, "&(980,679),(-3465,1156),(1343,-1386),(2429,703)."),
        (226, r"\lambda=\frac{103024-5651i}{10^5},"),
        (228, r"q=\frac{-86336-64403i}{10^5},"),
        (230, r"\rho=\frac{-78204+75669i}{10^5}."),
        (242, "1,053 complex coefficient inequalities through exponent 349 using 90-decimal outward-rounded intervals;"),
        (244, r"approximately \(0.998343562448508\);"),
        (247, r"|P(Re^{it})|>\frac{17}{25};"),
        (251, r"\sum_{k=1}^{15}|p_k|R^k<0.955697<1,"),
        (256, r"A_n\le\frac{45}{4}\frac{n+1}{23^n};"),
        (261, r"=\frac{546831}{920000}<1;"),
        (265, r"|F_2|<30,\qquad |F_3|<141,\qquad |F_4|<1020;"),
        (269, "(51/50)^{350}>1020."),
        (283, r"\(\left[6751/2500,\ 77/20\right)\)"),
        (283, r"\(|\mu|^4|c_4|\in[162024/625,1848/5)\); \(|\mu|^{12}|\Delta|\in[2461468662008/244140625,3652264/125)\)."),
        (284, r"\(\left[1/81,\ (4795/288)^{2/3}\right]\)"),
        (284, r"\(|\mu|^6|c_6|\in[32/27,14385]\); lower \(|\mu|^{12}|\Delta|=16/19683\)."),
        (285, r"\([1/625,\ 259259/73728]\)"),
        (285, r"Lower products \(73728/336875\), \(884736/8421875\), and \(12230590464/38230180419921875\)."),
        (286, r"\([1/1296,\ 481/496]\)"),
        (286, r"Lower products \(31/81\), \(2501/5832\), and \(161051/2176782336\)."),
        (303, r"Y^2=X^3-\frac{31}{3}X-\frac{2501}{108}."),
        (310, r"=\frac{159106433}{864}."),
        (319, r"Exact complex point at \(|\mu|^4=21/5=4.2\); search best \(4.429389802327143\)."),
        (323, r"| 8 | **COMPUTED** | \(3.339911944448428\). |"),
        (326, r"Every feasible point satisfies \(|\mu|^4<3.85\)."),
        (343, "- W12_P06_certificate.zip[Complete certificate archive]"),
    ],
    "p12": [
        (9, r"there is **no integral nonplanar curve of degree \(7\) on \(X_7\)**."),
        (11, r"The same conclusion holds over \(\overline{\mathbf F}_{29}\) and \(\overline{\mathbf F}_{71}\)"),
        (31, "is independently certified by the characteristic-13 Hermitian-surface columns."),
        (39, r"0\le p_a(C)\le 6."),
        (47, "C^2=2p_a-23."),
        (106, "G^4=343G^2+2058G,"),
        (110, r"21^1,\qquad (-7)^{72},\qquad (-14)^{18},\qquad 0^{56}."),
        (119, r"1^{48},\quad 7^{38},\quad 49^5,"),
        (127, "The 42 special plane sections and the 21 special quadric sections generate the full rank-56 relation kernel."),
        (146, r"\(200{,}312\) residue-level vectors survive the mod-\(7\) joins, but every one fails the full integral lift."),
        (150, r"1^{47},\quad 7^{40},\quad49^4,"),
        (156, r"G^+=\frac{343G+6G^2-G^3}{12348},"),
        (211, r"=7-\frac{2}{7}(T_0+T_1+T_2)+\frac{Q}{49}."),
        (217, r"Q=14\bigl(T_0+T_1+T_2+7p_a-105\bigr)."),
        (232, "=72-2p_a-2T_i."),
        (243, r"\boxed{T_i\le36-p_a.}"),
        (254, r"\boxed{T_i=105-7p_a.}"),
        (275, r"**PROVED.** An integral nonplanar septic cannot be invariant under any \(H_i\)."),
        (295, "(0,0,2),(1,1,0),(3,0,3),(4,1,1),(6,0,4)."),
        (303, "is the seven-dimensional regular representation: every character occurs once."),
        (314, r"so their \(T\)-values are at most \(21\)."),
        (324, r"\binom{13}{6}=1716"),
        (335, "- 28 possible canonical first rows;"),
        (336, "- 1,984 canonical matrices;"),
        (337, "- 168,358 expanded matrices;"),
        (338, r"- 392 matrices containing a literal entry \(7\);"),
        (340, "`1260ef4818ffbd591dc30df236ceccab567cdf4db0d17b507eaccdda9f3ed629`."),
        (344, r"(7-d)\cdot\texttt{0x1111111}."),
        (356, r"| 0 | \(-23\) | 36 | 168,358 | 73,067 | 1,190,869 | 0 | **0** |"),
        (360, r"| 4 | \(-15\) | 32 | 140,953 | 70,127 | 1,129,129 | 24,696 | **0** |"),
        (362, r"| 6 | \(-11\) | 30 | 106,555 | 41,609 | 1,090,027 | 175,616 | **0** |"),
        (366, r"343\cdot24=8232."),
        (372, r"24,696=6\cdot4,116"),
        (376, "(23,30,30)."),
        (382, r"=2\cdot392+18\cdot1,176+2\cdot2,744+18\cdot8,232,"),
        (386, "(T_0,T_1,T_2)=(21,21,21)."),
        (409, "T_0=105,98,91,84,77,70,63."),
        (415, r"\boxed{\text{zero projected-code matrices}.}"),
        (428, "| 1 | 14 |"),
        (433, "| 6 | 28,483 |"),
        (437, "- 9,863 join-usable matrices;"),
        (438, "- 159,544 compatible first pairs;"),
        (439, "- 1,176 full vectors;"),
        (441, r"- 147 plane classes \(H-L\);"),
        (442, "- 1,029 nonplanar classes."),
        (448, "7s^3-7s^2+1=0."),
        (452, r"At \(29\), the roots are \(2,7,21\); at \(71\), they are \(7,28,37\)."),
        (509, r"37,\quad29,\quad25"),
        (519, "p_a=(a-1)(6-a)=0,4,6."),
        (526, r"h^0(C,\mathcal O_C(2))=15-p_a=9,"),
        (540, "(p=29,71,113),"),
        (597, r"p_a(H)=15,\qquad H^2=7,\qquad m_L=1,\qquad T_i=0."),
        (616, "- W12_P12_verifier.tar.gz[Exact verifier bundle]"),
        (621, "The full verifier rerun completed in approximately 94 seconds and reproduced every count above."),
    ],
}


def response_lines(key):
    return (W12 / INPUTS[key][0]).read_text(encoding="utf-8").split("\n")


def stage_custody():
    out = {"inputs": {}, "prompts": {}, "baselines": {}, "anchors": {}}
    for key, (rel, size, digest) in INPUTS.items():
        path = W12 / rel
        require(path.is_file(), f"audited response missing: attacks/wave-12/{rel}")
        data = path.read_bytes()
        require(len(data) == size, f"{key}: size {len(data)} != {size}")
        got = hashlib.sha256(data).hexdigest()
        want = digest if not MUT.get("custody_digest") else "0" + digest[1:]
        require(got == want, f"{key}: SHA-256 {got} != {want}")
        lines = data.decode("utf-8").split("\n")
        for line_no, needle in ANCHORS[key]:
            require(needle in lines[line_no - 1], f"{key}: line {line_no} lacks {needle!r}")
        out["inputs"][key] = {"bytes": size, "sha256": got, "lines": len(data.decode("utf-8").splitlines())}
        out["anchors"][key] = len(ANCHORS[key])
    for key, (rel, digest) in PROMPTS.items():
        path = W12 / rel
        require(path.is_file(), f"prompt missing: attacks/wave-12/{rel}")
        got = hashlib.sha256(path.read_bytes()).hexdigest()
        require(got == digest, f"prompt {key}: SHA-256 {got} != {digest}")
        out["prompts"][key] = got
    for key, (name, digest, anchors) in BASELINES.items():
        path = W11 / name
        require(path.is_file(), f"baseline missing: attacks/wave-11/{name}")
        data = path.read_bytes()
        got = hashlib.sha256(data).hexdigest()
        require(got == digest, f"baseline {key}: SHA-256 {got} != {digest}")
        lines = data.decode("utf-8").split("\n")
        for line_no, needle in anchors:
            require(needle in lines[line_no - 1], f"baseline {key}: line {line_no} lacks {needle!r}")
        out["baselines"][key] = {"sha256": got, "anchors": len(anchors)}
    # The files the two responses point to were never collected with them.
    marker = "](sand" + "box:"
    out["uncollected_attachments"] = {key: "\n".join(response_lines(key)).count(marker) for key in INPUTS}
    require(out["uncollected_attachments"] == {"p06": 5, "p12": 4}, "attachment link count changed")
    return out


# --------------------------------------------------------------------------
# W12-P06: the Weierstrass series
# --------------------------------------------------------------------------
def wp_coefficients(c2, c3, top, zero, scale):
    """c_k of z^2 wp(z) = 1 + sum_{k >= 2} c_k z^(2k), from c_2 = g2/20 and c_3 = g3/28."""
    c = {2: c2, 3: c3}
    for k in range(4, top + 1):
        c[k] = sum((c[m] * c[k - m] for m in range(2, k - 1)), zero) * scale(3, (2 * k + 1) * (k - 3))
    return c


def stage_p06_series():
    R, g2, g3 = ring("g2 g3", QQ)
    top = 12
    c = wp_coefficients(g2 * QQ(1, 20), g3 * QQ(1, 28), top, R(0), QQ)
    # In w = z^2: A = z^2 X = 1 + sum c_k w^k and B = z^3 Y = 1 - sum (k - 1) c_k w^k, where
    # X = wp and Y = -wp'/2.  The curve Y^2 = X^3 - 5 c_2 X - 7 c_3 reads B^2 = A^3 - 5 c_2 w^2 A - 7 c_3 w^3.
    A = [R(1), R(0)] + [c[k] for k in range(2, top + 1)]
    B = [R(1), R(0)] + [-(k - 1) * c[k] for k in range(2, top + 1)]

    def mul(x, y):
        return [sum((x[i] * y[n - i] for i in range(n + 1)), R(0)) for n in range(top + 1)]

    A3, B2 = mul(mul(A, A), A), mul(B, B)
    for n in range(top + 1):
        rhs = A3[n] - (5 * c[2] * A[n - 2] if n >= 2 else R(0)) - (7 * c[3] if n == 3 else R(0))
        require(B2[n] == rhs, f"the series does not satisfy the differential equation at z^{2 * n}")
    require(5 * c[2] == g2 * QQ(1, 4) and 7 * c[3] == g3 * QQ(1, 4), "5 alpha and 7 beta are g2/4 and g3/4")
    require(c[4] == g2 ** 2 * QQ(1, 1200) and c[5] == g2 * g3 * QQ(3, 6160), "c_4 and c_5")
    # t = -x/y = X/Y = z A/B:  t/z = 1 + (g2/10) w^2 + (3 g3/28) w^3 + (g2^2/120) w^4 + ...
    inv = [R(1)] + [R(0)] * top
    for n in range(1, top + 1):
        inv[n] = -sum((B[i] * inv[n - i] for i in range(1, n + 1)), R(0))
    ratio = mul(A, inv)
    printed = [R(1), R(0), g2 * QQ(1, 10), g3 * QQ(3, 28), g2 ** 2 * QQ(1, 120)]
    require(ratio[:5] == printed, "printed series of t in z")
    # the printed inverse: substitute z(t) into t(z) and compare with t through t^9
    order = 10
    zt = [R(0)] * (order + 1)
    zt[1], zt[5], zt[7], zt[9] = R(1), -g2 * QQ(1, 10), -g3 * QQ(3, 28), g2 ** 2 * QQ(1, 24)

    def tmul(x, y):
        return [sum((x[i] * y[n - i] for i in range(n + 1)), R(0)) for n in range(order + 1)]

    power, total = [R(1)] + [R(0)] * order, [R(0)] * (order + 1)
    z1 = list(zt)
    for e in range(1, order + 1):
        power = tmul(power, z1)
        if e % 2 == 1 and (e - 1) // 2 < len(ratio):
            coeff = ratio[(e - 1) // 2]
            total = [x + coeff * y for x, y in zip(total, power)]
    require(total == [R(0), R(1)] + [R(0)] * (order - 1), "printed inverse series of z in t")
    # E0: y^2 = x^3 - 2x, so g2 = 8 and g3 = 0; c4 = -48 a4 and c6 = -864 a6 for y^2 = x^3 + a4 x + a6
    e0 = wp_coefficients(Fr(8, 20), Fr(0), 8, Fr(0), Fr)
    require(e0[2] == Fr(2, 5) and e0[4] == Fr(4, 75) and e0[3] == e0[5] == e0[7] == 0, "E0 expansion")
    require(-48 * -2 == 96 and Fr(12, 240) == Fr(1, 20) and Fr(216, 6048) == Fr(1, 28), "normalisation of alpha and beta")
    return {"orders_checked": 2 * top, "t_series": ["1", "0", "g2/10", "3 g3/28", "g2^2/120"],
            "e0": {"e1": fs(e0[2]), "e2": fs(e0[4]), "e3": fs(e0[6]), "e4": fs(e0[8])}}


# --------------------------------------------------------------------------
# W12-P06: the formal coefficient model
# --------------------------------------------------------------------------
def p06_model(W=12):
    """Bounded coefficient variables a_d (d != 2), b_d (d != 3), c_d (d != 4) through weight W.

    With z = mu s / u(s) and u(0) = 1, the three monic witnesses cleared of their poles are
        A = s^2 X,   B = s^3 (Y + p X),   C = s^4 (X^2 + q Y + r X),
        s^2 X = u^2 + sum_k ct_k s^(2k) u^(2-2k),   s^3 Y = u^3 - sum_k (k-1) ct_k s^(2k) u^(3-2k),
    with ct_2 = alpha, ct_3 = beta and the recursion of the Weierstrass series.  The jets u_d, p, q,
    r, alpha, beta are solved in terms of the independent variables; every other variable gives one
    relation `variable - its value on the section`, which vanishes on every disc.
    """
    if ("model", W) in MEMO:
        return MEMO["model", W]
    kinds = [(k, d) for d in range(1, W + 1) for k in "abc" if (k, d) not in (("a", 2), ("b", 3), ("c", 4))]
    R, *gens = ring(" ".join(f"{k}{d}" for k, d in kinds), QQ)
    var = dict(zip(kinds, gens))
    Z, one = R(0), R(1)
    jets = {"u": [one] + [Z] * W, "p": Z, "q": Z, "r": Z, "al": Z, "be": Z}

    def mul(x, y, n):
        out = [Z] * n
        for i, xi in enumerate(x[:n]):
            if xi:
                for j, yj in enumerate(y[:n - i]):
                    if yj:
                        out[i + j] += xi * yj
        return out

    def build(n):
        u = jets["u"][:n]
        ui = [one] + [Z] * (n - 1)
        for k in range(1, n):
            ui[k] = -sum((u[j] * ui[k - j] for j in range(1, k + 1)), Z)
        u2 = mul(u, u, n)
        u3 = mul(u2, u, n)
        top = (n - 1) // 2
        c = wp_coefficients(jets["al"], jets["be"], top, Z, QQ)
        inv = {1: ui}
        for k in range(2, 2 * top - 1):
            inv[k] = mul(inv[k - 1], ui, n)
        sh = lambda x, k: [Z] * k + x[:n - k]
        A, Y = list(u2), list(u3)
        for k in range(2, top + 1):
            if c[k]:
                A = [x + c[k] * y for x, y in zip(A, sh(inv[2 * k - 2], 2 * k))]
                Y = [x - (k - 1) * c[k] * y for x, y in zip(Y, sh(inv[2 * k - 3], 2 * k))]
        B = [x + jets["p"] * y for x, y in zip(Y, sh(A, 1))]
        C = [x + jets["q"] * y + jets["r"] * z for x, y, z in zip(mul(A, A, n), sh(Y, 1), sh(A, 2))]
        return A, B, C

    half = QQ(1, 2)
    relations = []
    for d in range(1, W + 1):
        A, B, C = build(d + 1)
        if d == 1:
            jets["u"][1] = var["a", 1] * half
            jets["p"] = var["b", 1] - 3 * jets["u"][1]
            jets["q"] = var["c", 1] - 4 * jets["u"][1]
        elif d == 2:
            jets["u"][2] = (var["b", 2] - B[2]) * QQ(1, 3)
            jets["r"] = var["c", 2] - build(3)[2][2]
        elif d == 4:
            jets["al"] = (3 * (var["a", 4] - A[4]) - 2 * (var["b", 4] - B[4])) * QQ(1, 5)
            jets["u"][4] = (var["a", 4] - A[4] - jets["al"]) * half
        elif d == 6:
            jets["be"] = (3 * (var["a", 6] - A[6]) - 2 * (var["b", 6] - B[6])) * QQ(1, 7)
            jets["u"][6] = (var["a", 6] - A[6] - jets["be"]) * half
        else:
            jets["u"][d] = (var["a", d] - A[d]) * half
        A, B, C = build(d + 1)
        for k, series in (("a", A), ("b", B), ("c", C)):
            if (k, d) in var:
                g = var[k, d] - series[d]
                if g:
                    relations.append((d, f"{k}{d}", g))
    model = {"ring": R, "var": var, "gens": gens, "weights": [d for _, d in kinds],
             "index": {kind: i for i, kind in enumerate(kinds)}, "jets": jets, "relations": relations}
    MEMO["model", W] = model
    return model


def monomials(model, weight):
    """All monomials of the given weight in the bounded variables, as ring elements."""
    R, gens, wts = model["ring"], model["gens"], model["weights"]

    def rec(i, w):
        if i == len(gens):
            if w == 0:
                yield R(1)
            return
        k = 0
        while k * wts[i] <= w:
            for rest in rec(i + 1, w - k * wts[i]):
                yield gens[i] ** k * rest
            k += 1

    return rec(0, weight)


def multiples(model, W, e0=False):
    """Every monomial multiple of weight W of a relation; on E0 also the multiples of beta."""
    out, names = [], []
    for d, name, g in model["relations"]:
        if d <= W:
            for m in monomials(model, W - d):
                out.append(m * g)
                names.append((name, tuple(next(iter(m.keys())))))
    if e0:
        out += [m * model["jets"]["be"] for m in monomials(model, W - 6)]
    return out, names


def l1_identity(P0, mults, nums, den):
    """Coefficients of P0 + sum (n_j / den) mult_j, as {monomial: Fraction} without zeros."""
    require(len(nums) == len(mults), f"{len(nums)} multipliers for {len(mults)} multiples")
    total = {m: to_fr(v) for m, v in P0.items()}
    for n, g in zip(nums, mults):
        if n:
            f = Fr(n, den)
            for m, v in g.items():
                total[m] = total.get(m, 0) + f * to_fr(v)
    return {m: v for m, v in total.items() if v}


def l1_norm(total):
    return sum((abs(v) for v in total.values()), Fr(0))


def solve_consistent(rows, rhs):
    """A solution of a consistent, possibly singular, square rational system (free variables zero)."""
    n = len(rows)
    M = [list(r) + [b] for r, b in zip(rows, rhs)]
    where, row = {}, 0
    for col in range(n):
        piv = next((r for r in range(row, n) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        inv = 1 / M[row][col]
        M[row] = [x * inv for x in M[row]]
        for r in range(n):
            if r != row and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[row])]
        where[col] = row
        row += 1
    require(all(M[r][n] == 0 for r in range(row, n)), "the projection system is inconsistent")
    return [M[where[c]][n] if c in where else Fr(0) for c in range(n)]


def dual_certificate(P0, mults, total, seeds):
    """Proof that no combination P0 + sum t_j mult_j has a smaller l1 norm than `total`.

    A vector y on the monomials with |y| <= 1, y orthogonal to every multiple and y . P0 = ||total||_1
    gives ||P0 + G t||_1 >= y . (P0 + G t) = y . P0 for every t.  Off the zero set of `total`, y is
    its sign; on the zero set it is the stored seed / 4096, corrected by the exact least-squares
    projection onto the orthogonality conditions.
    """
    cols = [{m: to_fr(v) for m, v in g.items()} for g in mults]
    mono = sorted(set(P0.keys()).union(*[set(col) for col in cols]))
    zero = [m for m in mono if m not in total]
    require(len(zero) == len(seeds), f"zero set has {len(zero)} monomials, {len(seeds)} seeds stored")
    y = {m: Fr(1 if v > 0 else -1) for m, v in total.items()}
    y.update({m: Fr(s, 4096) for m, s in zip(zero, seeds)})
    zset = set(zero)
    gz = [{m: v for m, v in col.items() if m in zset} for col in cols]
    defect = [sum((v * y[m] for m, v in col.items()), Fr(0)) for col in cols]
    P = len(cols)
    gram = [[Fr(0)] * P for _ in range(P)]
    for a in range(P):
        ga = gz[a]
        for b in range(a, P):
            gb = gz[b]
            small, large = (ga, gb) if len(ga) <= len(gb) else (gb, ga)
            gram[a][b] = gram[b][a] = sum((v * large[m] for m, v in small.items() if m in large), Fr(0))
    for a, la in enumerate(solve_consistent(gram, defect)):
        if la:
            for m, v in gz[a].items():
                y[m] -= v * la
    require(all(sum((v * y[m] for m, v in col.items()), Fr(0)) == 0 for col in cols), "dual vector is not orthogonal to every multiple")
    top = max((abs(y[m]) for m in zero), default=Fr(0))
    require(top <= 1, f"dual vector exceeds 1: {float(top)}")
    value = sum((to_fr(v) * y[m] for m, v in P0.items()), Fr(0))
    require(value == l1_norm(total), "dual value differs from the norm of the identity")
    return {"zero_set": len(zero), "largest_dual_entry": float(top)}


# Multipliers of the relation multiples, in the order produced by multiples(); `den` is their
# common denominator and `seeds` the dual seeds on the sorted zero set of the identity.
W4_NUMS = [0, 8, -8]
W4_SEEDS = [-2138, 2847, 2138, 2138, -2138, 1024, -2138, 2048]
W6_NUMS = [56, 187, 0, -56, 0, 32, 128, 0, -32, 0, -40, -112, 0, 40, -64, 0, 112, -52, 0, 0, -2204, 0, -416, 357, 0]   # over 2
W6_SEEDS = [1917, -1917, 2681, -2179, -2905, -2368, 1915, -2681, 2368, 108, -214, -108, 3072, 2179, 2376, -2013,
            -2376, -3072, -12, 25, 12, 0, -3178, -3281, 2368, 2048, 449, -853, -108, -242, -3014, 108, 2376, 12, -25,
            -12, 475, 2577, -449, 446, 2966, 0, 242, 1024, 237, -1024, 25, 0, -2435, 108, 2048, 474, 2215, -2048, 199,
            -2018, 449, 1972, 475, 30]
# The end of the optimal segment at weight 6 that has integer coefficients and 54 monomials.
W6_RESPONSE_NUMS = [28, 56, 0, -28, 0, 16, 64, 0, -16, 0, -20, -56, 0, 20, -32, 0, 56, -26, 0, 0, -1152, 0, -208, 216, 0]
W8_NUMS = (
    "c-mc22@b<B2>TF7+>rl&Y(ToHnvha(Fg7Wt6rd;>5U^_i@~Hr37swEBN`eXGNbA#@K)*m`s{&J^0?&tN(Nz;v0Ihj5JC~PHAm?-so}i!dgx1"
    "Z3a%?<ZgSI81P3bMYBT*$9o?%KUi;o4o9>&sWUS(FX$+2ShRkOkGv|0YXKr!99jZf!Sd7<^q9vomf=fizlTWI%Vx{5-4;@+&WwV6B%`g~{~Z"
    "tufiza(kRGoRcQR?gME`AR;eng{%=KX>1F)gM;^Utj"
)   # over 12
W8_SEEDS = (
    "c-mD|2@WGM2>TEtaR&1LkF8C*E3GP}DZ?0JOygXaFS=4b&vV2(>>XctTt?O9U9IMq8#hMY&*(tX6i&NZOgM!EZ;47|xH+Gh9XzvEnG5h&!rW"
    "vLJWcEjQk>V%;x^I=usMs#mk9)Zz$KoWN;!&xUx`hp>~n-IK@o)sgBk$!@hhS2?=bZgcapgVh$Pu4V{lMS^RR=Ei+&mYw(N%N0y!z&-n_f1R"
    "Q!&`|D6kl#zE;EAn}41N?fma@VzqWA|b*XqFs+7pL`o;GCFq2EBtaaPs#CZO7=F2wng{zoz<-vS4=4kdA{<-w5`bT^hEMNn?Y-4Tds%mR*rT"
    "n4C=RGMD9;mzU$r~LQTk-DqF?ELsT$P5GYN$ffQFCgC)My9XkdE6%8Zu*tA4iG&*_GCX_oc+A2^NnmqfUz9aLZ>IKDIhaOq?Jz2nj+7FsN_p"
    "i_PjH$!g<3FCR%4@;)5r+)ptYk^|prz#Gby>4G9;KXl-F@%ew*L$40`ZEa;rs_}o9$?;1z;e*-ZQ_XOYB~cB<Gihs=}#@VR<?DO;;p&pJ$qe"
    "`HCvlKfhVp3ZAc%1{hkwnBJ;!c^a#>i&_u<)!>BD2<18x45n~@;UJi;{<h`|;cBRLF+lzwK*THxgdKmWSm$Mo6GKpGnjS>CS2341gujM{IH>"
    "3Ykudn?s416XNbdY2p)eQ$3!T!RX0;AHyR<u4W&gpRd-@NKT<!<"
)
W12_UNIVERSAL_NUMS = (
    "c-pO*?UExou0vla9U+m_*ZaTNJ%G|R)xC2g_Q!5*c-(fTQX)YBq}$V;-uHY?Un8DRM&)i#_H5bt=NbH?jXm=D)akYM^Xako;l9|s;ZpwJ$MY"
    "FuJiW$R&u5O+pNhu2x%0`hxcsvYi$uh!hou%z<I7^foTIUWF?b(&jvf&_qG#!St12#PjYXzkGdtT}wL5$4n;Tia_p=v=nQcFF&v^Qo`SiA1d"
    "b8R=+x5g5tjf(i;Bc-CF4NsywY*@SS*+h$(~f%!R_upO@cdAaHs}8AuKUspb1I%UYdqE11gi~wdM3fymCu>8^h{p7H1TDtO^^R@_6miOxE`H"
    "jY))6Lwj#80&F6EvPBQdKj>@TB9pz^?g+>c-#8CYC>Xd`DNBIN3Ay!JXvfzU#Xxu*g<U7Ja2ufS{%rkZG-+%q2Q`mKEUQRvjzxpe{MgB)uCg"
    "&*~q+%?meGF}z_;z+QaxFz>w9px%I)~~Rjc~>mz#<dSMAmw8<(LG#3oK`o)sZv3!>MBg=;c7g{rWIAt14zQmk@Q<+=MIV^evgE5&k3411qAR"
    "0<S`B2<sppQp0|Q+BFM!1Ju>n)d^#meS-fgvOhVBQUiF{A-L*<U$|NVH9+3Ou;zapdy`OZUnF%>XOE%8wNq=1cAf!<`r1OuA@&(Wtq+zsM{q"
    "g^sPCxBl|zdF6Kcs7`iTxwoi`VVt9RFalar4C@K3T-T&nUXn)b`PIi5KOIs2?^>+qlfPZ0SXI>Vt-6!OW#71Ga+rlXNXjt+3&JTwALAgF;^9"
    "FezYy2`t&d~?=bdJ0)*!BHy&GLn{*YbX?>sAN^o&|%~9f+J6<vF%M%dEH4|Hkc#wf>Ba@IgUya?pn_pWO~fKL|853Ey`UywwBOD*{wGoAAv_"
    "qqTqqPXY_c;eFuO!cPPX#<E@2{5B%N;h{zJC9U?y=xaq*_h&ZyvedO@&2ZsdMp$Zo)OFOJE5dl5u3S0r(4z(z0?AJ`%_i}F2#Pku#`u)d`ee"
    "1Rh*u50N)x#kV$Kp%K-`w9-n&S5V7BdxSOr3T_u`9LK0D6XX+>=xBt|`k2|2jM*z&JspZp3=tDWzcS#OxLTFb!;u*jP1Id!C^$2+<$|0T#Kd"
    "0E}2F1$>^fb}b80I&(@LNFCt+EQN^2`YEFvAz-LO-xGd{_@_4mO%S&#0FLrVx1x=k_Qu1PI7~DNHCsz&5c*it7pe+523SAs7F&&%cRzf^UGc"
    "^iPS80+g`u5-5xu%pe^KVY#{SBm_-DjaC^oX(32B=yxdwwA$+$`bxaf+Kyo8E~v$m$nnofYJg*-|D%r>E|TT`?a>U|XVbDzTj;T-Tw#ff^LF"
    "%BE%##3<bA?NW(?9i)FfkzYZRFZUxF~wI<lcmSXLyU)r)O!ul=ai^z8;Ra?y=C<LyuW`#N^HgYNbOBN_gpTff(ubPNr<$wZF7qFirnbbP_TK"
    "bj}(MNMp{Tm*@NXksbpnJ0)!JJfg_(mkcb8(fz|2uMVS^9?R_3u0CvN{^(+a9iB#o8!Y;(Zdfr|812Prhn)DtT*ZoxjK6_UD8W=WBU}r2H$3"
    ";OFxC9!F=@RcIJ-@#7KE^^{(*aWL!>D>-Sg`S1m-;jEx3~}Qcgdnqu%e@OBo(n2W%mH1LZim9f0I8$ngKi*@Ai#fi-2&afQ`jt|0UX;Gj_fH"
    "C=^lnpqn%l1^X~LwU(9`7dY#hp3~QpG9@@R(FH4A2S5?HI_zf@nEK%?85Hg6pTmXK6-1XZTCQR4=z0XKtAxF^Fcyh;#2%Dn6IEdcfI0iN8&r"
    "B=CzX52_~Ht0&1~(@fWoz^Wabf1f=DVmP?<-80ofF8s3`WO1~&Ib4tg1)z|@ieK`hZQH;BQ;v%*rj6}9bJp`gN+&}1xx!SLext_a3zFU^Z^m"
    "a1<`Xs>t)adF)#sZvNM`b$kgeN!9hHa;Qqw7aQuh<BTmcD>GF)=fFKOeR~NQv{-<IAbVSnL6c$sP|=+8jjo$oyvx@$JKrLOqK5LCgSw1*KA8"
    "tp*TT}jsjfB&yy6@SnQWlr>d&g`CF^VcKDRry5VRYEdwK>uJgu`BwtusRzbh)h)yE5kb#yWYVCuqayTF#`?IhK-;$I%@@PnuYOkbQU8n}-ZQ"
    "d*h?r@~Mf6i{V1OAMe%Lu$)El|>xq_;FFyu8`zbU}db;D=!<%72ORlyUDTe6l07*9Dg&xSB{@p_T<xr19YD$jV4cTaaq<z1mhdtR-TGc$dsF"
    "P`{4By-CO^z>!1_1|wa=)ljmGTe%+NC)d*@aoWX#<E6@j2!z|`Hb?@EJn&=FIJFBOK<=3w%4vTT-BQ1XKyX-r4BF54=*z0>=g>%~+C+QONMv"
    "1_v{WuMO^1+hn|8BAjoMAxmKla28|fBKUK$1?(%?i?1f^qlL~Jr<_NmC6bdJ&z>4CqgV%=BTM4n6Snk#EiZL$?9QQ8!=s8n1d##H1YEPLFkE"
    "=k6Trc%yTpTWxRG@<h?C7$?qEekDrXPh1!mBi{o2y(Bt4VHuh#B)rLTr2cg@Ep{#+X7FyL}l+~Z@Z}8A%9mC-sQFt!!(Ae5mT&%Uf{*by%g!"
    "2?KP73;ID2Y+-X-hyIbBAaA(LB!kt&dHw}mLIlE12LLBeyr3MhaP)oH4%ovtDd0_DzdMA7d?*N4O-NuAtNl&gb2dYBUz4E)0_VzIM3Y+jzW9"
    "9YLr`DgGat-|&lDGD}KHE0BiyhkY+fiQ@QiWAz^lMT~9qI|;OL;AdtearP2y%H{93h%<WdR6861OQktFJ`05Z1H}SC(?iN)SSK{y~Ewxf${Z"
    "8&4?Oke8DU0CBmmn+P$z8CMOu`j7T|;{^UCU|fx79WuqR^}Kbh*#ix#n1QaDcoqr;^l_QmAcn|hvCC=^Q_%>#ndP9$5N#vlP1ZMQHx(3tZga"
    "Xc*w9>swo)a$GOtC@W~M%}wL;@c=9~uHenGvj8;`e7GI2XuZ^t7xYumtqr_&=L5hv-Hq7Rcd_iH1Hy&D?BetTA-Li~THS>+Lc2+>2Xb75GGT"
    "@Y>}p^of`4~u5_+|-&?#YB*^;(@6O6YlLf<OleAt7QGO@@xdq_Tkx0qA}Q7p_i{wq#j=c{_p;7$MMlnU{4SJaGyFAxZ4(Rp#%Du91K%1%>A^"
    "l!!xqzo+rXgO0+7OgKJQLa~X2gY6O-1Z96yJzR0}6e9v@mRoAQM5j%)<*0L61NraXVKYi4OcR7)dhHRS4EQOZ-!$Rz#AmBH(U5dkQ_uJdM6{"
    "83GY24K{^xqAb$4S_WJ2%3@%buu3%{yvJdzyKK$UV{nI;c?CIMj7+D~*OH!>$j;Q-d}&r%><6x730bB|@n4oUOav_xw@~v3dbk-!ytldgZ~{"
    "G>NjUYY1Mlxr)DQ{zG&&wQ5*$nr_Zi&3Znw)_Ae$VJfYkI&@D(HJ9A7_#bib)jQNCG<K!gUe~w&u&yJAiI7UWH^V=i?+`=~xPyt?edrxJy8o"
    "Cfj5`RG^CIVNk}<?EK1D|(amSaThBV~;TxwFObZ;@GqA5C5`*Qnap>CyIx>#<x>wxu+y=wg!EIDO&GWpv;!n?U|&qmLumdAtWaPVRaQgf#AO"
    "C#g?54qePujNovNlz~RhMPt1WS?`b^(y2$3^+%2p}R}ae5iYhsD=x)n&^h6&1v69=FXi+K)xbbRCp+{r6yll7UDGc@(9SJ4NtG{cxcI<zqCh"
    "-fCYc2*6#3!8E(1{X5sQE^_}2ocoE%FGH3k75uw4O9bju0R$ESp9g9fI3#9sH)tcmhR0<k+XwC^ex{FqiFKW=1q{{41Zb41*e!e~H|LPAVx~"
    "^PvXY~^rFUjmI{gAPz2Ml+xwf-E%e9TI4h9^YSkMBP+zZ!I?ja1Uf6i4*67u;RW(VF>dtyR6b#Ry@b?l|EL5;&<U&6@(156vquysqKbAlmXR"
    "ZI|XJ?^L7QnRk`NI~KI}ANhSIR4Lj4C)cu=G(P^7M9s-}%=wG`w>z9{GT%0A60N2>)qo@YlY!f;7?(-y^S65-50a^t{8N!Wa$2Ck{d{xVC}w"
    "`t2x{^-3}1-?TDjjDUE{Q+dD{^C;GM3cL;d%>jaYe0b&vDyn>_q*Q;J-wt2^JB5+2K8YM$SUObJchIaAQ(sPgnYgxZt9@<irF>A(5w)`~N4r"
    "@k)hr^<w-1fbDxV_k1MeY(>Zwp;D~kaM+Xu8Ox0zIz{@o6!#b>_+2y3O}BAbbtPBL-{k(c1iwW6h0bP-CMm%8K?NlKXZ3+b1(V3(^l=fd-Ch"
    "{BwJ19&qp$UVj}kwcTnB_SfYza@>%0mmR;6c{|M6Y7ox;*#kjpc7?9iaogP))&%RO={nsxVcl-vIe1ARsmyPS!IFpfi!QI%z{!5Op19I@c1>"
    "NpkVA}+=_NFM_#s0%b?IG1E&A{K&?tOlKR}+PQ6-4wwGlzuMqO2<2rsjC%eZLE2{)5HDm--jlKU<aTzi3ls24LW`zQ5(6_E<kn?H5`7PAm0W"
    "ikybi<v8qq{$j!N{VB=Aob!D~Xc)SFbTs2)H}ap2<TB}K1<fm@ALqfxyusL4;r2H@_5QBHMQD>x^|!_SiHXK-{!e}(wc}R=e)V$L%2$Eo{z&"
    "$20AbLiX<R<T%^bfff9&aaJS7iyvxlYV?f(GldJH)"
)
W12_E0_NUMS = (
    "c-pO+S(4mH4n!|Rn#G1#?tig)?jWl&rLmd*XjNND$s{8XSlk_8m+Ou)#x+;8>#m1Can(9cndiFsRLZ*Aigh+$@4fb%SDmZ%9#@}daaWDr>vf"
    "MAt6XEYYqiSVBU-O~Sf#STY2&*48g;RJ+x&IcHrTVxaqZbBpDSzLELt$(tT>%-*NAbhIBd{M#AJg~uot^?@7AwqY}Z?@T5XN1md+{e*ipH))"
    ")SrYI<|AMM!gC@wQMcgPH!@-mw9oHRyb|BFuY&2t$FpMH3~b8t=lX9sAtcyWn9;n7{;cXWk!jzF^6*;KKE5O=Ui>f#S%J5^OaV+Ea3@VyH^y"
    "ObUzMdUDhk5<N^7OVONdKGWXb{U!%0nzX`>`P}!jqHJzlz^{j>k{64Eb7v9SRsSL$43dbFFT!UR}nTo+`>+AOX+0V1Bl<S}UjHLv^g;zWKD3"
    ">O#J32*UcR80s5{yiQO~?yLN7%@)PK-#B&7)VF%FIy%C&g)-M{Ct>i-_I37lN;#oznUH#2(nWif+75C#2jz;+m73?7KxHinVW6yRoq>A8SRI"
    "2hLi`Bpw;-3gV_L8P}@ii98j-S{Y`ZDrMvS*5_c+c}U9=oa#PGJ!NReAl22bPVmBx?HZ&UpH5Zix3j$SbqhRJlp#}@fI*FAgP1oSIwSpBcae"
    ">QIx9-pYbuxOXN;*lWq*mEE6TTz@1v`ji|$%&E4Q<}L++<gPq|j_V`_J2HAR9aT8)Dp7wOj*A#KMG51h&eIdpAmq)s`oIq1~kzK)8CNHy&=N"
    "!3-)#4&04maQSbr~pRAqh~3*^^{j716;i-RzgH-ZA_D`6-2sPnJ)aI<<E0OeT$#Jywa$o7*r29LxP41882gQR|*XQmOWfm(_^*%COz&a3}en"
    "AmqpWGd7R;N8chkUWXFkt*|w9Vlq`g^*!;JKx*liIrP^Rk1xVK@vrfw8_qo{<J|%tlqhKhn`T6p-=>Mw6)>UF%SwTGr4gpd@-yCxb^>ELX2#"
    "ak*2;-Hs6Iku4zolZlsUQp%Vx4Q9T7CK>AQNHKDW7wt5a7OwFi}O?rt^zDAuc^u74+54QK&B`ASFa*9U{+;&0o82lxH)PhHY|pH_&IDD5<94"
    "jx1Z%)x}<vxvWtt!xh-BI;@LraaUK#1^>XAGI}YS`E#w|JQ^zVI3G!)hz=d1<d*f?Km+C3917)N?DOU6kEo2#{FB+YsEP{LzSWDse1&AD42n"
    "F5sj7TA<T#(nCU9Rz67lkoR@!p>S{;6>u!K%*pyK&rf3QAV4MU#JOAYHcfHm|8^#lRP_!X0KUce1uVtG?tBcw+}(N!jmv;=Aj$>4IgPs6~yM"
    "Br15)};q-0Ythg6KH%FAnZ0(hv%50^?@Qc+6mqOwS7X~E&^-_11C{eQIrb}!r013)uzw7AbU2!fyA>YEP#Nr+!)-XRmhqtVw8`eX_fn6<Aex"
    "-@EFQ^Dt6?_PZk;cq2u(nbX393E#hd~ip9bKI>1ge&{kZr$nwL2hHZ<0t5zPz3r1g|hyid8*Z2d^FopuGFRCcrE1Y!Vd@=kxkt~z442Lz4_w"
    "J;;T`&q^BCK-rhi;kxh6-rOvsfjzpHtK#Xcq2N9kZ@c1n|aGoGP^G!&rBws!vHEw-C%r42j_sXB!qmYcALSw8#;b^hCnv6v`Cc_Iu_2lp71R"
    "r*OeQx-(jkeNH1d00`+ZmWY)yXc;Cj!B}CH0I)6MhPoIMhmeR$U5Ov9ZPTQr$IY@LouyP8+KB?-+cR88l2<z8z{8`cFjiW*QfKHc>Sb>mpnc"
    "CVQxSwM`3#UO1-^@L0M|$xi<Qpg@JB^F6*}*}tqxUKMKP}~fu_onUM$Xv%tvZrqhzE7$z*WnP_W=>mnJvB8Z@`lTS&0KbY%<?FMzd+X<brav"
    "LclqT{6E&;*y7o5fyV<Q{7Ah3D;FsCfhB-vye=HB_EVOReUBHN~Ee1VLmagf|J$TR~C;A*vE+@8HnSYykSt967<I@3dK8S)c^<cl7J+2*Acj"
    "+8=F``yyLnOjiUQ<0byJd%bnRR_$UsN6%VnlT~>qwBzV}+K4b=UyD3uT&|bn1!_8DuOEn4efH#wp9VsY$sgtdx8etdYoRokR3c#hsh5g|gE6"
    "!Qhrn`#EBEW7z-pxo@SN6n(Hib;1s+5mhGB5%tLPFW2u#lMj9NRbQql;v+r2P>00YMa>#ncjyPIV_?jf^Ci?%u3JtpE)Kf;#}E8PKJ6#Fue6"
    "n8adOK#P{T>;lcIK}j-7cEBB24yZ#3B4@3;tjB1XM1j;c@F9mam5K!Sy-Wf~0d`#(on>0VKPdUUp^C}KHU71f>WFQUPyz|`VNo@m-3o4P9Hs"
    "blt4`%bQ45lx>f4rr?cE)r_~gj5?hx4u?;eX4GL8lni?)oG2rX(dz}GVI;L{D@^9FKCQWlHJkYWWOmf=n{sH09Lbot2_Z$?XG=$%&f%f!!fA"
    "docV6yQkpD=2-1BsM+u+h>7SUv&jqN|e&V^B>|?P0ge2QM8Jm2n1*hYhK@MzVNpB)XR^w#Ps2gnhJWFo6W8?%mAL6Mi3D$7>0;#`Qa0kw-<V"
    "vo{|mE+vxIe2%OZJbIfcpP)M=dldG|4V$Yu&%iD)MUs_=cM6AB<S8;#I4a;@fssz|qQKxcN%Eox){rclkYJCd{=$nwGq$5P@{6?G^$_+kn6-"
    "kP4-XhgiJzsd@sy2;c0I$`&1j4su!#Jc^)WDCh<RHn^2m`^^eJBo5PSi<vi_gs(Yc<u(Rv>osHZ6Mnl${XS4%NJoOdzsZ4vl}*`POZ?9vUcs"
    "t?Vdv+LnYd++Hdzr9PTY*b(z_<q@!G7*&z+qDhHjno<J2H6<#){o(O^Lb^`s6E_UcH(GV<R}n?5Vi}amYC$p_mUU9{hDIAtWHTxmBtqH7Z_A"
    "@8L^Yt&uET$5TItT3-N+{1<tbu5M0PEpvO0?+vHo@iv>YM0+PUakMOz)X!3VU^iKroVTbPxUFX@q!2$iTji~QLtAx~WTaZ{+70+~?P@+ghdj"
    "rl{E2U#vA?-m7B@=3MywA-1O|K87U>!J2kvz46l-S1$J-b!H~(ul{6K>I;3j2s$oREhhWyeMv=lm<XX6W^oBnq{3clkSgNK?2ZUR%@nXROph"
    "YBII4<7V!ymP2zCu2Y;LDY2tJdAe-Y|sf}g*+&r1_3<NjrkCDf{zfX%QlBgh+kH&Ojmw2X8F16hOEBXMR^0@0md3a6+%JrR8v=jsj*`ppFX="
    "AlJs`|<)N$jRYT`c)8nQ%&i=++Q2;asUdES^!dU-h~)+j!tjfYVB9c>}1#6NF*NUt@aa=rL%b@hy1*SL;zt7A%o|hYa@zYRUi(5t{a-w0_48"
    "x4rw{W(SZ=vyABIf2kdUrL(u55T$LAn$c5eE@`pIwJ5%T-ujfBI7;%^>0mL_X`0SfH1xda{?w*|Y9Z@d|7p3$HOH4ZLo#;?W^^`uT_vQNCUZ"
    "wwSv3nIIYJ^vap*a#b9g`_jSQulrCzPUlUJXC8X&Y?g&J9m@RY&hy>2JOP?4(p>*|gCWR*gLccqWIge73NT8^L6ote2g4C?RXMoI|hZA3DzV"
    "2Pdc1l1KLTkOx2TRI{>I+}ULU-hh>nD0I6r25qD1D+Ca!f3#cPRi2Ib<feO8ewS+789ab5gf7DTAsqGSh44*#-F_S7x4$_qd_iOIK|>=8W26"
    "Besr}*wt9<je(qKd?Qj<jgS3a-soe^Y8!}#PWvP_eXRX9FHBN{<*XyrTdfK30yJ!LA+(!iQwYXOWzuZ<3y=s@)&qF)wGBrWsKWb3uhSg~Goe"
    "FdQrNrKOI1vHgPJ+UC0@U0{jW|CO$}h)tQLdW1)FX%xfEN*>!2|M&l-+V+6VfJ&Wlb&*=s?c#9m(yfikoGglSE&d_Tv1=W<8qi<9Tbi9NADJ"
    "k>dh0EQoi~UQJJIyyv_h=D%~otx()_<I%qP$cm6w1p7`&fjsc6=Q#>Nj;)4fkU#$U2Z=`AH*=7yNx$ZJN8LGk;~K%5B_}RRlP2g)v$wpJ#zn"
    "qe<FzygL*xlx(}dAad9dr))4GS>SoGyVQ5Se*T6j<JbLPvVgx^0%d9`PdlLq>?XJ4T7R8zZ#JK$$tHJ*blw}P<q&&s~6e)oDdYPqf3T{&g^d"
    "9S9Y9A-UB{xvN&U8>XauYQc4ORcSt8ejUt+bTdj@w|)se9b_vAq+KKBu7tqUFx<|{hcJ8-`dD=Fo#CGK$uko)&Hl%{My2*Rpv<ceTQCoLrnE"
    "<QJ^T%=^(k?Z`oC8hR|}gX~^(YLld>~9B>W`fi}EcS%1F{QvvLpEC_oZ*G@|yx)aTv{H`K5@Owi=Cq*tweicupq`?#JKa)aZ`ljYH=RKNjb{"
    "}-uJI6WZSCM|h_6+vl4`A5PtChZg-6HNAf{>zdZRj<X0=#o-@g(|_=bJ8uZnqeoBi|FjhW$mO(|#$aI8J2h7MY8V+@NS4_*Sc`WFJ1BXzh<+"
    "Ms_OTj8(E{{(cpmu^bwO?f$cnCQBQJ=q7M6oF_N?>D_6`%^4DqA+e{ro+G~$ox^bP`norfAlkj_Q^fd17wNRAH`K|xcXEI|#J^k=spnQ(?}^"
    "gdv<jKKlx`ZE>+P3#4}F9naI=_h?AZ_(alZ&n)7T+kk$^ytYTgxHO^s$@sNrQ6Uw(aY!1OR2Al<EZ2K!qBfU51Z{)S!8^G!3&@00KLV&aUAP"
    "Vgxb0w6TaJOwM{Znp-djGls}K}Q5af}aQ`VmipC5S9Dg0dmk{o4(e(t2BRl=4p0?1N`0-&c!-#0anlm@a}5nEYbVbv4ZNUVFB4PLK-N~`hto"
    "#d|!;s9`4eK2XUw+hgics=J61o6-%apKY#xqegK9?fM*k@H{%GsDR#U`LA|P>YpvEMbb?BBLGdVV(f8he4iAoAmC|IPYO7w1R*j+c(pw>5Jx"
    "gi*>3-v*&J;D^-chZRu)S*zAie4rtv3$SkZ+IkbB;V#uWFz_Po`eE=Ie>!|D9qiEw#qeen_esd1*S$WK;(=PjVZkXivM9DV;{X>%{RVJdk}o"
    "`G0@@1Nhdc8~"
)
RELATION_SHAPE = [(3, "c3", 8), (5, "b5", 5), (5, "c5", 9), (6, "c6", 11), (7, "b7", 15), (7, "c7", 10), (8, "b8", 35),
                  (8, "c8", 31), (9, "b9", 47), (9, "c9", 71), (10, "b10", 97), (10, "c10", 96), (11, "b11", 120),
                  (11, "c11", 196), (12, "b12", 216), (12, "c12", 243)]


def printed_relations(model):
    """The relations and Q4 exactly as W12-P06 prints them (lines 84 to 122)."""
    v = model["var"]
    A1, B1, C1, B2, C2 = v["a", 1], v["b", 1], v["c", 1], v["b", 2], v["c", 2]
    A3, C3, A4, B4, A5, B5, C5, A6, C6 = (v["a", 3], v["c", 3], v["a", 4], v["b", 4], v["a", 5], v["b", 5],
                                         v["c", 5], v["a", 6], v["c", 6])
    half = QQ(1, 2)
    R3 = 2 * A3 - (A1 ** 3 - 2 * A1 ** 2 * B1 + A1 * B1 * C1 + 2 * A1 * B2 - A1 * C2 - B2 * C1 + C3)
    R5B = B5 + (A1 * B4 - 2 * A4 * B1 - 3 * A5 - B2 * A3) * half
    R5C = C5 - (-A1 ** 2 * A3 + 2 * A1 * A4 + 2 * A1 * B1 * A3 - 2 * A1 * B4 + 2 * A5 - B1 * C1 * A3 + B4 * C1 + C2 * A3)
    R6C = C6 + (2 * A1 ** 2 * A4 - 2 * A1 ** 2 * B4 + 2 * A1 * A5 + 2 * A1 * B2 * A3 + A1 * B4 * C1 - 2 * A4 * C2
                - 3 * A5 * C1 - 4 * A6 - B2 * C1 * A3 - 2 * A3 ** 2) * half
    lead = -8 if not MUT.get("q4_coefficient") else -7
    Q4 = (A1 ** 4 + lead * A1 ** 2 * B1 * C1 + 8 * A1 ** 2 * B2 + 8 * A1 ** 2 * C2 + 8 * A1 * B1 ** 2 * C1 - 16 * A1 * B1 * B2
          - 8 * A1 * B1 * C2 + 8 * A1 * B2 * C1 - 8 * A1 * C3 - 56 * A1 * A3 - 8 * B1 * B2 * C1 + 8 * B1 * C3
          + 80 * B1 * A3 + 16 * B2 ** 2 + 144 * A4 - 96 * B4)
    return R3, R5B, R5C, R6C, Q4


def stage_p06_identities():
    model = p06_model()
    rel = {name: g for _, name, g in model["relations"]}
    require([(d, name, len(g)) for d, name, g in model["relations"]] == RELATION_SHAPE, "shape of the relations through weight 12")
    R3, R5B, R5C, R6C, Q4 = printed_relations(model)
    require(R3 + rel["c3"] == 0, "printed relation of order three")
    require(R5B == rel["b5"] and R5C == rel["c5"] and R6C == rel["c6"], "printed relations of orders five and six")
    al240 = 240 * model["jets"]["al"]
    be6048 = 6048 * model["jets"]["be"]
    out = {"relations": len(model["relations"])}
    # weight 4: 240 alpha + 8 (b1 - a1) (c3 relation) is the printed Q4
    m4, names4 = multiples(model, 4)
    q4 = l1_identity(al240, m4, W4_NUMS, 1)
    require(q4 == {m: to_fr(c) for m, c in Q4.items()}, "240 alpha = Q4 does not hold with the printed Q4")
    require(l1_norm(q4) == 481 and len(q4) == 16, "norm and length of Q4")
    out["q4"] = {"norm": 481, "monomials": 16, "raw_norm_of_240_alpha": fs(l1_norm({m: to_fr(c) for m, c in al240.items()})),
                 **dual_certificate(al240, m4, q4, W4_SEEDS)}
    # weight 6: the unprinted Q6
    m6, names6 = multiples(model, 6)
    require(len(m6) == 25, "25 multiples at weight six")
    nums = list(W6_RESPONSE_NUMS)
    if MUT.get("w6_multiplier"):
        nums[20] += 1
    q6 = l1_identity(be6048, m6, nums, 1)
    require(l1_norm(q6) == 14385, f"norm of the reconstructed Q6 is {fs(l1_norm(q6))}")
    require(len(q6) == 54 and all(c.denominator == 1 for c in q6.values()), "Q6 has 54 integer monomials")
    index = {name: j for j, name in enumerate(names6)}
    weight1 = {kind: tuple(1 if i == model["index"][kind] else 0 for i in range(len(model["gens"]))) for kind in (("a", 1), ("b", 1), ("c", 1))}
    got = {(rname, kind[0]): nums[index[rname, weight1[kind]]] for rname in ("b5", "c5") for kind in weight1}
    # W12-P06 prints -288 A1 R5B + (108 A1 - 104 B1) R5C; its relations are 4 and 2 times the ones here.
    require(got == {("b5", "a"): 4 * -288, ("b5", "b"): 0, ("b5", "c"): 0, ("c5", "a"): 2 * 108, ("c5", "b"): 2 * -104, ("c5", "c"): 0},
            f"multipliers of the two relations of order five: {got}")
    require(nums[24] == 0, "the relation of order six is not used")
    inner = l1_identity(be6048, m6, W6_NUMS, 2)
    require(l1_norm(inner) == 14385 and len(inner) == 56, "interior point of the optimal segment")
    out["q6"] = {"norm": 14385, "monomials": 54, "interior_monomials": 56,
                 "raw_norm_of_6048_beta": fs(l1_norm({m: to_fr(c) for m, c in be6048.items()})),
                 **dual_certificate(be6048, m6, inner, W6_SEEDS)}
    return out


# --------------------------------------------------------------------------
# W12-P06: new ceilings, the E0 certificate, the order-four point
# --------------------------------------------------------------------------
def count_weighted(weights, total):
    ways = [1] + [0] * total
    for w in weights:
        for t in range(w, total + 1):
            ways[t] += ways[t - w]
    return ways[total]


def gauss_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def evaluate(poly, point):
    """Value of a ring element at {generator index: (re, im)} with Fraction parts."""
    re = im = Fr(0)
    for monom, coeff in poly.items():
        z = (to_fr(coeff), Fr(0))
        for i, e in enumerate(monom):
            for _ in range(e):
                z = gauss_mul(z, point[i])
        re, im = re + z[0], im + z[1]
    return (re, im)


ORDER4_POINT = {("a", 1): (-4257, 9048), ("b", 1): (1955, -9806), ("c", 1): (-8647, 5021), ("b", 2): (7175, -6965),
                ("c", 2): (800, -9967), ("c", 3): (-6456, -7636), ("b", 4): (8430, 5378)}   # over 10^4


def order_four_point(model):
    """An exact point of the order-four relaxation with |240 alpha| = 2016/5, that is |mu|^4 = 21/5 on E0."""
    idx = model["index"]
    point = {idx[kind]: (Fr(x, 10 ** 4), Fr(y, 10 ** 4)) for kind, (x, y) in ORDER4_POINT.items()}
    zero = (Fr(0), Fr(0))
    rel3 = next(g for _, name, g in model["relations"] if name == "c3")
    al240 = 240 * model["jets"]["al"]
    a3_monomial = tuple(1 if i == idx["a", 3] else 0 for i in range(len(model["gens"])))
    a4_monomial = tuple(1 if i == idx["a", 4] else 0 for i in range(len(model["gens"])))
    require(to_fr(rel3[a3_monomial]) == -2 and to_fr(al240[a4_monomial]) == 144, "a3 and a4 enter linearly")
    point[idx["a", 3]] = point[idx["a", 4]] = zero
    v = evaluate(rel3, point)
    point[idx["a", 3]] = (v[0] / 2, v[1] / 2)
    t = Fr(-343, 100)
    omega = ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
    target = (Fr(2016, 5) * omega[0], Fr(2016, 5) * omega[1])
    k = evaluate(al240, point)
    point[idx["a", 4]] = ((target[0] - k[0]) / 144, (target[1] - k[1]) / 144)
    require(evaluate(rel3, point) == zero, "the point violates the relation of order three")
    require(evaluate(al240, point) == target and target[0] ** 2 + target[1] ** 2 == Fr(2016, 5) ** 2, "value of 240 alpha at the point")
    sizes = {f"{k}{d}": point[idx[k, d]][0] ** 2 + point[idx[k, d]][1] ** 2
             for k, d in (("a", 1), ("b", 1), ("c", 1), ("b", 2), ("c", 2), ("a", 3), ("c", 3), ("a", 4), ("b", 4))}
    require(all(s <= 1 for s in sizes.values()), f"a coefficient leaves the unit disc: {sizes}")
    mu4 = Fr(5, 2) * Fr(2016, 5) / 240
    require(mu4 == Fr(21, 5) and mu4 > Fr(81, 20), "radius of the order-four point")
    return {"mu4": fs(mu4), "largest_squared_modulus": float(max(sizes.values())),
            "a3_squared_modulus": float(sizes["a3"]), "a4_squared_modulus": float(sizes["a4"])}


def root_bracket(norm, power, digits):
    """The smallest k / 10^digits whose `power`-th power exceeds `norm`."""
    scale = 10 ** digits
    lo, hi = 0, 10 ** (digits + 6)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Fr(mid, scale) ** power > norm:
            hi = mid
        else:
            lo = mid
    return Fr(hi, scale)


def stage_p06_ceiling():
    model = p06_model()
    al240 = 240 * model["jets"]["al"]
    out = {}
    # weight 8: the least l1 norm of (240 alpha)^2 modulo the relations
    m8, _ = multiples(model, 8)
    require(len(m8) == 127, "127 multiples at weight eight")
    q8 = l1_identity(al240 ** 2, m8, unpack(W8_NUMS), 12)
    require(l1_norm(q8) == Fr(620515, 3) and len(q8) == 163, f"weight-eight identity: norm {fs(l1_norm(q8))}, {len(q8)} monomials")
    bound8 = root_bracket(Fr(620515, 3), 2, 4)
    require(bound8 == Fr(4547949, 10 ** 4) and bound8 < 455, "square root of 620515/3")
    out["weight8"] = {"norm": "620515/3", "monomials": 163, "ceiling_below": fs(bound8),
                      **dual_certificate(al240 ** 2, m8, q8, unpack(W8_SEEDS))}
    # weight 12, every curve: an identity with integer multipliers
    cube = al240 ** 3
    m12, _ = multiples(model, 12)
    require(len(m12) == 1753, "1,753 multiples at weight twelve")
    q12 = l1_identity(cube, m12, unpack(W12_UNIVERSAL_NUMS), 1)
    norm12 = l1_norm(q12)
    require(norm12 == Fr(5382859455, 64) and len(q12) == 2169, f"weight-twelve identity: norm {fs(norm12)}, {len(q12)} monomials")
    target = 439 if not MUT.get("ceiling_target") else 438
    require(norm12 < target ** 3, f"the universal identity does not prove the ceiling {target}")
    bound12 = root_bracket(norm12, 3, 4)
    require(bound12 == Fr(4381382, 10 ** 4), "cube root of the weight-twelve norm")
    out["weight12"] = {"norm": fs(norm12), "monomials": len(q12), "ceiling_below": fs(bound12),
                       "ladder": ["529", "495", "481", fs(bound8), fs(bound12)]}
    # weight 12 on E0 (beta = 0, alpha = (2/5) mu^4): (96 mu^4)^3 = (240 alpha)^3 <= norm
    m12e, _ = multiples(model, 12, e0=True)
    require(len(m12e) == 1896, "1,896 multiples at weight twelve on E0")
    qe = l1_identity(cube, m12e, unpack(W12_E0_NUMS), 1)
    norme = l1_norm(qe)
    require(norme == Fr(609433122959, 12096) and len(qe) == 2277, f"E0 identity: norm {fs(norme)}, {len(qe)} monomials")
    radius = Fr(77, 20) if not MUT.get("e0_target") else Fr(96, 25)
    require(norme < (96 * radius) ** 3, f"the E0 identity does not prove the radius {fs(radius)}")
    alpha_cubed = norme / 240 ** 3
    # W12-P06: float optimum 3.644529319708833, certified 3.644788, both below 73/20 < (77/50)^3
    require(Fr(3644529319708833, 10 ** 15) < alpha_cubed < Fr(3644788, 10 ** 6) < Fr(73, 20) < Fr(77, 50) ** 3,
            "comparison with the constants of W12-P06")
    radius_bound = root_bracket(norme, 3, 4) / 96
    require(root_bracket(norme, 3, 4) == Fr(3693415, 10 ** 4), "cube root of the E0 norm")
    out["e0"] = {"norm": fs(norme), "monomials": len(qe), "alpha_cubed_at_most": float(alpha_cubed),
                 "radius_below": float(radius_bound), "old_radius": "165/32"}
    # the 33 bounded variables of the order-12 relaxation and its two monomial counts
    bounded = model["weights"]
    jets_e0 = list(range(1, 13)) + [1, 1, 2, 4]        # u_1 .. u_12, p, q, r, alpha
    counts = {"bounded_variables": len(bounded), "bounded_monomials": count_weighted(bounded, 12),
              "jet_monomials_e0": count_weighted(jets_e0, 12), "jet_monomials_all": count_weighted(jets_e0 + [6], 12)}
    require(counts == {"bounded_variables": 33, "bounded_monomials": 3675, "jet_monomials_e0": 1940, "jet_monomials_all": 2058},
            f"monomial counts {counts}")
    out["counts"] = counts
    out["order_four"] = order_four_point(model)
    return out


# --------------------------------------------------------------------------
# W12-P06: the infinite disc at mu^4 = 6751/2500
# --------------------------------------------------------------------------
P_PAIRS = [(-2061, 10072), (-10113, -11115), (8937, -1270), (-3924, -263), (-3736, 609), (4084, 4263), (15227, -5206),
           (785, 3917), (417, -2407), (-966, 1476), (-3343, -1063), (980, 679), (-3465, 1156), (1343, -1386), (2429, 703)]
LAMBDA, Q_CORR, RHO = (103024, -5651), (-86336, -64403), (-78204, 75669)   # all over 10^5


def disc_coefficients(digits=90, top=354):
    """Laurent coefficients of the three witnesses in ball arithmetic.

    A ball (x, y, r) stands for all complex z with |z - (x + i y)/S| <= r/S, S = 10^digits.
    With h = s/P, X = mu^2 wp(mu h), Y = -mu^3 wp'(mu h)/2 and alpha = (2/5) mu^4 = 1.08016:
        a_n = [s^n] s^2 X,  b_n = [s^n] s^3 Y,  a2_n = [s^n] s^4 X^2.
    For n <= 7 the expansion gives a_n = [P^2]_n + alpha [P^-2]_(n-4) and
    b_n = [P^3]_n - alpha [P^-1]_(n-4).  For n >= 7 the equations X' = -2 Y h' and
    Y' = -(3 X^2 - 5 alpha) h' give, with w = h',
        (n - 2) a_n + 2 b_n = -2 sum_{k<n} b_k w_(n-k),
        6 a_n + (n - 3) b_n = -3 sum_{0<i<n} a_i a_(n-i) - 3 sum_{k<n} a2_k w_(n-k) + 5 alpha w_(n-4),
    of determinant (n - 6)(n + 1).
    """
    S = 10 ** digits
    unit = S // 10 ** 5
    p = [(S, 0, 0)] + [(a * unit, b * unit, 0) for a, b in P_PAIRS]
    lam = ((LAMBDA[0] + (3000 if MUT.get("lower_lambda") else 0)) * unit, LAMBDA[1] * unit)
    q, rho = (Q_CORR[0] * unit, Q_CORR[1] * unit), (RHO[0] * unit, RHO[1] * unit)
    alpha = (108016 * unit, 0)

    def conv(xs, ys, pairs):
        """Sum of products xs[i] * ys[j]: exact products of the centres, one rounding at the end."""
        re = im = rad = 0
        for i, j in pairs:
            x0, y0, r0 = xs[i]
            x1, y1, r1 = ys[j]
            re += x0 * x1 - y0 * y1
            im += x0 * y1 + y0 * x1
            if r0 or r1:
                rad += (abs(x0) + abs(y0)) * r1 + (abs(x1) + abs(y1)) * r0 + r0 * r1
        return (re // S, im // S, -(-rad // S) + 2)

    def scale(k, z):
        return (k * z[0], k * z[1], abs(k) * z[2])

    def add(*zs):
        return (sum(z[0] for z in zs), sum(z[1] for z in zs), sum(z[2] for z in zs))

    def cmul(c, z):
        cx, cy = c
        x, y, r = z
        return ((cx * x - cy * y) // S, (cx * y + cy * x) // S, -(-(abs(cx) + abs(cy)) * r // S) + 2)

    def div(z, k):
        return (z[0] // k, z[1] // k, -(-z[2] // k) + 2)

    def overlap(u, v):
        return abs(u[0] - v[0]) <= u[2] + v[2] + 2 and abs(u[1] - v[1]) <= u[2] + v[2] + 2

    g = [(S, 0, 0)]                                     # 1/P
    for n in range(1, top):
        z = conv(p, g, [(k, n - k) for k in range(1, min(n, 15) + 1)])
        g.append((-z[0], -z[1], z[2]))
    w = [scale(n + 1, g[n]) for n in range(top)]        # h' = (s/P)'
    pp = p + [(0, 0, 0)] * 8
    P2 = [conv(pp, pp, [(i, n - i) for i in range(n + 1)]) for n in range(8)]
    P3 = [conv(P2, pp, [(i, n - i) for i in range(n + 1)]) for n in range(8)]
    G2 = [conv(g, g, [(i, n - i) for i in range(n + 1)]) for n in range(4)]
    a, b, a2 = [None] * top, [None] * top, [None] * top
    for n in range(8):
        a[n] = add(P2[n], cmul(alpha, G2[n - 4])) if n >= 4 else P2[n]
        b[n] = add(P3[n], scale(-1, cmul(alpha, g[n - 4]))) if n >= 4 else P3[n]
    direct7 = (a[7], b[7])
    for n in range(7):
        a2[n] = conv(a, a, [(i, n - i) for i in range(n + 1)])
    for n in range(7, top):
        r1 = scale(-2, conv(b, w, [(k, n - k) for k in range(n)]))
        inner = conv(a, a, [(i, n - i) for i in range(1, n)])
        r2 = add(scale(-3, inner), scale(-3, conv(a2, w, [(k, n - k) for k in range(n)])), scale(5, cmul(alpha, w[n - 4])))
        det = (n - 6) * (n + 1)
        a[n] = div(add(scale(n - 3, r1), scale(-2, r2)), det)
        b[n] = div(add(scale(n - 2, r2), scale(-6, r1)), det)
        a2[n] = add(scale(2, a[n]), inner)
        if n == 7:
            require(overlap(a[7], direct7[0]) and overlap(b[7], direct7[1]), "recurrence and expansion disagree at n = 7")
    # the curve itself, as a redundant control on every coefficient: (s^3 Y)^2 = (s^2 X)^3 - 5 alpha s^4 (s^2 X)
    for n in (8, 40, 120, top - 1):
        lhs = conv(b, b, [(i, n - i) for i in range(n + 1)])
        rhs = add(conv(a2, a, [(i, n - i) for i in range(n + 1)]), scale(-5, cmul(alpha, a[n - 4])))
        require(overlap(lhs, rhs), f"the coefficients leave the curve at s^{n}")

    def squared_modulus_bounds(z):
        x, y, r = z
        centre = x * x + y * y
        return Fr(centre + 2 * (abs(x) + abs(y)) * r + r * r, S * S), Fr(max(centre - 2 * (abs(x) + abs(y)) * r, 0), S * S)

    tests = []
    for d in range(1, 352):
        if d != 2:
            tests.append(("F2", d - 2, a[d]))
    for d in range(1, 353):
        if d != 3:
            tests.append(("F3", d - 3, add(b[d], cmul(lam, a[d - 1]))))
    for d in range(1, 354):
        if d != 4:
            tests.append(("F4", d - 4, add(a2[d], cmul(q, b[d - 1]), cmul(rho, a[d - 2]))))
    constants = {"F2": a[2], "F3": add(b[3], cmul(lam, a[2])), "F4": add(a2[4], cmul(q, b[3]), cmul(rho, a[2]))}
    return tests, constants, squared_modulus_bounds, max(z[2] for _, _, z in tests), S


def gauss_poly_mul(f, g):
    out = [(0, 0)] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x != (0, 0):
            for j, y in enumerate(g):
                z = gauss_mul(x, y)
                o = out[i + j]
                out[i + j] = (o[0] + z[0], o[1] + z[1])
    return out


def circle_polynomial(radius, bound):
    """A real polynomial T(y) of degree 30, a positive multiple of (1 + y^2)^15 (|P(R z)|^2 - bound^2)
    at z = (1 + i y)/(1 - i y).  Its leading coefficient is the same multiple of the value at z = -1."""
    (rn, rd), (bn, bd) = radius, bound
    c = [(10 ** 5 * rd ** 15, 0)] + [(a * rn ** k * rd ** (15 - k), b * rn ** k * rd ** (15 - k)) for k, (a, b) in enumerate(P_PAIRS, 1)]
    w = {}
    for j, cj in enumerate(c):
        for k, ck in enumerate(c):
            z = gauss_mul(cj, (ck[0], -ck[1]))
            o = w.get(j - k, (0, 0))
            w[j - k] = (o[0] + z[0], o[1] + z[1])
    shift = bn * bn * 10 ** 10 * rd ** 30
    require(shift % (bd * bd) == 0, "bound scaling")
    w[0] = (w[0][0] - shift // (bd * bd), w[0][1])
    require(all(w[-n] == (w[n][0], -w[n][1]) for n in range(16)), "Hermitian symmetry")
    plus, minus = [[(1, 0)]], [[(1, 0)]]
    for _ in range(30):
        plus.append(gauss_poly_mul(plus[-1], [(1, 0), (0, 1)]))
        minus.append(gauss_poly_mul(minus[-1], [(1, 0), (0, -1)]))
    T = [(0, 0)] * 31
    for n in range(-15, 16):
        for e, z in enumerate(gauss_poly_mul(plus[15 + n], minus[15 - n])):
            v = gauss_mul(w[n], z)
            T[e] = (T[e][0] + v[0], T[e][1] + v[1])
    require(all(z[1] == 0 for z in T), "the circle polynomial is not real")
    return [z[0] for z in T]


def negative_remainder(A, B):
    """A positive multiple of -(A mod B) for integer polynomials given low to high."""
    A, db, lb, sign = list(A), len(B) - 1, B[-1], 1
    while len(A) - 1 >= db:
        k, la = len(A) - 1 - db, A[-1]
        A = [lb * x for x in A]
        if lb < 0:
            sign = -sign
        for i, y in enumerate(B):
            A[i + k] -= la * y
        while A and A[-1] == 0:
            A.pop()
        if not A:
            return []
    content = 0
    for x in A:
        content = gcd(content, x)
    return [-sign * x // content for x in A]


def sturm_real_roots(T):
    """Number of distinct real roots, from the sign variations of the Sturm chain at -oo and +oo."""
    T = list(T)
    while T and T[-1] == 0:
        T.pop()
    chain = [T, [k * T[k] for k in range(1, len(T))]]
    while len(chain[-1]) > 1:
        rem = negative_remainder(chain[-2], chain[-1])
        if not rem:
            break
        chain.append(rem)

    def variations(signs):
        return sum(1 for x, y in zip(signs, signs[1:]) if x != y)

    at_plus = [1 if f[-1] > 0 else -1 for f in chain]
    at_minus = [(1 if f[-1] > 0 else -1) * (-1) ** (len(f) - 1) for f in chain]
    return variations(at_minus) - variations(at_plus), len(chain)


def stage_p06_lower():
    out = {}
    # 1. the 1,053 inequalities through exponent 349
    tests, constants, bounds, max_radius, S = disc_coefficients()
    require(len(tests) == 1053 and Counter(t[0] for t in tests) == {"F2": 350, "F3": 351, "F4": 352}, "number of inequalities")
    worst = max((bounds(z)[0], name, e) for name, e, z in tests)
    require(worst[0] < Fr(999, 1000), f"a squared modulus reaches {float(worst[0])} at {worst[1]}, exponent {worst[2]}")
    require(worst[1:] == ("F4", 19) and abs(worst[0] - Fr(998343562448508, 10 ** 15)) < Fr(1, 10 ** 14), "largest squared modulus")
    per_family = {name: float(max(bounds(z)[0] for n, _, z in tests if n == name)) for name in ("F2", "F3", "F4")}
    free = {name: float(bounds(z)[1]) for name, z in constants.items()}
    require(bounds(constants["F4"])[1] > 1, "the constant term of F4 before its free constant")
    out["inequalities"] = {"count": 1053, "largest_squared_modulus": float(worst[0]), "at": [worst[1], worst[2]],
                           "per_family": per_family, "largest_ball_radius": float(Fr(max_radius, S)),
                           "squared_constants_before_the_free_constants": free}
    # 2. P has no zero in |s| <= 51/50 and |P| > 17/25 on the circle
    radius = (51, 50)
    R = Fr(*radius)
    abs_p = [sqrt_up(a * a + b * b) / 10 ** 5 for a, b in P_PAIRS]
    sigma = sum(x * R ** k for k, x in enumerate(abs_p, 1))
    require(sigma < Fr(955697, 10 ** 6) < 1, "coefficient sum of P - 1 on the circle")
    low = (17, 25) if not MUT.get("sturm_bound") else (69, 100)
    T = circle_polynomial(radius, low)
    roots, length = sturm_real_roots(T)
    require(len(T) == 31 and T[-1] > 0 and T[0] > 0 and length == 31, "shape of the circle polynomial and its chain")
    require(roots == 0, f"|P| = {low[0]}/{low[1]} has {roots} solutions on the circle")
    sharp = [sturm_real_roots(circle_polynomial(radius, b))[0] for b in ((6808, 10 ** 4), (6809, 10 ** 4))]
    require(sharp == [0, 2], "the minimum of |P| on the circle lies between 0.6808 and 0.6809")
    require(R / Fr(17, 25) == Fr(3, 2), "|h| <= 3/2 on the closed disc")
    out["circle"] = {"coefficient_sum_below": float(sigma), "sturm_chain_length": length, "real_roots": roots,
                     "minimum_of_abs_P_between": ["0.6808", "0.6809"]}
    # 3. the envelope A_n <= (45/4)(n + 1)/23^n for the coefficients of z^2 wp(z) on E0 in mu^4
    e = wp_coefficients(Fr(2, 5), Fr(0), 30, Fr(0), Fr)       # e[2n] = A_n
    ratios = [e[2 * n] / (Fr(45, 4) * (n + 1) / Fr(23) ** n) for n in range(1, 16)]
    require(all(x <= 1 for x in ratios) and all(e[k] == 0 for k in range(3, 31, 2)), "envelope for n <= 15")
    # induction for n >= 16: (45/8)(n - 1)(n + 6) <= (4n + 1)(2n - 3), that is 19 n^2 - 305 n + 246 >= 0
    require(all(8 * (4 * n + 1) * (2 * n - 3) - 45 * (n - 1) * (n + 6) == 19 * n * n - 305 * n + 246 for n in range(40)), "induction step, algebra")
    require(19 * 16 * 16 - 305 * 16 + 246 >= 0 and 2 * 19 * 16 - 305 > 0, "induction step for n >= 16")
    require(all(sum((m + 1) * (n - m + 1) for m in range(1, n)) * 6 == (n - 1) * (n + 1) * (n + 6) for n in range(2, 40)), "convolution of the envelope")
    out["envelope"] = {"largest_ratio": float(max(ratios)), "at_n": ratios.index(max(ratios)) + 1}
    # 4. bounds on |s| = 51/50 and the Cauchy tail
    tau = Fr(6751, 2500) * Fr(3, 2) ** 4 / 23
    require(tau == Fr(546831, 920000) and tau < 1, "tau")
    inverse_h = (1 + Fr(955697, 10 ** 6)) / R                     # 1/|h| = |P|/R
    s1 = 1 / (1 - tau) ** 2 - 1                                     # sum (n + 1) tau^n
    s2 = 2 * tau * (1 + tau) / (1 - tau) ** 3 + tau / (1 - tau) ** 2 - tau / (1 - tau)   # sum (2n - 1)(n + 1) tau^n
    partial = lambda f: sum(f(n) * tau ** n for n in range(1, 80))
    require(0 < s1 - partial(lambda n: n + 1) < Fr(1, 10 ** 9) and 0 < s2 - partial(lambda n: (2 * n - 1) * (n + 1)) < Fr(1, 10 ** 9),
            "closed forms of the two series")
    bx = inverse_h ** 2 + Fr(45, 4) * Fr(2, 3) ** 2 * s1           # |X| <= |h|^-2 + sum A_n mu^(4n) |h|^(4n-2)
    by = inverse_h ** 3 + Fr(45, 4) * Fr(2, 3) ** 3 * s2           # |Y| <= |h|^-3 + sum (2n-1) A_n mu^(4n) |h|^(4n-3)
    size = lambda z: sqrt_up(z[0] ** 2 + z[1] ** 2) / 10 ** 5
    b3 = by + size(LAMBDA) * bx
    b4 = bx ** 2 + size(Q_CORR) * by + size(RHO) * bx
    require(bx < 30 and b3 < 141 and b4 < 1020, "boundary bounds 30, 141, 1020")
    rn, rd = radius if not MUT.get("tail_radius") else (101, 100)
    require(rn ** 350 > 1020 * rd ** 350, "Cauchy bound for the exponents from 350 on")
    out["tail"] = {"tau": fs(tau), "bounds": [float(bx), float(b3), float(b4)], "radius_to_the_350": float(Fr(51, 50) ** 350)}
    return out


# --------------------------------------------------------------------------
# W12-P06: the four-curve table
# --------------------------------------------------------------------------
def short_invariants(a4, a6):
    """c4, c6, discriminant and j of y^2 = x^3 + a4 x + a6."""
    c4, c6 = -48 * Fr(a4), -864 * Fr(a6)
    disc = -16 * (4 * Fr(a4) ** 3 + 27 * Fr(a6) ** 2)
    require(c4 ** 3 - c6 ** 2 == 1728 * disc, "c4^3 - c6^2 = 1728 disc")
    return c4, c6, disc, (c4 ** 3 / disc if disc else None)


def unit_disc_radius(alpha0, beta0, theta0):
    """With u = 1 and p = q = r = 0 the witnesses are X, Y, X^2.  If 3 theta0^2 >= |alpha0| and
    3 theta0^3 >= |beta0| then |ct_k| <= 3 theta^k for theta = theta0 |mu|^2 (induction on the
    recursion: 27/(2k+1) <= 3 for k >= 4), and all three witnesses are bounded by 1 once
    theta <= 1/2.  Returns the certified |mu|^4 = 1/(4 theta0^2)."""
    theta0 = Fr(theta0)
    require(3 * theta0 ** 2 >= abs(alpha0) and 3 * theta0 ** 3 >= abs(beta0), "theta0 too small")
    theta = Fr(1, 2)
    require(all(27 <= 3 * (2 * k + 1) for k in range(4, 60)), "induction for the coefficients")
    # X: 3 theta^k;  Y: 3 (k - 1) theta^k;  X^2: 6 theta^3 at n = 3 and (9n - 21) theta^n for n >= 4
    require(all(3 * (k - 1) * theta ** k <= 1 for k in range(2, 60)) and all(Fr(k, k - 1) * theta <= 1 for k in range(2, 60)), "Y")
    require(6 * theta ** 3 <= 1 and all((9 * n - 21) * theta ** n <= 1 for n in range(4, 60))
            and all(Fr(9 * n - 12, 9 * n - 21) * theta <= 1 for n in range(4, 60)), "X^2")
    return 1 / (4 * theta0 ** 2)


def stage_p06_table():
    out = {}
    ceiling4, ceiling6 = 481, 14385
    new4 = Fr(4381382, 10 ** 4)                                     # from stage p06_ceiling
    # E0
    c4, c6, disc, j = short_invariants(-2, 0)
    require((c4, c6, disc, j) == (96, 0, 512, 1728), "E0")
    lo, hi = Fr(6751, 2500), Fr(77, 20)
    require(Fr(8, 3) < lo < hi < Fr(81, 20) < Fr(165, 32) and 96 * Fr(165, 32) == 495, "E0 chain of bounds")
    require((lo * c4, hi * c4) == (Fr(162024, 625), Fr(1848, 5)), "E0 products with c4")
    require((lo ** 3 * disc, hi ** 3 * disc) == (Fr(2461468662008, 244140625), Fr(3652264, 125)), "E0 products with the discriminant")
    out["E0"] = {"interval": [fs(lo), fs(hi)], "unit_disc": fs(unit_disc_radius(Fr(2, 5), 0, Fr(37, 100)))}
    # j = 0
    c4, c6, disc, j = short_invariants(0, -1)
    require((c4, c6, disc, j) == (0, 864, -432, 0), "j = 0")
    require(Fr(ceiling6, c6) == Fr(4795, 288), "weight-six bound at j = 0")
    low = Fr(1, 81)
    require(Fr(1, 9) ** 2 == low and Fr(1, 9) ** 3 * c6 == Fr(32, 27) and low ** 3 * abs(disc) == Fr(16, 19683), "j = 0 lower products")
    better = unit_disc_radius(0, Fr(1, 7), Fr(37, 100))
    require(low < better and better ** 3 < Fr(4795, 288) ** 2, "j = 0 endpoints are ordered")
    out["j0"] = {"interval": ["1/81", "(4795/288)^(2/3)"], "upper_float": float(Fr(4795, 288)) ** (2 / 3), "unit_disc": fs(better)}
    # j = -32768
    k = Fr(-32768, -32768 - 1728)
    A, B = -3 * k, -2 * k
    c4, c6, disc, j = short_invariants(A, B)
    require(k == Fr(512, 539) and (A, B) == (Fr(-1536, 539), Fr(-1024, 539)) and j == -32768, "j = -32768 model")
    require(1728 * 4 * A ** 3 / (4 * A ** 3 + 27 * B ** 2) == -32768, "the control formula of the prompt")
    require(Fr(ceiling4) / c4 == Fr(259259, 73728), "j = -32768 upper endpoint")
    low = Fr(1, 625)
    require((low * c4, Fr(1, 25) ** 3 * c6, low ** 3 * abs(disc)) ==
            (Fr(73728, 336875), Fr(884736, 8421875), Fr(12230590464, 38230180419921875)), "j = -32768 lower products")
    better = unit_disc_radius(A / -5, B / -7, Fr(9, 20))
    require(low < better < new4 / c4 < Fr(259259, 73728), "j = -32768 endpoints are ordered")
    out["j-32768"] = {"interval": ["1/625", "259259/73728"], "unit_disc": fs(better), "new_upper": float(new4 / c4)}
    # 11a1: y^2 + y = x^3 - x^2 - 10x - 20, X = x - 1/3, Y = y + 1/2
    x, y = sp.symbols("x y")
    X, Y = x - sp.Rational(1, 3), y + sp.Rational(1, 2)
    require(sp.expand((Y ** 2 - (X ** 3 - sp.Rational(31, 3) * X - sp.Rational(2501, 108))) - (y ** 2 + y - (x ** 3 - x ** 2 - 10 * x - 20))) == 0,
            "short model of 11a1")
    c4, c6, disc, j = short_invariants(Fr(-31, 3), Fr(-2501, 108))
    require((c4, c6, disc) == (496, 20008, -11 ** 5), "11a1 invariants")
    low = Fr(1, 1296)
    require((low * c4, Fr(1, 36) ** 3 * c6, low ** 3 * abs(disc)) == (Fr(31, 81), Fr(2501, 5832), Fr(161051, 2176782336)), "11a1 lower products")
    better = unit_disc_radius(Fr(31, 15), Fr(2501, 756), Fr(26, 25))
    require(low < better < new4 / c4 < Fr(481, 496), "11a1 endpoints are ordered")
    out["11a1"] = {"interval": ["1/1296", "481/496"], "unit_disc": fs(better), "new_upper": float(new4 / c4)}
    require(Fr(ceiling4 ** 3 + ceiling6 ** 2, 1728) == Fr(159106433, 864), "discriminant bound")
    out["discriminant_bound"] = "159106433/864"
    return out


# --------------------------------------------------------------------------
# W12-P12: the lattice of the 147 lines
# --------------------------------------------------------------------------
PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
PERMUTATIONS4 = []
for _perm in permutations(range(4)):
    _sign = 1
    for _i in range(4):
        for _j in range(_i + 1, 4):
            if _perm[_i] > _perm[_j]:
                _sign = -_sign
    PERMUTATIONS4.append((_perm, _sign))


def cell(i, a, b):
    return 49 * i + 7 * (a % 7) + (b % 7)


def line_forms(n):
    """Line n is x_s + zeta^e x_t = 0 for the two triples (s, t, e) returned."""
    i, a, b = n // 49, (n % 49) // 7, n % 7
    (s0, t0), (s1, t1) = PAIRINGS[i]
    return ((s0, t0, a), (s1, t1, b))


def index_of(forms):
    norm = []
    for s, t, e in forms:
        if s > t:
            s, t, e = t, s, -e
        norm.append((s, t, e % 7))
    norm.sort()
    (s0, t0, a), (s1, t1, b) = norm
    return 49 * PAIRINGS.index(((s0, t0), (s1, t1))) + 7 * a + b


def torus(shift):
    """Image of every line under x_k -> zeta^(shift_k) x_k."""
    return [index_of([(s, t, e + shift[s] - shift[t]) for s, t, e in line_forms(n)]) for n in range(147)]


def coordinate_permutation(pi):
    return [index_of([(pi[s], pi[t], e) for s, t, e in line_forms(n)]) for n in range(147)]


def incidence_determinant(n, m):
    """Determinant of the four forms of two lines, in the group ring Z[Z/7] (zeta is the generator).
    It vanishes in Z[zeta_7] exactly when its seven coefficients are equal."""
    rows = [{s: 0, t: e} for s, t, e in line_forms(n) + line_forms(m)]
    coeff = [0] * 7
    for perm, sign in PERMUTATIONS4:
        if perm[0] in rows[0] and perm[1] in rows[1] and perm[2] in rows[2] and perm[3] in rows[3]:
            coeff[(rows[0][perm[0]] + rows[1][perm[1]] + rows[2][perm[2]] + rows[3][perm[3]]) % 7] += sign
    return coeff


def gram():
    """Intersection matrix of the lines: A.B iff a - b = c - d, A.D iff a + b = e - f, B.D iff c + d = e + f."""
    if "G" in MEMO:
        return MEMO["G"]
    G = [[0] * 147 for _ in range(147)]
    for i in range(3):
        for a in range(7):
            for b in range(7):
                n = cell(i, a, b)
                G[n][n] = -5
                for x in range(7):
                    if x != a:
                        G[n][cell(i, x, b)] = 1
                    if x != b:
                        G[n][cell(i, a, x)] = 1
    wrong = -1 if MUT.get("incidence_rule") else 1
    for a in range(7):
        for b in range(7):
            for c in range(7):
                for d in range(7):
                    if (a - b - c + d) % 7 == 0:
                        G[cell(0, a, b)][cell(1, c, d)] = G[cell(1, c, d)][cell(0, a, b)] = 1
                    if (a + b - c + wrong * d) % 7 == 0:
                        G[cell(0, a, b)][cell(2, c, d)] = G[cell(2, c, d)][cell(0, a, b)] = 1
                    if (a + b - c - d) % 7 == 0:
                        G[cell(1, a, b)][cell(2, c, d)] = G[cell(2, c, d)][cell(1, a, b)] = 1
    MEMO["G"] = G
    return G


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def rref_mod(rows, p, order=None):
    rows = [[x % p for x in r] for r in rows]
    n = len(rows[0]) if rows else 0
    order = list(range(n)) if order is None else list(order)
    out, pivots = [], []
    for col in order:
        k = next((j for j, r in enumerate(rows) if r[col]), None)
        if k is None:
            continue
        piv = rows.pop(k)
        inv = pow(piv[col], -1, p)
        piv = [x * inv % p for x in piv]
        rows = [[(x - r[col] * y) % p for x, y in zip(r, piv)] if r[col] else r for r in rows]
        out = [[(x - r[col] * y) % p for x, y in zip(r, piv)] if r[col] else r for r in out]
        out.append(piv)
        pivots.append(col)
    return out, pivots


def rank_mod(rows, p):
    return len(rref_mod(rows, p)[0])


def nullspace_mod(rows, n, p):
    """Basis of {h : h . r = 0 for every row r} modulo p."""
    red, pivots = rref_mod(rows, p)
    basis = []
    for f in (c for c in range(n) if c not in pivots):
        h = [0] * n
        h[f] = 1
        for r, c in zip(red, pivots):
            h[c] = (-r[f]) % p
        basis.append(h)
    return basis


def tracked_elimination(G, modulus=343):
    """Row elimination over Z/343 with pivots of least 7-adic valuation.  Returns the level of every
    row (valuation of its pivot, 3 for the rows that become zero), T with T G = E mod 343, where
    row r of E is divisible by 7^level[r] and vanishes in the columns of all earlier pivots, E itself
    and the pivots (row, column) in the order in which they were chosen."""
    n = len(G)
    M = [[x % modulus for x in row] for row in G]
    T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    rows, cols, level_of, pivots = list(range(n)), list(range(n)), {}, []
    for level in range(3):
        unit = 7 ** level
        while True:
            pivot = None
            for r in rows:
                Mr = M[r]
                for c in cols:
                    x = Mr[c]
                    if x and x % (7 * unit):
                        pivot = (r, c)
                        break
                if pivot:
                    break
            if not pivot:
                break
            r, c = pivot
            level_of[r] = level
            pivots.append((r, c))
            rows.remove(r)
            cols.remove(c)
            Mr, Tr = M[r], T[r]
            inv = pow(Mr[c] // unit, -1, modulus)
            for r2 in rows:
                x = M[r2][c]
                if x:
                    f = (x // unit) * inv % modulus
                    M[r2] = [(u - f * v) % modulus for u, v in zip(M[r2], Mr)]
                    T[r2] = [(u - f * v) % modulus for u, v in zip(T[r2], Tr)]
    for r in rows:
        level_of[r] = 3
        require(not any(M[r]), "a residual row is not zero modulo 343")
    return level_of, T, M, pivots


def special_sections():
    """The 42 planes (seven lines, sum H) and the 21 quadrics (fourteen lines, sum 2H)."""
    planes, quadrics = [], []
    for i in range(3):
        for a in range(7):
            planes.append([cell(i, a, b) for b in range(7)])
            planes.append([cell(i, b, a) for b in range(7)])
    for k in range(7):
        quadrics.append([cell(0, a, a - k) for a in range(7)] + [cell(1, a, a - k) for a in range(7)])
        quadrics.append([cell(0, a, k - a) for a in range(7)] + [cell(2, a, a - k) for a in range(7)])
        quadrics.append([cell(1, a, k - a) for a in range(7)] + [cell(2, a, k - a) for a in range(7)])
    return planes, quadrics


def indicator(lines):
    v = [0] * 147
    for n in lines:
        v[n] += 1
    return v


def lattice():
    """Everything the membership test needs: G, the kernel relations and the rows of the elimination."""
    if "lattice" in MEMO:
        return MEMO["lattice"]
    G = gram()
    planes, quadrics = special_sections()
    e0 = indicator(planes[0])
    relations = ([[x - y for x, y in zip(indicator(P), e0)] for P in planes[1:]]
                 + [[x - 2 * y for x, y in zip(indicator(Q), e0)] for Q in quadrics])
    level_of, T, E, pivots = tracked_elimination(G)
    rows = {lv: [T[r] for r in range(147) if level_of[r] == lv] for lv in range(4)}
    data = {"G": G, "relations": relations, "levels": Counter(level_of.values()), "rows": rows, "T": T, "E": E,
            "level_of": level_of, "pivots": pivots,
            "mod49": [[x % 49 for x in t] for t in rows[2] + rows[3]], "mod7": [[x % 7 for x in t] for t in rows[1]],
            "five": [[x % 49 for x in t] for t in rows[2]]}
    MEMO["lattice"] = data
    return data


def in_lattice(m):
    """m in G Z^147.  Two-sided: m is orthogonal to ker G (so it lies in the saturation of the column
    lattice), and m mod 49 lies in the column space of G over Z/49, which is the double annihilator
    of the module {y : G y = 0 mod 49}; that module is generated by the rows of T of levels 2 and 3
    and by 7 times the rows of level 1.  The saturation is killed by 49 modulo the lattice."""
    data = lattice()
    return (all(dot(r, m) == 0 for r in data["relations"])
            and all(dot(t, m) % 49 == 0 for t in data["mod49"])
            and all(dot(t, m) % 7 == 0 for t in data["mod7"]))


def power_functions():
    """r_j = a^j, c_j = b^j, p_j = (a - b)^j, q_j = (a + b)^j on F_7^2, with 0^0 = 1."""
    def table(g):
        return [[pow(g(a, b) % 7, j, 7) for a in range(7) for b in range(7)] for j in range(7)]
    return {"r": table(lambda a, b: a), "c": table(lambda a, b: b),
            "p": table(lambda a, b: a - b), "q": table(lambda a, b: a + b)}


def pairing_code():
    """The projection of the line code to one pairing: r(a) + c(b) + p(a - b) + q(a + b) with
    sum r = sum c; dimension 21, 28 parity checks."""
    if "code" not in MEMO:
        f = power_functions()
        gens = f["r"][:6] + f["c"][:6] + f["p"] + f["q"] + [[(x + y) % 7 for x, y in zip(f["r"][6], f["c"][6])]]
        code, _ = rref_mod(gens, 7)
        require(len(code) == 21, "dimension of the projected code")
        checks = nullspace_mod(code, 49, 7)
        require(len(checks) == 28, "28 parity checks")
        MEMO["code"] = (code, checks)
    return MEMO["code"]


def coordinate_functionals():
    """Linear forms r_n, c_n, p_n, q_n (n = 3..6) on functions F_7^2 -> F_7 that read off the
    coefficient of a^n, b^n, (a - b)^n, (a + b)^n of a code word, from its monomial coefficients."""
    if "coords" in MEMO:
        return MEMO["coords"]

    def e(i, x):
        return (1 - pow(x, 6, 7)) % 7 if i == 0 else (-comb(6, i) * pow(-x, 6 - i, 7)) % 7

    def coef(i, j):
        return [e(i, x) * e(j, y) % 7 for x in range(7) for y in range(7)]

    out, inv2 = {}, pow(2, -1, 7)
    for n in range(3, 7):
        s = [x * pow(n, -1, 7) % 7 for x in coef(1, n - 1)]
        u = [x * pow(comb(n, 2), -1, 7) % 7 for x in coef(2, n - 2)]
        sg = 1 if n % 2 == 0 else -1
        q = [(x + y) * inv2 % 7 for x, y in zip(s, u)]
        p = [sg * (y - x) * inv2 % 7 for x, y in zip(s, u)]
        out["r", n] = [(x - y - z) % 7 for x, y, z in zip(coef(n, 0), p, q)]
        out["c", n] = [(x - sg * y - z) % 7 for x, y, z in zip(coef(0, n), p, q)]
        out["p", n], out["q", n] = p, q
    f = power_functions()
    for kind in "rcpq":
        for j in range(7):
            for (k2, n), lam in out.items():
                require(dot(lam, f[kind][j]) % 7 == (1 if (k2 == kind and n == j) else 0), f"functional {k2}{n} on {kind}^{j}")
    MEMO["coords"] = out
    return out


def joint_checks():
    """Fifteen congruences modulo 7 that couple the three pairings."""
    co = coordinate_functionals()
    Z = [0] * 49

    def vec(b0=None, b1=None, b2=None):
        return (b0 or Z) + (b1 or Z) + (b2 or Z)

    def lin(*terms):
        out = [0] * 49
        for coefficient, lam in terms:
            out = [(x + coefficient * y) % 7 for x, y in zip(out, lam)]
        return out

    neg = lambda lam: [(-x) % 7 for x in lam]
    r6, p6, q6 = co["r", 6], co["p", 6], co["q", 6]
    r5, c5, p5, q5 = co["r", 5], co["c", 5], co["p", 5], co["q", 5]
    r4, c4, p4, q4 = co["r", 4], co["c", 4], co["p", 4], co["q", 4]
    return [
        vec(r6, neg(p6)), vec(p6, neg(r6)), vec(q6, neg(q6)),
        vec(lin((1, r5), (-1, c5)), neg(p5)), vec(p5, lin((-1, r5), (1, c5))),
        vec(r6, None, neg(p6)), vec(None, r6, neg(q6)), vec(q6, None, neg(r6)),
        vec(lin((1, r5), (1, c5)), None, neg(p5)), vec(None, lin((1, r5), (1, c5)), neg(q5)),
        vec(q5, None, lin((-1, r5), (1, c5))), vec(None, q5, lin((-1, r5), (-1, c5))),
        vec(lin((2, r4), (2, c4)), neg(p4), neg(p4)), vec(neg(p4), lin((2, r4), (2, c4)), neg(q4)),
        vec(neg(q4), neg(q4), lin((2, r4), (2, c4))),
    ]


def adic_functionals():
    """Six integer vectors y with G y = 0 modulo 49, one for each pair of pairings and j = 3, 4.
    For m = G z this forces y . m = 0 modulo 49, a congruence beyond the code modulo 7."""
    co = coordinate_functionals()
    power_sum = {2: 91, 3: 441}
    out = []
    for j in (3, 4):
        w = 6 - j
        for name, first, second, sign, kind1, kind2 in (("01", 0, 1, -1, "p", "p"), ("02", 0, 2, 1, "q", "p"), ("12", 1, 2, 1, "q", "q")):
            y = [0] * 147
            for a in range(7):
                for b in range(7):
                    k = (a + sign * b) % 7
                    y[cell(first, a, b)] = k ** w - (power_sum[w] if k == 0 else 0) + 7 * co[kind1, j][7 * a + b]
                    y[cell(second, a, b)] = -7 * co[kind2, j][7 * a + b]
            out.append((name, j, y))
    return out


def stage_p12_lattice():
    out = {}
    G = gram()
    require(all(G[n][m] == G[m][n] for n in range(147) for m in range(n)), "G is symmetric")
    # exact incidence: in Z[zeta_7], and for one primitive seventh root in each of F_29, F_71, F_113
    roots = {}
    for p in (29, 71, 113):
        z = next(pow(g, (p - 1) // 7, p) for g in range(2, p) if pow(g, (p - 1) // 7, p) != 1)
        require(pow(z, 7, p) == 1, "seventh root of unity")
        roots[p] = [pow(z, k, p) for k in range(7)]
    met = 0
    for n in range(147):
        for m in range(n + 1, 147):
            det = incidence_determinant(n, m)
            meet = len(set(det)) == 1
            require(meet == (G[n][m] == 1), f"incidence of lines {n} and {m}")
            for p, powers in roots.items():
                require((dot(det, powers) % p == 0) == meet, f"incidence of lines {n} and {m} at {p}")
            met += meet
    require(met == 147 * 26 // 2 and all(sum(1 for x in row if x == 1) == 26 for row in G), "each line meets 26 others")
    out["incidence"] = {"pairs": 147 * 146 // 2, "meeting_pairs": met, "characteristics": [0, 29, 71, 113]}
    # powers of G through the sparse rows
    sparse = [[(k, v) for k, v in enumerate(row) if v] for row in G]

    def times_g(M):
        res = []
        for n in range(147):
            acc = [0] * 147
            for k, v in sparse[n]:
                Mk = M[k]
                acc = [x + v * y for x, y in zip(acc, Mk)]
            res.append(acc)
        return res

    G2 = times_g(G)
    G3 = times_g(G2)
    G4 = times_g(G3)
    require(all(G4[n][m] == 343 * G2[n][m] + 2058 * G[n][m] for n in range(147) for m in range(147)), "G^4 = 343 G^2 + 2058 G")
    traces = [sum(M[n][n] for n in range(147)) for M in (G, G2, G3)]
    mult = (1, 72, 18, 56)                                         # eigenvalues 21, -7, -14, 0
    eig = (21, -7, -14, 0)
    require(all(x ** 4 == 343 * x ** 2 + 2058 * x for x in eig), "roots of x^4 - 343 x^2 - 2058 x")
    require(sum(mult) == 147 and all(sum(m * x ** k for m, x in zip(mult, eig)) == traces[k - 1] for k in (1, 2, 3)), f"traces {traces}")
    require(len(set(eig)) == 4, "distinct eigenvalues, so the three traces determine the multiplicities")
    require(all(Fr(343 * x + 6 * x ** 2 - x ** 3, 12348) == Fr(1, x) for x in eig[:3]), "pseudo-inverse (343 G + 6 G^2 - G^3)/12348")
    require(21 * 7 ** 72 * 14 ** 18 == 3 * 2 ** 18 * 7 ** 91, "product of the nonzero eigenvalues")
    out["spectrum"] = {"traces": traces, "multiplicities": dict(zip(map(str, eig), mult)), "rank": 91}
    # Smith form: the discriminant of the lattice divides 3 * 2^18 * 7^91, the ranks at 2 and 3 are 91
    data = lattice()
    require(data["levels"] == {0: 48, 1: 38, 2: 5, 3: 56}, f"local Smith form at 7: {data['levels']}")
    require(rank_mod(G, 2) == 91 and rank_mod(G, 3) == 91 and rank_mod(G, 7) == 48, "ranks of G modulo 2, 3 and 7")
    T, E, level_of = data["T"], data["E"], data["level_of"]
    for r in range(147):
        Tr = T[r]
        require([sum(Tr[k] * v for k, v in sparse[c]) % 343 for c in range(147)] == E[r]
                and all(x % 7 ** level_of[r] == 0 for x in E[r]), "T G = E with the stated divisibility")
    require(rank_mod(T, 7) == 147, "T is invertible")
    # echelon structure: the pivot of a row has exactly the valuation of its level and the row vanishes
    # in the columns of all earlier pivots.  Hence sum c_r E_r = 0 modulo 49 forces 49 | c_r at level 0
    # and 7 | c_r at level 1: the module {y : y G = 0 mod 49} is generated by the rows of T of levels
    # 2 and 3 and by 7 times the rows of level 1, as the membership test assumes.
    earlier = []
    for r, c in data["pivots"]:
        unit = 7 ** level_of[r]
        require(E[r][c] % unit == 0 and E[r][c] % (7 * unit) != 0 and not any(E[r][k] for k in earlier), "echelon structure of E")
        earlier.append(c)
    require(len(earlier) == 91 == len(set(earlier)) and all(not any(E[r]) for r in range(147) if level_of[r] == 3), "91 pivots, 56 zero rows")
    out["smith_at_7"] = {"1": 48, "7": 38, "49": 5, "0": 56, "discriminant": "7^48", "ranks_mod_2_3_7": [91, 91, 48]}
    # kernel: planes and quadrics
    planes, quadrics = special_sections()
    require(all([dot(row, indicator(P)) for row in G] == [1] * 147 for P in planes), "a special plane cuts every line once")
    require(all([dot(row, indicator(Q)) for row in G] == [2] * 147 for Q in quadrics), "a special quadric is 2H")
    rel = data["relations"]
    rel_ranks = {str(p): rank_mod(rel, p) for p in (2, 3, 5, 7, 1000003)}
    require(rel_ranks == {"2": 56, "3": 56, "5": 56, "7": 52, "1000003": 56}, f"ranks of the section relations {rel_ranks}")
    kernel7 = [[x % 7 for x in t] for t in data["rows"][3]]
    require(rank_mod(kernel7, 7) == 56 and rank_mod(kernel7 + rel, 7) == 56, "the section relations reduce into the kernel modulo 7")
    out["relations"] = {"count": len(rel), "ranks": rel_ranks, "index_in_integer_kernel_divisible_by": "7^4"}
    # membership test: controls
    state = 12345
    for _ in range(40):
        z = []
        for _ in range(147):
            state = (1103515245 * state + 12345) % 2 ** 31
            z.append(state % 7 - 3)
        require(in_lattice([dot(row, z) for row in G]), "a vector G z fails the membership test")
    ones = [1] * 147
    require(in_lattice(ones) and in_lattice([1 - x for x in G[0]]) and in_lattice([7] * 147), "H, H - L and 7H are members")
    require(not in_lattice([1 + (7 if k == 5 else 0) for k in range(147)]) and not in_lattice([49 if k == 5 else 0 for k in range(147)]),
            "vectors outside the rational span")
    # the code, the joint checks and the six functionals
    code, checks = pairing_code()
    for i in range(3):
        proj = [row[49 * i:49 * i + 49] for row in G]
        require(all(dot(h, r) % 7 == 0 for h in checks for r in proj) and rank_mod(proj, 7) == 21, f"projection of the line code to pairing {i}")
    joint = joint_checks()
    require(all(dot(h, row) % 7 == 0 for h in joint for row in G), "a joint check fails on a row of G")
    single = [[0] * (49 * i) + h + [0] * (49 * (2 - i)) for i in range(3) for h in checks]
    require(rank_mod(single + joint, 7) == 99 == 147 - 48, "the 84 + 15 checks cut out the line code")
    functionals = adic_functionals()
    non_members = 0
    for name, j, y in functionals:
        gy = [dot(row, y) for row in G]
        require(all(x % 49 == 0 for x in gy), f"functional {name}/{j}: G y is not zero modulo 49")
        # G y / 7 and G y / 49 are integral and in the rational span, but y is not in the kernel modulo 7
        non_members += (not in_lattice([x // 7 for x in gy])) + (not in_lattice([x // 49 for x in gy]))
    require(non_members == 12, "G y/7 and G y/49 must fail the membership test")
    ys = [[x % 7 for x in y] for _, _, y in functionals]
    extra = [[x % 7 for x in t] for t in data["rows"][2]]
    ranks = (rank_mod(kernel7 + ys, 7), rank_mod(kernel7 + extra, 7), rank_mod(kernel7 + extra + ys, 7))
    require(ranks == (60, 61, 61), f"span of the six functionals modulo the kernel: {ranks}")
    out["code"] = {"dimension": 21, "parity_checks": 28, "joint_checks": 15, "rank_of_all_checks": 99,
                   "functionals_mod_49": 6, "their_rank_modulo_the_kernel": 4, "needed_for_two_sided": 5}
    # translate identity: for H_i fixing pairing i,  G (sum_h h) = 2 J - G E_i G
    for i, shift in enumerate(((1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1))):
        images = [torus(tuple(t * x for x in shift)) for t in range(7)]
        require(all(images[1][n] == n for n in range(49 * i, 49 * i + 49)) and all(images[1][n] != n for n in range(147) if n // 49 != i),
                f"H_{i} fixes exactly the lines of pairing {i}")
        for r in range(147):
            Gr = G[r]
            acc = [0] * 147
            for k, v in sparse[r]:
                if k // 49 == i:
                    acc = [x + v * y for x, y in zip(acc, G[k])]
            require([sum(Gr[im[n]] for im in images) for n in range(147)] == [2 - x for x in acc], f"translate identity for H_{i}")
    # square formula: 49 G = 28 J - 7 G^2 + sum_f g_f g_f^t over the 21 line sets, g_f = G f - 1
    sets = ([[cell(0, a, a - k) for a in range(7)] for k in range(7)] + [[cell(0, a, k - a) for a in range(7)] for k in range(7)]
            + [[cell(1, a, k - a) for a in range(7)] for k in range(7)])
    gf = [[dot(row, indicator(f)) - 1 for row in G] for f in sets]
    for n in range(147):
        acc = [28 - 7 * x for x in G2[n]]
        for g in gf:
            if g[n]:
                acc = [x + g[n] * y for x, y in zip(acc, g)]
        require(acc == [49 * x for x in G[n]], "square formula")
    out["identities"] = {"translate": 3, "square_formula_sets": len(sets)}
    return out


# --------------------------------------------------------------------------
# W12-P12: matrices of one pairing
# --------------------------------------------------------------------------
def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for value in range(total + 1):
        for rest in compositions(total - value, parts - 1):
            yield (value,) + rest


def cost_of(values):
    return sum(v * (v - 1) // 2 for v in values)


def pack4(values):
    return sum(v << (4 * i) for i, v in enumerate(values))


def staircase_checks():
    """The 28 parity checks in echelon form from the last cell backwards, grouped by the last row
    they involve: 0, 1, 2, 6, 6, 6, 7 checks end in rows 0..6."""
    if "stairs" not in MEMO:
        _, checks = pairing_code()
        stairs, pivots = rref_mod(checks, 7, order=range(48, -1, -1))
        groups = defaultdict(list)
        for h, pivot in zip(stairs, pivots):
            require(max(i for i, x in enumerate(h) if x) == pivot, "staircase form")
            groups[pivot // 7].append(h)
        require([len(groups[k]) for k in range(7)] == [0, 1, 2, 6, 6, 6, 7], "shape of the staircase")
        MEMO["stairs"] = groups
    return MEMO["stairs"]


def row_images(r):
    for u in range(1, 7):
        for w in range(7):
            image = [0] * 7
            for b in range(7):
                image[(u * b + w) % 7] = r[b]
            yield tuple(image)


def single_pairing(degree, t_max):
    """All 7 x 7 matrices over N with every row and column sum `degree`, in the projected code
    modulo 7, with T = sum binom(m, 2) <= t_max, up to the 294 maps (a, b) -> (u a + v, u b + w):
    row 0 has least cost and is least among its images under b -> u b + w.  Rows are searched in
    order of cost; the checks ending in row k select row k from a table keyed by the syndrome of
    the rows above; column sums are packed in nibbles and guarded against exceeding `degree`."""
    groups = staircase_checks()
    width = [len(groups[k]) for k in range(7)]
    rows = sorted(compositions(degree, 7), key=lambda r: (cost_of(r), r))
    require(len(rows) == comb(degree + 6, 6), "number of rows")
    cost = [cost_of(r) for r in rows]
    number = {r: n for n, r in enumerate(rows)}
    colsum = [pack4(r) for r in rows]
    ones = [pack4([1] * width[k]) for k in range(7)]
    part = {}
    for k in range(1, 7):
        for j in range(k):
            part[k, j] = [pack4([dot(h[7 * j:7 * j + 7], r) % 7 for h in groups[k]]) for r in rows]
    bucket = []
    for k in range(7):
        table = defaultdict(list)
        for n, r in enumerate(rows):
            table[pack4([(-dot(h[7 * k:7 * k + 7], r)) % 7 for h in groups[k]])].append(n)
        bucket.append(dict(table))
    firsts = sorted({min(row_images(r)) for r in rows if cost_of(r) <= t_max // 7}, key=number.get)
    guard_degree = degree if not MUT.get("column_guard") else 6
    guard, overflow = (7 - guard_degree) * int("1" * 7, 16), int("8" * 7, 16)
    found = []

    def red(z, mask):
        return z - 7 * (((z + mask) >> 3) & mask)

    def deeper(k, chosen, total, columns, sums, floor):
        if k == 7:
            found.append(tuple(chosen))
            return
        for r in bucket[k].get(sums[k], ()):
            t = cost[r]
            if t < floor:
                continue
            if total + t + (6 - k) * floor > t_max:
                break
            c = columns + colsum[r]
            if (c + guard) & overflow:
                continue
            nxt = {kk: red(sums[kk] + part[kk, k][r], ones[kk]) for kk in range(k + 1, 7)}
            deeper(k + 1, chosen + [r], total + t, c, nxt, floor)

    p30, p31, p32, o3, look3 = part[3, 0], part[3, 1], part[3, 2], ones[3], bucket[3].get
    for first in firsts:
        r0 = number[first]
        floor = cost[r0]
        for r1 in bucket[1].get(red(part[1, 0][r0], ones[1]), ()):
            t1 = cost[r1]
            if t1 < floor:
                continue
            if t1 + 6 * floor > t_max:
                break
            c1 = colsum[r0] + colsum[r1]
            if (c1 + guard) & overflow:
                continue
            s3 = red(p30[r0] + p31[r1], o3)
            base = {kk: red(part[kk, 0][r0] + part[kk, 1][r1], ones[kk]) for kk in range(4, 7)}
            for r2 in bucket[2].get(red(part[2, 0][r0] + part[2, 1][r1], ones[2]), ()):
                z = s3 + p32[r2]
                z -= 7 * (((z + o3) >> 3) & o3)
                if look3(z) is None:
                    continue
                t2 = cost[r2]
                if t2 < floor or t1 + t2 + 5 * floor > t_max:
                    continue
                c2 = c1 + colsum[r2]
                if (c2 + guard) & overflow:
                    continue
                sums = {kk: red(base[kk] + part[kk, 2][r2], ones[kk]) for kk in range(4, 7)}
                sums[3] = z
                deeper(3, [r0, r1, r2], floor + t1 + t2, c2, sums, floor)
    canonical = sorted(tuple(v for r in sol for v in rows[r]) for sol in found)
    return canonical, len(firsts)


def cell_maps():
    """(a, b) -> (u a + v, u b + w): for each of the 294 maps, image[cell] = old[source[cell]]."""
    out = []
    for u in range(1, 7):
        for v in range(7):
            for w in range(7):
                source = [0] * 49
                for a in range(7):
                    for b in range(7):
                        source[7 * ((u * a + v) % 7) + (u * b + w) % 7] = 7 * a + b
                out.append(source)
    return out


def expand(canonical):
    out = set()
    maps = [itemgetter(*source) for source in cell_maps()]
    for m in canonical:
        for g in maps:
            out.add(g(m))
    return sorted(out)


def digest_of(vectors):
    return hashlib.sha256("\n".join("".join(map(str, v)) for v in vectors).encode()).hexdigest()


def census7():
    """Every matrix with margins 7 in the projected code, with no bound on T (T <= 147 always)."""
    if "census7" not in MEMO:
        canonical, firsts = single_pairing(7, 147)
        MEMO["census7"] = (canonical, firsts, expand(canonical))
    return MEMO["census7"]


def stage_p12_census():
    out = {}
    canonical, firsts, mats = census7()
    require((firsts, len(canonical), len(mats)) == (47, 3494, 260184), f"complete census: {firsts} first rows, {len(canonical)} canonical, {len(mats)} matrices")
    cost = [cost_of(m) for m in mats]
    require(all(sum(m[7 * a:7 * a + 7]) == 7 and sum(m[a::7]) == 7 for m in mats[::997] for a in range(7)), "margins")
    _, checks = pairing_code()
    require(all(dot(h, m) % 7 == 0 for m in mats[::997] for h in checks), "sampled matrices lie in the code")
    whole = set(mats)
    transpose = itemgetter(*[7 * b + a for a in range(7) for b in range(7)])
    require(all(transpose(m) in whole for m in mats), "the census is closed under transposition")
    histogram = Counter(cost)
    out["complete"] = {"canonical_first_rows": firsts, "canonical": len(canonical), "matrices": len(mats),
                       "largest_T": max(cost), "matrices_with_T_147": histogram[147], "distinct_T_values": len(histogram)}
    # the response's set: T <= 36
    low = [m for m, t in zip(mats, cost) if t <= 36]
    digest = digest_of(low)
    require(len(low) == 168358 and digest == "1260ef4818ffbd591dc30df236ceccab567cdf4db0d17b507eaccdda9f3ed629", f"T <= 36: {len(low)} matrices, digest {digest}")
    first_rows_36 = len({min(row_images(r)) for r in compositions(7, 7) if cost_of(r) <= 36 // 7})
    stats = {"matrices": len(low), "sha256": digest, "with_an_entry_7": sum(1 for m in low if 7 in m),
             "canonical": sum(1 for m in canonical if cost_of(m) <= 36), "canonical_first_rows": first_rows_36}
    require((stats["with_an_entry_7"], stats["canonical"], stats["canonical_first_rows"]) == (392, 1984, 28), f"T <= 36 statistics {stats}")
    by_genus = [sum(1 for t in cost if t <= 36 - pa) for pa in range(7)]
    require(by_genus == [168358, 166055, 149675, 146147, 140953, 128311, 106555], f"single matrices by arithmetic genus {by_genus}")
    out["t_at_most_36"] = {**stats, "by_arithmetic_genus": by_genus}
    # an explicit family as a completeness control: p(a - b) + q(a + b) with p, q >= 0, min p = 0, total 7
    ip, iq = [(a - b) % 7 for a in range(7) for b in range(7)], [7 + (a + b) % 7 for a in range(7) for b in range(7)]
    family = {tuple(v[i] + v[j] for i, j in zip(ip, iq)) for v in compositions(7, 14) if 0 in v[:7]}
    require(len(family) == comb(20, 13) - 1 == 77519 and family <= whole, "the family p(a - b) + q(a + b) is contained in the census")
    require(sum(1 for m in family if cost_of(m) <= 36) == 59473, "members of the family with T <= 36")
    out["explicit_family"] = {"matrices": len(family), "with_T_at_most_36": 59473}
    # degrees 1 to 6 with T <= (d - 1)^2, and the permutation matrices by brute force
    counts = []
    for d in range(1, 7):
        can, _ = single_pairing(d, (d - 1) ** 2)
        counts.append(len(expand(can)))
    require(counts == [14, 91, 364, 1260, 6902, 28483], f"degrees 1 to 6: {counts}")
    brute = sum(1 for perm in permutations(range(7)) if all(sum(h[7 * a + perm[a]] for a in range(7)) % 7 == 0 for h in checks))
    require(brute == 14, "permutation matrices in the code")
    out["degrees_1_to_6"] = counts
    # invariant stabilizer: T_0 = 105 - 7 p_a and every diagonal and antidiagonal sum in {0, 7, 14}
    strata = {}
    for pa in range(7):
        t0 = 105 - 7 * pa
        sel = [m for m, t in zip(mats, cost) if t == t0]
        good = [m for m in sel if all(sum(m[7 * a + (a - k) % 7] for a in range(7)) in (0, 7, 14)
                                      and sum(m[7 * a + (k - a) % 7] for a in range(7)) in (0, 7, 14) for k in range(7))]
        strata[str(t0)] = [len(sel), len(good)]
    require(strata == {"105": [84, 0], "98": [0, 0], "91": [0, 0], "84": [0, 0], "77": [84, 0], "70": [210, 0], "63": [1848, 0]},
            f"invariant strata {strata}")
    require(sum(1 for t in cost if t == 0) == 1 and (1,) * 49 in whole, "the all-ones matrix is the only one with T = 0")
    out["invariant_strata"] = strata
    return out


# --------------------------------------------------------------------------
# W12-P12: the join of the three pairings
# --------------------------------------------------------------------------
COORDS = [("r", 6), ("p", 6), ("q", 6), ("r", 5), ("c", 5), ("p", 5), ("q", 5),
          ("r", 4), ("c", 4), ("p", 4), ("q", 4), ("p", 3), ("q", 3)]
MOD7 = bytes(x % 7 for x in range(256))


def signatures(matrices, degree):
    """For each matrix whose diagonal sums D_k (a - b = k) and antidiagonal sums A_k (a + b = k) are
    at most 2 * degree: (D, A, T, the 13 coordinates of COORDS modulo 7, the matrix)."""
    if ("row_tables", degree) not in MEMO:
        co = coordinate_functionals()
        lams = [co[key] for key in COORDS]
        tables = []
        for a in range(7):
            table = {}
            for r in compositions(degree, 7):
                fields = [0] * 28
                for b, v in enumerate(r):
                    fields[(a - b) % 7] += v
                    fields[7 + (a + b) % 7] += v
                for n, lam in enumerate(lams):
                    fields[14 + n] = dot(lam[7 * a:7 * a + 7], r) % 7
                fields[27] = cost_of(r)
                table[r] = int.from_bytes(bytes(fields), "little")
            tables.append(table)
        MEMO["row_tables", degree] = tables
    t0, t1, t2, t3, t4, t5, t6 = MEMO["row_tables", degree]
    recs, cap = [], 2 * degree
    for m in matrices:
        total = t0[m[0:7]] + t1[m[7:14]] + t2[m[14:21]] + t3[m[21:28]] + t4[m[28:35]] + t5[m[35:42]] + t6[m[42:49]]
        b = total.to_bytes(28, "little")
        D, A = b[0:7], b[7:14]
        if max(D) <= cap and max(A) <= cap:
            recs.append((D, A, b[27], b[14:27].translate(MOD7), bytes(m)))
    return recs


def adic(V, cache={}):
    """For line sums V_k that are constant modulo 7: the pair read by the functionals of degree
    3 and 4, namely -(sum k^3 V_k)/7 and -(sum k^2 V_k)/7 - V_0 modulo 7."""
    if V not in cache:
        k3 = sum(k ** 3 * v for k, v in enumerate(V))
        k2 = sum(k ** 2 * v for k, v in enumerate(V))
        require(k3 % 7 == 0 and k2 % 7 == 0, "line sums are not constant modulo 7")
        cache[V] = ((-(k3 // 7)) % 7, (-(k2 // 7) - V[0]) % 7)
    return cache[V]


def key_residues(co, adic_d=None, adic_a=None):
    """The residues modulo 7 that the join compares, for one block in each of its roles.  A triple of
    blocks (M0, M1, M2) passes when k0(M0) = k1(M1) and u0(M0) + u1(M1) = k2(M2) modulo 7: these are
    the fifteen joint checks, and with the line-sum residues of adic() also the six congruences
    modulo 49."""
    r6, p6, q6, r5, c5, p5, q5, r4, c4, p4, q4, p3, q3 = co
    dm, sm, w4 = (r5 - c5) % 7, (r5 + c5) % 7, (2 * (r4 + c4)) % 7
    k0, k1 = [r6, p6, q6, dm, p5], [p6, r6, q6, p5, dm]
    if MUT.get("key_layout"):
        k1 = [r6, p6, q6, p5, dm]
    u0 = [r6, 0, q6, sm, 0, q5, 0, w4, (-p4) % 7, q4]
    u1 = [0, r6, 0, 0, sm, 0, q5, (-p4) % 7, w4, q4]
    k2 = [p6, q6, r6, p5, q5, dm, sm, p4, q4, w4]
    if adic_d is not None:
        (d3, d4), (a3, a4) = adic_d, adic_a
        k0 += [(p3 - d3) % 7, (p4 - d4) % 7]
        k1 += [p3, p4]
        u0 += [(q3 - a3) % 7, (q4 - a4) % 7, 0, 0]
        u1 += [0, 0, (q3 - a3) % 7, (q4 - a4) % 7]
        k2 += [p3, p4, q3, q4]
    return k0, k1, u0, u1, k2


def keys_hold_on_generators():
    """Every row g of G satisfies, with degree 1, each equality that the join imposes on a triple of
    blocks: complementary line sums on the 21 quadrics, the fifteen residues modulo 7 and the six
    modulo 49.  All of these are additive in the vector, so they hold on all of G Z^147 with the
    degree equal to the plane sum; no vector of the lattice is lost by the keys."""
    co = coordinate_functionals()
    lams = [co[key] for key in COORDS]
    for g in gram():
        blocks = [g[49 * i:49 * i + 49] for i in range(3)]
        D = [tuple(sum(b[7 * a + (a - k) % 7] for a in range(7)) for k in range(7)) for b in blocks]
        A = [tuple(sum(b[7 * a + (k - a) % 7] for a in range(7)) for k in range(7)) for b in blocks]
        require(all(D[0][k] + D[1][k] == 2 and A[0][k] + D[2][k] == 2 and A[1][k] + A[2][k] == 2 for k in range(7)),
                "line sums of a generator on the quadrics")
        parts = [key_residues([dot(lam, b) % 7 for lam in lams], adic(D[i]), adic(A[i])) for i, b in enumerate(blocks)]
        require(parts[0][0] == parts[1][1], "a generator fails an equality of the pair key")
        require([(x + y) % 7 for x, y in zip(parts[0][2], parts[1][3])] == parts[2][4], "a generator fails an equality of the third key")
    return 147


def join(matrices, degree, fold=False):
    """All triples (M0, M1, M2) with complementary line sums on the 21 quadrics and the 15 joint
    checks.  With fold=True the six congruences modulo 49 are part of the keys as well."""
    recs = signatures(matrices, degree)
    comp = bytes((2 * degree - x) % 256 for x in range(256))
    zero7 = bytes(7)
    second, third = defaultdict(list), defaultdict(list)
    K0, K1, U0, U1 = [], [], [], []
    for n, (D, A, T, co, m) in enumerate(recs):
        t0, t1, v0, v1, t2 = key_residues(co, adic(D) if fold else None, adic(A) if fold else None)
        k0, k1 = D.translate(comp) + bytes(t0), D + bytes(t1)
        u0 = A.translate(comp) + zero7 + bytes(v0)
        u1 = zero7 + A.translate(comp) + bytes(v1)
        k2 = D + A + bytes(t2)
        K0.append(k0)
        K1.append(k1)
        second[k1].append(n)
        U0.append(int.from_bytes(u0, "little"))
        U1.append(int.from_bytes(u1, "little"))
        third[int.from_bytes(k2, "little")].append(n)
    mixed = (1 << (8 * 21)) | (1 << (8 * 22)) | (1 << (8 * 23))     # the three fields that add two residues
    pairs, triples, look = 0, [], third.get
    for n0, key in enumerate(K0):
        partners = second.get(key)
        if not partners:
            continue
        u0 = U0[n0]
        for n1 in partners:
            pairs += 1
            z = u0 + U1[n1]
            z -= 7 * (((z + mixed) >> 3) & mixed)
            hit = look(z)
            if hit:
                for n2 in hit:
                    triples.append((n0, n1, n2))
    return {"recs": recs, "K0": K0, "K1": K1, "pairs": pairs, "triples": triples}


def classify(recs, triples, degree):
    """Arithmetic genus of every triple from the exact square formula
    49 c^2 = 7 (4 d^2 - 21 d - 2 sum T) + Q and 2 p_a - 2 = c^2 + 3 d."""
    d = degree
    nd = [sum((x - d) ** 2 for x in r[0]) for r in recs]
    na = [sum((x - d) ** 2 for x in r[1]) for r in recs]
    kept = defaultdict(list)
    for n0, n1, n2 in triples:
        num = 7 * (4 * d * d - 21 * d - 2 * (recs[n0][2] + recs[n1][2] + recs[n2][2])) + nd[n0] + na[n0] + na[n1]
        require(num % 49 == 0 and (num // 49 + 3 * d) % 2 == 0, "a triple has a non-integral square or genus")
        kept[(num // 49 + 3 * d + 2) // 2].append((n0, n1, n2))
    return kept


def adic_residues(recs, triple):
    """The six residues -y . m / 7 modulo 7 of a triple; all zero is necessary for m in G Z^147."""
    n0, n1, n2 = triple
    D0, A0, _, co0, _ = recs[n0]
    _, A1, _, co1, _ = recs[n1]
    co2 = recs[n2][3]
    d3, d4 = adic(D0)
    a3, a4 = adic(A0)
    b3, b4 = adic(A1)
    return ((d3 - co0[11] + co1[11]) % 7, (d4 - co0[9] + co1[9]) % 7, (a3 - co0[12] + co2[11]) % 7,
            (a4 - co0[10] + co2[9]) % 7, (b3 - co1[12] + co2[12]) % 7, (b4 - co1[10] + co2[10]) % 7)


def vector_of(recs, triple):
    return recs[triple[0]][4] + recs[triple[1]][4] + recs[triple[2]][4]


def members(recs, triples):
    """Exact membership in G Z^147 for triples that already satisfy the rational conditions and the
    code modulo 7: only the five rows of level 2 remain, evaluated blockwise."""
    five = lattice()["five"]
    cache = {}

    def part(block, n):
        if (block, n) not in cache:
            m = recs[n][4]
            cache[block, n] = [dot(t[49 * block:49 * block + 49], m) for t in five]
        return cache[block, n]

    return [t for t in triples
            if all((x + y + z) % 49 == 0 for x, y, z in zip(part(0, t[0]), part(1, t[1]), part(2, t[2])))]


def orbit_sizes(vectors, generators):
    getters = []
    for image in generators:
        source = [0] * 147
        for n, x in enumerate(image):
            source[x] = n
        getters.append(itemgetter(*source))
    sizes, todo = Counter(), set(vectors)
    while todo:
        v = todo.pop()
        orbit, stack = {v}, [v]
        while stack:
            w = stack.pop()
            for g in getters:
                x = bytes(g(w))
                if x not in orbit:
                    orbit.add(x)
                    stack.append(x)
        require(orbit <= vectors, "an orbit leaves the set")
        todo -= orbit
        sizes[len(orbit)] += 1
    return dict(sorted(sizes.items()))


def parse_table(lines, first, last):
    return [[int(re.sub(r"[^0-9-]", "", c)) for c in line.strip().strip("|").split("|")] for line in lines[first - 1:last]]


def stage_p12_join():
    out = {}
    G = gram()
    lines = response_lines("p12")
    zero6 = (0,) * 6
    functionals = adic_functionals()
    # degree six: the positive control
    can6, _ = single_pairing(6, 25)
    j6 = join(expand(can6), 6)
    kept6 = classify(j6["recs"], j6["triples"], 6)
    summary6 = {str(pa): len(v) for pa, v in sorted(kept6.items())}
    require((len(j6["recs"]), j6["pairs"], len(j6["triples"])) == (9863, 159544, 1176) and summary6 == {"4": 1029, "10": 147},
            f"degree-six join: {len(j6['recs'])} usable, {j6['pairs']} pairs, {summary6}")
    all6 = j6["triples"]
    require(all(adic_residues(j6["recs"], t) == zero6 for t in all6) and len(members(j6["recs"], all6)) == 1176,
            "the 1,176 degree-six vectors are integral")
    require(all(in_lattice(list(vector_of(j6["recs"], t))) for t in kept6[4][::147] + kept6[10][::49]), "full membership test on a sample")
    planes6 = {bytes(1 - x for x in row) for row in G}
    require({vector_of(j6["recs"], t) for t in kept6[10]} == planes6, "the 147 classes of genus 10 are the classes H - L")
    patterns6 = {str(pa): sorted({tuple(sorted(j6["recs"][n][2] for n in t)) for t in v}) for pa, v in kept6.items()}
    require(patterns6 == {"4": [(17, 17, 17)], "10": [(0, 0, 15)]}, f"T patterns in degree six {patterns6}")
    require(len(join(expand(can6), 6, fold=True)["triples"]) == 1176, "folded join in degree six")
    out["degree6"] = {"usable": 9863, "pairs": 159544, "vectors": 1176, "by_arithmetic_genus": summary6, "integral": 1176}
    # degree seven, T <= 36: the table of the response
    _, _, mats = census7()
    cost = [cost_of(m) for m in mats]
    low = [m for m, t in zip(mats, cost) if t <= 36]
    j7 = join(low, 7)
    recs = j7["recs"]
    kept7 = classify(recs, j7["triples"], 7)
    summary7 = {str(pa): len(v) for pa, v in sorted(kept7.items())}
    require(summary7 == {"4": 24696, "6": 175616, "9": 11760, "12": 210, "15": 1}, f"degree-seven join with T <= 36: {summary7}")
    passing = [t for t in j7["triples"] if adic_residues(recs, t) == zero6]
    if MUT.get("skip_adic"):
        passing = list(j7["triples"])
    # the fast residues agree with the definition y . m modulo 49 on a sample
    for t in j7["triples"][::1500]:
        m = list(vector_of(recs, t))
        direct = [dot(y, m) for _, _, y in functionals]
        require(all(x % 7 == 0 for x in direct), "y . m is not divisible by 7 on a code vector")
        by_name = {(name, j): (-(x // 7)) % 7 for (name, j, _), x in zip(functionals, direct)}
        require(tuple(by_name[key] for key in (("01", 3), ("01", 4), ("02", 3), ("02", 4), ("12", 3), ("12", 4))) == adic_residues(recs, t),
                "fast residues differ from -y . m / 7")
    first, second = defaultdict(Counter), defaultdict(Counter)
    for k0, k1, rec in zip(j7["K0"], j7["K1"], recs):
        first[k0][rec[2]] += 1
        second[k1][rec[2]] += 1
    table, passing_set = [], set(passing)
    for pa in range(7):
        bound = 36 - pa
        pairs = sum(sum(c for t, c in cnt.items() if t <= bound) * sum(c for t, c in second[key].items() if t <= bound)
                    for key, cnt in first.items() if key in second)
        inside = [t for t in kept7.get(pa, ()) if all(recs[n][2] <= bound for n in t)]
        table.append([pa, 2 * pa - 23, bound, sum(1 for t in cost if t <= bound), sum(1 for r in recs if r[2] <= bound), pairs,
                      len(inside), sum(1 for t in inside if t in passing_set)])
    require(table == parse_table(lines, 356, 362), f"degree-seven table differs from the response: {table}")
    require(j7["pairs"] == 1190869 and len(recs) == 73067, "pairs and usable matrices at T <= 36")
    require([vector_of(recs, t) for t in passing] == [bytes([1] * 147)], "with T <= 36 only the plane class passes the six congruences")
    patterns7 = {str(pa): sorted({tuple(sorted(recs[n][2] for n in t)) for t in kept7[pa]}) for pa in (4, 6)}
    require(patterns7 == {"4": [(23, 30, 30)], "6": [(21, 21, 21)]}, f"T patterns {patterns7}")
    out["degree7_table"] = {"rows": table, "residue_level_vectors": summary7, "pre_smith_total": 24696 + 175616,
                            "passing_all_congruences": len(passing)}
    # monomial orbits of the two residue-level families
    gens = [torus((1, 0, 0, 0)), coordinate_permutation((1, 0, 2, 3)), coordinate_permutation((1, 2, 3, 0))]
    if MUT.get("orbit_generators"):
        gens = gens[:1]
    require(all(sorted(im) == list(range(147)) and all(G[im[n]][im[m]] == G[n][m] for n in range(147) for m in range(147)) for im in gens),
            "the generators preserve the intersection form")
    orbits = {str(pa): orbit_sizes({vector_of(recs, t) for t in kept7[pa]}, gens) for pa in (4, 6)}
    require(orbits == {"4": {4116: 6}, "6": {392: 2, 1176: 18, 2744: 2, 8232: 18}}, f"orbit sizes {orbits}")
    require(6 * 4116 == 24696 and 2 * 392 + 18 * 1176 + 2 * 2744 + 18 * 8232 == 175616 and 343 * 24 == 8232, "orbit sums")
    out["orbits"] = {pa: {str(size): n for size, n in sizes.items()} for pa, sizes in orbits.items()}
    # degree seven with no bound on T: the six congruences folded into the keys, then exact membership.
    # Completeness: the census holds every block, the keys are necessary (proved on the generators),
    # and the signatures the keys are built from are recomputed directly on a sample.
    generators = keys_hold_on_generators()
    full = join(mats, 7, fold=True)
    frecs = full["recs"]
    lams = [coordinate_functionals()[key] for key in COORDS]
    for D, A, T, co, m in frecs[::1009]:
        require(bytes(sum(m[7 * a + (a - k) % 7] for a in range(7)) for k in range(7)) == D
                and bytes(sum(m[7 * a + (k - a) % 7] for a in range(7)) for k in range(7)) == A
                and cost_of(m) == T and bytes(dot(lam, m) % 7 for lam in lams) == co, "signature of a matrix")
    fkept = classify(frecs, full["triples"], 7)
    lattice_points = {pa: members(frecs, v) for pa, v in fkept.items()}
    counts = {str(pa): [len(fkept[pa]), len(lattice_points[pa])] for pa in sorted(fkept)}
    require(counts == {"-48": [21952, 21952], "-27": [18816, 18816], "-6": [2436, 2436], "15": [1, 1]}, f"complete join {counts}")
    require(all(in_lattice(list(vector_of(frecs, t))) for v in lattice_points.values() for t in v[::997]), "full membership test on a sample")
    require(all(max(frecs[n][2] for n in t) == 147 for pa, v in fkept.items() if pa != 15 for t in v), "every other class has a block of seven 7s")
    require([vector_of(frecs, t) for t in fkept[15]] == [bytes([1] * 147)], "the class of arithmetic genus 15 is H")
    # a seventh of a class with all entries 0 or 7 satisfies the plane and quadric sums but is not a class
    sample = [x // 7 for x in vector_of(frecs, fkept[-48][0])]
    require(set(sample) == {0, 1} and not in_lattice(sample), "a seventh of a 0/7 class")
    out["degree7_complete"] = {"matrices": len(mats), "usable": len(frecs), "pairs_with_folded_keys": full["pairs"],
                               "generators_satisfying_every_key": generators,
                               "candidates_and_lattice_points_by_arithmetic_genus": counts,
                               "lattice_points": sum(len(v) for v in lattice_points.values()),
                               "with_nonnegative_arithmetic_genus": sum(len(v) for pa, v in lattice_points.items() if pa >= 0)}
    require(out["degree7_complete"]["lattice_points"] == 43205 and out["degree7_complete"]["with_nonnegative_arithmetic_genus"] == 1,
            "the plane class is the only lattice point of nonnegative arithmetic genus")
    return out


# --------------------------------------------------------------------------
# W12-P12: tables
# --------------------------------------------------------------------------
def stage_p12_arith():
    out = {}
    # Castelnuovo for degree 7 in P^3 and adjunction with K = 3H
    m, eps = divmod(7 - 1, 2)
    require(m * (m - 1) + m * eps == 6, "Castelnuovo bound")
    rows = [(pa, 2 * pa - 23, 36 - pa, 105 - 7 * pa) for pa in range(7)]
    for pa, square, trivial, invariant in rows:
        require(2 * pa - 2 == square + 21 and square < 0, "adjunction")
        require(72 - 2 * pa - 2 * invariant == 6 * square and invariant > trivial, "the two stabilizer cases are disjoint")
        require(98 - (2 * invariant + 49) == 7 * square, "invariant case of the translate identity")
        require(all(49 * (square - 7) + 14 * t == 14 * (t + 7 * pa - 105) for t in range(300)), "Q = 14 (T_0 + T_1 + T_2 + 7 p_a - 105)")
    require(2 * 15 - 2 == 7 + 21 and 72 - 2 * 15 == 42 == 6 * 7, "the plane class")
    # Riemann-Hurwitz 2g - 2 = 7 (2g' - 2) + 6b
    hurwitz = sorted((g, h, b) for g in range(7) for h in range(7) for b in range(20) if 2 * g - 2 == 7 * (2 * h - 2) + 6 * b)
    require(hurwitz == [(0, 0, 2), (1, 1, 0), (3, 0, 3), (4, 1, 1), (6, 0, 4)], f"Riemann-Hurwitz list {hurwitz}")
    # an invariant class has M_1, M_2 constant on seven-cycles with values 0, 1, 2 and sum 7
    require(max(7 * sum(x * (x - 1) // 2 for x in v) for v in compositions(7, 7) if max(v) <= 2) == 21, "T <= 21 for the other two pairings")
    # quadrics: bidegree (a, b), a + b = 7; residual (7 - a, 7 - b)
    quadric = [((a, 7 - a), (a - 1) * (6 - a), a * a + (7 - a) ** 2) for a in (1, 2, 3)]
    require([q[1] for q in quadric] == [0, 4, 6] and [q[2] for q in quadric] == [37, 29, 25], "smooth quadric")
    require(all(14 - (2 * pa - 23) == res for _, pa, res in quadric), "residual intersection is 14 - C^2")
    # quadric cone: a E + 7 f on F_2 with E^2 = -2, E.f = 1, K = -2E - 4f, hyperplane E + 2f
    for a in (1, 2, 3):
        square, canonical = -2 * a * a + 14 * a, -14
        require((square + canonical + 2) // 2 == (a - 1) * (6 - a) and -2 * a + 7 + 2 * a == 7 and -2 * a + 7 >= 0, "cone")
    require(-2 * 4 + 7 < 0, "a = 4 is not a strict transform")
    require(14 > 2 * 6 - 2 and 14 + 1 - 6 == 9 < comb(5, 3), "a septic of arithmetic genus 6 lies on a quadric")
    roots = {p: [s for s in range(p) if (7 * s ** 3 - 7 * s ** 2 + 1) % p == 0] for p in (29, 71, 113)}
    require(roots == {29: [2, 7, 21], 71: [7, 28, 37], 113: [37, 92, 98]}, f"roots of 7s^3 - 7s^2 + 1: {roots}")
    require(comb(13, 6) == 1716 and 6 * 7 * 7 == 294 and 343 * 24 == 8232 and 3 * 343 == 1029 and 1029 // 7 == 147, "counts")
    require(24696 + 175616 == 200312, "residue-level total")
    out["genus_table"] = [list(r) for r in rows]
    out["riemann_hurwitz"] = [list(t) for t in hurwitz]
    out["quadric"] = [[list(q[0]), q[1], q[2]] for q in quadric]
    out["roots"] = {str(p): r for p, r in roots.items()}
    return out


# --------------------------------------------------------------------------
# harness
# --------------------------------------------------------------------------
STAGES = [
    ("custody", stage_custody),
    ("p06_series", stage_p06_series),
    ("p06_identities", stage_p06_identities),
    ("p06_ceiling", stage_p06_ceiling),
    ("p06_lower", stage_p06_lower),
    ("p06_table", stage_p06_table),
    ("p12_lattice", stage_p12_lattice),
    ("p12_census", stage_p12_census),
    ("p12_join", stage_p12_join),
    ("p12_arith", stage_p12_arith),
]
MUTATIONS = [
    ("custody_digest", stage_custody, "a response with another digest is rejected"),
    ("q4_coefficient", stage_p06_identities, "with -7 in place of -8 the printed Q4 is not 240 alpha"),
    ("w6_multiplier", stage_p06_identities, "one changed multiplier leaves the optimal segment at weight six"),
    ("ceiling_target", stage_p06_ceiling, "the weight-twelve identity does not reach the ceiling 438"),
    ("e0_target", stage_p06_ceiling, "the E0 identity does not reach the radius 96/25"),
    ("lower_lambda", stage_p06_lower, "a shifted lambda breaks an inequality of the pole-three witness"),
    ("sturm_bound", stage_p06_lower, "|P| = 69/100 is attained on the circle"),
    ("tail_radius", stage_p06_lower, "on the radius 101/100 the Cauchy bound is not below 1"),
    ("incidence_rule", stage_p12_lattice, "a wrong sign in the rule for pairings 0 and 2 contradicts the lines"),
    ("column_guard", stage_p12_census, "the degree-six column guard rejects every column sum 7"),
    ("key_layout", keys_hold_on_generators, "a transposed pair key is not satisfied by the lines themselves"),
    ("skip_adic", stage_p12_join, "without the congruences modulo 49 the residue-level vectors survive"),
    ("orbit_generators", stage_p12_join, "the torus alone has orbits of size 7"),
]


def max_rss_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024 * 1024) if sys.platform == "darwin" else rss / 1024


def atomic_write_json(path, payload):
    path = Path(path)
    with tempfile.NamedTemporaryFile("w", dir=str(path.parent), prefix=".ckpt_", suffix=".json", delete=False) as fh:
        json.dump(payload, fh, indent=1, sort_keys=True)
        tmp = fh.name
    os.replace(tmp, path)


def stable(obj):
    """Round floats to ten significant digits so that the result digest does not depend on the last bits."""
    if isinstance(obj, float):
        return float(f"{obj:.10g}")
    if isinstance(obj, list):
        return [stable(v) for v in obj]
    if isinstance(obj, dict):
        return {k: stable(v) for k, v in obj.items()}
    return obj


def _alarm(_signum, _frame):
    raise TimeoutError("stage exceeded its time limit")


def run(argv=None, emit=True):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--stage", default="all", choices=["all"] + [name for name, _ in STAGES])
    parser.add_argument("--checkpoint", type=Path, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--stage-timeout", type=int, default=15)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args(argv)
    if args.selftest:
        return selftest()

    t_start = time.perf_counter()
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    ground = str(sp.polys.domains.GROUND_TYPES)
    saved = {}
    if args.resume and args.checkpoint and args.checkpoint.exists():
        data = json.loads(args.checkpoint.read_text())
        if data.get("sha256_prefix") == sha[:16] and data.get("ground_types") == ground:
            saved = data.get("stages", {})
    selected = [s for s in STAGES if args.stage in ("all", s[0])]
    done, resumed = dict(saved), []
    signal.signal(signal.SIGALRM, _alarm)
    for name, fn in selected:
        if name in saved:
            resumed.append(name)
            if emit:
                print(f"[STAGE {name}] RESUMED | saved_time={saved[name]['time']:.3f}s", file=sys.stderr)
            continue
        t0 = time.perf_counter()
        signal.alarm(args.stage_timeout)
        try:
            result = fn()
        finally:
            signal.alarm(0)
        dt = time.perf_counter() - t0
        done[name] = {"result": stable(json.loads(json.dumps(result))), "time": dt}
        if emit:
            print(f"[STAGE {name}] OK | time={dt:.3f}s | maxRSS={max_rss_mb():.2f} MB", file=sys.stderr)
        if args.checkpoint:
            atomic_write_json(args.checkpoint, {"script": SCRIPT_NAME, "sha256_prefix": sha[:16], "ground_types": ground, "stages": done})
    runtime = time.perf_counter() - t_start
    results = {name: done[name]["result"] for name, _ in selected}
    digest = hashlib.sha256(json.dumps(results, sort_keys=True).encode()).hexdigest()
    summary = {
        "script": SCRIPT_NAME,
        "stage": args.stage,
        "ground_types": ground,
        "sha256": sha,
        "resumed": resumed,
        "results": results,
        "results_sha256": digest,
    }
    if emit:
        print(json.dumps(summary, indent=1, sort_keys=True))
        print(
            f"PASS: {SCRIPT_NAME} | stage={args.stage} | ground={ground} | sha256={sha[:16]} | "
            f"results={digest[:16]} | runtime={runtime:.2f}s | maxRSS={max_rss_mb():.1f}MB"
        )
    return 0, summary


def selftest():
    names = [name for name, _ in STAGES]
    with tempfile.TemporaryDirectory() as tmp:
        ckpt = str(Path(tmp) / "ckpt.json")
        _, s1 = run(["--stage", "p06_table", "--checkpoint", ckpt], emit=False)
        require(s1["resumed"] == [], "first run must compute")
        _, s2 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s2["resumed"] == ["p06_table"], "second run must reuse exactly the saved stage")
        _, s3 = run(["--stage", "all", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s3["resumed"] == names, "third run must reuse every stage")
        require(s2["results"] == s3["results"] and s2["results_sha256"] == s3["results_sha256"], "resumed results differ from computed results")
        # A checkpoint written by a different script version must be ignored.
        data = json.loads(Path(ckpt).read_text())
        data["sha256_prefix"] = "0" * 16
        Path(ckpt).write_text(json.dumps(data))
        _, s4 = run(["--stage", "p06_table", "--checkpoint", ckpt, "--resume"], emit=False)
        require(s4["resumed"] == [], "a foreign checkpoint must not be reused")
    print("CHECKPOINT_RESUME_ROUNDTRIP_OK")
    signal.signal(signal.SIGALRM, _alarm)
    for flag, fn, why in MUTATIONS:
        MUT.clear()
        MEMO.clear()
        MUT[flag] = True
        signal.alarm(15)
        try:
            fn()
            caught = None
        except CheckFailure as exc:
            caught = str(exc)
        finally:
            signal.alarm(0)
            MUT.clear()
            MEMO.clear()
        require(caught is not None, f"mutation {flag} was not detected ({why})")
        print(f"MUTATION_DETECTED {flag}: {why} | {caught[:110]}")
    print(f"MUTATION_CONTROLS_OK {len(MUTATIONS)}/{len(MUTATIONS)}")
    return 0, {}


if __name__ == "__main__":
    try:
        code, _ = run()
    except CheckFailure as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    except TimeoutError as exc:
        print(f"FAIL: {SCRIPT_NAME} | {exc}", file=sys.stderr)
        code = 1
    sys.exit(code)
