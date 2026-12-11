#!/usr/bin/env python3
"""Cross-family audit verifier for Wave 14 `5.6 Pro` Swarm Batch A (W14-P01 .. W14-P06).

The verifier is standalone and read-only. It does the following:

* checks custody: SHA-256 and byte sizes of the six responses, the six prompts, the
  manifest, the archive files and the pinned controls it cites;
* checks line anchors that bind every transcribed claim to the response bytes;
* independently recomputes the key numerical and symbolic witnesses of each probe;
* runs mutation controls under ``--selftest``.

It writes nothing outside a ``tempfile.TemporaryDirectory()``, apart from an optional
``--checkpoint`` JSON file at a path the caller gives.

Run from the repository root:

    SYMPY_GROUND_TYPES=python uv run --offline --with sympy python3 -B \
        attacks/checks/opus_audit_w14_p01_p06_check.py [--stage NAME ...] \
        [--checkpoint FILE [--resume]] [--selftest]

Stages: custody p01 p02 p03 p04 p05 p06 hygiene. Each stage runs under signal.alarm(15).
"""

import argparse
import cmath
import copy
import functools
import hashlib
import itertools
import json
import math
import os
import signal
import sys
import tempfile
import time
import warnings
from contextlib import contextmanager
from fractions import Fraction as Fr
from pathlib import Path

warnings.filterwarnings("ignore")

ROOT = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
ALARM_SECONDS = 15
STAGES = ["custody", "p01", "p02", "p03", "p04", "p05", "p06", "hygiene"]


class CheckFailure(Exception):
    pass


class StageTimeout(Exception):
    pass


COUNTER = {"checks": 0, "executed": 0}


def require(cond, msg):
    COUNTER["checks"] += 1
    if not cond:
        raise CheckFailure(msg)


def near(a, b, rel=0.0, ab=0.0):
    a, b = float(a), float(b)
    return abs(a - b) <= max(ab, rel * max(abs(a), abs(b)))


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def read_lines(path):
    return Path(path).read_text(encoding="utf-8").split("\n")


# ---------------------------------------------------------------------------------
# Custody data
# ---------------------------------------------------------------------------------

OUT = "attacks/wave-14/private-response-archive/"
PRM = "attacks/wave-14/web_ui_prompts/"
ARC = "statements_only/statements_only/"

RESPONSES = {
    "P01": (OUT + "prompt_w14_p01_response.md", 22256, "faf335b0ffd2cb3199b9affdf30eda203b6205a4b77e78b3efd4eb15e7c8ce1f"),
    "P02": (OUT + "prompt_w14_p02_response.md", 27396, "330ecc31ce2baf2aa44b313b79ce594933bd60e3131e0991cfbfb38213dd6d16"),
    "P03": (OUT + "prompt_w14_p03_response.md", 22761, "ea63118e5fb6f843e497921957b4191fa6044b9f4b863157c4157fed3661cddf"),
    "P04": (OUT + "prompt_w14_p04_response.md", 28167, "356e5fd8d0bd35840c5efcb2d6d580bebb05ca50269690c40902ad7c4e4ed4bf"),
    "P05": (OUT + "prompt_w14_p05_response.md", 21561, "10d39c318d87960a30faf91dd88f749c1ed9b9cb1e7a2e181dcd93289c0ed35d"),
    "P06": (OUT + "prompt_w14_p06_response.md", 27872, "055e8d99e6e282c1c0fb139f6eca8a8c1c0473767ceea88c8aaaef64e4e1e738"),
}

PROMPTS = {
    "P01": (PRM + "prompt_w14_p01_56pro_genus_three_stable_model_and_pointed_forms.md", 5054, "211a3c242470392f20c33a80a3dd27a6b4d059750081f815a0fe875c0deed23b"),
    "P02": (PRM + "prompt_w14_p02_56pro_top_form_multipliers_and_abelian_periods.md", 5107, "c45b4476873141d88e63580fe33d61b66e6e29d715fe8d5d9b8e095e77263f05"),
    "P03": (PRM + "prompt_w14_p03_56pro_familywise_disc_psi_slopes_at_nodes.md", 5091, "a13616f520b8cd99e9ebfc35a132f2d2f0a4bdc43dbab1a6099bc59e4afdb209"),
    "P04": (PRM + "prompt_w14_p04_56pro_common_denominator_log_forms_and_node_necks.md", 5022, "024d8c38c0c3a4e53d31b095c8f0fe1fa44974d35c4d08fdbc03dfcc2930a87f"),
    "P05": (PRM + "prompt_w14_p05_56pro_artin_s4_and_two_icosahedral_fields.md", 6122, "da2e73ae3ff103efd218b73d9c622795084a96705594e9726875cb2f0c8562cd"),
    "P06": (PRM + "prompt_w14_p06_56pro_dedekind_compositum_virtual_characters_and_zeros.md", 4152, "bd1a9f0b01ed06f1e35d312ec9b69a885847e36e23bef255abca7cf025264a2a"),
}

MANIFEST = ("attacks/wave-14/w14_56pro_swarm_manifest_astra.md", 25275, "1e5f1e8c96c024312fea99bc49fdf1179b4c078e596dfb9b2a8a8e0132c06e93")

ARCHIVE = {
    "BogomolovMiyaokaYau.lean": (15849, "260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70"),
    "SharpMordellConjecture.lean": (38340, "2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283"),
    "HeightConjecture.lean": (14124, "0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1"),
    "LangSilvermanConjecture.lean": (16864, "2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1"),
    "ArtinHolomorphy.lean": (2507, "0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84"),
    "DedekindConjecture.lean": (848, "80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4"),
    "BombieriLangHeights.lean": (19290, "4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d"),
}

CONTROLS = {
    "attacks/lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean": (273623, "e786ae4c8ab9f992e8e752672cf779994d7dc3912fe6109436d1df537352b9c1"),
    "attacks/wave-12/astra_w12_remaining_disc_to_forms_lean.md": (27195, "3a4cf57d1b2a719601fc37ba315e74cfc0d000b565a81d19a72a54a2774bd7df"),
    "attacks/wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md": (70184, "2f473ee56a1c10a9fce652ce155f101524fe5d48c614f51cecb32a701f3b258e"),
    "attacks/wave-12/fable_audit_w12_p01_p08_swarm.md": (37849, "c9d472b6c2fbed708521984e60ca5a036b0947172851b53159716fa3a09c5f0e"),
    "attacks/wave-11/fable_audit_w11_p01_p06_swarm.md": (30534, "e792031ef61815be29b2c66d65372c9d467256921ea6fbd82f60dea4d19af447"),
    "attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md": (51223, "6897b442ea42d3e64ac71e2807bc64e12fb8fa606e98b5cdee705410db58d797"),
    "attacks/wave-10/fable_audit_w10_05_06.md": (50637, "3f54e83fb2492f7850147b9a9ee1dd24cf21b79e49b6bc5385b100744224ec1f"),
    "attacks/wave-10/fable_meet_the_integers_core_definition.md": (46941, "b05a6522cf6a9ddb26c773eba0369f34f6e9fd04d524aab1538fed35aa09ef3f"),
}

ARCHIVE_ANCHORS = [
    ("BogomolovMiyaokaYau.lean", 108, "def IsDualising"), ("BogomolovMiyaokaYau.lean", 111, "def IsNodal"),
    ("BogomolovMiyaokaYau.lean", 146, "structure IsModel"), ("BogomolovMiyaokaYau.lean", 158, "def IsStable"),
    ("BogomolovMiyaokaYau.lean", 166, "def wedgeNorm"), ("BogomolovMiyaokaYau.lean", 171, "def GlobalSections"),
    ("BogomolovMiyaokaYau.lean", 174, "structure IsFrame"), ("BogomolovMiyaokaYau.lean", 182, "def wedgeIndex"),
    ("BogomolovMiyaokaYau.lean", 185, "def detDegree"), ("BogomolovMiyaokaYau.lean", 213, "def IsNode"),
    ("BogomolovMiyaokaYau.lean", 222, "def IsThick (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode f y (π ^ m)"),
    ("BogomolovMiyaokaYau.lean", 224, "def Node"), ("BogomolovMiyaokaYau.lean", 242, "def nu"),
    ("BogomolovMiyaokaYau.lean", 245, "def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)"),
    ("BogomolovMiyaokaYau.lean", 247, "def tau : ℝ := sInf (insert (2 * C.genus - 2 : ℝ)"),
    ("BogomolovMiyaokaYau.lean", 250, "def nodeSum"),
    ("BogomolovMiyaokaYau.lean", 251, "q.1.2 * Real.log (Ideal.absNorm P.asIdeal)"),
    ("BogomolovMiyaokaYau.lean", 271, "def RankEq"), ("BogomolovMiyaokaYau.lean", 280, "def BoundsWith"),
    ("BogomolovMiyaokaYau.lean", 285, "(1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A"),
    ("BogomolovMiyaokaYau.lean", 286, "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A"),
    ("BogomolovMiyaokaYau.lean", 287, "(tau C l + ε) * N l + A"),
    ("BogomolovMiyaokaYau.lean", 288, "((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A"),
    ("BogomolovMiyaokaYau.lean", 300, "def GlobalModel"),
    ("SharpMordellConjecture.lean", 44, "def IsPointedCurve"), ("SharpMordellConjecture.lean", 47, "def IsDisc"),
    ("SharpMordellConjecture.lean", 91, "def IsIntegralForm"), ("SharpMordellConjecture.lean", 95, "def HasUnitMass"),
    ("SharpMordellConjecture.lean", 99, "def FormsLe"), ("SharpMordellConjecture.lean", 178, "def IsDivisorDisc"),
    ("SharpMordellConjecture.lean", 188, "def DivisorHeightLe"), ("SharpMordellConjecture.lean", 218, "def IsPolarForm"),
    ("SharpMordellConjecture.lean", 222, "def PolarFormsLe"), ("SharpMordellConjecture.lean", 332, "structure Pair"),
    ("SharpMordellConjecture.lean", 381, "def PairHeightAt"), ("SharpMordellConjecture.lean", 385, "def PoleHeightAt"),
    ("SharpMordellConjecture.lean", 604, "def PointedFamily.HasHeight"), ("SharpMordellConjecture.lean", 638, "def Pair.DiscLe"),
    ("SharpMordellConjecture.lean", 644, "def ForHeights"),
    ("SharpMordellConjecture.lean", 649, "def WeilOfDiscs : Prop := ∀ g n, 2 < 2 * g + n"),
    ("SharpMordellConjecture.lean", 651, "def DiscsOfWeil : Prop := ∀ g n, 2 < 2 * g + n"),
    ("SharpMordellConjecture.lean", 727, "def discHeight"),
    ("SharpMordellConjecture.lean", 729, "def DiscIsPsi : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n"),
    ("SharpMordellConjecture.lean", 759, "def Least"),
    ("HeightConjecture.lean", 17, "structure TopFormModel"), ("HeightConjecture.lean", 30, "def archSqNorm"),
    ("HeightConjecture.lean", 189, "def multipliers"), ("HeightConjecture.lean", 282, "def stableHeight"),
    ("LangSilvermanConjecture.lean", 75, "def finLogNorm"), ("LangSilvermanConjecture.lean", 90, "def relFaltingsHeight"),
    ("LangSilvermanConjecture.lean", 270, "def IsSemistable"), ("LangSilvermanConjecture.lean", 306, "structure Embedding"),
    ("LangSilvermanConjecture.lean", 322, "def Generates"), ("LangSilvermanConjecture.lean", 330, "def Embedding.canon"),
    ("LangSilvermanConjecture.lean", 335, "def Below (A : AbelianVariety K) (H : ℝ) : Prop := 1 ≤ H ∧"),
    ("LangSilvermanConjecture.lean", 352, "def ForAllData"), ("LangSilvermanConjecture.lean", 355, "def LangSilverman"),
    ("ArtinHolomorphy.lean", 27, "def inertiaInvariants"), ("ArtinHolomorphy.lean", 34, "def IsEulerFactor"),
    ("ArtinHolomorphy.lean", 42, "def ArtinConjecture"),
    ("DedekindConjecture.lean", 10, "def Quotient"), ("DedekindConjecture.lean", 15, "def Compositum"),
    ("DedekindConjecture.lean", 22, "def Statement : Prop := Quotient ∧ Compositum"),
    ("BombieriLangHeights.lean", 96, "def UnitOff"), ("BombieriLangHeights.lean", 100, "noncomputable def logJacobian"),
    ("BombieriLangHeights.lean", 102, "def IsLogForm"), ("BombieriLangHeights.lean", 156, "def IsDivisorialForm"),
]

CONTROL_ANCHORS = [
    ("attacks/wave-10/fable_meet_the_integers_core_definition.md", 201, ["1.3105329259", "4.861491"]),
    ("attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md", 268, ["-0.929913", "-0.768210"]),
    ("attacks/wave-11/fable_w11_core_hybrid_shtukas_and_t1.md", 311, ["6751/2500", "495"]),
    ("attacks/wave-11/fable_audit_w11_p01_p06_swarm.md", 41, ["7.0814226324", "1.9672169472", "7.9326642303"]),
    ("attacks/wave-10/fable_audit_w10_05_06.md", 63, ["2+8m", "-8m", "VERIFIED"]),
    ("attacks/wave-12/fable_audit_w12_p01_p08_swarm.md", 119, [r"H^0(\mathcal X,\omega^{\otimes m})", "VERIFIED"]),
    ("attacks/wave-12/gateb_lean_audit_w12_m81_m83_m87_m88_fable.md", 15, ["#88", "PASS"]),
    ("attacks/lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean", 3826, ["theorem pairHeightAt_to_poleHeightAt"]),
    ("attacks/lean_direct/DirectArrow_W12_AllDiscToForms_RemainingPairs.lean", 3827, ["PairHeightAt g n r ε B → PoleHeightAt g n r ε (B+4*r)"]),
    ("attacks/wave-12/astra_w12_remaining_disc_to_forms_lean.md", 19, ["normalized window minus its marked value is a unit"]),
    ("attacks/wave-12/astra_w12_remaining_disc_to_forms_lean.md", 154, ["Real.log (256 / Real.pi) / 2"]),
]

RESPONSE_ANCHORS = {
    "P01": [
        (112, "779384557568"), (113, r"2^{12}\cdot19\cdot223\cdot44909"), (123, "84a^5"),
        (128, "(9,9)"), (128, "218"), (128, "nonsplit"), (129, "(214,111)"), (129, "10472"), (129, r"\sqrt{73}=\pm96"),
        (130, "(24326,22454)"), (130, "1831098983"), (130, "39841"), (130, "32119"),
        (174, r"\delta_\infty(v)=1-4u^3v-7u^6"), (455, r"\frac{4\pi\,2^k}{4(1/10)^7}"), (471, "(1/10)^{-7/2}"),
        (510, "-1024q^7+320q^3-1280q^2+1024q-1"), (527, r"\frac{29}{200}"),
        (536, "0.002680028320221774"), (538, r"1.126950982106120\times10^{13}"),
        (539, r"1.539650108521462\times10^{-6}"), (541, r"2.017459618740241\times10^{51}"),
        (561, r"-124.0556067654320<\kappa<43.43707731850789"),
        (573, "7.83302665&0.80845008&0.14644534"), (574, "0.80845008&4.66435746&0.30240967"),
        (575, "0.14644534&0.30240967&7.95801108"), (583, "16.87866"), (583, "16.85439"), (583, "16.92760"),
        (584, "36347.41"), (585, "72998.90"), (585, "72611.79"), (585, "73846.93"), (586, "-7.67483"),
        (615, r"=4-\frac{4}{3}"), (640, r"\log190279433"), (641, "19.06400424970470"),
        (648, "114.3840254982282"), (649, "285.9600637455705"), (650, "69.90134891558390"), (651, "196.9947105802819"),
        (674, "y=-x-x^2-2x^3-5x^4-14x^5-42x^6-131x^7"), (681, "1+2x+6x^2+20x^3+70x^4+252x^5"), (682, "+924x^6+3430x^7"),
        (705, r"\phi=\frac{y+1-x-x^2-2x^3}{x^4}"), (722, r"B=x\bigl(7x^6-1+P_3'(x)z\bigr)-4nz"),
        (748, r"a=x^5\phi^{14}"), (749, r"b=10000\,B\phi^{14}"), (762, "0.6283190023263924"), (829, "-0.67361"),
        (859, "1.855624012913367"), (876, "-0.3091105172963988"), (929, "2.074145939018801"),
    ],
    "P02": [
        (222, "1.10243939899658277277944937549554344"), (228, "2.20487879799316554555889875099108689"),
        (235, "4.86149051383978651661388454234536546"), (244, "-0.790672540491550536189350992211"),
        (299, "-1.31053292591150951825227508330"), (307, r"\log2+\frac12\log\pi"),
        (333, "4x^3-4x^2-40x-79"), (339, r"\Delta=-11^5"), (339, "c_4=496"), (339, "c_6=20008"),
        (363, r"Y^2=4X^3-\frac{124}{3}X-\frac{2501}{27}"), (405, "4.01297482487206108863615745725009254"),
        (411, "1.26920930427955342168879461675454730"), (417, "1.45881661693849522933088961290367525"),
        (425, "1.14939010612325238068762821217659493"), (434, "1.85154362345595931770800671182524888"),
        (442, "4(x-5)^2(x-2)"), (445, r"\((5,5)\)"), (465, "-0.308009841118403064689014261459"),
        (532, "23.63409001615423153663267456686516417"), (567, "-2.62106585182301903650455016661"),
        (613, "x^6+2x^5+3x^4+4x^3-x^2-2x+1"), (619, r"2^{12}\cdot277"), (751, "M_0M_2-|M_1|^2"),
        (796, "(x-22)^2(x+1)(x+123)(x^2-78x+12)"), (803, "(22,101)"),
        (976, "-1.3105329259115095183"), (976, "-0.7381679829868094312"), (977, "-0.3080098411184030647"),
        (977, "0.2643551018062970224"), (978, "-2.6210658518230190365"), (978, "-1.4763359659736188624"),
        (1000, r"\frac{6751}{2500}"), (1002, r"\frac{165}{32}"), (1016, "-0.4100523927752135157"),
        (1018, "-0.2483499775463945909"), (1033, "0.03226000033271273599"), (1042, "0.0005045410390592955"),
        (1107, r"\frac94,-\frac{21}{8}"), (1115, r"\frac{12769}{7056}"), (1116, r"\frac{900271}{592704}"),
        (1140, "(X^2+2Z^2)^2"), (1141, "4XZ(X^2-2Z^2)"), (1149, r"\log12"),
        (1156, "0.84306351722356727477"), (1158, "0.96403854881443886631"), (1162, "0.91304"),
        (1167, r"2^{\operatorname{ack}(32,1)}"),
    ],
    "P03": [
        (64, r"false: \(2<2\)"), (65, r"true: \(3<4\)"), (66, r"true: \(3<5\)"), (87, "y^2=x(x-1)(x-s^2)"),
        (99, "Y^2=X(X-v^2)(X-1)"), (132, r"\frac{s^4}{4}(1+O(s^2))"),
        (161, r"e_0=4,\qquad e_{\pm1}=2,\qquad e_\infty=4"), (213, r"\frac{\lambda}{x},"),
        (260, "(1,x,y,s^3,sx)"), (297, r"u^2-u-(1+\lambda)uz^2+\lambda z^4=0"),
        (303, r"x=z^{-2}+(1+\lambda)-\lambda z^2"), (304, r"+\lambda(1+\lambda)z^4"),
        (305, r"-\lambda(\lambda^2+3\lambda+1)z^6"), (369, r"c_4=16(\lambda^2-\lambda+1)"),
        (371, r"\Delta=16\lambda^2(1-\lambda)^2"), (417, r"\frac{x(x-a)(x+b)}{a^3}"),
        (528, "Y^2=X^5+X+v^{10}"), (542, "D(t)=256t^5+3125"), (548, "D(s)=256s^{40}+3125"),
        (636, r"r^5=\frac14,\qquad t_*=-5r^4"), (652, r"10r^3\xi^2+10r^2\xi^3+5r\xi^4+\xi^5"),
        (660, r"\xi=\eta-\frac{\tau}{20r^3}"), (701, "u^4=u^5+tuz^8+z^{10}"),
        (707, "u=1-tz^8-z^{10}+O(z^{16})"), (719, r"x^2=z^{-4}-2tz^4+\cdots"), (721, r"x^3=z^{-6}-3tz^2+\cdots"),
        (865, r"-\frac12\log(-\log|q|)"),
    ],
    "P04": [
        (76, "2.200223779"), (144, r"\frac1{15}"), (152, r"\frac{14}{15}16^k"),
        (284, r"\frac{\pi}{256}|\mu|^2|\eta(0)|^{2/m}\le1"), (376, "x=-y^2-y^6+O(y^{10})"),
        (377, r"-(1+3y^4+O(y^8))\,dy"), (396, r"3\pi\epsilon^{2/3}"), (402, r"(1+t^2-6t^4-7t^6+\cdots)(dt)^3"),
        (508, r"\operatorname{logJac}(x^2y,xy)=\frac1{xy}"), (679, r"\frac{\pi^2}{65536}"),
        (718, r"\frac{\pi^2}{32768}"), (829, r"2\pi\log\frac1{|q|}"), (851, r"\frac{\pi}{1-p/m}"),
        (923, r"2\pi(1-|q|^2)"), (978, r"m_q'\;=\;e\,m_q"), (1086, r"\frac{2\pi}{\log(1/|q|)}"),
        (1173, "2*pi**2*R**6"),
    ],
    "P05": [
        (13, "f_S(x)&=x^4-x-1"), (14, "f_M(x)&=x^5-x^4+2x^2-2x+2"), (15, "f_R(x)&=x^5-11x^3-5x^2+18x+9"),
        (24, "18496=136^2"), (25, "111767184=10572^2"), (31, r"\beta=\frac{a^4-3a^3-2a^2+a-3}{6}"),
        (39, "=1762^2"), (40, "3104644"), (67, "x^4(x+1)"), (68, "(x+2)^3(x^2-7x-4)"),
        (71, "(x+415)^3(x^2-364x-74)"), (77, "(x-1)x^2(x^2+x-1)"),
        (173, "37,41,59,67,71,79,89"), (174, "11,31,43,47,61,73,101"),
        (204, r"3^\dagger,31,37,61,79"), (205, "17,29,47,67,71,83"),
        (263, "w_M=21x^4+5x^3+23x^2+17x+3"), (272, "[3,17,23,5,21]"), (273, "[15,13,23,21,20]"),
        (274, "[20,19,6,9,21]"), (275, "[13,0,23,15,13]"), (282, r"V_5\equiv14\pmod{25}"),
        (294, "w_R=20x^4+x^3+15x^2+12x+11"), (303, "[11,12,15,1,20]"), (304, "[20,20,5,3,16]"),
        (305, "[21,10,10,1,18]"), (306, "[23,7,20,20,21]"), (313, r"V_5\equiv22\pmod{25}"),
        (341, r"\sigma=(2\,3)(4\,5)"), (373, r"\det(1-T\sigma\mid V^I)=1+T"),
        (416, "2,3,5,19,31,43,47"), (417, "7,11,13,23,29,41,59,61,89,97"), (418, "17,37,53,67,79"),
        (419, "71,73,101"), (427, "2,3,5,17,19,31,37,43,47,53,67,79"),
        (493, r"\operatorname{mult}_{1}(\rho\otimes\rho)=3"), (534, "(2+8m,-8m)"),
        (551, r"5A_M&=\{3,13,19,29,53,83\}"), (552, r"5B_M&=\{5,7,23,97\}"),
        (567, r"5A_R&=\{5,11,23,41,53,59,97\}"), (568, r"5B_R&=\{7,13,19,43,73,89,101\}"),
    ],
    "P06": [
        (207, "m_{a,b,c}"), (228, r"\Theta=\chi_{60}+\chi_{120}"), (263, "P_2(T)=P_3(T)=P_5(T)=1"),
        (317, r"L(s,\chi_{12})L(s,\chi_{24})"), (413, r"\Theta=V_++2V_-"),
        (447, "(1+T+T^2)(1-T+T^2)^2"), (448, "(1-T^2)^3"), (449, "(1+T+T^2)^3"), (450, "(1-T)^6"),
        (451, "(1-T)^2(1+T)^4"), (474, r"P_{\Theta,2}(T)=1."), (488, r"P_{\Theta,3}(T)=1."),
        (512, r"P_{\Theta,5}(T)=1-T^2."), (628, r"\pi_{C_3}=1+3+3'+2\cdot4+5"), (634, r"\Theta=3+3'+5."),
        (655, "(1-T)^{11}"), (656, "(1-T)^5(1+T)^6"), (657, "(1-T)^3(1+T+T^2)^4"), (658, "(1-T)(1-T^5)^2"),
        (665, "=1+T+T^2+T^3+T^4"), (674, r"\(3\) | \(5\)"), (675, r"\(11\) | \(1+1+3\)"),
        (676, r"\(37\) | \(1+2+2\)"), (677, r"\(691\) | \(1+1+1+1+1\)"),
        (719, r"P_{\Theta,2}(T)=1+T+T^2."), (752, r"P_{\Theta,17}(T)=(1+T)^2(1-T)."),
        (837, r"R_m(T)=\frac{1+T^m}{1-T^m}"), (865, "1+2T^m+2T^{2m}+2T^{3m}"),
        (967, r"\frac{2mT^{m-1}}{1-T^{2m}}"), (996, "-2m,&n/m"), (1069, r"-8\quad\text{on }C_+"),
        (1071, r"+8\quad\text{on }C_-"),
    ],
}


def check_digest(rel, size, digest, root=ROOT):
    data = (Path(root) / rel).read_bytes()
    require(len(data) == size, f"size mismatch for {rel}: {len(data)} != {size}")
    require(sha256_bytes(data) == digest, f"SHA-256 mismatch for {rel}")


def check_anchors(lines, anchors, label):
    for line, token in anchors:
        require(1 <= line <= len(lines) and token in lines[line - 1], f"{label}: anchor L{line} missing token {token!r}")


def stage_custody():
    for key, (rel, size, digest) in RESPONSES.items():
        check_digest(rel, size, digest)
    manifest_text = (ROOT / MANIFEST[0]).read_text(encoding="utf-8")
    check_digest(*MANIFEST)
    for key, (rel, size, digest) in PROMPTS.items():
        check_digest(rel, size, digest)
        require(digest in manifest_text, f"prompt digest of {key} not recorded in the manifest")
    for name, (size, digest) in ARCHIVE.items():
        check_digest(ARC + name, size, digest)
    for rel, (size, digest) in CONTROLS.items():
        check_digest(rel, size, digest)
    cache = {}
    for name, line, token in ARCHIVE_ANCHORS:
        lines = cache.setdefault(name, read_lines(ROOT / ARC / name))
        check_anchors(lines, [(line, token)], name)
    for rel, line, tokens in CONTROL_ANCHORS:
        lines = cache.setdefault(rel, read_lines(ROOT / rel))
        check_anchors(lines, [(line, t) for t in tokens], rel)
    n = 0
    for key, anchors in RESPONSE_ANCHORS.items():
        check_anchors(read_lines(ROOT / RESPONSES[key][0]), anchors, key)
        n += len(anchors)
    for key, anchors in DERIVED_ANCHORS().items():
        check_anchors(read_lines(ROOT / RESPONSES[key][0]), anchors, key)
        n += len(anchors)
    return {"responses": 6, "prompts": 6, "archive_files": len(ARCHIVE), "controls": len(CONTROLS),
            "archive_anchors": len(ARCHIVE_ANCHORS), "response_anchors": n}


# ---------------------------------------------------------------------------------
# Small exact helpers: polynomials over Z/m (low-first lists) and truncated series
# ---------------------------------------------------------------------------------

def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pnorm(a, m):
    return ptrim([c % m for c in a])


def padd(a, b, m):
    n = max(len(a), len(b))
    return pnorm([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)], m)


def psub(a, b, m):
    n = max(len(a), len(b))
    return pnorm([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)], m)


def pmul(a, b, m=None):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return pnorm(r, m) if m else ptrim(r)


def prem(a, f, m):
    a = pnorm(a, m)
    df = len(f) - 1
    inv = pow(f[-1] % m, -1, m)
    while a and len(a) - 1 >= df:
        c = a[-1] * inv % m
        sh = len(a) - 1 - df
        for i, y in enumerate(f):
            a[sh + i] = (a[sh + i] - c * y) % m
        a = ptrim(a)
    return a


def pdivmod(a, b, p):
    a = pnorm(a, p)
    b = pnorm(b, p)
    q = [0] * max(1, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while a and len(a) >= len(b):
        c = a[-1] * inv % p
        sh = len(a) - len(b)
        q[sh] = c
        for i, y in enumerate(b):
            a[sh + i] = (a[sh + i] - c * y) % p
        a = ptrim(a)
    return ptrim(q), a


def pgcd(a, b, p):
    a, b = pnorm(a, p), pnorm(b, p)
    while b:
        a, b = b, pdivmod(a, b, p)[1]
    if a:
        inv = pow(a[-1], -1, p)
        a = [c * inv % p for c in a]
    return a


def pderiv(a):
    return ptrim([i * a[i] for i in range(1, len(a))])


def ppowmod(base, e, f, m):
    result, b = [1], prem(base, f, m)
    while e:
        if e & 1:
            result = prem(pmul(result, b, m), f, m)
        b = prem(pmul(b, b, m), f, m)
        e >>= 1
    return result


def peval_elem(poly, elem, f, m):
    acc = []
    for c in reversed(poly):
        acc = padd(prem(pmul(acc, elem, m), f, m), [c], m)
    return acc


def factor_pattern(f, p):
    """Degrees of the irreducible factors of f mod p, or None when f mod p is not squarefree."""
    g = pnorm(f, p)
    inv = pow(g[-1], -1, p)
    g = [c * inv % p for c in g]
    if len(pgcd(g, pderiv(g), p)) > 1:
        return None
    pattern, h, d = [], [0, 1], 0
    while len(g) > 1:
        d += 1
        if 2 * d > len(g) - 1:
            pattern.append(len(g) - 1)
            break
        h = ppowmod(h, p, g, p)
        c = pgcd(g, psub(h, [0, 1], p), p)
        if len(c) > 1:
            pattern += [d] * ((len(c) - 1) // d)
            g = pdivmod(g, c, p)[0]
            h = prem(h, g, p)
    return tuple(sorted(pattern))


def has_root_mod(f, p):
    return any(sum(c * pow(x, i, p) for i, c in enumerate(f)) % p == 0 for x in range(p))


def dedekind_maximal(f, p, factors):
    """Dedekind criterion. factors: [(monic integer lift low-first, exponent)] of f mod p."""
    prod = [1]
    for g, e in factors:
        for _ in range(e):
            prod = pmul(prod, g)
    n = max(len(f), len(prod))
    diff = [(f[i] if i < len(f) else 0) - (prod[i] if i < len(prod) else 0) for i in range(n)]
    require(all(c % p == 0 for c in diff), f"claimed factorization of f mod {p} is wrong")
    for g, _ in factors:
        require(len(g) <= 2 or not has_root_mod(g, p), f"claimed irreducible factor mod {p} has a root")
    big_f = pnorm([c // p for c in diff], p)
    return all(not (e >= 2 and prem(big_f, g, p) == []) for g, e in factors)


def pi_primes(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def smul(a, b, n):
    r = [Fr(0)] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[: n - i]):
                r[i + j] += x * y
    return r


def sinv(a, n):
    r = [Fr(0)] * n
    r[0] = Fr(1) / a[0]
    for k in range(1, n):
        r[k] = -sum(a[i] * r[k - i] for i in range(1, min(k, len(a) - 1) + 1)) / a[0]
    return r


def spow(a, e, n):
    r = [Fr(1)] + [Fr(0)] * (n - 1)
    for _ in range(e):
        r = smul(r, a, n)
    return r


def sderiv(a):
    return [i * a[i] for i in range(1, len(a))] + [Fr(0)]


# ---------------------------------------------------------------------------------
# Plane quadrature for integrals of |...|/|F| over C (smooth partition of unity)
# ---------------------------------------------------------------------------------

@functools.lru_cache(maxsize=None)
def gauss_legendre01(n):
    xs, ws = [], []
    for i in range(1, n + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3, p2 = p2, p1
                p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1)
            z1, z = z, z - p1 / pp
            if abs(z - z1) < 1e-15:
                break
        xs.append((1 - z) / 2)
        ws.append(1.0 / ((1 - z * z) * pp * pp))
    return tuple(xs), tuple(ws)


def sstep(t):
    if t <= 0:
        return 0.0
    if t >= 1:
        return 1.0
    a, b = math.exp(-1.0 / t), math.exp(-1.0 / (1.0 - t))
    return a / (a + b)


def plane_integrals(coeffs_low, func, nfun, nr=160, nt=256, nd=40, ndt=96, no=96):
    import mpmath as mp
    hi = list(reversed(coeffs_low))
    lc = abs(hi[0])
    roots = [complex(r) for r in mp.polyroots(hi, maxsteps=400, extraprec=200)]
    dmin = min(abs(a - b) for a, b in itertools.combinations(roots, 2))
    r1 = 0.45 * dmin
    r0 = 0.1 * r1
    big0 = max(abs(r) for r in roots) + r1 + 0.5
    big1 = 2 * big0

    def absf(z):
        v = lc
        for r in roots:
            v *= abs(z - r)
        return v

    def bump(z):
        for r in roots:
            d = abs(z - r)
            if d < r1:
                return 1.0 - sstep((d - r0) / (r1 - r0))
        return 0.0

    tot = [0j] * nfun
    xs, ws = gauss_legendre01(nd)
    for r in roots:
        for t, w in zip(xs, ws):
            rho = r1 * t * t
            wt = 2 * r1 * t * w * rho * (1.0 - sstep((rho - r0) / (r1 - r0))) * (2 * math.pi / ndt)
            if wt == 0:
                continue
            for k in range(ndt):
                z = r + rho * cmath.exp(2j * math.pi * (k + 0.5) / ndt)
                vals = func(z, absf(z))
                for i in range(nfun):
                    tot[i] += vals[i] * wt
    xs, ws = gauss_legendre01(nr)
    for s_, w in zip(xs, ws):
        rr = big1 * s_
        base = big1 * w * rr * (2 * math.pi / nt) * (1.0 - sstep((rr - big0) / (big1 - big0)))
        if base == 0:
            continue
        for k in range(nt):
            z = rr * cmath.exp(2j * math.pi * k / nt)
            b = 1.0 - bump(z)
            if b:
                vals = func(z, absf(z))
                for i in range(nfun):
                    tot[i] += vals[i] * base * b
    xs, ws = gauss_legendre01(no)
    for t, w in zip(xs, ws):
        rr = big0 / (t * t)
        base = 2 * big0 * big0 * t ** -5 * w * (2 * math.pi / nt) * sstep((rr - big0) / (big1 - big0))
        if base == 0:
            continue
        for k in range(nt):
            z = rr * cmath.exp(2j * math.pi * k / nt)
            vals = func(z, absf(z))
            for i in range(nfun):
                tot[i] += vals[i] * base
    return tot, roots


# ---------------------------------------------------------------------------------
# P01: genus-three curve y^2 + y = x^7 - x
# ---------------------------------------------------------------------------------

P01_CLAIMS = {
    "disc": 779384557568, "disc_fac": {2: 12, 19: 1, 223: 1, 44909: 1},
    "nodes": {19: {"pt": (9, 9), "alpha": 218, "Fa": 15, "c": 14, "split": False},
              223: {"pt": (214, 111), "alpha": 10472, "Fa": 62, "c": 73, "split": True, "sqrt": 96},
              44909: {"pt": (24326, 22454), "alpha": 1831098983, "Fa": 39841, "c": 32119, "split": False}},
    "R_low": [-1, 1024, -1280, 320, 0, 0, 0, -1024],
    "L2": 1.539650108521462e-6, "w1_low": 0.002680028320221774, "w1_up": 1.126950982106120e13,
    "w2_up": 2.017459618740241e51, "kappa": (-124.0556067654320, 43.43707731850789),
    "nodes_product": 190279433, "delta": 19.06400424970470,
    "rhs": (114.3840254982282, 285.9600637455705, 69.90134891558390, 196.9947105802819),
    "rhs_coeff": (Fr(6), Fr(15), Fr(11, 3), Fr(31, 3)), "tau": Fr(8, 3), "nu": 1,
    "G_num": ((7.83302665, 0.80845008, 0.14644534), (0.80845008, 4.66435746, 0.30240967), (0.14644534, 0.30240967, 7.95801108)),
    "w1_num": 16.87866, "w1_rng": (16.85439, 16.92760), "idprod": 72998.90, "idprod_rng": (72611.79, 73846.93),
    "chosen_prod": 36347.41, "kappa_heur": -7.67483, "h1": -0.67361,
    "yser": [0, -1, -1, -2, -5, -14, -42, -131], "zinv": [1, 2, 6, 20, 70, 252, 924, 3430],
    "mass": 0.6283190023263924, "A20": 1.855624012913367, "forms1": -0.3091105172963988, "forms2": 2.074145939018801,
    "orders": {"x": -2, "y": -7, "phi": 1, "B": -14, "a": 4, "b": 0}, "phi_pole_P": 4, "num_zero_Q": 4,
}


@functools.lru_cache(maxsize=None)
def compute_p01():
    import mpmath as mp
    import sympy as sp
    mp.mp.dps = 30
    out = {}
    x, s, u, v, X, Y = sp.symbols("x s u v X Y")
    F = 4 * x**7 - 4 * x + 1
    out["disc"] = int(sp.discriminant(F, x))
    out["disc_fac"] = {int(k): int(e) for k, e in sp.factorint(out["disc"]).items()}
    Fl, dF = [1, -4, 0, 0, 0, 0, 0, 4], [-4, 0, 0, 0, 0, 0, 28]

    def ev(poly, t, m=None):
        r = 0
        for c in reversed(poly):
            r = r * t + c
            if m:
                r %= m
        return r

    nodes = {}
    for p in (19, 223, 44909):
        g = pgcd(Fl, dF, p)
        a = 7 * pow(24, -1, p) % p
        p2 = p * p
        alpha = (a - ev(dF, a, p2) * pow(168 * pow(a, 5, p2), -1, p2)) % p2
        c = 84 * pow(a, 5, p) % p
        nodes[p] = {"gcd_deg": len(g) - 1, "a": a, "Fa_mod_p": ev(Fl, a, p), "dFa_mod_p": ev(dF, a, p),
                    "pt": (a, (-pow(2, -1, p)) % p), "alpha": alpha, "dF_alpha_p2": ev(dF, alpha, p2),
                    "F_alpha": ev(Fl, alpha, p2), "c": c, "c2": 168 * pow(a, 5, p) * pow(2, -1, p) % p,
                    "leg": legendre(c, p)}
    out["nodes"] = nodes
    zeta = sp.symbols("zeta")
    res = sp.Poly(sp.resultant(zeta**5 - 1, 4 * s**7 * zeta**2 - 4 * s * zeta + 1, zeta), s)
    out["res_coeffs"] = [int(cf) for cf in reversed(res.all_coeffs())]
    q = mp.mpf(3) / 5
    prod_f = mp.mpf(1)
    for j in range(5):
        c_j = q * mp.exp(2j * mp.pi * j / 5)
        prod_f *= 4 * c_j**7 - 4 * c_j + 1
    out["prod_F"] = complex(prod_f)
    r_q = sum(cf * (q**5) ** i for i, cf in enumerate(P01_CLAIMS["R_low"]))
    out["R_q"] = float(r_q)
    l2 = 5 ** mp.mpf(2.5) * q**10 / (2 * abs(prod_f)) * (4 * mp.pi) ** 6 * (mp.mpf(29) / 200) ** 10 * (mp.mpf(1) / 5) ** 2
    out["L2"] = float(l2)
    pi = mp.pi
    U = [14 * pi * mp.mpf("0.1") * (mp.mpf(6) / 5) ** k / (4 * (mp.mpf(3) / 5) ** 6) + 4 * pi * 2**k / (4 * mp.mpf("0.1") ** 7)
         + 2 * pi / 3 * mp.mpf(2) ** (k - 5) / (5 - k) for k in range(5)]
    KU = 14 * pi / (3 * (mp.mpf(3) / 5) ** 3) * mp.mpf("0.1") ** 1.5 + 2 * pi * mp.mpf("0.1") ** (-3.5) + 4 * pi / (3 * mp.sqrt(3)) * mp.mpf(2) ** (-1.5)
    out["U0"], out["KU"] = float(U[0]), float(KU)
    out["w1_up"] = float(mp.sqrt(4 * U[0] * 4 * U[2] * 4 * U[4]))
    w2 = mp.mpf(1)
    for k in range(5):
        w2 *= 4 * U[k]
    out["w2_up"] = float(w2 * 2 * (KU + U[0]))
    out["mass"] = float(2 * U[0] / mp.mpf(10) ** 8)
    roots = [complex(r) for r in mp.polyroots([4, 0, 0, 0, 0, 0, -4, 1], maxsteps=400, extraprec=200)]
    out["root_max"] = max(abs(r) for r in roots)
    out["root_sep"] = min(abs(a - b) for a, b in itertools.combinations(roots, 2))
    centres = [0.6 * cmath.exp(2j * math.pi * j / 5) for j in range(5)] + [0j]
    radii = [0.145] * 5 + [0.2]
    out["disc_zero_margin"] = min(min(abs(c - r) for r in roots) - rho for c, rho in zip(centres, radii))
    out["disc_overlap_margin"] = min(abs(centres[i] - centres[j]) - radii[i] - radii[j] for i in range(6) for j in range(i))

    def fval(z):
        return 4 * z**7 - 4 * z + 1

    M = [[2 * math.sqrt(math.pi) * rho * c**k / math.sqrt(abs(fval(c))) for k in range(3)] for c, rho in zip(centres, radii)]
    MM = [[sum(M[j][k].conjugate() * M[j][l] for j in range(6)) for l in range(3)] for k in range(3)]
    out["w1_low_audit"] = math.sqrt(det3(MM).real)
    S = sum(Fr(j * j - (j - 1) ** 2, 100) / (2 * (1 + Fr(4 * j, 10) + 4 * Fr(j, 10) ** 7)) for j in range(1, 21))
    out["A20_exact_over_pi"] = 4 * S
    out["A20"] = float(4 * S) * math.pi
    out["branch_free"] = Fr(4, 5) + 4 * Fr(1, 5) ** 7
    y = [0] * 8
    for _ in range(9):
        y2 = [sum(y[i] * y[k - i] for i in range(k + 1)) for k in range(8)]
        y = [(-1 if k == 1 else 0) + (1 if k == 7 else 0) - y2[k] for k in range(8)]
    out["yser"] = y
    zz = [Fr(1 if k == 0 else 0) + 2 * y[k] for k in range(8)]
    out["zinv"] = [int(c) for c in sinv(zz, 8)]
    yq = [(-1 if k == 0 else 0) - y[k] for k in range(8)]
    p3 = [1, -1, -1, -2]
    numq = [yq[k] + (p3[k] if k < 4 else 0) for k in range(8)]
    nump = [y[k] + (p3[k] if k < 4 else 0) for k in range(8)]
    out["num_zero_Q"] = next(k for k in range(8) if numq[k] != 0)
    out["phi_pole_P"] = 4 - next(k for k in range(8) if nump[k] != 0)
    # Orders at infinity: u = t^2, v = t w, w^2 + t^7 w = 1 - t^12, x = t^-2, y = t^-7 w.
    N = 40
    usub = [Fr(0)] * N
    usub[12], usub[14] = Fr(-1), Fr(1, 4)
    sq = [Fr(0)] * N
    term = [Fr(1)] + [Fr(0)] * (N - 1)
    for k in range(6):
        coef = Fr(1)
        for i in range(k):
            coef *= Fr(1, 2) - i
        coef /= math.factorial(k)
        sq = [sq[i] + coef * term[i] for i in range(N)]
        term = smul(term, usub, N)
    w = list(sq)
    w[7] -= Fr(1, 2)
    out["w_check"] = all(c == 0 for c in [smul(w, w, N)[i] + (w[i - 7] if i >= 7 else 0) - (1 if i == 0 else 0) + (1 if i == 12 else 0) for i in range(N - 8)])
    off = 20  # Laurent series stored as coefficient lists of t^(k - off)

    def lmul(a, b):
        r = [Fr(0)] * N
        for i, xa in enumerate(a):
            if xa:
                for j, yb in enumerate(b):
                    k = i + j - off
                    if 0 <= k < N:
                        r[k] += xa * yb
        return r

    def lconst(cst):
        r = [Fr(0)] * N
        r[off] = Fr(cst)
        return r

    def ladd(*ts):
        return [sum(t[i] for t in ts) for i in range(N)]

    def lscale(a, cst):
        return [cst * t for t in a]

    def lmono(e):
        r = [Fr(0)] * N
        r[off + e] = Fr(1)
        return r

    def order(a):
        return next(i for i in range(N) if a[i] != 0) - off

    xL = lmono(-2)
    yL = [Fr(0)] * N
    for i in range(N):
        if 0 <= i + 7 - off < N and i >= 0:
            pass
    for k in range(N):
        e = k - 7
        if 0 <= off + e < N:
            yL[off + e] = w[k]
    zL = ladd(lscale(yL, 2), lconst(1))
    P3 = ladd(lconst(1), lscale(xL, -1), lscale(lmul(xL, xL), -1), lscale(lmul(xL, lmul(xL, xL)), -2))
    dP3 = ladd(lconst(-1), lscale(xL, -2), lscale(lmul(xL, xL), -6))
    nL = ladd(yL, P3)
    x6 = lmul(lmul(lmul(xL, xL), lmul(xL, xL)), lmul(xL, xL))
    BL = ladd(lmul(xL, ladd(lscale(x6, 7), lconst(-1), lmul(dP3, zL))), lscale(lmul(nL, zL), -4))
    phiL = lmul(nL, lmono(8))
    out["orders"] = {"x": order(xL), "y": order(yL), "phi": order(phiL), "B": order(BL)}
    out["orders"]["a"] = 5 * out["orders"]["x"] + 14 * out["orders"]["phi"]
    out["orders"]["b"] = out["orders"]["B"] + 14 * out["orders"]["phi"]
    # Derivation identities on the finite chart and the infinity chart.
    z = 2 * Y + 1

    def D(poly):
        return z * sp.diff(poly, X) + (7 * X**6 - 1) * sp.diff(poly, Y)

    n = Y + 1 - X - X**2 - 2 * X**3
    P3s = 1 - X - X**2 - 2 * X**3
    B = X * (7 * X**6 - 1 + sp.diff(P3s, X) * z) - 4 * n * z
    out["D_curve"] = sp.expand(D(Y**2 + Y - X**7 + X)) == 0
    out["D_phi"] = sp.simplify(D(n / X**4) - B / X**5) == 0
    a_w, b_w = X**5 * (n / X**4) ** 14, 10000 * B * (n / X**4) ** 14
    out["unit_mass_identity"] = sp.simplify(b_w / (10000 * z) - a_w * (D(n / X**4) / z)) == 0
    G = sp.expand((Y**2 + Y - X**7 + X).subs({X: 1 / u, Y: v / u**4}) * u**8)
    out["inf_chart"] = sp.expand(G - (v**2 + u**4 * v - u + u**7)) == 0
    out["inf_deriv"] = (sp.expand(sp.diff(G, v) - (2 * v + u**4)) == 0, sp.expand(-sp.diff(G, u) - (1 - 4 * u**3 * v - 7 * u**6)) == 0,
                        sp.diff(G, u).subs({u: 0, v: 0}))
    out["theta_inf"] = sp.simplify((-u**-2) / ((2 * v + u**4) / u**4) + u**2 / (2 * v + u**4)) == 0
    out["rank1"] = sum(1 for k in range(8) if 2 - k >= 0)
    out["rank2"] = sum(1 for k in range(8) if 4 - k >= 0) + 1
    coarse, _ = plane_integrals(Fl, _p01_integrand, 9)
    tot, _ = plane_integrals(Fl, _p01_integrand, 9, nr=320, nt=512, nd=80, ndt=192, no=192)
    out["quad_drift"] = max(abs(a_ - b_) for a_, b_ in zip(coarse, tot))
    g = [4 * t for t in tot[:6]]
    Gm = [[g[0], g[1], g[2]], [g[1].conjugate(), g[3], g[4]], [g[2].conjugate(), g[4].conjugate(), g[5]]]
    dG = det3(Gm).real
    out["G"] = [[Gm[i][j].real for j in range(3)] for i in range(3)]
    out["G_imag"] = max(abs(Gm[i][j].imag) for i in range(3) for j in range(3))
    out["w1"] = math.sqrt(dG)
    inv00 = (Gm[1][1] * Gm[2][2] - Gm[1][2] * Gm[2][1]).real / dG
    out["h1"] = 0.5 * math.log(2 * inv00)
    n2 = [4 * tot[0].real, 4 * tot[6].real, 4 * tot[3].real, 4 * tot[7].real, 4 * tot[5].real, tot[8].real]
    out["idprod"] = math.prod(n2)
    return out


def _p01_integrand(z, a):
    sF = cmath.sqrt(4 * z**7 - 4 * z + 1)
    zc = z.conjugate()
    az = abs(z)
    return (1 / a, zc / a, zc * zc / a, az * az / a, z * zc * zc / a, az**4 / a, az / a, az**3 / a,
            (abs(1 - sF) + abs(1 + sF)) / a)


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def check_p01(C, comp):
    require(comp["disc"] == C["disc"], "P01 discriminant")
    require(comp["disc_fac"] == C["disc_fac"], "P01 discriminant factorization")
    for p, cl in C["nodes"].items():
        nd = comp["nodes"][p]
        require(nd["gcd_deg"] == 1 and nd["Fa_mod_p"] == 0 and nd["dFa_mod_p"] == 0, f"P01 single repeated root mod {p}")
        require(nd["pt"] == tuple(cl["pt"]), f"P01 singular point mod {p}")
        require(nd["alpha"] == cl["alpha"] and nd["dF_alpha_p2"] == 0, f"P01 critical lift mod {p}^2")
        require(nd["F_alpha"] % p == 0 and (nd["F_alpha"] // p) % p == cl["Fa"] and cl["Fa"] != 0, f"P01 F(alpha)/p mod {p}")
        require(nd["c"] == cl["c"] == nd["c2"] and nd["c"] != 0, f"P01 tangent-cone constant mod {p}")
        require((nd["leg"] == 1) == cl["split"], f"P01 split/nonsplit at {p}")
        if "sqrt" in cl:
            require(cl["sqrt"] ** 2 % p == cl["c"], f"P01 square root of c mod {p}")
    minus_r_s5 = [0] * (5 * (len(C["R_low"]) - 1) + 1)
    for i, cf in enumerate(C["R_low"]):
        minus_r_s5[5 * i] = -cf
    require(comp["res_coeffs"] == minus_r_s5, "P01 resultant equals -R(s^5)")
    require(comp["prod_F"].real < 0 and abs(comp["prod_F"].imag) < 1e-20, "P01 product of F at the five centres is negative")
    require(near(-comp["prod_F"].real, comp["R_q"], rel=1e-15) and comp["R_q"] > 0, "P01 prod F = -R((3/5)^5), so |prod F| = R > 0")
    require(near(comp["L2"], C["L2"], rel=1e-13), "P01 L2")
    require(near(comp["w1_up"], C["w1_up"], rel=1e-13), "P01 w1 upper bound")
    require(near(comp["w2_up"], C["w2_up"], rel=1e-13), "P01 w2 upper bound")
    require(comp["root_max"] < 1.1 and comp["root_sep"] > 0.7, "P01 root isolation |r|<1.1, separation >0.7")
    require(comp["disc_zero_margin"] > 0 and comp["disc_overlap_margin"] > 0, "P01 six discs zero-free and disjoint")
    require(C["w1_low"] < comp["w1_low_audit"] < comp["w1"], "P01 w1 lower bound implied by the six-disc contraction bound")
    k_lo, k_hi = math.log(C["w1_low"] / C["w2_up"]), math.log(C["w1_up"] / C["L2"])
    require(near(k_lo, C["kappa"][0], rel=1e-13) and near(k_hi, C["kappa"][1], rel=1e-13), "P01 kappa interval")
    require(19 * 223 * 44909 == C["nodes_product"] and near(math.log(C["nodes_product"]), C["delta"], rel=1e-14), "P01 delta")
    g, eps, nu, tau = 3, 1, C["nu"], C["tau"]
    rho = Fr(3 * 1) if 3 * 1 <= g - 1 else Fr(2 * g - 2) - Fr((g - 1) ** 2, 3 * 1)
    require(rho == tau and min(Fr(2 * g - 2), rho) == tau, "P01 tau = rho(3,1) = 8/3")
    coeff = ((1 + eps) * min(2 * g - 2, 3 * nu), 4 * g + 2 + eps, tau + eps, Fr(2 * g + 1, g - 1) * tau + eps)
    require(tuple(Fr(c) for c in coeff) == C["rhs_coeff"], "P01 BoundsWith coefficients at g=3, eps=1")
    for c, val in zip(C["rhs_coeff"], C["rhs"]):
        require(near(float(c) * C["delta"], val, rel=1e-14), "P01 BoundsWith right-hand sides")
    require(C["kappa"][1] < float(C["rhs_coeff"][2]) * C["delta"], "P01 kappa upper bound below the third right-hand side")

    def rho_q(g_, s_):
        return 3 * s_ if 3 * s_ <= g_ - 1 else Fr(2 * g_ - 2) - Fr((g_ - 1) ** 2) / (3 * s_)

    require(all(rho_q(3, Fr(a_, b_)) >= rho_q(3, Fr(1)) for a_, b_ in [(1, 1), (5, 4), (3, 2), (2, 1), (3, 1), (10, 1)])
            and rho_q(3, Fr(1)) < 2 * 3 - 2, "P01 rho(3, s) is minimal at s = 1 on s >= 1, below 2g-2")
    floor_rhs = min(Fr(min(2 * g - 2, 3 * nu)), tau)  # eps -> 0 limits of the two kappa coefficients (lines 285, 287)
    require(C["kappa"][1] < float(floor_rhs) * C["delta"], "P01 with A = 0 both kappa inequalities hold for every eps >= 0 (audit strengthening)")
    require(comp["quad_drift"] < 1e-5 and comp["G_imag"] < 1e-9, "P01 deterministic quadrature converged (coarse vs fine) and Gram real")
    dev = [[comp["G"][i][j] - C["G_num"][i][j] for j in range(3)] for i in range(3)]
    # The response's G_num is a median of 12 scrambled Sobol runs; its own w1 scramble range spans 0.43%.
    # Entries must agree within 4e-3 absolute (about 5e-4 of the diagonal), well inside that stated spread.
    require(max(abs(d_) for row in dev for d_ in row) < 4e-3, "P01 Gram entries agree with the Monte Carlo medians")
    require(all(dev[i][i] > 0 for i in range(3)), "P01 Monte Carlo diagonal medians are biased low (recorded finding)")
    require(C["w1_rng"][0] <= comp["w1"] <= C["w1_rng"][1] and near(comp["w1"], C["w1_num"], rel=1e-3), "P01 w1 inside the response's scramble range")
    require(near(comp["h1"], C["h1"], ab=1e-4), "P01 h1* quadrature")
    require(C["idprod_rng"][0] <= comp["idprod"] <= C["idprod_rng"][1] and near(comp["idprod"], C["idprod"], rel=2e-3),
            "P01 identity-frame product inside the response's scramble range")
    require(near(math.log(C["w1_num"] / C["chosen_prod"]), C["kappa_heur"], ab=1e-5), "P01 heuristic kappa arithmetic")
    require(comp["yser"] == C["yser"] and comp["zinv"] == C["zinv"], "P01 pointed expansions")
    require(comp["phi_pole_P"] == C["phi_pole_P"] and comp["num_zero_Q"] == C["num_zero_Q"], "P01 phi divisor at P and Q")
    require(comp["w_check"] and comp["orders"] == C["orders"], "P01 orders at infinity of x, y, phi, B, a, b")
    require(comp["D_curve"] and comp["D_phi"] and comp["unit_mass_identity"], "P01 derivation identities and b*eta = a*dphi")
    require(comp["inf_chart"] and comp["inf_deriv"][0] and comp["inf_deriv"][1] and comp["inf_deriv"][2] == -1, "P01 infinity chart")
    require(comp["theta_inf"] and comp["rank1"] == 3 and comp["rank2"] == 6 == (2 * 2 - 1) * (3 - 1), "P01 lattices and ranks")
    require(near(comp["mass"], C["mass"], rel=1e-14) and comp["mass"] < 1, "P01 unit-mass majorant")
    require(comp["A20_exact_over_pi"] * Fr(314159, 100000) > 1 and near(comp["A20"], C["A20"], rel=1e-14), "P01 A20")
    require(near(-0.5 * math.log(comp["A20"]), C["forms1"], rel=1e-14), "P01 FormsLe degree one")
    require(comp["branch_free"] < 1 and near(math.log(25 / math.pi), C["forms2"], rel=1e-14), "P01 FormsLe degree two")
    return {"w1": round(comp["w1"], 6), "h1": round(comp["h1"], 6), "idprod": round(comp["idprod"], 1),
            "G_diag": [round(comp["G"][i][i], 6) for i in range(3)], "G_max_dev": round(max(abs(d_) for row in dev for d_ in row), 6),
            "w1_low_audit": round(comp["w1_low_audit"], 5), "root_sep": round(comp["root_sep"], 6),
            "prod_F_at_centres": round(comp["prod_F"].real, 6)}


# ---------------------------------------------------------------------------------
# P02: top-form multipliers and abelian periods
# ---------------------------------------------------------------------------------

P02_CLAIMS = {
    "A0": "4.86149051383978651661388454234536546", "w1": "1.10243939899658277277944937549554344",
    "two_w1": "2.20487879799316554555889875099108689", "arch0": "-0.790672540491550536189350992211",
    "h0": "-1.31053292591150951825227508330",
    "B11_low": [-79, -40, -4, 4], "c4": 496, "c6": 20008, "Delta": -161051, "g2": Fr(124, 3), "g3": Fr(2501, 27),
    "e": "4.01297482487206108863615745725009254", "O1": "1.26920930427955342168879461675454730",
    "ImO2": "1.45881661693849522933088961290367525", "t": "1.14939010612325238068762821217659493",
    "A11": "1.85154362345595931770800671182524888", "h11": "-0.308009841118403064689014261459",
    "B11_mod11": [([-5, 1], 2), ([-2, 1], 1)], "node11": (5, 5),
    "A0sq": "23.63409001615423153663267456686516417", "h00": "-2.62106585182301903650455016661",
    "BC_low": [1, -2, -1, 4, 3, 2, 1], "BC_disc": 4096 * 277,
    "BC_mod277": [([-22, 1], 2), ([1, 1], 1), ([123, 1], 1), ([12, -78, 1], 1)], "node277": (22, 101),
    "hpi": [("-1.3105329259115095183", "-0.7381679829868094312", 1), ("-0.3080098411184030647", "0.2643551018062970224", 1),
            ("-2.6210658518230190365", "-1.4763359659736188624", 2)],
    "disc_lo": Fr(6751, 2500), "disc_hi": Fr(165, 32), "hdisc": ("-0.4100523927752135157", "-0.2483499775463945909"),
    "e11_c6": (20008, 16487, "0.03226000033271273599"), "e11_glob": (496, 495, "0.0005045410390592955"),
    "P": (Fr(-1), Fr(1)), "P2": (Fr(9, 4), Fr(-21, 8)), "P4": (Fr(12769, 7056), Fr(900271, 592704)),
    "canon": ("0.84306351722356727477", "0.96403854881443886631"), "canon_num": 0.91304, "H_floor": 1.686,
    "pinned_disc": (-0.929913, -0.768210), "pinned_gram": (7.0814226324, -1.9672169472, 7.9326642303),
}


def ec_add(P, Q, a4):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == -y2:
        return None
    lam = (3 * x1 * x1 + a4) / (2 * y1) if P == Q else (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


@functools.lru_cache(maxsize=None)
def compute_p02():
    import mpmath as mp
    import sympy as sp
    mp.mp.dps = 45
    out = {}
    r2 = mp.sqrt(2)
    I0 = mp.quad(lambda s_: 2 / mp.sqrt((r2 + s_**2) * (2 * r2 + s_**2)), [0, 1, mp.inf])
    out["I0"] = I0
    out["A0_gamma"] = mp.gamma(mp.mpf(1) / 4) ** 4 / (8 * mp.pi * r2)

    def delta_q(tau):
        qq = mp.exp(2j * mp.pi * tau)
        pr = mp.mpf(1)
        for k in range(1, 90):
            pr *= (1 - qq**k) ** 24
        return qq * pr

    out["h0_delta"] = -mp.log(abs(delta_q(1j))) / 12 - mp.log(2 * mp.pi)
    out["h0_closed"] = mp.log(2) + mp.log(mp.pi) / 2 - 2 * mp.log(mp.gamma(mp.mpf(1) / 4))
    g2, g3 = mp.mpf(124) / 3, mp.mpf(2501) / 27
    e = mp.findroot(lambda X_: 4 * X_**3 - g2 * X_ - g3, 4)
    out["e"] = e

    def q2(X_):
        return X_**2 + e * X_ + e**2 - g2 / 4

    O1 = 2 * mp.quad(lambda s_: 1 / mp.sqrt(q2(e + s_**2)), [0, 1, mp.inf])
    Oi = mp.quad(lambda s_: 1 / mp.sqrt(q2(e - s_**2)), [0, 1, mp.inf])
    H = mp.sqrt(3 * e**2 - mp.mpf(31) / 3)
    m = mp.mpf(1) / 2 - 3 * e / (4 * H)
    out.update(O1=O1, Oi=Oi, O1_K=2 * mp.ellipk(m) / mp.sqrt(H), Oi_K=mp.ellipk(1 - m) / mp.sqrt(H))
    t = Oi / O1
    tau = mp.mpf(1) / 2 + 1j * t
    out["t"] = t
    out["A11"] = O1 * Oi
    out["j"] = mp.kleinj(tau) * 1728
    out["h11_delta"] = mp.log(mp.mpf(11) ** 5) / 12 - mp.log(abs(delta_q(tau)) * t**6) / 12 - mp.log(2 * mp.pi)
    a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    out["c4"], out["c6"] = b2 * b2 - 24 * b4, -b2**3 + 36 * b2 * b4 - 216 * b6
    out["Delta"] = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    x, y = sp.symbols("x y")
    out["B11"] = [int(c) for c in reversed(sp.Poly(sp.expand((2 * y + 1) ** 2 - 4 * (y**2 + y - (x**3 - x**2 - 10 * x - 20))), x).all_coeffs())]
    hC, fC = x**3 + x**2 + x + 1, -x**2 - x
    BC = sp.Poly(sp.expand(hC**2 + 4 * fC), x)
    out["BC"] = [int(c) for c in reversed(BC.all_coeffs())]
    out["BC_disc"] = int(sp.discriminant(BC.as_expr(), x))
    hv = int(hC.subs(x, 22))
    yy = (-hv * pow(2, -1, 277)) % 277
    Fxy = y**2 + hC * y - fC
    out["node277"] = (22, yy, int(Fxy.subs({x: 22, y: yy})) % 277, int(sp.diff(Fxy, y).subs({x: 22, y: yy})) % 277,
                      int(sp.diff(Fxy, x).subs({x: 22, y: yy})) % 277)
    out["quad_disc_277"] = legendre(78 * 78 - 48, 277)
    X, Z = sp.symbols("X Z")
    f1, f2 = (X**2 + 2 * Z**2) ** 2, 4 * X * Z * (X**2 - 2 * Z**2)
    rx, rz = sp.factor(sp.resultant(f1, f2, X)), sp.factor(sp.resultant(f1, f2, Z))
    out["res_primes"] = (sorted(sp.factorint(sp.Poly(rx, Z).LC())), sorted(sp.factorint(sp.Poly(rz, X).LC())),
                         sp.Poly(rx, Z).as_expr() == sp.Poly(rx, Z).LC() * Z**16, sp.Poly(rz, X).as_expr() == sp.Poly(rz, X).LC() * X**16)
    xs = sp.symbols("xs")
    out["dbl_formula"] = sp.simplify(((3 * xs**2 - 2) ** 2 / (4 * (xs**3 - 2 * xs)) - 2 * xs) - (xs**2 + 2) ** 2 / (4 * xs * (xs**2 - 2))) == 0
    bad = 0
    for Xi in range(-40, 41):
        for Zi in range(1, 41):
            if math.gcd(Xi, Zi) != 1:
                continue
            u1, u2 = (Xi * Xi + 2 * Zi * Zi) ** 2, 4 * Xi * Zi * (Xi * Xi - 2 * Zi * Zi)
            M4 = max(abs(Xi), Zi) ** 4
            if 4 % math.gcd(u1, u2) or max(abs(u1), abs(u2)) > 12 * M4 or max(abs(u1), abs(u2)) < M4:
                bad += 1
    out["dbl_bad"] = bad
    Xn, Zn = -1, 1
    for _ in range(8):
        u1, u2 = (Xn * Xn + 2 * Zn * Zn) ** 2, 4 * Xn * Zn * (Xn * Xn - 2 * Zn * Zn)
        gg = math.gcd(u1, u2)
        Xn, Zn = u1 // gg, u2 // gg
    out["canon_num"] = 1.5 * math.log(max(abs(Xn), abs(Zn))) / 4**8
    fine = dict(nr=320, nt=512, nd=80, ndt=192, no=192)
    tot0, _ = plane_integrals([0, -8, 0, 4], lambda z, a: (2 / a,), 1, **fine)
    tot11, _ = plane_integrals([-79, -40, -4, 4], lambda z, a: (2 / a,), 1, **fine)
    jfun = lambda z, a: (2 / a, 2 * z / a, 2 * abs(z) ** 2 / a)  # noqa: E731
    totJm, _ = plane_integrals(out["BC"], jfun, 3, nr=480, nt=768, nd=80, ndt=192, no=192)
    totJ, rootsJ = plane_integrals(out["BC"], jfun, 3, nr=640, nt=1024, nd=100, ndt=256, no=256)
    out["quad_A0"], out["quad_A11"] = tot0[0].real, tot11[0].real
    out["gramJ"] = (totJ[0].real, totJ[1].real, totJ[2].real)
    out["gramJ_drift"] = max(abs(a_ - b_) / abs(b_) for a_, b_ in zip(totJm, totJ))
    out["gramJ_imag"] = max(abs(totJ[0].imag), abs(totJ[2].imag), abs(totJ[1].imag))
    out["detJ"] = totJ[0].real * totJ[2].real - abs(totJ[1]) ** 2
    return out


def mp_eq(a, b, digits):
    import mpmath as mp
    b = mp.mpf(b) if isinstance(b, str) else b
    return abs(a - b) <= mp.mpf(10) ** (-digits) * max(1, abs(b))


def check_p02(C, comp):
    import mpmath as mp
    mp.mp.dps = 45
    two_w1 = comp["I0"]
    require(mp_eq(two_w1 / 2, C["w1"], 33) and mp_eq(two_w1, C["two_w1"], 33), "P02 E0 period omega_1")
    require(mp_eq(two_w1**2, C["A0"], 33) and mp_eq(comp["A0_gamma"], C["A0"], 33), "P02 A0 = 4 omega_1^2 = Gamma(1/4)^4/(8 pi sqrt2)")
    arch0 = -mp.log(mp.mpf(C["A0"])) / 2
    require(mp_eq(arch0, C["arch0"], 28), "P02 -1/2 log A0")
    h0 = arch0 - 3 * mp.log(2) / 4
    require(mp_eq(h0, C["h0"], 28) and mp_eq(comp["h0_delta"], C["h0"], 28) and mp_eq(comp["h0_closed"], C["h0"], 28),
            "P02 stable height of E0 (three routes)")
    require(comp["B11"] == C["B11_low"], "P02 E11 quadratic-completion polynomial")
    require((comp["c4"], comp["c6"], comp["Delta"]) == (C["c4"], C["c6"], C["Delta"]) == (496, 20008, -11**5), "P02 E11 invariants")
    require(Fr(C["c4"], 12) == C["g2"] and Fr(C["c6"], 216) == C["g3"], "P02 E11 Weierstrass form")
    require(mp_eq(comp["e"], C["e"], 33), "P02 E11 real root")
    require(mp_eq(comp["O1"], C["O1"], 33) and mp_eq(comp["O1_K"], C["O1"], 33), "P02 E11 real period")
    require(mp_eq(comp["Oi"], C["ImO2"], 33) and mp_eq(comp["Oi_K"], C["ImO2"], 33), "P02 E11 imaginary period")
    require(mp_eq(comp["t"], C["t"], 33) and mp_eq(comp["A11"], C["A11"], 33), "P02 E11 tau and covolume")
    require(abs(comp["j"] - mp.mpf(496) ** 3 / (-161051)) < mp.mpf(10) ** -25, "P02 E11 j-invariant from tau")
    h11 = -mp.log(mp.mpf(C["A11"])) / 2
    require(mp_eq(h11, C["h11"], 28) and mp_eq(comp["h11_delta"], C["h11"], 28), "P02 E11 height (period and Delta routes)")
    prod = [1]
    for g, e in C["B11_mod11"]:
        for _ in range(e):
            prod = pmul(prod, g)
    require(pnorm([4 * c for c in prod], 11) == pnorm(C["B11_low"], 11), "P02 B mod 11")
    n11 = C["node11"]
    require((2 * n11[1] + 1) % 11 == 0 and sum(c * n11[0] ** i for i, c in enumerate(C["B11_low"])) % 11 == 0
            and C["c4"] % 11 != 0 and legendre(-C["c6"], 11) == 1, "P02 split I5 node at 11")
    require(mp_eq(mp.mpf(C["A0"]) ** 2, C["A0sq"], 33) and mp_eq(2 * mp.mpf(C["h0"]), C["h00"], 28), "P02 product surface")
    require(comp["BC"] == C["BC_low"] and comp["BC_disc"] == C["BC_disc"], "P02 genus-two sextic and discriminant 2^12*277")
    prod = [1]
    for g, e in C["BC_mod277"]:
        for _ in range(e):
            prod = pmul(prod, g)
    require(pnorm(prod, 277) == pnorm(C["BC_low"], 277) and comp["quad_disc_277"] == -1, "P02 sextic mod 277")
    nd = comp["node277"]
    require(nd[:2] == C["node277"] and nd[2:] == (0, 0, 0), "P02 node at (22,101) mod 277")
    for h, hp, g in C["hpi"]:
        require(mp_eq(mp.mpf(h) + g * mp.log(mp.pi) / 2, hp, 18), "P02 pi-normalized heights")
    lo = -mp.log(mp.mpf(C["disc_hi"].numerator) / C["disc_hi"].denominator) / 4
    hi = -mp.log(mp.mpf(C["disc_lo"].numerator) / C["disc_lo"].denominator) / 4
    require(mp_eq(lo, C["hdisc"][0], 18) and mp_eq(hi, C["hdisc"][1], 18), "P02 E0 disc controls")
    require(near(float(lo - 3 * mp.log(2) / 4), C["pinned_disc"][0], ab=1e-6) and near(float(hi - 3 * mp.log(2) / 4), C["pinned_disc"][1], ab=1e-6),
            "P02 disc controls equal pinned W11 bracket plus 3/4 log 2")
    a, b, v = C["e11_c6"]
    require(mp_eq(mp.log(mp.mpf(a) / b) / 6, v, 18), "P02 E11 c6 control")
    a, b, v = C["e11_glob"]
    require(mp_eq(mp.log(mp.mpf(a) / b) / 4, v, 18), "P02 E11 global disc control")
    P = C["P"]
    for Q in (P, C["P2"], C["P4"]):
        require(Q[1] ** 2 == Q[0] ** 3 - 2 * Q[0], "P02 point on y^2 = x^3 - 2x")
    require(ec_add(P, P, -2) == C["P2"] and ec_add(C["P2"], C["P2"], -2) == C["P4"], "P02 doubling 2P, 4P")
    require(C["P2"][0].denominator != 1, "P02 2P non-integral, hence P nontorsion")
    require(comp["dbl_formula"] and comp["dbl_bad"] == 0, "P02 doubling map and the gcd|4, [M^4, 12 M^4] bounds")
    rp = comp["res_primes"]
    require(rp[0] == [2] and rp[1] == [2] and rp[2] and rp[3], "P02 resultants are 2-powers times monomials")
    hx4 = mp.log(max(C["P4"][0].numerator, C["P4"][0].denominator))
    lo_c = mp.mpf(3) / 32 * (hx4 - mp.log(4) / 3)
    hi_c = mp.mpf(3) / 32 * (hx4 + mp.log(12) / 3)
    require(mp_eq(lo_c, C["canon"][0], 18) and mp_eq(hi_c, C["canon"][1], 18), "P02 canonical-height interval")
    require(lo_c <= comp["canon_num"] <= hi_c and near(comp["canon_num"], C["canon_num"], ab=6e-5), "P02 numerical canonical height")
    require(2 * float(lo_c) > C["H_floor"] > math.log(2), "P02 H = B canon(P) > 1.686 > log 2")
    require(near(comp["quad_A0"], float(mp.mpf(C["A0"])), rel=1e-8) and near(comp["quad_A11"], float(mp.mpf(C["A11"])), rel=1e-8),
            "P02 plane quadrature reproduces both period covolumes")
    require(comp["gramJ_drift"] < 2e-7 and comp["gramJ_imag"] < 1e-9, "P02 J Gram quadrature converged")
    for got, pin in zip(comp["gramJ"], C["pinned_gram"]):
        require(near(got, pin, rel=5e-8), "P02 J Gram entries reproduce pinned W11 N3")
    return {"detJ": round(comp["detJ"], 5), "h_J_audit": round(-0.5 * math.log(comp["detJ"]), 5),
            "canon_num": round(comp["canon_num"], 6), "quad_A0_relerr": float("%.1e" % (comp["quad_A0"] / float(mp.mpf(C["A0"])) - 1)),
            "quad_A11_relerr": float("%.1e" % (comp["quad_A11"] / float(mp.mpf(C["A11"])) - 1))}


# ---------------------------------------------------------------------------------
# P03: familywise DiscIsPsi slopes
# ---------------------------------------------------------------------------------

P03_CLAIMS = {
    "e": {"0": 4, "1": 2, "-1": 2, "inf": 4},
    "xser": ["1", "1 + l", "-l", "l*(1 + l)", "-l*(l**2 + 3*l + 1)"],
    "c4": "16*(l**2 - l + 1)", "Delta": "16*l**2*(1 - l)**2",
    "D2": "256*t**5 + 3125", "useries": {0: "1", 8: "-t", 10: "-1"}, "x2_z4": "-2*t", "x3_z2": "-3*t",
    "ranges": {(1, 0): (False, False), (1, 1): (True, True), (2, 0): (True, True)},
}


@functools.lru_cache(maxsize=None)
def compute_p03():
    import sympy as sp
    out = {}
    x, l, xi, eps, s, v, X, Y, y, z, t, r, tau, eta, a, b = sp.symbols("x l xi eps s v X Y y z t r tau eta a b")
    g = x * (x - 1) * (x - l)
    out["midpoint"] = sp.expand(g.subs(x, l / 2 + xi) - (xi**3 + (l / 2 - 1) * xi**2 - l**2 / 4 * xi + l**2 / 4 - l**3 / 8)) == 0
    xm = ((1 + l) - sp.sqrt(1 - l + l**2)) / 3
    out["crit0"] = sp.series(g.subs(x, xm), l, 0, 4).removeO()
    xp = ((2 + eps) + sp.sqrt(1 + eps + eps**2)) / 3
    out["crit1"] = sp.series(g.subs({x: xp, l: 1 + eps}), eps, 0, 3).removeO()
    sig = sp.symbols("sig")

    def low_order(expr, var):
        poly = sp.Poly(sp.expand(expr), var)
        return min(m_[0] for m_ in poly.monoms())

    ginf = X * (X - v**2) * (X - 1)
    xinf = ((1 + v**2) - sp.sqrt(1 - v**2 + v**4)) / 3
    crit_inf = sp.series(ginf.subs(X, xinf), v, 0, 7).removeO()
    out["crit_inf_lead"] = sp.expand(crit_inf).coeff(v, 4)
    out["e"] = {"0": low_order(out["crit0"].subs(l, s**2), s),
                "1": low_order(out["crit1"].subs(eps, (1 + sig) ** 2 - 1), sig),
                "-1": low_order(out["crit1"].subs(eps, (-1 + sig) ** 2 - 1), sig),
                "inf": low_order(crit_inf, v)}
    lhs = (l * y / x**2) ** 2
    rhs = (l / x) * (l / x - 1) * (l / x - l)
    out["tauT_identity"] = sp.simplify((lhs - rhs).subs(y**2, x * (x - 1) * (x - l))) == 0
    x1, y1 = sp.symbols("x1 y1")
    slope = y1 / x1
    x3 = sp.simplify(slope**2 + (1 + l) - x1)
    out["translate_x"] = sp.simplify((x3 - l / x1).subs(y1**2, x1 * (x1 - 1) * (x1 - l))) == 0
    out["translate_y"] = sp.simplify(-(slope * (l / x1)) + l * y1 / x1**2) == 0
    out["inf_chart"] = sp.expand(((x * (x - 1) * (x - l)) - y**2).subs({x: X / v**2, y: Y / v**3, l: 1 / v**2}, simultaneous=True) * v**6
                                 - (X * (X - v**2) * (X - 1) - Y**2)) == 0
    out["omega_scale"] = sp.simplify((1 / v**2) / (2 * Y / v**3) - v / (2 * Y)) == 0
    om_inf = 1 / v  # omega_inf / omega, from omega = v * omega_inf
    out["frames"] = (sp.simplify((om_inf**3).subs(v, 1 / s) - s**3) == 0,
                     sp.simplify((x * v**2 * om_inf**3).subs(v, 1 / s) - s * x) == 0,
                     sp.simplify((y * v**3 * om_inf**3).subs(v, 1 / s) - y) == 0)
    Zs = sp.symbols("Zs")
    N = 6
    u = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
    for _ in range(N + 1):
        inv = [sp.Integer(0)] * N
        inv[0] = 1 / u[0]
        for k in range(1, N):
            inv[k] = sp.expand(-sum(u[i] * inv[k - i] for i in range(1, k + 1)) / u[0])
        u = [sp.expand((1 if k == 0 else 0) + ((1 + l) if k == 1 else 0) - l * (inv[k - 2] if k >= 2 else 0)) for k in range(N)]
    out["u_eq"] = sp.expand(sum(sp.expand(sum(u[i] * u[k - i] for i in range(k + 1))) * Zs**k for k in range(N))
                            - sum(u[k] * Zs**k for k in range(N)) - (1 + l) * Zs * sum(u[k] * Zs**k for k in range(N)) + l * Zs**2).as_poly(Zs)
    out["xser"] = [sp.expand(c) for c in u[:5]]
    a2, a4 = -(1 + l), l
    b2, b4, b6, b8 = 4 * a2, 2 * a4, 0, -a4**2
    out["c4"] = sp.expand(b2**2 - 24 * b4)
    out["Delta"] = sp.expand(-b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6)
    A = sp.symbols("A")
    out["sextic_res"] = sp.resultant((16 * (A**2 - A + 1)) ** 3, 16 * A**2 * (A - 1) ** 2, A)
    out["frey"] = sp.simplify((a * X) * (a * X - a) * (a * X + b) / a**3 - X * (X - 1) * (X + b / a)) == 0
    out["g2_chart"] = sp.expand(((X / v**2) ** 5 + (1 / v**8) * (X / v**2) + 1 - (Y / v**5) ** 2) * v**10 - (X**5 + X + v**10 - Y**2)) == 0
    out["D2"] = sp.expand(sp.discriminant(x**5 + t * x + 1, x))
    D40 = sp.Poly(256 * s**40 + 3125, s)
    out["D40_sqfree"] = sp.degree(sp.gcd(D40, D40.diff(s))) == 0
    out["eta_scale"] = (sp.simplify((1 / v**2) / (Y / v**5) - v**3 / Y) == 0, sp.simplify((X / v**2) * (1 / v**2) / (Y / v**5) - v * X / Y) == 0)
    rel = r**5 - sp.Rational(1, 4)
    ts = -5 * r**4
    out["collision"] = (sp.rem(sp.expand(r**5 + ts * r + 1), rel, r) == 0, sp.expand(5 * r**4 + ts) == 0)
    expo = sp.expand((r + xi) ** 5 + (ts + tau) * (r + xi) + 1)
    out["expansion"] = sp.rem(sp.expand(expo - (10 * r**3 * xi**2 + 10 * r**2 * xi**3 + 5 * r * xi**4 + xi**5 + r * tau + tau * xi)), rel, r) == 0
    shifted = sp.expand((10 * r**3 * xi**2 + tau * xi).subs(xi, eta - tau / (20 * r**3)))
    out["shift_kills_mixed"] = sp.simplify(shifted.coeff(eta, 1).coeff(tau, 1)) == 0
    out["q_coeff"] = sp.expand(expo).subs(xi, 0).coeff(tau, 1)
    N2 = 16
    uu = [Fr(1)] + [Fr(0)] * (N2 - 1)
    tt = Fr(7, 3)
    for _ in range(4):
        num = [Fr(0)] * N2
        for k in range(N2):
            if k >= 8:
                num[k] += tt * uu[k - 8]
            if k == 10:
                num[k] += 1
        q4 = sinv(spow(uu, 4, N2), N2)
        corr = smul(num, q4, N2)
        uu = [(1 if k == 0 else 0) - corr[k] for k in range(N2)]
    out["useries"] = uu
    out["useries_t"] = tt
    out["u4_eq"] = all(c == 0 for c in [spow(uu, 4, N2)[k] - spow(uu, 5, N2)[k] - (tt * uu[k - 8] if k >= 8 else 0) - (1 if k == 10 else 0) for k in range(N2)])
    out["x2_z4"] = spow(uu, 2, N2)[8]
    out["x3_z2"] = spow(uu, 3, N2)[8]
    out["ranges"] = {(gg, m): (2 < 2 * gg + m, 3 < 2 * gg + m + 1) for gg, m in [(1, 0), (1, 1), (2, 0)]}
    out["leg_heights"] = all(math.isclose(math.log(max(abs(q.numerator), abs(q.denominator))), math.log(N_)) for N_ in (3, 5, 7, 11)
                             for q in (Fr(1, N_), 1 - Fr(1, N_), Fr(N_)))
    return out


def check_p03(C, comp):
    import sympy as sp
    l, eps, t = sp.symbols("l eps t")
    require(comp["midpoint"], "P03 midpoint expansion (with the omitted -(l^2/4) xi term)")
    require(sp.expand(comp["crit0"] - (l**2 / 4 - l**3 / 8 - sp.Rational(1, 16) * l**4 * 0)).coeff(l, 2) == 0
            and sp.expand(comp["crit0"]).coeff(l, 2) == sp.Rational(1, 4) and sp.expand(comp["crit0"]).coeff(l, 1) == 0
            and sp.expand(comp["crit0"]).coeff(l, 0) == 0, "P03 critical value near lambda=0 is lambda^2/4 + O(lambda^3)")
    c1 = sp.expand(comp["crit1"])
    require(c1.coeff(eps, 0) == 0 and c1.coeff(eps, 1) == 0 and c1.coeff(eps, 2) == -sp.Rational(1, 4), "P03 critical value near lambda=1")
    require(comp["e"] == C["e"], "P03 plumbing exponents")
    require(comp["tauT_identity"] and comp["translate_x"] and comp["translate_y"], "P03 T-involution and translation formulas")
    require(comp["inf_chart"] and comp["omega_scale"] and all(comp["frames"]), "P03 Legendre infinity chart and the cubic frames (1,x,y,s^3,sx)")
    require(comp["crit_inf_lead"] == sp.Rational(1, 4), "P03 q_inf = v^4/4 (1 + O(v^2))")
    require(all(c == 0 for c in comp["u_eq"].all_coeffs()[-6:]), "P03 u-series solves the u-equation")
    require(all(sp.expand(a - sp.sympify(b, locals={"l": l})) == 0 for a, b in zip(comp["xser"], C["xser"])), "P03 x-series coefficients")
    require(sp.expand(comp["c4"] - sp.sympify(C["c4"], locals={"l": l})) == 0
            and sp.expand(comp["Delta"] - sp.sympify(C["Delta"], locals={"l": l})) == 0, "P03 Legendre c4 and Delta")
    require(comp["sextic_res"] != 0, "P03 the two sextic forms have no common zero")
    require(comp["frey"] and comp["g2_chart"], "P03 Frey rescaling and genus-two infinity chart")
    require(sp.expand(comp["D2"] - sp.sympify(C["D2"], locals={"t": t})) == 0 and comp["D40_sqfree"], "P03 genus-two discriminants")
    require(all(comp["eta_scale"]) and all(comp["collision"]) and comp["expansion"] and comp["shift_kills_mixed"], "P03 genus-two collision")
    require(sp.simplify(comp["q_coeff"] - sp.Symbol("r")) == 0, "P03 q = r (t - t_*) + ...")
    tt = comp["useries_t"]
    want = {k: (Fr(1) if C["useries"].get(k) == "1" else (-tt if C["useries"].get(k) == "-t" else (Fr(-1) if C["useries"].get(k) == "-1" else Fr(0))))
            for k in range(16)}
    require(comp["u4_eq"] and all(comp["useries"][k] == want[k] for k in range(16)), "P03 genus-two u-series through z^15")
    require(comp["x2_z4"] == -2 * tt and comp["x3_z2"] == -3 * tt and C["x2_z4"] == "-2*t" and C["x3_z2"] == "-3*t", "P03 x^2 and x^3 corrections")
    require(comp["ranges"] == C["ranges"], "P03 range table against WeilOfDiscs/DiscIsPsi")
    require(comp["leg_heights"], "P03 h(lambda_N) = log N")
    return {"plumbing": comp["e"], "ranges_ok": True}


# ---------------------------------------------------------------------------------
# P04: denominators, log forms and node necks
# ---------------------------------------------------------------------------------

P04_CLAIMS = {
    "c": 2.200223779, "sep": Fr(1, 15), "x_at_P": [0, 0, -1, 0, 0, 0, -1, 0, 0, 0], "omega_at_P": [-1, 0, 0, 0, -3, 0, 0, 0],
    "eta_P_lead": 1, "eta_O": [1, 0, 1, 0, -6, 0, -7], "vol": "pi**2/65536", "ctrl": "pi**2/32768",
    "neck": "2*pi*log(1/q)", "cleared": "2*pi*(1 - q**2)",
}


@functools.lru_cache(maxsize=None)
def compute_p04():
    import sympy as sp
    out = {}
    x, y, q, r, th, R, eps, m, p = sp.symbols("x y q r theta R epsilon m p", positive=True)
    N = 12
    xs = [Fr(0)] * N
    y2 = [Fr(0)] * N
    y2[2] = Fr(1)
    for _ in range(6):
        xs = [spow(xs, 3, N)[k] - y2[k] for k in range(N)]
    out["x_at_P"] = xs[:10]
    dx = sderiv(xs)
    om = [dx[k + 1] / 2 for k in range(N - 1)]
    out["omega_at_P"] = om[:8]
    xr = [xs[k + 2] for k in range(N - 2)]
    inv_xr = sinv(xr, N - 2)
    om3 = spow(om, 3, N - 2)
    eta_y2 = smul([(1 if k == 2 else 0) + inv_xr[k] for k in range(N - 2)], om3, N - 2)
    out["eta_P_lead"] = eta_y2[0]
    M = 12
    W = [Fr(1)] + [Fr(0)] * (M - 1)
    for _ in range(M):
        W2 = smul(W, W, M)
        W = [(1 if k == 0 else 0) - (W2[k - 4] if k >= 4 else 0) for k in range(M)]
    tW = [Fr(0)] + [c for c in sderiv(W)[: M - 1]]
    omega_t = [(1 if k == 0 else 0) + c / 2 for k, c in enumerate(smul(tW, sinv(W, M), M))]
    one_plus = [(1 if k == 0 else 0) + (W[k - 2] if k >= 2 else 0) for k in range(M)]
    out["eta_O"] = smul(one_plus, spow(omega_t, 3, M), M)[:7]
    X, Y = sp.symbols("X Y")
    out["groebner_unit"] = list(sp.groebner([2 * Y, 3 * X**2 - 1, Y**2 - X**3 + X], X, Y, order="lex").exprs) == [1]
    out["mass_at_P"] = sp.simplify(sp.integrate(2 * sp.pi * r ** sp.Rational(-4, 3) * r, (r, 0, eps)) - 3 * sp.pi * eps ** sp.Rational(2, 3)) == 0

    def logjac(u1, u2):
        return sp.simplify(sp.Matrix([[sp.diff(u1, X) / u1, sp.diff(u1, Y) / u1], [sp.diff(u2, X) / u2, sp.diff(u2, Y) / u2]]).det())

    out["logjac"] = (sp.simplify(logjac(X, X * Y) - 1 / (X * Y)) == 0, sp.simplify(logjac(X * Y, X) + 1 / (X * Y)) == 0,
                     sp.simplify(logjac(X**2 * Y, X * Y) - 1 / (X * Y)) == 0, sp.simplify(logjac(X**2 * Y, X**3 * Y**2) - logjac(X, Y)) == 0)
    out["unitoff"] = (sp.expand(X * Y * X - X**2 * Y) == 0, sp.simplify(X * Y / X - Y) == 0, sp.expand(X * Y * X * Y - X**2 * Y**2) == 0,
                      sp.simplify(X * Y / (X * Y) - 1) == 0)
    out["detPhi"] = sp.Matrix([[1, 0], [Y, X]]).det() == X
    rho = sp.Rational(1, 16)
    out["vol"] = sp.simplify((sp.pi * rho**2) ** 2)
    out["ctrl"] = sp.simplify(sp.pi * rho**2 * sp.integrate(4 * r**2 * 2 * sp.pi * r, (r, 0, sp.sqrt(rho))))
    out["ctrl_R"] = sp.simplify(sp.pi * R**2 * sp.integrate(4 * r**2 * 2 * sp.pi * r, (r, 0, R)) - 2 * sp.pi**2 * R**6) == 0
    out["logdiv"] = sp.limit((2 * sp.pi * sp.integrate(1 / r, (r, eps, 1))) ** 2, eps, 0, "+") == sp.oo
    out["neck"] = sp.simplify(2 * sp.pi * sp.integrate(r**-2 * r, (r, q, 1)))
    ok = True
    for mm, pp in [(3, 1), (3, 2), (3, 3), (3, 5), (2, 1), (2, 4)]:
        val = 2 * sp.pi * sp.integrate(r ** (1 - sp.Rational(2 * pp, mm)), (r, q, 1))
        if pp < mm:
            want = sp.pi / (1 - sp.Rational(pp, mm)) * (1 - q ** (2 - sp.Rational(2 * pp, mm)))
        elif pp == mm:
            want = 2 * sp.pi * sp.log(1 / q)
        else:
            want = sp.pi / (sp.Rational(pp, mm) - 1) * (q ** (2 - sp.Rational(2 * pp, mm)) - 1)
        ok = ok and sp.simplify(sp.expand_log(val - want, force=True)) == 0
    out["Mmp"] = ok
    avg = sp.simplify(sp.integrate(sp.expand((1 + q / r**2 * sp.cos(2 * th)) ** 2 + (q / r**2 * sp.sin(2 * th)) ** 2), (th, 0, 2 * sp.pi)) / (2 * sp.pi))
    out["avg"] = sp.simplify(avg - (1 + q**2 / r**4)) == 0
    out["cleared"] = sp.simplify(sp.integrate((1 + q**2 / r**4) * r, (r, q, 1)) * 2 * sp.pi)
    u_, v_ = sp.symbols("u v")
    out["residues"] = (sp.simplify(((u_ + q / u_) / u_).subs(q, 0) - 1) == 0, sp.simplify(((q / v_ + v_) * (-1 / v_)).subs(q, 0) + 1) == 0)
    return out


def check_p04(C, comp):
    import sympy as sp
    q = sp.Symbol("q", positive=True)
    require(near(0.5 * math.log(256 / math.pi), C["c"], ab=5e-10) and 0.5 * math.log(256 / math.pi) < 4, "P04 loss constant")
    require(Fr(1, 16) / (1 - Fr(1, 16)) == C["sep"] and all(Fr(14, 15) * 16 ** (2 * g) - 1 > 0 for g in range(1, 6)), "P04 disc separation")
    require(comp["x_at_P"] == [Fr(c) for c in C["x_at_P"]] and comp["omega_at_P"] == [Fr(c) for c in C["omega_at_P"]], "P04 expansions at P")
    require(comp["eta_P_lead"] == C["eta_P_lead"] and comp["mass_at_P"], "P04 double pole with finite 2/3-mass")
    require(comp["eta_O"] == [Fr(c) for c in C["eta_O"]], "P04 eta expansion at O")
    require(comp["groebner_unit"], "P04 (2y, 3x^2-1) is the unit ideal on E minus O")
    require(all(comp["logjac"]) and all(comp["unitoff"]) and comp["detPhi"], "P04 log Jacobians, UnitOff and rank drop")
    require(sp.simplify(comp["vol"] - sp.sympify(C["vol"])) == 0 and sp.simplify(comp["ctrl"] - sp.sympify(C["ctrl"])) == 0
            and comp["ctrl_R"], "P04 product-disc volumes")
    require(comp["logdiv"], "P04 (dx/x ^ dy/y)^m has infinite mass")
    require(sp.simplify(comp["neck"] - sp.sympify(C["neck"], locals={"q": q})) == 0 and comp["Mmp"], "P04 neck masses")
    require(comp["avg"] and sp.simplify(comp["cleared"] - sp.sympify(C["cleared"], locals={"q": q})) == 0, "P04 cleared neck mass")
    require(all(comp["residues"]), "P04 branch-symmetric residue cancellation")
    return {"eta_O": [int(c) for c in comp["eta_O"]]}


# ---------------------------------------------------------------------------------
# P05: Artin S4 control and two A5 fields
# ---------------------------------------------------------------------------------

FS, FM, FR = [-1, -1, 0, 0, 1], [2, -2, 2, 0, -1, 1], [9, 18, -5, -11, 0, 1]

P05_CLAIMS = {
    "disc": {"S": -283, "M": 18496, "R": 111767184}, "sqrt": {"M": 136, "R": 10572}, "real_roots": {"S": 2, "M": 1, "R": 5},
    "witness": {"S": [(2, (4,)), (7, (1, 3))], "M": [(3, (5,)), (11, (1, 1, 3))], "R": [(5, (5,)), (17, (1, 1, 3))]},
    "beta_minpoly": [27, 45, -24, -46, -11, 1], "dK": {"M": 18496, "R": 3104644}, "sqrt_dK_R": 1762,
    "gamma_minpoly": [8874, -9534, 3490, -475, 11, 1],
    "local": {"M2": [([0, 1], 4), ([1, 1], 1)], "M17": [([2, 1], 3), ([-4, -7, 1], 1)], "R881": [([415, 1], 3), ([-74, -364, 1], 1)],
              "R3poly": [([-1, 1], 1), ([0, 1], 2), ([-1, 1, 1], 1)], "gamma2": [([0, 1], 3), ([1, 1, 1], 1)]},
    "R3_degrees": (1, 2, 2),
    "M_5cycle": {3: (184, 1, 1, "+"), 5: (185, 1, 4, "-"), 7: (186, 3, 4, "-"), 13: (187, 6, 6, "+"), 19: (188, 3, 3, "+"),
                 23: (189, 21, 2, "-"), 29: (190, 20, 20, "+"), 53: (191, 30, 30, "+"), 83: (192, 53, 53, "+"), 97: (193, 39, 58, "-")},
    "M_2A": [37, 41, 59, 67, 71, 79, 89], "M_3A": [11, 31, 43, 47, 61, 73, 101],
    "R_5cycle": {5: (215, 2, 2, "+"), 7: (216, 2, 5, "-"), 11: (217, 1, 1, "+"), 13: (218, 3, 10, "-"), 19: (219, 8, 11, "-"),
                 23: (220, 15, 15, "+"), 41: (221, 35, 35, "+"), 43: (222, 37, 6, "-"), 53: (223, 25, 25, "+"),
                 59: (224, 11, 11, "+"), 73: (225, 60, 13, "-"), 89: (226, 70, 19, "-"), 97: (227, 96, 96, "+"), 101: (228, 68, 33, "-")},
    "R_2A": [3, 31, 37, 61, 79], "R_3A": [17, 29, 47, 67, 71, 83],
    "lift_M": {"w": [3, 17, 23, 5, 21], "orbit": [[0, 1, 0, 0, 0], [3, 17, 23, 5, 21], [15, 13, 23, 21, 20], [20, 19, 6, 9, 21], [13, 0, 23, 15, 13]], "V": 14, "cls": "5B"},
    "lift_R": {"w": [11, 12, 15, 1, 20], "orbit": [[0, 1, 0, 0, 0], [11, 12, 15, 1, 20], [20, 20, 5, 3, 16], [21, 10, 10, 1, 18], [23, 7, 20, 20, 21]], "V": 22, "cls": "5A"},
    "S4": {(4,): [2, 3, 5, 19, 31, 43, 47], (1, 3): [7, 11, 13, 23, 29, 41, 59, 61, 89, 97], (1, 1, 2): [17, 37, 53, 67, 79],
           (2, 2): [71, 73, 101], (1, 1, 1, 1): [83]},
    "S4_distinguishing": [2, 3, 5, 17, 19, 31, 37, 43, 47, 53, 67, 79],
    "tensor_mult": (3, 1), "block_mult": (2, 0), "ramified_factor": [1, 1], "P2M": [1],
}


def five_cycle_table(f, primes, sq):
    rows = {}
    for p in primes:
        if factor_pattern(f, p) != (5,):
            continue
        r = [[0, 1]]
        for _ in range(4):
            r.append(ppowmod(r[-1], p, f, p))
        V = [1]
        for j in range(5):
            for k in range(j):
                V = prem(pmul(V, psub(r[j], r[k], p), p), f, p)
        rows[p] = (sq % p, V[0] if V else 0, len(V))
    return rows


def frob_lift_orbit(f, w, m=25):
    orbit = [[0, 1]]
    for _ in range(5):
        orbit.append(peval_elem(w, orbit[-1], f, m))
    V = [1]
    for j in range(5):
        for k in range(j):
            V = prem(pmul(V, psub(orbit[j], orbit[k], m), m), f, m)
    return orbit, V


def a5_elements():
    return [pm for pm in itertools.permutations(range(5)) if perm_sign(pm) == 1]


def perm_sign(pm):
    sgn, seen = 1, set()
    for i in range(len(pm)):
        if i in seen:
            continue
        j, ln = i, 0
        while j not in seen:
            seen.add(j)
            j = pm[j]
            ln += 1
        if ln % 2 == 0:
            sgn = -sgn
    return sgn


def cycle_type(pm):
    seen, out = set(), []
    for i in range(len(pm)):
        if i in seen:
            continue
        j, ln = i, 0
        while j not in seen:
            seen.add(j)
            j = pm[j]
            ln += 1
        out.append(ln)
    return tuple(sorted(out))


def compose(a, b):
    return tuple(a[b[i]] for i in range(len(b)))


def inverse(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def closure(gens):
    n = len(gens[0])
    group = {tuple(range(n))}
    frontier = list(group)
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = compose(g, h)
                if k not in group:
                    group.add(k)
                    new.append(k)
        frontier = new
    return group


@functools.lru_cache(maxsize=None)
def a5_class_5a():
    c = (1, 2, 3, 4, 0)
    return frozenset(compose(compose(h, c), inverse(h)) for h in a5_elements())


PHI, PHI_BAR = (1 + 5 ** 0.5) / 2, (1 - 5 ** 0.5) / 2


def chi_a5(kind, pm):
    """Character table of A5; 5A is the class of (0 1 2 3 4), and 3' is the Galois conjugate of 3."""
    ct = cycle_type(pm)
    if ct == (5,) and kind in ("3", "3'"):
        in_a = pm in a5_class_5a()
        return (PHI if in_a else PHI_BAR) if kind == "3" else (PHI_BAR if in_a else PHI)
    table = {"1": {(1, 1, 1, 1, 1): 1, (1, 2, 2): 1, (1, 1, 3): 1, (5,): 1},
             "3": {(1, 1, 1, 1, 1): 3, (1, 2, 2): -1, (1, 1, 3): 0},
             "4": {(1, 1, 1, 1, 1): 4, (1, 2, 2): 0, (1, 1, 3): 1, (5,): -1},
             "5": {(1, 1, 1, 1, 1): 5, (1, 2, 2): 1, (1, 1, 3): -1, (5,): 0}}
    return table["3" if kind == "3'" else kind][ct]


def avg_dim(kind, group):
    """Average of an A5 character over a subgroup or coset, returned as an exact integer Fraction."""
    val = sum(chi_a5(kind, g) for g in group) / len(group)
    r = round(val)
    if abs(val - r) > 1e-9:
        raise CheckFailure(f"non-integral character average for {kind}")
    return Fr(r)


@functools.lru_cache(maxsize=None)
def compute_p05():
    import sympy as sp
    out = {}
    x, a, y = sp.symbols("x a y")
    polys = {"S": FS, "M": FM, "R": FR}
    exprs = {k: sum(c * x**i for i, c in enumerate(v)) for k, v in polys.items()}
    out["disc"] = {k: int(sp.discriminant(e, x)) for k, e in exprs.items()}
    out["real_roots"] = {k: sp.Poly(e, x).count_roots() for k, e in exprs.items()}
    out["patterns"] = {k: {p: factor_pattern(v, p) for p in pi_primes(101)} for k, v in polys.items()}
    fR = exprs["R"]

    def minpoly(expr):
        num, den = sp.fraction(sp.together(expr))
        res = sp.Poly(sp.resultant(fR.subs(x, a), den * y - num, a), y)
        return [int(c) for c in reversed(sp.Poly(res.monic().as_expr(), y).all_coeffs())], res
    beta = (a**4 - 3 * a**3 - 2 * a**2 + a - 3) / sp.Integer(6)
    out["beta_minpoly"], _ = minpoly(beta)
    out["gamma_minpoly"], _ = minpoly(-3 * beta - 2 * a + a**2)
    out["gamma3_minpoly"], _ = minpoly(beta + a**2)
    out["disc_gamma"] = int(sp.discriminant(sum(c * y**i for i, c in enumerate(out["gamma_minpoly"])), y))
    out["disc_gamma3"] = int(sp.discriminant(sum(c * y**i for i, c in enumerate(out["gamma3_minpoly"])), y))
    out["M_table"] = five_cycle_table(FM, [p for p in pi_primes(101) if p not in (2, 17)], 136)
    out["R_table"] = five_cycle_table(FR, [p for p in pi_primes(101) if p not in (2, 3)], 10572)
    out["lift"] = {}
    for key, f in (("M", FM), ("R", FR)):
        w = P05_CLAIMS["lift_" + key]["w"]
        orbit, V = frob_lift_orbit(f, w)
        out["lift"][key] = {"f_of_w": peval_elem(f, w, f, 25), "w_mod5": pnorm(w, 5) == ppowmod([0, 1], 5, f, 5),
                            "orbit": [o + [0] * (5 - len(o)) for o in orbit], "V": V}
    els = a5_elements()
    tau_, sig_ = (1, 2, 0, 3, 4), (0, 2, 1, 4, 3)
    out["normalizes"] = compose(compose(sig_, tau_), inverse(sig_)) == inverse(tau_)
    out["coset_types"] = [cycle_type(compose(sig_, pw)) for pw in (tuple(range(5)), tau_, compose(tau_, tau_))]
    stab = [g for g in els if g[4] == 4]
    trans = []
    for g1 in stab:
        for g2 in stab:
            H = closure([g1, g2])
            if all(any(h[0] == k for h in H) for k in range(4)):
                trans.append(frozenset(H))
    v4 = frozenset(g for g in stab if cycle_type(g) in ((1, 1, 1, 1, 1), (1, 2, 2)))
    out["transitive_contain_v4"] = len(set(trans)) >= 1 and all(v4 <= H for H in trans) and len(v4) == 4
    out["dim3_v4"] = Fr(sum(chi_a5("3", g) for g in v4), 4)
    return out


def check_p05(C, comp):
    require(comp["disc"] == C["disc"] and C["sqrt"]["M"] ** 2 == C["disc"]["M"] and C["sqrt"]["R"] ** 2 == C["disc"]["R"], "P05 polynomial discriminants")
    require(comp["real_roots"] == C["real_roots"], "P05 signatures")
    for k, wit in C["witness"].items():
        for p, pat in wit:
            require(comp["patterns"][k][p] == pat, f"P05 group witness {k} mod {p}")
    require(comp["beta_minpoly"] == C["beta_minpoly"], "P05 beta is integral")
    require(Fr(C["disc"]["R"], 36) == C["dK"]["R"] == C["sqrt_dK_R"] ** 2 and C["dK"]["R"] == 4 * 881**2, "P05 index 6 and d_K = 1762^2")
    require(comp["gamma_minpoly"] == C["gamma_minpoly"], "P05 gamma minimal polynomial")
    v2 = 0
    d = comp["disc_gamma"]
    while d % 2 == 0:
        d //= 2
        v2 += 1
    require(v2 == 2 and dedekind_maximal(C["gamma_minpoly"], 2, C["local"]["gamma2"]), "P05 Z[gamma] is 2-maximal, v_2(d_K)=2")
    require(comp["disc_gamma3"] % 3 != 0 and factor_pattern(comp["gamma3_minpoly"], 3) == C["R3_degrees"], "P05 index prime 3: residue degrees 1,2,2")
    require(dedekind_maximal(FM, 2, C["local"]["M2"]) and dedekind_maximal(FM, 17, C["local"]["M17"]), "P05 Z[a] maximal for f_M")
    require(dedekind_maximal(FR, 881, C["local"]["R881"]) and C["dK"]["R"] % 3 != 0, "P05 881-maximality and 3 not dividing d_K")
    prod = [1]
    for g, e in C["local"]["R3poly"]:
        for _ in range(e):
            prod = pmul(prod, g)
    require(pnorm(prod, 3) == pnorm(FR, 3), "P05 f_R mod 3")
    for key, table, two, three, sq in (("M", "M_5cycle", "M_2A", "M_3A", 136), ("R", "R_5cycle", "R_2A", "R_3A", 10572)):
        rows = comp[key + "_table"]
        require(sorted(rows) == sorted(C[table]), f"P05 5-cycle primes of f_{key}")
        for p, (_, dm, vm, sign) in C[table].items():
            got = rows[p]
            require(got[2] <= 1 and got[0] == dm and got[1] == vm, f"P05 signed Vandermonde f_{key} at {p}")
            require((vm - sign_to_int(sign) * sq) % p == 0 and (vm * vm - C["disc"][key]) % p == 0, f"P05 orientation sign f_{key} at {p}")
        bad = (2, 17) if key == "M" else (2,)
        pats = comp["patterns"][key]
        good = [p for p in pi_primes(101) if p not in bad]
        cls2 = [p for p in good if pats[p] == (1, 2, 2) or (key == "R" and p == 3)]
        cls3 = [p for p in good if pats[p] == (1, 1, 3)]
        require(cls2 == C[two] and cls3 == C[three], f"P05 2A/3A lists for f_{key}")
        require(not any(pats[p] == (1, 1, 1, 1, 1) for p in good), f"P05 no split prime through 101 for f_{key}")
        require(sorted(cls2 + cls3 + list(C[table])) == good, f"P05 complete good-prime table for f_{key}")
    for key, sq in (("M", 136), ("R", 10572)):
        L, cl = comp["lift"][key], C["lift_" + key]
        require(L["f_of_w"] == [] and L["w_mod5"], f"P05 mod-25 lift of Frobenius for f_{key}")
        require(L["orbit"][:5] == cl["orbit"] and L["orbit"][5] == [0, 1, 0, 0, 0] and len({tuple(o) for o in L["orbit"][:5]}) == 5,
                f"P05 orbit of order 5 for f_{key}")
        require(len(L["V"]) <= 1 and L["V"][0] == cl["V"], f"P05 V_5 mod 25 for f_{key}")
        want = "5A" if (cl["V"] - sq) % 25 == 0 else ("5B" if (cl["V"] + sq) % 25 == 0 else "?")
        require(want == cl["cls"], f"P05 p=5 class for f_{key}")
    require(comp["normalizes"] and comp["coset_types"] == [(1, 2, 2)] * 3, "P05 sigma normalizes tau; sigma tau^i in 2A")
    tau_, sig_ = (1, 2, 0, 3, 4), (0, 2, 1, 4, 3)
    inert = [(0, 1, 2, 3, 4), tau_, compose(tau_, tau_)]
    dimVI, trace = avg_dim("3", inert), avg_dim("3", [compose(sig_, g) for g in inert])
    require(dimVI == 1 and trace == -1 and [1, -int(trace)] == C["ramified_factor"], "P05 ramified factor det(1 - T sigma | V^I) = 1+T")
    require(comp["transitive_contain_v4"] and comp["dim3_v4"] == 0 and C["P2M"] == [1], "P05 P_{2,M} = 1")
    pats = comp["patterns"]["S"]
    for pat, plist in C["S4"].items():
        require([p for p in pi_primes(101) if pats[p] == pat] == plist, f"P05 S4 factorization type {pat}")
    require(sorted(C["S4"][(4,)] + C["S4"][(1, 1, 2)]) == C["S4_distinguishing"], "P05 S4 distinguishing primes")
    s4 = s4_table()
    require(s4 == {(1, 1, 1, 1): ((1, -3, 3, -1), (1, -3, 3, -1)), (1, 1, 2): ((1, -1, -1, 1), (1, 1, -1, -1)), (2, 2): ((1, 1, -1, -1), (1, 1, -1, -1)),
                   (1, 3): ((1, 0, 0, -1), (1, 0, 0, -1)), (4,): ((1, 1, 1, 1), (1, -1, 1, -1))}, "P05 S4 standard vs sign-twist factors")
    z5 = [cmath.exp(2j * math.pi * k / 5) for k in range(5)]
    spec3, spec3p = [0, 1, 4], [0, 2, 3]
    m_self = sum(1 for i in spec3 for j in spec3 if (i + j) % 5 == 0)
    m_mixed = sum(1 for i in spec3 for j in spec3p if (i + j) % 5 == 0)
    b_self = sum(1 for i in (1, 4) for j in (1, 4) if (i + j) % 5 == 0)
    b_mixed = sum(1 for i in (1, 4) for j in (2, 3) if (i + j) % 5 == 0)
    require((m_self, m_mixed) == C["tensor_mult"] and (b_self, b_mixed) == C["block_mult"], "P05 tensor multiplicities")
    require(abs(sum(z5[k] for k in spec3) - (1 + math.sqrt(5)) / 2) < 1e-12, "P05 5A spectrum has trace phi")
    require(all(-8 * mm < 0 for mm in range(1, 6)), "P05 virtual multiplicity -8m negative")
    return {"M_5A": [p for p, r in C["M_5cycle"].items() if r[3] == "+"], "R_5A": [p for p, r in C["R_5cycle"].items() if r[3] == "+"]}


def sign_to_int(s):
    return 1 if s == "+" else -1


def s4_table():
    import sympy as sp
    T = sp.symbols("T")
    reps = {(1, 1, 1, 1): (0, 1, 2, 3), (1, 1, 2): (1, 0, 2, 3), (2, 2): (1, 0, 3, 2), (1, 3): (1, 2, 0, 3), (4,): (1, 2, 3, 0)}
    out = {}
    for ct, pm in reps.items():
        Mx = sp.zeros(4, 4)
        for i, j in enumerate(pm):
            Mx[j, i] = 1
        sgn = perm_sign(pm)
        full = sp.factor((sp.eye(4) - T * Mx).det())
        std = sp.Poly(sp.cancel(full / (1 - T)), T)
        tw = sp.Poly(sp.cancel((sp.eye(4) - T * sgn * Mx).det() / (1 - sgn * T)), T)
        out[ct] = (tuple(int(c) for c in reversed(std.all_coeffs())), tuple(int(c) for c in reversed(tw.all_coeffs())))
    return out


# ---------------------------------------------------------------------------------
# P06: Dedekind compositum characters and counterfeit zeros
# ---------------------------------------------------------------------------------

P06_CLAIMS = {
    "theta_biquad": {(0, 1, 1): 1, (1, 1, 1): 1}, "fund_disc": {(0, 1, 1): 60, (1, 1, 1): 120},
    "biquad_rows": {7: (253, 1, 1), 11: (254, 1, -1), 13: (255, -1, 1), 17: (256, 1, 1), 19: (257, -1, 1), 23: (258, -1, -1)},
    "nested": [12, 24],
    "theta_s3c2": {"1+": 0, "sgn+": 0, "V+": 1, "1-": 0, "sgn-": 0, "V-": 2},
    "s3c2_rows": {7: ((3,), -1, [1, -1, 2, -1, 2, -1, 1]), 11: ((1, 2), 1, [1, 0, -3, 0, 3, 0, -1]), 19: ((3,), 1, [1, 3, 6, 7, 6, 3, 1]),
                  31: ((1, 1, 1), 1, [1, -6, 15, -20, 15, -6, 1]), 43: ((1, 1, 1), -1, [1, 2, -1, -4, -1, 2, 1])},
    "s3c2_ramified": {2: [1], 3: [1], 5: [1, 0, -1]},
    "theta_a5": {"1": 0, "3": 1, "3'": 1, "4": 0, "5": 1},
    "a5_class_poly": {"1A": "(1-T)**11", "2A": "(1-T)**5*(1+T)**6", "3A": "(1-T)**3*(1+T+T**2)**4", "5A": "(1-T)*(1-T**5)**2"},
    "a5_samples": {3: (5,), 11: (1, 1, 3), 37: (1, 2, 2), 691: (1, 1, 1, 1, 1)},
    "P2": [1, 1, 1], "P17": "(1+T)**2*(1-T)", "trace_change": -8, "m": 4,
}


@functools.lru_cache(maxsize=None)
def compute_p06():
    import sympy as sp
    out = {}
    mult = {}
    for abc in itertools.product((0, 1), repeat=3):
        a_, b_, c_ = abc
        mult[abc] = 1 + (1 if b_ == c_ == 0 else 0) - (1 if c_ == 0 else 0) - (1 if b_ == 0 else 0)
    out["mult"] = mult
    fd = {}
    for abc in itertools.product((0, 1), repeat=3):
        d = 2 ** abc[0] * 3 ** abc[1] * 5 ** abc[2]
        fd[abc] = d if d % 4 == 1 else 4 * d
    out["fund_disc"] = fd
    out["biquad"] = {p: (legendre(60, p), legendre(120, p)) for p in (7, 11, 13, 17, 19, 23)}
    out["ramified_both"] = all(60 % p == 0 and 120 % p == 0 for p in (2, 3, 5))
    nested_E = {abc for abc in fd if abc[2] == 0}
    nested_k = {abc for abc in fd if abc[1] == 0 and abc[2] == 0}
    out["nested"] = sorted(fd[abc] for abc in nested_E - nested_k)
    S3 = list(itertools.permutations(range(3)))
    G = [(g, e) for g in S3 for e in (1, -1)]
    tau = (0, 2, 1)
    H = [(g, e) for g in S3 for e in (1, -1) if g in ((0, 1, 2), tau)]
    J = [(g, 1) for g in S3 if perm_sign(g) == 1]
    HJ = [h for h in H if h in J]
    gen = closure_pairs(H + J)
    chi_v = {(1, 1, 1): 2, (1, 2): 0, (3,): -1}

    def irr(name, g, e):
        base = {"1": 1, "sgn": perm_sign(g), "V": chi_v[cycle_type(g)]}[name[:-1]]
        return base * (e if name[-1] == "-" else 1)

    names = ["1+", "sgn+", "V+", "1-", "sgn-", "V-"]

    def dim_fix(name, U):
        return Fr(sum(irr(name, g, e) for g, e in U), len(U))

    out["s3c2"] = {nm: dim_fix(nm, HJ) + dim_fix(nm, list(gen)) - dim_fix(nm, H) - dim_fix(nm, J) for nm in names}
    out["s3c2_sizes"] = (len(HJ), len(gen))
    T = sp.symbols("T")
    PV = {(1, 1, 1): (1 - T) ** 2, (1, 2): 1 - T**2, (3,): 1 + T + T**2}
    rows = {}
    for p in (7, 11, 19, 31, 43):
        pat = factor_pattern([-2, 0, 0, 1], p)
        ct = {(3,): (3,), (1, 2): (1, 2), (1, 1, 1): (1, 1, 1)}[pat]
        epsp = legendre(5, p)
        poly = sp.expand(PV[ct] * PV[ct].subs(T, epsp * T) ** 2)
        rows[p] = (pat, epsp, [int(c) for c in reversed(sp.Poly(poly, T).all_coeffs())])
    out["s3c2_rows"] = rows
    I2 = [(g, 1) for g in S3 if perm_sign(g) == 1]
    I3 = [(g, 1) for g in S3]
    I5 = [((0, 1, 2), 1), ((0, 1, 2), -1)]
    out["s3c2_inv"] = {"I2": (dim_fix("V+", I2), dim_fix("V-", I2)), "I3": (dim_fix("V+", I3), dim_fix("V-", I3)),
                       "I5": (dim_fix("V+", I5), dim_fix("V-", I5))}
    out["P5"] = [int(c) for c in reversed(sp.Poly(sp.expand(PV[(1, 2)]), T).all_coeffs())]
    out["local_facts"] = (all(c % 2 == 0 for c in (0, 0, -2)) and (-2) % 4 != 0,
                          sp.expand((sp.Symbol("w") - 1) ** 3 - 2) == sp.Symbol("w") ** 3 - 3 * sp.Symbol("w") ** 2 + 3 * sp.Symbol("w") - 3,
                          5 % 8 == 5, (-15) % 8 == 1, legendre(5, 3) == -1, factor_pattern([-2, 0, 0, 1], 5) == (1, 2))
    psi = cmath.exp(2j * math.pi / 3)
    U = [(g, e) for g in S3 for e in (1, -1) if perm_sign(g) == 1]
    ind_ok = True
    for eta_on in (False, True):
        for g, e in G:
            val = 0
            for rep in ((0, 1, 2), tau):
                conj_g = compose(compose(inverse(rep), g), rep)
                if perm_sign(conj_g) == 1:
                    k = {(0, 1, 2): 0, (1, 2, 0): 1, (2, 0, 1): 2}[conj_g]
                    val += psi**k * (e if eta_on else 1)
            ind_ok = ind_ok and abs(val - irr("V-" if eta_on else "V+", g, e)) < 1e-12
    out["monomial"] = ind_ok and len(U) == 6
    els = a5_elements()
    Ha = [g for g in els if g[0] == 0]
    Ja = [g for g in els if g[1] == 1]
    HJa = [g for g in Ha if g in Ja]
    gen_a = closure(Ha + Ja)
    kinds = ["1", "3", "3'", "4", "5"]

    out["a5"] = {k: avg_dim(k, HJa) + avg_dim(k, list(gen_a)) - avg_dim(k, Ha) - avg_dim(k, Ja) for k in kinds}
    out["a5_sizes"] = (len(HJa), len(gen_a), len(Ha))
    out["pi_c3"] = {k: avg_dim(k, HJa) for k in kinds}
    out["pi_a4"] = {k: avg_dim(k, Ha) for k in kinds}
    zeta, om = cmath.exp(2j * math.pi / 5), cmath.exp(2j * math.pi / 3)
    spectra = {"1A": [1] * 11, "2A": [1, -1, -1] * 2 + [1, 1, 1, -1, -1], "3A": [1, om, om**2] * 2 + [1, om, om, om**2, om**2],
               "5A": [1, zeta, zeta**4, 1, zeta**2, zeta**3] + [zeta**k for k in range(5)]}
    out["a5_polys"] = {}
    for cls, sp_ in spectra.items():
        coeffs = [1 + 0j]
        for lam in sp_:
            coeffs = [(coeffs[i] if i < len(coeffs) else 0) - (lam * coeffs[i - 1] if i >= 1 else 0) for i in range(len(coeffs) + 1)]
        out["a5_polys"][cls] = coeffs
    out["phi_identity"] = sp.expand((1 + (1 + sp.sqrt(5)) / 2 * T + T**2) * (1 + (1 - sp.sqrt(5)) / 2 * T + T**2)) == sp.expand(1 + T + T**2 + T**3 + T**4)
    out["a5_samples"] = {p: factor_pattern(FM, p) for p in (3, 11, 37, 691)}
    stab4 = [g for g in els if g[4] == 4]
    v4 = [g for g in stab4 if cycle_type(g) in ((1, 1, 1, 1, 1), (1, 2, 2))]
    three = (1, 2, 0, 3, 4)
    out["p2"] = (avg_dim("3", v4) + avg_dim("3'", v4), avg_dim("5", v4), avg_dim("5", [compose(three, g) for g in v4]),
                 avg_dim("5", [compose(compose(three, three), g) for g in v4]))
    cond = {(1, 0, 0): 2, (1, 0, 1): 2, (0, 1, 0): 3, (1, 1, 0): 3, (0, 1, 1): 3, (1, 1, 1): 3, (0, 0, 1): 0}
    best = None
    for v1, v2 in itertools.combinations(cond, 2):
        v3 = tuple((p + q) % 2 for p, q in zip(v1, v2))
        sub = {v1, v2, v3}
        if (0, 0, 1) in sub or len(sub) < 3:
            continue
        tot = sum(cond[v] for v in sub)
        best = tot if best is None else min(best, tot)
    out["biquad_min_disc_exp"] = best
    tau5, sig5 = (1, 2, 0, 3, 4), (0, 2, 1, 4, 3)
    coset17 = [compose(sig5, pw) for pw in ((0, 1, 2, 3, 4), tau5, compose(tau5, tau5))]
    inert17 = [(0, 1, 2, 3, 4), tau5, compose(tau5, tau5)]
    out["p17"] = tuple(avg_dim(k, coset17) for k in ("3", "3'", "5"))
    out["p17_dims"] = tuple(avg_dim(k, inert17) for k in ("3", "3'", "5"))
    out["a5_char_orth"] = all(avg_dim(k, list(gen_a)) == (1 if k == "1" else 0) for k in kinds)
    return out


def closure_pairs(gens):
    def mul(a, b):
        return (compose(a[0], b[0]), a[1] * b[1])
    group = {((0, 1, 2), 1)}
    frontier = list(group)
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = mul(g, h)
                if k not in group:
                    group.add(k)
                    new.append(k)
        frontier = new
    return group


def rm_series(m, n, sign=1):
    num = [Fr(0)] * n
    den = [Fr(0)] * n
    num[0] = den[0] = Fr(1)
    if m < n:
        num[m] += 1
        den[m] -= 1
    ser = smul(num, sinv(den, n), n)
    return ser if sign == 1 else sinv(ser, n)


def check_p06(C, comp):
    import sympy as sp
    T = sp.symbols("T")
    theta = {abc: mlt for abc, mlt in comp["mult"].items() if mlt}
    require(theta == C["theta_biquad"] and all(m_ >= 0 for m_ in comp["mult"].values()), "P06 biquadratic Theta")
    require(all(comp["fund_disc"][abc] == d for abc, d in C["fund_disc"].items()), "P06 fundamental discriminants 60 and 120")
    for p, (_, c60, c120) in C["biquad_rows"].items():
        require(comp["biquad"][p] == (c60, c120), f"P06 chi_60, chi_120 at {p}")
    require(comp["ramified_both"] and comp["nested"] == C["nested"], "P06 ramified factors at 2,3,5 and nested quotient")
    require(comp["s3c2"] == {k: Fr(v) for k, v in C["theta_s3c2"].items()} and comp["s3c2_sizes"] == (1, 12), "P06 S3xC2 Theta = V+ + 2V-")
    for p, (pat, epsp, coeffs) in C["s3c2_rows"].items():
        require(comp["s3c2_rows"][p] == (pat, epsp, coeffs), f"P06 S3xC2 Euler factor at {p}")
    inv = comp["s3c2_inv"]
    require(inv["I2"] == (0, 0) and inv["I3"] == (0, 0) and inv["I5"] == (2, 0) and comp["P5"] == C["s3c2_ramified"][5], "P06 S3xC2 ramified factors")
    require(all(comp["local_facts"]) and comp["monomial"], "P06 local facts and monomiality")
    require(comp["a5"] == {k: Fr(v) for k, v in C["theta_a5"].items()} and comp["a5_sizes"] == (3, 60, 12), "P06 A5 Theta = 3 + 3' + 5")
    require(comp["pi_c3"] == {"1": 1, "3": 1, "3'": 1, "4": 2, "5": 1} and comp["pi_a4"] == {"1": 1, "3": 0, "3'": 0, "4": 1, "5": 0},
            "P06 induced decompositions")
    for cls, expr in C["a5_class_poly"].items():
        want = [int(c) for c in reversed(sp.Poly(sp.expand(sp.sympify(expr, locals={"T": T})), T).all_coeffs())]
        got = comp["a5_polys"][cls]
        require(len(got) == len(want) and all(abs(g - w_) < 1e-9 for g, w_ in zip(got, want)), f"P06 A5 class polynomial {cls}")
    require(comp["phi_identity"], "P06 (1+phi T+T^2)(1+phi' T+T^2) = 1+T+...+T^4")
    require(comp["a5_samples"] == C["a5_samples"], "P06 sample primes")
    dim3, dim5, tr1, tr2 = comp["p2"]
    p2_poly = [1, -tr1, (tr1 * tr1 - tr2) / 2] if dim5 == 2 else None
    require(dim3 == 0 and dim5 == 2 and p2_poly == C["P2"], "P06 P_{Theta,2} = 1+T+T^2 from V4 inertia and 3-cycle Frobenius")
    require(comp["biquad_min_disc_exp"] == 8 > 6, "P06 D = I = V4 excluded: totally ramified biquadratic needs v_2(d) >= 8 > 6")
    require(comp["a5_char_orth"], "P06 A5 character table: only the trivial character has A5-invariants")
    require(comp["p17_dims"] == (1, 1, 1) and comp["p17"] == (-1, -1, 1), "P06 P_{Theta,17}: inertia C3, Frobenius traces")
    want17 = [int(c) for c in reversed(sp.Poly(sp.expand(sp.sympify(C["P17"], locals={"T": T})), T).all_coeffs())]
    require(want17 == [1, 1, -1, -1], "P06 P_{Theta,17} = (1+T)^2(1-T)")
    m, n = C["m"], 30
    Rm, Rinv = rm_series(m, n), rm_series(m, n, -1)
    require(Rm[:3 * m + 1] == [Fr(1)] + [Fr(0)] * (m - 1) + [Fr(2)] + [Fr(0)] * (m - 1) + [Fr(2)] + [Fr(0)] * (m - 1) + [Fr(2)], "P06 R_m expansion")
    require(Rinv[m] == -2 and Rinv[2 * m] == 2 and Rinv[3 * m] == -2, "P06 R_m^{-1} expansion")
    logR = [Fr(0)] * n
    for k in range(1, n // m + 1):
        if k % 2 and k * m < n:
            logR[k * m] = Fr(2, k)
    dlog = smul(sderiv(Rm), sinv(Rm, n), n)
    expect = [Fr(0)] * n
    for k in range(n):
        if (k + 1) % m == 0 and ((k + 1) // m) % 2 == 1:
            expect[k] = Fr(2 * m)
    require(dlog[: n - 1] == expect[: n - 1] and [(k * logR[k]) for k in range(1, n - 1)] == [dlog[k - 1] for k in range(1, n - 1)], "P06 log-derivative of R_m")
    changes = {k: -k * logR[k] for k in range(1, n) if logR[k]}
    require(all(v == -2 * m and (k // m) % 2 == 1 for k, v in changes.items()) and changes[m] == C["trace_change"], "P06 trace changes -2m")
    A = [Fr(1), Fr(1), Fr(1)] + [Fr(0)] * (n - 3)
    B = [Fr(1), Fr(-1), Fr(1)] + [Fr(0)] * (n - 3)
    At, Bt = smul(A, Rm, n), smul(B, Rinv, n)
    require(smul(smul(At, Bt, n), B, n) == smul(smul(A, B, n), B, n) and At[:m] == A[:m] and Bt[:m] == B[:m], "P06 counterfeit preserves product and jets")
    Tm = sp.symbols("Tm")
    phi36 = sp.expand((1 + Tm + Tm**2) * (1 - Tm + Tm**2))
    require(sp.degree(sp.gcd(sp.expand((1 - Tm**4) * (1 + Tm**4)), phi36)) == 0 and sp.degree(sp.gcd(sp.expand((1 - Tm**3) * (1 + Tm**3)), phi36)) > 0,
            "P06 3 not dividing m avoids cancellation")
    return {"theta_biquad": "chi_60 + chi_120", "theta_a5": "3 + 3' + 5"}


# ---------------------------------------------------------------------------------
# Hygiene
# ---------------------------------------------------------------------------------

def forbidden_tokens():
    return ["/Us" + "ers/", "/Vol" + "umes/", "/t" + "mp/", "/.v" + "ol/", "sand" + "box:", "chat" + "gpt.com/c/",
            "@gm" + "ail", "@ly" + "tiq", "@perc" + "ivio", "art" + "us", "ly" + "tiq", "perc" + "ivio"]


def scan_hygiene(paths):
    hits = []
    toks = [t.lower() for t in forbidden_tokens()]
    for p in paths:
        text = Path(p).read_text(encoding="utf-8").lower()
        for t in toks:
            if t in text:
                hits.append((Path(p).name, t))
    return hits


def deliverables():
    files = [SELF]
    rep = ROOT / "attacks/wave-14/opus_audit_w14_p01_p06_swarm.md"
    if rep.exists():
        files.append(rep)
    files += sorted((ROOT / "wiki/inbox").glob("*_opus-w14-swarm-a_*.md"))
    return files


def stage_hygiene():
    files = deliverables()
    hits = scan_hygiene(files)
    require(not hits, f"hygiene hits: {hits}")
    return {"files_scanned": len(files)}


# ---------------------------------------------------------------------------------
# Stage runner, checkpoint and self-test
# ---------------------------------------------------------------------------------

def DERIVED_ANCHORS():
    rows = {"P05": [], "P06": []}
    for table in ("M_5cycle", "R_5cycle"):
        for p, (line, d, v, s) in P05_CLAIMS[table].items():
            rows["P05"].append((line, f"| {p} | {d} | {v} | \\({s}\\)"))
    for p, (line, a, b) in P06_CLAIMS["biquad_rows"].items():
        rows["P06"].append((line, f"| \\({p}\\) | \\({a}\\) | \\({b}\\) |"))
    return rows


def stage_probe(key):
    claims = {"p01": P01_CLAIMS, "p02": P02_CLAIMS, "p03": P03_CLAIMS, "p04": P04_CLAIMS, "p05": P05_CLAIMS, "p06": P06_CLAIMS}[key]
    comp = {"p01": compute_p01, "p02": compute_p02, "p03": compute_p03, "p04": compute_p04, "p05": compute_p05, "p06": compute_p06}[key]()
    checker = {"p01": check_p01, "p02": check_p02, "p03": check_p03, "p04": check_p04, "p05": check_p05, "p06": check_p06}[key]
    return checker(claims, comp)


STAGE_FUNCS = {"custody": stage_custody, "hygiene": stage_hygiene}
for _k in ("p01", "p02", "p03", "p04", "p05", "p06"):
    STAGE_FUNCS[_k] = functools.partial(stage_probe, _k)


@contextmanager
def alarm(seconds, label):
    def handler(signum, frame):
        raise StageTimeout(f"{label} exceeded {seconds}s")
    old = signal.signal(signal.SIGALRM, handler)
    signal.alarm(seconds)
    try:
        yield
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)


def binding():
    h = hashlib.sha256(SELF.read_bytes())
    rels = [v[0] for v in RESPONSES.values()] + [v[0] for v in PROMPTS.values()] + [MANIFEST[0]]
    rels += [ARC + n for n in ARCHIVE] + list(CONTROLS)
    for rel in rels:
        h.update(rel.encode())
        h.update(sha256_bytes((ROOT / rel).read_bytes()).encode())
    return h.hexdigest()


def atomic_write(path, data):
    path = Path(path)
    tmp = path.with_name(path.name + ".partial")
    tmp.write_text(json.dumps(data, indent=1, sort_keys=True, default=str), encoding="utf-8")
    os.replace(tmp, path)


def run_stages(names, checkpoint=None, resume=False, quiet=False):
    bind = binding()
    state = {"binding": bind, "stages": {}}
    if resume:
        if checkpoint is None:
            raise SystemExit("--resume needs --checkpoint")
        cp = Path(checkpoint)
        if cp.exists():
            loaded = json.loads(cp.read_text(encoding="utf-8"))
            if loaded.get("binding") == bind:
                state = loaded
            elif not quiet:
                print("checkpoint binding mismatch: stale checkpoint ignored, all stages rerun")
    for name in names:
        prev = state["stages"].get(name, {})
        if resume and prev.get("status") == "pass":
            if not quiet:
                print(f"[{name:8s}] RESUMED (checks={prev['checks']}, {prev['seconds']}s in the recorded run)")
            continue
        c0, t0 = COUNTER["checks"], time.perf_counter()
        COUNTER["executed"] += 1
        try:
            with alarm(ALARM_SECONDS, name):
                summary = STAGE_FUNCS[name]()
        except (CheckFailure, StageTimeout) as exc:
            state["stages"][name] = {"status": "fail", "error": str(exc)}
            if checkpoint:
                atomic_write(checkpoint, state)
            raise
        dt = time.perf_counter() - t0
        state["stages"][name] = {"status": "pass", "checks": COUNTER["checks"] - c0, "seconds": round(dt, 3), "summary": summary}
        if checkpoint:
            atomic_write(checkpoint, state)
        if not quiet:
            print(f"[{name:8s}] PASS checks={COUNTER['checks'] - c0:4d} time={dt:6.2f}s {json.dumps(summary, default=str)}")
    return state


def expect_failure(label, fn):
    try:
        fn()
    except CheckFailure:
        return label
    raise CheckFailure(f"mutation control not detected: {label}")


def mutated(base, path, value):
    c = copy.deepcopy(base)
    cur = c
    for k in path[:-1]:
        cur = cur[k]
    cur[path[-1]] = value
    return c


def selftest():
    t0 = time.perf_counter()
    detected = []
    with tempfile.TemporaryDirectory(prefix="w14_opus_audit_") as td:
        ck = Path(td) / "checkpoint.json"
        e0 = COUNTER["executed"]
        state = run_stages(STAGES, ck, resume=False, quiet=True)
        require(all(v["status"] == "pass" for v in state["stages"].values()) and COUNTER["executed"] - e0 == len(STAGES), "selftest full run")
        e1 = COUNTER["executed"]
        run_stages(STAGES, ck, resume=True, quiet=True)
        require(COUNTER["executed"] == e1, "selftest: resume skips completed stages")
        data = json.loads(ck.read_text(encoding="utf-8"))
        data["stages"]["p03"]["status"] = "fail"
        atomic_write(ck, data)
        e2 = COUNTER["executed"]
        run_stages(STAGES, ck, resume=True, quiet=True)
        require(COUNTER["executed"] - e2 == 1, "selftest: resume reruns only the unfinished stage")
        data = json.loads(ck.read_text(encoding="utf-8"))
        data["binding"] = "0" * 64
        atomic_write(ck, data)
        e3 = COUNTER["executed"]
        run_stages(STAGES, ck, resume=True, quiet=True)
        require(COUNTER["executed"] - e3 == len(STAGES), "selftest: tampered binding forces a full rerun")
        detected.append("checkpoint binding tamper")
        with alarm(ALARM_SECONDS, "mutations"):
            work = Path(td) / "copy"
            work.mkdir()
            rel, size, digest = RESPONSES["P01"]
            raw = (ROOT / rel).read_bytes()
            (work / "resp.md").write_bytes(raw[:-1] + bytes([raw[-1] ^ 1]))
            detected.append(expect_failure("response byte flip", lambda: check_digest("resp.md", size, digest, root=work)))
            lines = raw.decode("utf-8").split("\n")
            lines[111] = lines[111].replace("779384557568", "779384557569")
            detected.append(expect_failure("altered response claim line",
                                           lambda: check_anchors(lines, RESPONSE_ANCHORS["P01"], "P01-copy")))
            c1 = compute_p01()
            for label, path, value in [("P01 c=14->15", ("nodes", 19, "c"), 15), ("P01 L2", ("L2",), 1.5397e-6),
                                       ("P01 A20", ("A20",), 1.855624012913368 * 1.001), ("P01 disc", ("disc",), 779384557569),
                                       ("P01 alpha", ("nodes", 223, "alpha"), 10473), ("P01 split flag", ("nodes", 44909, "split"), True),
                                       ("P01 series -131", ("yser",), [0, -1, -1, -2, -5, -14, -42, -132])]:
                detected.append(expect_failure(label, lambda p=path, v=value: check_p01(mutated(P01_CLAIMS, p, v), c1)))
            c2 = compute_p02()
            for label, path, value in [("P02 A11 (20th decimal)", ("A11",), "1.85154362345595931770810671182524888"),
                                       ("P02 x(4P)", ("P4",), (Fr(12769, 7057), Fr(900271, 592704))),
                                       ("P02 h(E0) (20th decimal)", ("h0",), "-1.31053292591150951835227508330"),
                                       ("P02 disc ceiling", ("disc_hi",), Fr(529, 96))]:
                detected.append(expect_failure(label, lambda p=path, v=value: check_p02(mutated(P02_CLAIMS, p, v), c2)))
            c3 = compute_p03()
            detected.append(expect_failure("P03 e0 4->3", lambda: check_p03(mutated(P03_CLAIMS, ("e", "0"), 3), c3)))
            detected.append(expect_failure("P03 x-series z^6", lambda: check_p03(mutated(P03_CLAIMS, ("xser",), ["1", "1 + l", "-l", "l*(1 + l)", "-l*(l**2 + 2*l + 1)"]), c3)))
            c4 = compute_p04()
            detected.append(expect_failure("P04 eta series -7", lambda: check_p04(mutated(P04_CLAIMS, ("eta_O",), [1, 0, 1, 0, -6, 0, -8]), c4)))
            detected.append(expect_failure("P04 cleared mass", lambda: check_p04(mutated(P04_CLAIMS, ("cleared",), "2*pi*(1 - q)"), c4)))
            c5 = compute_p05()
            rows = copy.deepcopy(P05_CLAIMS["M_5cycle"])
            rows[97] = (193, 39, 58, "+")
            detected.append(expect_failure("P05 5A/5B sign flip", lambda: check_p05(mutated(P05_CLAIMS, ("M_5cycle",), rows), c5)))
            detected.append(expect_failure("P05 S4 list", lambda: check_p05(mutated(P05_CLAIMS, ("S4", (2, 2)), [71, 73]), c5)))
            detected.append(expect_failure("P05 V5 mod 25", lambda: check_p05(mutated(P05_CLAIMS, ("lift_R", "V"), 3), c5)))
            c6 = compute_p06()
            detected.append(expect_failure("P06 Theta multiplicity", lambda: check_p06(mutated(P06_CLAIMS, ("theta_s3c2", "V-"), 1), c6)))
            detected.append(expect_failure("P06 P_{Theta,17}", lambda: check_p06(mutated(P06_CLAIMS, ("P17",), "(1+T)*(1-T)**2"), c6)))
            detected.append(expect_failure("P06 P_{Theta,2}", lambda: check_p06(mutated(P06_CLAIMS, ("P2",), [1, -1, 1]), c6)))
            detected.append(expect_failure("P06 trace change", lambda: check_p06(mutated(P06_CLAIMS, ("trace_change",), -4), c6)))
            detected.append(expect_failure("P06 A5 class polynomial", lambda: check_p06(mutated(P06_CLAIMS, ("a5_class_poly", "3A"), "(1-T)**3*(1+T+T**2)**3*(1+T)**2"), c6)))
            bad = Path(td) / "inject.md"
            bad.write_text("clean text\n" + "sand" + "box:" + "/mnt/data/x\n", encoding="utf-8")
            detected.append(expect_failure("hygiene injection", lambda: require(not scan_hygiene([bad]), "hygiene hit")))
    return {"mutations_detected": len(detected), "labels": detected, "seconds": round(time.perf_counter() - t0, 2)}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--stage", action="append", choices=STAGES, help="stage to run (repeatable); default all")
    ap.add_argument("--checkpoint", help="JSON checkpoint path (written atomically after each stage)")
    ap.add_argument("--resume", action="store_true", help="skip stages already passed under the same binding")
    ap.add_argument("--selftest", action="store_true", help="checkpoint/resume tests and mutation controls in a temporary directory")
    args = ap.parse_args(argv)
    os.chdir(ROOT)
    t0 = time.perf_counter()
    try:
        if args.selftest:
            res = selftest()
            print(f"[selftest] PASS mutations_detected={res['mutations_detected']} time={res['seconds']}s")
            print("           " + "; ".join(res["labels"]))
        else:
            names = args.stage or STAGES
            run_stages(names, args.checkpoint, args.resume)
    except (CheckFailure, StageTimeout) as exc:
        print(f"FAIL: {exc}")
        return 1
    print(f"ALL PASS checks={COUNTER['checks']} wall={time.perf_counter() - t0:.2f}s binding={binding()[:16]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
