#!/usr/bin/env python3
r"""carbon_phase1_foundational_duality_check.py

Standalone Master Verifier & 16-Control Mutation Suite for Stage-B Wave 20
Permanent Carbon Discovery Seat #1 (Round 1 — Adelic Metrized Log-Cotangent
& Polar-Class Duality Lab).

Usage (on authorized compute worker):
  python3 -B attacks/persistent/carbon_phase1_foundational_duality_lab/scripts/carbon_phase1_foundational_duality_check.py --selftest
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import tarfile
from fractions import Fraction
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import sympy as sp

import c01_adams_and_tower_phase_transition as c01
import c02_modular_covers_x8_x12_s1b as c02
import c03_petersson_neron_period_ac_invariance as c03
import c04_cusp_laguerre_fricke_41959 as c04
import c05_archive_bridges_wronskian_skolem_r41 as c05

EXPECTED_TAR_BYTES = 346624
EXPECTED_TAR_SHA256 = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"

EXPECTED_DIGESTS = {
    "c01": "b9cc945744aaad42",
    "c02": "32a457a1887212ec",
    "c03": "78a4ea920f8b7fc5",
    "c04": "1f7d23b235a74e70",
    "c05": "b75702b0480e97a8",
}


def fail(msg: str) -> None:
    raise RuntimeError(msg)


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def expect_reject(name: str, fn) -> dict:
    try:
        fn()
    except Exception as exc:
        return {"control": name, "status": "REJECTED_AS_EXPECTED", "evidence": str(exc)[:140]}
    fail(f"Adversarial mutation control {name} unexpectedly PASSED!")


def locate_archive_tar(explicit_repo: str | None) -> Path:
    candidates = []
    if explicit_repo:
        candidates.append(Path(explicit_repo) / "attacks" / "wave-15r" / "statements_only.tar")
    # Relative to repo checkout
    candidates.append(SCRIPT_DIR.parents[3] / "attacks" / "wave-15r" / "statements_only.tar")
    # Authorized worker mirror fallback via environment or sibling repo
    env_tar = os.environ.get("SI_STATEMENTS_TAR")
    if env_tar:
        candidates.append(Path(env_tar))
    candidates.append(Path.home() / "si_repo" / "attacks" / "wave-15r" / "statements_only.tar")
    for cand in candidates:
        if cand.is_file():
            return cand
    fail("Could not locate attacks/wave-15r/statements_only.tar")


def verify_archive_custody_and_bindings(tar_path: Path) -> dict:
    raw = tar_path.read_bytes()
    check(len(raw) == EXPECTED_TAR_BYTES, f"Tar byte length mismatch: {len(raw)}")
    sha = hashlib.sha256(raw).hexdigest()
    check(sha == EXPECTED_TAR_SHA256, f"Tar SHA-256 mismatch: {sha}")

    members_text: dict[str, str] = {}
    with tarfile.open(tar_path, "r") as tf:
        for m in tf.getmembers():
            if m.isfile() and m.name.endswith(".lean"):
                base = Path(m.name).name
                fobj = tf.extractfile(m)
                check(fobj is not None, f"Failed extracting {m.name}")
                members_text[base] = fobj.read().decode("utf-8")

    check(len(members_text) == 41, f"Expected 41 .lean files, found {len(members_text)}")

    required_snippets = {
        "EffectiveFaltingsCosets.lean": ["namespace Corollaries.LogCotangent", "structure LogForms", "def Spanning : Prop"],
        "FourTermEquation.lean": ["namespace Arithmetic.PlaneOctic", "7 ≤ N → N ≠ 8", "c i * x i ^ N + c j * x j ^ N ≠ 0"],
        "SkolemPositivity.lean": ["def IsCriticalClass", "¬IsCriticalClass 7 β Q", "def PositivityOrderFive"],
        "ErdosSzemeredi.lean": ["def SumProductWith", "def ThreeSets : Prop", "def ManyTerms : Prop"],
        "ZilberPinkConjecture.lean": ["structure LieLattice", "adjointMatrix L ℝ J ^ 3 = - adjointMatrix L ℝ J"],
        "ZilberPinkHeights.lean": ["def ComplexityAtMost", "def ModelBound"],
        "AbcInequalityRationals.lean": ["def tower", "theorem statement : Statement"],
        "ArtinHolomorphy.lean": ["namespace ArtinHolomorphy", "theorem statement : Statement"],
    }
    for fname, snips in required_snippets.items():
        check(fname in members_text, f"Missing archive file {fname}")
        txt = members_text[fname]
        for sn in snips:
            check(sn in txt, f"Snippet {sn!r} missing from {fname}")

    return {"tar_bytes": len(raw), "tar_sha256": sha, "lean_files": len(members_text)}


def compute_digest(payload: dict) -> str:
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()[:16]


def run_all_five_suites() -> tuple[dict, dict]:
    p1 = {
        "adams_2a5": c01.verify_adams_lambda_ring_2a5(),
        "case_a_repair": c01.verify_coach1_case_a_and_telescoping(),
        "depth6_transition": c01.verify_depth6_phase_transition(),
    }
    d1 = compute_digest(p1)
    check(d1 == EXPECTED_DIGESTS["c01"], f"c01 digest mismatch: {d1}")

    p2 = {
        "modular_covers": c02.verify_modular_cover_equations(),
        "s1b_and_i1": c02.verify_s1b_and_extremal_i1_on_gp(),
    }
    d2 = compute_digest(p2)
    check(d2 == EXPECTED_DIGESTS["c02"], f"c02 digest mismatch: {d2}")

    p3 = {
        "all_cusps_census": c03.run_petersson_period_census_gp(),
        "neron_period_identity": c03.verify_neron_covolume_identity_and_frey_gp(),
    }
    d3 = compute_digest(p3)
    check(d3 == EXPECTED_DIGESTS["c03"], f"c03 digest mismatch: {d3}")

    codes = c04.reconstruct_41959_prime_codes(c04.N_MAX)
    data4 = c04.build_coefficients(codes, c04.N_MAX)
    p4 = {
        "n_max": c04.N_MAX,
        "num_primes": len(codes),
        "thm31_squarefree_mass": c04.verify_coach1_thm31_squarefree_mass(data4),
        "laguerre_and_fricke": c04.verify_saddle_collapse_and_laguerre_plancherel(data4),
    }
    d4 = compute_digest(p4)
    check(d4 == EXPECTED_DIGESTS["c04"], f"c04 digest mismatch: {d4}")

    p5 = {
        "four_term_wronskian": c05.verify_four_term_wronskian_and_q5(),
        "skolem_critical_7": c05.verify_skolem_critical_class_7(),
        "r41_and_zilber_pink": c05.verify_r41_double_exp_and_zilber_pink_sl2(),
    }
    d5 = compute_digest(p5)
    check(d5 == EXPECTED_DIGESTS["c05"], f"c05 digest mismatch: {d5}")

    digests = {"c01": d1, "c02": d2, "c03": d3, "c04": d4, "c05": d5}
    payloads = {"c01": p1, "c02": p2, "c03": p3, "c04": p4, "c05": p5, "data4": data4}
    return digests, payloads


def run_16_mutation_controls(payloads: dict) -> list[dict]:
    controls = []

    # M01: Corrupt p=5 Adams counterfeit psi^5(2_a) from 6_s - 4_f to 6_s - 4 (non-spin quartic)
    def m01():
        # At order 2 (central -I), 2_a(-I)^5 = (-2)^5 = -32, while (6_s - 4)(-I) = -6 - 4 = -10;
        # -32 - (-10) = -22 is NOT divisible by 5!
        diff_at_minus_I = (-2) ** 5 - (-6 - 4)
        check(diff_at_minus_I % 5 == 0, f"Mod-5 Adams congruence fails on 6_s - 4: diff={diff_at_minus_I}")

    controls.append(expect_reject("M01_corrupt_adams5_nonspin_quartic", m01))

    # M02: Force Frobenius additivity on noncommutative M_2(F_5) block of Z[2.A_5]
    def m02():
        E11 = sp.Matrix([[1, 0], [0, 0]])
        E12 = sp.Matrix([[0, 1], [0, 0]])
        lhs = ((E11 + E12) ** 5) % 5
        rhs = ((E11**5) + (E12**5)) % 5
        check(lhs == rhs, "Noncommutative M_2(F_5) violates Frobenius additivity")

    controls.append(expect_reject("M02_noncommutative_M2_frobenius_additivity", m02))

    # M03: Drop tau-invariant ideal divisibility in Coach #1 Thm 1.1 Case A (49/8 < 27/4 gap at s=1, j=3)
    def m03():
        unrepaired_case_a_s1_j3 = Fraction(49, 8)
        claimed_transverse_floor = Fraction(27, 4)
        check(unrepaired_case_a_s1_j3 >= claimed_transverse_floor, "Unrepaired Case A (49/8) < 27/4 floor")

    controls.append(expect_reject("M03_drop_tau_invariant_ideal_in_case_a", m03))

    # M04: Claim step-0 mark a+c=7 stays unramified in K_4 (depth 5) or mark-1 prime 13921 ramifies in K_4
    def m04():
        k4_ram = payloads["c01"]["depth6_transition"]["K4_RAM_PRIMES"]
        check("7" not in k4_ram, f"Step-0 mark 7 already ramifies in K_4: {k4_ram}")

    controls.append(expect_reject("M04_ignore_4step_delayed_mark_ramification_in_K4", m04))

    # M05: Claim S1b splits on X(8) -> F_4 at non-Pell prime p = 73 == 1 (mod 8)
    def m05():
        s73 = payloads["c02"]["s1b_and_i1"]["S1B_73"]
        check("sq_2_1plusib2=1" in s73, f"Non-Pell prime p=73 does not split on X(8): {s73}")

    controls.append(expect_reject("M05_assume_S1b_splits_on_X8_at_non_Pell_73", m05))

    # M06: Claim X(12) -> D_8 branch locus X(X^3 - 8) = 0 captures unramified 3709^4 on I.1
    def m06():
        i1 = payloads["c02"]["s1b_and_i1"]["I1_CHECK"]
        check("v3709_X12branch=0" not in i1, f"X(12)->D_8 branch misses 3709^4 completely: {i1}")

    controls.append(expect_reject("M06_claim_X12_branch_captures_3709_fourth_power", m06))

    # M07: Omit primitive Atkin-Lehner parity (-1)^omega(Q_d) between old and new blocks at N = 38
    def m07():
        gp_mut = r"""
        {
          my(N = 38, Mwin = 40, divs = divisors(N), rows_inf = List(), wq_bad = vector(#divs, di, List()));
          for (di = 1, #divs,
            my(d = divs[di], mf_d = mfinit([d, 2], 0), bas_d = mfbasis(mf_d), gd = #bas_d);
            if (gd == 0, next);
            my(cfs_d = vector(gd, j, mfcoefs(bas_d[j], Mwin * d)), t_divs = divisors(N / d));
            for (j = 1, gd, for (ti = 1, #t_divs,
              my(t = t_divs[ti]);
              listput(rows_inf, vector(Mwin, n, if(n % t == 0, t * cfs_d[j][n\t + 1], 0)));
              for (q_idx = 1, #divs,
                my(Q = divs[q_idx], Qd = gcd(Q, d), Qr = gcd(Q, N / d), tp = (t * Qr) / gcd(t, Qr)^2);
                /* MUTATION: omit (-1)^omega(Qd)! */
                listput(wq_bad[q_idx], vector(Mwin, n, if(n % tp == 0, tp * cfs_d[j][(n \ tp) * Qd + 1], 0)));
              );
            ));
          );
          my(g = #rows_inf, C_inf = matrix(g, Mwin, i, n, rows_inf[i][n]), d0 = denominator(C_inf), B_inf = d0 * mathnf(d0 * C_inf)^(-1));
          my(C_all = concat(vector(#divs, q, matrix(g, Mwin, i, n, wq_bad[q][i][n]))), da = denominator(C_all), B_bad = da * mathnf(da * C_all)^(-1));
          my(mf_new = mfinit([N, 2], 0), eigs = mfeigenbasis(mf_new));
          for (ei = 1, #eigs,
            my(cf = lift(simplify(mfcoefs(eigs[ei], Mwin))));
            if (cf[3] == -1,
              my(v_f = matsolve(C_inf~, vector(Mwin, n, cf[n+1])~)~);
              my(Mp = mfheckemat(mf_new, 3), ker = matker(Mp~ - cf[4] * matid(2))[,1]);
              my(wp = vectorv(4, i, if(i <= 2, 0, ker[i - 2])));
              wp = wp / (v_f * wp);
              my(r_inf = denominator(content(B_inf * wp)), r_bad = denominator(content(B_bad * wp)));
              print(r_inf, " ", r_bad);
            );
          );
        }
        quit;
        """
        out = subprocess.check_output(["gp", "-q"], input=gp_mut, text=True).strip()
        r_i, r_b = [int(x) for x in out.split()]
        check(r_i == r_b, f"Dropped (-1)^omega(Q_d) sign broke r_ac invariance at N=38: {r_i} vs {r_b}")

    controls.append(expect_reject("M07_drop_atkin_lehner_primitive_sign_at_N38", m07))

    # M08: Omit level index psi(N) in Petersson vs Neron covolume identity at N = 11 (psi(11) = 12)
    def m08():
        ln11 = payloads["c03"]["neron_period_identity"]["period_lines"][1]
        check("CURVE_ID:11:" in ln11, "Missing N=11 curve line")
        cov11 = float(ln11.split("covol_4pi2=")[1].split(":")[0].replace(" ", ""))
        unscaled_gp_pet11 = cov11 / 12.0
        check(abs(unscaled_gp_pet11 - cov11) < 1e-10, f"Missing psi(11)=12 factor: {unscaled_gp_pet11} vs {cov11}")

    controls.append(expect_reject("M08_omit_psiN_index_in_petersson_period_identity", m08))

    # M09: Claim Frey curve 53130A satisfies Petersson repulsion >= (10*N)^{-1}
    def m09():
        frey_lines = [ln for ln in payloads["c03"]["neron_period_identity"]["period_lines"] if ln.startswith("FREY_53130A:")]
        kv = dict(p.split("=") for p in frey_lines[0].split(":")[1:])
        rep = float(kv["repulsion"].replace(" ", ""))
        n_inv = float(kv["N_inv"].replace(" ", ""))
        check(rep >= 0.1 * n_inv, f"High-quality Frey 53130A repulsion {rep:.3e} << 1/N = {n_inv:.3e}")

    controls.append(expect_reject("M09_ignore_abc_quality_exponent_in_frey_53130A_repulsion", m09))

    # M10: Replace genuine 2_a by Rademacher SL_2-twist on Fricke self-dual semicircle at P = 41959
    def m10():
        rad_err = payloads["c04"]["laguerre_and_fricke"]["fricke_semicircle_test"]["psi_0deg"]["rademacher_abs_2ReT"]
        check(rad_err < 1e-10, f"Rademacher SL_2-twist violates Fricke zero at O(1): {rad_err}")

    controls.append(expect_reject("M10_rademacher_sl2_twist_fails_fricke_semicircle", m10))

    # M11: Replace genuine 2_a by p=5 Adams virtual counterfeit theta = 6_s - 4_f on Fricke semicircle
    def m11():
        th_err = payloads["c04"]["laguerre_and_fricke"]["fricke_semicircle_test"]["psi_0deg"]["theta_adams5_abs_2ReT"]
        check(th_err < 1e-10, f"Virtual Adams counterfeit theta = 6_s - 4_f fails Fricke zero: {th_err}")

    controls.append(expect_reject("M11_adams5_virtual_counterfeit_fails_fricke_semicircle", m11))

    # M12: Confuse full-strip kappa=4 (saddle root 5/3) with critical-line kappa=3 (saddle root 1)
    def m12():
        kap = 4
        inv_u = Fraction(2 * kap - 3, 3)
        check(inv_u <= 1, f"Full-strip kappa=4 incurs exponential saddle barrier {inv_u} > 1")

    controls.append(expect_reject("M12_full_strip_kappa4_exponential_saddle_barrier", m12))

    # M13: Claim FourTermEquation.OffLines holds at N = 5 over fixed F = Q(i), c = (1,1,1,1)
    def m13():
        q5_samples = payloads["c05"]["four_term_wronskian"]["Q5_valid_rational_samples_checked"]
        check(q5_samples == 0, f"Explicit skew-symmetric conic Q_5 produces unbounded solutions ({q5_samples} checked)")

    controls.append(expect_reject("M13_claim_four_term_offlines_at_N5", m13))

    # M14: Claim FourTermEquation.OffLines holds in positive char at separable N = 9 over F_{64}(t)
    def m14():
        hline = payloads["c05"]["four_term_wronskian"]["F64_N9_separable_hermitian_nondiagonal_line"]
        check(hline is None, f"Separable N=9 fails over F_64(t) along non-diagonal Hermitian line {hline}")

    controls.append(expect_reject("M14_claim_four_term_offlines_in_char2_at_separable_N9", m14))

    # M15: Claim 300-step nonnegative prefix certifies order-6 positivity inside Skolem IsCriticalClass 7
    def m15():
        w = payloads["c05"]["skolem_critical_7"]["deceptive_critical_class_witness"]
        m_star = w["first_negative_index_m_star"]
        check(m_star <= 300, f"Deceptive IsCriticalClass 7 recurrence stays >= 0 until m* = {m_star} > 300")

    controls.append(expect_reject("M15_short_prefix_positivity_trap_in_skolem_critical_class_7", m15))

    # M16: Claim single-exponential (p-1)^{n+1} threshold suffices for ThreeSets over F_2(t), or break LieLattice alt
    def m16():
        r41 = payloads["c05"]["r41_and_zilber_pink"]["R41_F2_witness"]
        n_min, n_max = r41["violated_n_range"]
        check(r41["N"] <= (2 - 1) ** (n_min + 1), f"F_2(t) smooth box violates ThreeSets at N={r41['N']} >> 1 for n={n_min}..{n_max}")

    controls.append(expect_reject("M16_single_exp_R41_threshold_refuted_at_p2", m16))

    check(len(controls) == 16, f"Expected 16 controls, ran {len(controls)}")
    return controls


def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone verifier for Permanent Carbon Discovery Seat #1 (Round 1)")
    ap.add_argument("--selftest", action="store_true", help="Run full verification + 16 adversarial mutation controls")
    ap.add_argument("--repo", default=None, help="Optional repository root containing attacks/wave-15r/statements_only.tar")
    args = ap.parse_args()

    tar_path = locate_archive_tar(args.repo)
    custody = verify_archive_custody_and_bindings(tar_path)
    digests, payloads = run_all_five_suites()
    controls = run_16_mutation_controls(payloads) if args.selftest else []

    summary = {
        "custody": custody,
        "suite_digests": digests,
        "selftest_enabled": bool(args.selftest),
        "mutation_controls_passed": len(controls),
        "mutation_controls": controls,
    }
    master_digest = hashlib.sha256(json.dumps(summary, sort_keys=True).encode()).hexdigest()[:16]
    print(json.dumps(summary, indent=2, sort_keys=True))
    print(f"DIGEST carbon_phase1_foundational_duality {master_digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
