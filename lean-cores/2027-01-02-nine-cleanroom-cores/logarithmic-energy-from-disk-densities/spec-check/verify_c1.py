import cmath
import math


def off_diag(points):
    total = 0.0
    q = len(points)
    for i in range(q):
        for j in range(q):
            if i != j:
                dist = abs(points[i] - points[j])
                total += 0.0 if dist == 0.0 else math.log(dist)
    return total


def circle_potential(w):
    norm_w = abs(w)
    return 0.0 if norm_w <= 1.0 else math.log(norm_w)


def circle_potential_quadrature(w, n_theta=4096):
    total = 0.0
    for k in range(n_theta):
        theta = 2.0 * math.pi * (k + 0.5) / n_theta
        t = cmath.rect(1.0, theta)
        dist = abs(w - t)
        total += 0.0 if dist == 0.0 else math.log(dist)
    return total / n_theta


def statement_rhs(q, potentials_at_y, energy_val, density_cost_val):
    return (
        2.0 * q * sum(potentials_at_y)
        - (q ** 2) * energy_val
        + 12.0 * q * (1.0 + math.log(2.0 * q) + density_cost_val)
    )


def custom_potential_exact(w, radius=1.0):
    s = abs(w)
    if s >= radius:
        return math.log(s)
    return math.log(radius) - 2.0 + 2.0 * math.sqrt(s / radius)


def custom_potential_quadrature(w, radius=1.0, n_u=600, n_theta=512):
    # Substitution rho = radius * u^2 maps (1 / (2 * sqrt(radius * rho))) d_rho to du on [0, 1].
    total = 0.0
    for iu in range(n_u):
        u = (iu + 0.5) / n_u
        rho = radius * (u ** 2)
        circle_avg = math.log(max(abs(w), rho))
        # Also cross-check angular average directly on a coarser subset.
        if iu % 20 == 0:
            ang = 0.0
            for it in range(n_theta):
                theta = 2.0 * math.pi * (it + 0.5) / n_theta
                dist = abs(w - cmath.rect(rho, theta))
                ang += math.log(dist)
            ang /= n_theta
            assert abs(ang - circle_avg) < 5e-3, f"Jensen mismatch: {ang} vs {circle_avg}"
        total += circle_avg
    return total / n_u


def custom_energy_exact(radius=1.0):
    return math.log(radius) - 1.0


def custom_A(w, radius=1.0):
    s = abs(w)
    if s == 0.0:
        return 0.0
    if s <= radius:
        return max(1.0, math.sqrt(2.0 / (radius * s)))
    return 1.0


def custom_density_cost_exact(radius=1.0):
    # For radius <= 2, sqrt(2 / (radius * rho)) >= 1 on all (0, radius].
    # For general radius > 0, A(rho) = max(1, sqrt(2 / (radius * rho))).
    rho_cut = min(radius, 2.0 / radius)
    u_cut = math.sqrt(rho_cut / radius)
    # Integral from u = 0 to u_cut of log(sqrt(2 / (radius^2 * u^2))) du
    # = integral_0^{u_cut} (0.5 * log(2 / radius^2) - log(u)) du
    # = 0.5 * log(2 / radius^2) * u_cut - (u_cut * log(u_cut) - u_cut)
    if u_cut == 0.0:
        return 0.0
    return 0.5 * math.log(2.0 / (radius ** 2)) * u_cut - u_cut * math.log(u_cut) + u_cut


def custom_density_cost_quadrature(radius=1.0, n_u=4000):
    total = 0.0
    for iu in range(n_u):
        u = (iu + 0.5) / n_u
        rho = radius * (u ** 2)
        total += math.log(custom_A(rho, radius=radius))
    return total / n_u


def custom_ball_measure_quadrature(w, r, radius=1.0, n_u=1200):
    # Exact angular fraction of circle {|z| = rho} inside B(w, r), integrated over u in (0, 1).
    s = abs(w)
    total = 0.0
    for iu in range(n_u):
        u = (iu + 0.5) / n_u
        rho = radius * (u ** 2)
        if abs(rho - s) >= r:
            continue
        if rho + s <= r:
            frac = 1.0
        else:
            # Law of cosines: |rho e^{i theta} - s|^2 = rho^2 + s^2 - 2 rho s cos(theta) < r^2
            cos_val = (rho ** 2 + s ** 2 - r ** 2) / (2.0 * rho * s)
            cos_val = max(-1.0, min(1.0, cos_val))
            frac = math.acos(cos_val) / math.pi
        total += frac
    return total / n_u


def main():
    lines = []
    lines.append("=== C1 Specification & Instance Verification ===")
    lines.append("")

    # 1. Given satisfier: Frozen.good
    y_good = [0.0 + 0.0j, 2.0 + 0.0j]
    q_good = 2
    v_good = [circle_potential(z) for z in y_good]
    for z, v_ex in zip(y_good, v_good):
        v_num = circle_potential_quadrature(z)
        assert abs(v_ex - v_num) < 1e-6
    lhs_good = off_diag(y_good)
    rhs_good = statement_rhs(q_good, v_good, 0.0, 0.0)
    assert q_good >= 2 and math.log(abs(y_good[0] - y_good[1])) > 0.0
    assert lhs_good <= rhs_good
    lines.append("[1] Given satisfier (Frozen.good):")
    lines.append(f"    q = {q_good}, y = [0, 2], NontrivialCase = True, Hyp = True")
    lines.append(f"    V(0) = {v_good[0]:.10f}, V(2) = {v_good[1]:.10f}, I = 0.0, D_mu = 0.0")
    lines.append(f"    LHS (offDiag) = {lhs_good:.10f} (= 2*log(2))")
    lines.append(f"    RHS           = {rhs_good:.10f} (= 24 + 52*log(2))")
    lines.append(f"    Slack         = {rhs_good - lhs_good:.10f} >= 0  [PASS]")
    lines.append("")

    # 2. Given excluded case: Frozen.bad
    y_bad = [0.0 + 0.0j, 0.0 + 0.0j]
    q_bad = 2
    distinct_bad = len({(z.real, z.imag) for z in y_bad}) == len(y_bad)
    lean_offdiag_bad = off_diag(y_bad)
    rhs_bad = statement_rhs(q_bad, [circle_potential(z) for z in y_bad], 0.0, 0.0)
    assert not distinct_bad
    lines.append("[2] Given excluded case (Frozen.bad):")
    lines.append(f"    q = {q_bad}, y = [0, 0], injective = {distinct_bad} -> Hyp = False")
    lines.append(
        f"    Lean junk offDiag (via Real.log 0 = 0) = {lean_offdiag_bad:.10f} "
        f"(vs mathematical -inf), RHS = {rhs_bad:.10f}"
    )
    lines.append("    Excluded cleanly by Hyp.distinct (Function.Injective)  [PASS]")
    lines.append("")

    # 3. Given boundary case: Frozen.single
    y_single = [1.0 + 0.0j]
    q_single = 1
    v_single_num = circle_potential_quadrature(y_single[0])
    v_single = [circle_potential(y_single[0])]
    assert abs(v_single[0] - v_single_num) < 2e-3
    lhs_single = off_diag(y_single)
    rhs_single = statement_rhs(q_single, v_single, 0.0, 0.0)
    assert lhs_single == 0.0 and lhs_single <= rhs_single
    lines.append("[3] Given boundary case (Frozen.single / Frozen.Endpoint):")
    lines.append("    q = 1 (lower endpoint of 1 <= q), y = [1] (on unit-circle support)")
    lines.append(f"    V(1) = {v_single[0]:.10f}, I = 0.0, D_mu = 0.0")
    lines.append(f"    LHS (offDiag) = {lhs_single:.10f}")
    lines.append(f"    RHS           = {rhs_single:.10f} (= 12*(1 + log(2)))")
    lines.append(f"    Slack         = {rhs_single - lhs_single:.10f} >= 0  [PASS]")
    lines.append("")

    # 4. Custom instance A: unbounded density on closed unit disk (radius = 1, I = -1 < 0)
    rad1 = 1.0
    y_custom = [0.0 + 0.0j, 0.25 + 0.0j, -1.0 + 0.0j, 2.0j]
    q_custom = len(y_custom)
    v_custom = [custom_potential_exact(z, radius=rad1) for z in y_custom]
    for z, v_ex in zip(y_custom, v_custom):
        v_q = custom_potential_quadrature(z, radius=rad1)
        assert abs(v_ex - v_q) < 2e-3, f"Potential mismatch at {z}: {v_ex} vs {v_q}"
    i_custom = custom_energy_exact(radius=rad1)
    d_custom = custom_density_cost_exact(radius=rad1)
    d_custom_q = custom_density_cost_quadrature(radius=rad1)
    assert abs(d_custom - (1.0 + 0.5 * math.log(2.0))) < 1e-12
    assert abs(d_custom - d_custom_q) < 1e-3

    # Verify disk bound mu(B(w, r)) <= min(1, A(w) * r) for w != 0, and failure of linear bound at w = 0.
    max_ratio = 0.0
    for s in [1e-4, 1e-2, 0.1, 0.25, 0.5, 0.9, 1.0, 1.5]:
        a_val = custom_A(s, radius=rad1)
        assert a_val >= 1.0
        for r in [1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5, 1.0, 2.0]:
            m_ball = custom_ball_measure_quadrature(s, r, radius=rad1)
            bound = min(1.0, a_val * r)
            ratio = m_ball / bound
            max_ratio = max(max_ratio, ratio)
            assert m_ball <= bound + 2e-3, f"Ball bound failed at s={s}, r={r}: {m_ball} > {bound}"
    # At w = 0 (mu-null singleton), mu(B(0, r)) = sqrt(r), so mu(B(0, r)) / r = 1 / sqrt(r) -> +inf.
    null_point_slope_1e6 = math.sqrt(1e-6) / 1e-6

    lhs_custom = off_diag(y_custom)
    rhs_custom = statement_rhs(q_custom, v_custom, i_custom, d_custom)
    assert lhs_custom <= rhs_custom

    lines.append("[4] Custom instance (unbounded density A(w) = sqrt(2/|w|) on unit disk, R = 1):")
    lines.append("    d_mu(rho e^{i theta}) = (1 / (2*sqrt(rho))) d_rho (d_theta / 2*pi) on (0, 1] x (0, 2*pi]")
    lines.append(f"    I = {i_custom:.10f} (nonzero negative energy)")
    lines.append(f"    D_mu = {d_custom:.10f} (= 1 + 0.5*log(2), unbounded A on support)")
    lines.append(
        f"    Ball bound check across non-zero w grid: max mu(B(w,r))/min(1,A(w)r) = {max_ratio:.6f} <= 1"
    )
    lines.append(
        f"    At mu-null origin w = 0, mu(B(0, 1e-6))/1e-6 = {null_point_slope_1e6:.1f} "
        "(confirming ae quantifier in Hyp.disks is essential)"
    )
    lines.append("    Points y = [0 (singular support), 1/4 (interior), -1 (boundary), 2i (exterior)], q = 4")
    lines.append(f"    LHS (offDiag) = {lhs_custom:.10f}")
    lines.append(f"    RHS           = {rhs_custom:.10f}")
    lines.append(f"    Slack         = {rhs_custom - lhs_custom:.10f} >= 0  [PASS]")
    lines.append("")

    # Stress-test multi-scale root-of-unity clusters on custom measure (R = 1)
    min_slack_cluster = float("inf")
    for eps in [1e-6, 1e-3, 1e-1, 0.5, 1.0, 10.0]:
        q_cl = 8
        pts = [cmath.rect(eps, 2.0 * math.pi * k / q_cl) for k in range(q_cl)]
        lhs_cl = off_diag(pts)
        rhs_cl = statement_rhs(
            q_cl,
            [custom_potential_exact(z, radius=rad1) for z in pts],
            i_custom,
            d_custom,
        )
        slack_cl = rhs_cl - lhs_cl
        min_slack_cluster = min(min_slack_cluster, slack_cl)
        assert slack_cl >= 0.0
    lines.append(
        f"    Multi-scale q = 8 cluster check (eps in [1e-6, 10]): min slack = {min_slack_cluster:.6f} >= 0  [PASS]"
    )
    lines.append("")

    # 5. Downstream Consumer & adapter check on rescaled custom measure (R = 4, I = log(4) - 1 > 0)
    rad4 = 4.0
    m_cons = 4
    d_cons = 40  # 8 * (m + 1) = 40 <= d
    rho_cons = [0.0 + 0.0j, 0.25 + 0.0j, -1.0 + 0.0j, 2.0j]
    i_cons = custom_energy_exact(radius=rad4)
    dmu_cons = custom_density_cost_exact(radius=rad4)
    sum_v_cons = sum(custom_potential_exact(z, radius=rad4) for z in rho_cons)
    j_cons = d_cons * sum_v_cons
    h_cons = d_cons * i_cons - j_cons / d_cons
    s_cons = 0.5
    t_scale = 1.0 + math.log(d_cons) + (h_cons + s_cons) / d_cons
    dg_cons = off_diag(rho_cons)
    assert d_cons >= 8 * (m_cons + 1)
    assert h_cons >= 0.0 and s_cons >= 0.0
    assert dmu_cons <= 100.0 * t_scale
    stmt_bound = statement_rhs(
        m_cons,
        [custom_potential_exact(z, radius=rad4) for z in rho_cons],
        i_cons,
        dmu_cons,
    )
    cons_bound = (
        (2.0 * (m_cons / d_cons) - (m_cons / d_cons) ** 2) * j_cons
        - (m_cons ** 2) * h_cons / d_cons
        + 2000.0 * m_cons * t_scale
    )
    assert dg_cons <= stmt_bound <= cons_bound
    lines.append("[5] Downstream Consumer & adapter check (rescaled R = 4 custom measure, m = 4, d = 40):")
    lines.append(
        f"    I = {i_cons:.10f}, H = {h_cons:.10f} >= 0, S = {s_cons:.10f} >= 0, J = {j_cons:.10f}"
    )
    lines.append(f"    D_mu = {dmu_cons:.10f} <= 100*T = {100.0 * t_scale:.10f}")
    lines.append(
        f"    D_g = {dg_cons:.10f} <= Statement RHS = {stmt_bound:.10f} <= Consumer RHS = {cons_bound:.10f}  [PASS]"
    )

    output_text = "\n".join(line.rstrip() for line in lines) + "\n"
    print(output_text, end="")


if __name__ == "__main__":
    main()
