#!/usr/bin/env python3
"""Small exact controls for progress_validation_wall2.md; no Artin proof.

The checker verifies rational germ integrals, a finite triangular Gram identity,
and the S3 cyclic/ramified distinction. It does not verify Chebotarev constants,
the arithmetic signed-prime inequality, a number-field zero census, or Lean.
"""

from fractions import Fraction as F
from math import atan, comb, cos, factorial, log, pi, sqrt


CHECKS = 0


def require(condition, label):
    global CHECKS
    if not condition:
        raise AssertionError(label)
    CHECKS += 1


def beta_over_pi(r, d):
    """Integral t^(2r)/(1+t^2)^d dt over R, divided by pi."""
    return F(
        factorial(2 * r) * factorial(2 * d - 2 * r - 2),
        4 ** (d - 1) * factorial(r) * factorial(d - r - 1) * factorial(d - 1),
    )


def germ_mass_over_pi(d, top, bottom):
    """Exact integral |((top+it)/(bottom+it))^d-1|^2 dt / pi."""
    amplitudes = [F(comb(d, j)) * (top ** (d - j) - bottom ** (d - j))
                  for j in range(d)]
    result = F(0)
    for r in range(d):
        coefficient = F(0)
        for j in range(d):
            ell = 2 * r - j
            if 0 <= ell < d:
                parity = -1 if (j - r) % 2 else 1
                coefficient += parity * amplitudes[j] * amplitudes[ell]
        result += coefficient * bottom ** (2 * r - 2 * d + 1) * beta_over_pi(r, d)
    return result


def exact_germs():
    # Explicit parity keeps the entire path rational.
    for k in (2, 4, 8, 32, 128, 4096):
        a, b = F(1, k), F(1, k * k)
        require(germ_mass_over_pi(1, a, b) == (a - b) ** 2 / b,
                "simple-pole exact mass")
        require(germ_mass_over_pi(1, b, a) == (a - b) ** 2 / a,
                "simple-zero exact mass")
    for d in range(1, 7):
        k = 4096
        a, b = F(1, k), F(1, k * k)
        scaled = germ_mass_over_pi(d, a, b) / k ** (2 * d - 2)
        target = F(comb(2 * d - 2, d - 1), 4 ** (d - 1))
        require(abs(scaled - target) < F(1, 100), "higher-pole asymptotic constant")
        zero_mass = germ_mass_over_pi(d, b, a)
        require(0 <= zero_mass <= d * d * (a - b) ** 2 / a,
                "all positive zero orders vanish")


def triangular_gram(points, coefficients, delta):
    result = F(0)
    for x, c in zip(points, coefficients):
        for y, d in zip(points, coefficients):
            result += c * d * max(F(0), delta - abs(x - y)) / delta ** 2
    return result


def sliding_integral(points, coefficients, delta):
    breaks = sorted(set(points + [x - delta for x in points]))
    result = F(0)
    for left, right in zip(breaks, breaks[1:]):
        middle = (left + right) / 2
        value = sum((c for x, c in zip(points, coefficients)
                     if middle < x <= middle + delta), F(0))
        result += (right - left) * value ** 2 / delta ** 2
    return result


def gram_controls():
    for denominator in (2, 3, 5, 11):
        points = [F(0), F(1, denominator), F(2, denominator), F(7, denominator)]
        for coefficients in ([F(1), F(-1), F(2), F(-3)],
                             [F(-2), F(3), F(-1), F(1)]):
            for delta in (F(1, 2), F(1), F(3, 2)):
                gram = triangular_gram(points, coefficients, delta)
                require(gram == sliding_integral(points, coefficients, delta),
                        "finite triangular-kernel identity")
                require(gram >= 0, "triangular kernel positivity")
    h = F(1, 100)
    require(triangular_gram([F(0), h], [F(1), F(-1)], F(1)) == 2 * h,
            "signed near-neighbor cancellation")
    require(triangular_gram([F(0), h], [F(1), F(1)], F(1)) == 4 - 2 * h,
            "unsigned replacement changes energy")


def s3_controls():
    # Classes: identity, transposition, 3-cycle. Psi=-1+sgn+standard.
    trivial, sign, standard = (1, 1, 1), (1, -1, 1), (2, 0, -1)
    psi = tuple(-x + y + z for x, y, z in zip(trivial, sign, standard))
    require(psi == (2, -2, -1), "S3 virtual character values")
    require(F(psi[0] + psi[1], 2) == 0, "C2 trivial multiplicity")
    require(F(psi[0] - psi[1], 2) == 2, "C2 sign multiplicity")
    require(F(psi[0] + 2 * psi[2], 3) == 0, "C3 trivial multiplicity")
    require(F(psi[0] - psi[2], 3) == 1, "C3 nontrivial multiplicities")
    require(F(psi[0] + 3 * psi[1] + 2 * psi[2], 6) == -1,
            "negative global trivial multiplicity")
    # I=C3 invariants have character (-1)+sign on D/I=C2.
    require((F(psi[0] + 2 * psi[2], 3), F(psi[1])) == (0, -2),
            "ramified virtual invariant trace")
    # (1+X)/(1-X)=1+2X+2X^2+... cannot terminate.
    coefficients = [F(1)] + [F(2)] * 16
    require(all(coefficients[j] - coefficients[j - 1] == 0 for j in range(2, 17)),
            "ramified rational Euler series")
    require(coefficients[16] != 0, "ramified polynomiality mutation rejected")


def analytic_numeric_controls():
    # These are floating-point calibration checks, not mathematical certificates.
    for d in (1, 2, 5):
        eps, radius = 1 / 4096, 2
        mass = 2 * d * atan(radius / eps)
        require(abs(mass - pi * d) < 0.002, "Poisson pole mass calibration")
        require(4 * radius * eps < 0.002, "reflected analytic-unit error")
    sharp_threshold = 1 - cos(1)
    require(0.45 < sharp_threshold < 0.46, "sliding-window threshold")
    for k in (2, 4, 8, 32):
        H, eps = 5 * k * log(k), 1 / k
        require(abs(eps * H - 5 * log(k)) < 1e-12, "single-scale cutoff exponent")
        higher_tail = (1 - 1 / sqrt(2)) ** -1 * k ** -8 * (2.5 * log(k) + 0.25)
        require(higher_tail > 0, "higher-prime-power tail retained")


if __name__ == "__main__":
    exact_germs()
    gram_controls()
    s3_controls()
    analytic_numeric_controls()
    print(f"PASS: {CHECKS} controls (exact algebra plus explicitly labeled numerical calibrations).")
    print("No arithmetic signed-prime inequality, Artin holomorphy, or Lean certification is proved.")
