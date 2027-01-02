# Dyadic rescaling with a sharp omitted tail

Take arbitrary natural A, w, b, J with w ≥ 1, b ≤ w and J ≤ 2^b. Put P = (A+1)w, M = (A+2)w+b. Choose any real y, integer Z, natural heights hⱼ and real values vⱼ indexed by Fin J. Assume |vⱼ| ≤ 2^(2w) for each j and

    |y/2^P − Σⱼ vⱼ/2^hⱼ − Z| ≤ 2^(−2P).

Define tⱼ = 2^(P−hⱼ) vⱼ when hⱼ ≤ P+M, and tⱼ = 0 otherwise. The exponent is a signed integer. Both inequalities must hold on the same data, with exactly the indicated offset.

    Σⱼ |2^P (vⱼ/2^hⱼ) − tⱼ| ≤ 2^(−Aw−1)
    |y − Σⱼ tⱼ − 2^(Aw) (2^w Z)| ≤ 2^(−Aw)

This includes A = 0, b = 0, J = 0 and arbitrary large natural heights. The first bound is attained. No integrality or tensor representation of y or v is assumed.

## Consumer

The adapter uses this estimate to pass from the failure of a restricted crossing rule to a sign-square lower bound. At width w, an input is a quadruple of elements of Fin (2^w). The target is 1 exactly when opposite labels match, and 0 otherwise. A sign square has internal widths p and w−p for 0 ≤ p ≤ w, and four sign tables contracted around the square. Each square has its own natural denominator exponent h.

The rule asks, for each natural A and each positive natural D, at every sufficiently large w, for at most 2^⌊w/D⌋ integer squares of the same exact total width with entries of absolute value at most 1 and signed exponents of absolute value at most (A+2)w+⌊w/D⌋. One list must work for all inputs modulo 2^(Aw), to absolute error at most 2^(−Aw). The integer offset may depend on the input.

Assuming the rule fails, the conclusion gives a real δ > 0 and a natural A such that at unboundedly many widths w, for every natural J ≤ 2^(δw), no list of J sign squares fits the target divided by 2^((A+1)w) on all inputs modulo integers within 2^(−2(A+1)w). The failure of the rule remains a premise of this consumer. The scalar assertion itself has no such premise.

## Controls

All three use A = w = b = 1 and J = 2, so P = 2 and P+M = 6.

* Heights (1,6), values (−2,4), y = 0 and Z = 1 give error 1/16 at the retained endpoint.
* Replacing height 6 by 5 gives error 1/8 and violates the hypothesis.
* Heights (7,7), values (4,4), y = Z = 0 give error 1/16 and omitted absolute sum 1/4, exactly the upper bound.
