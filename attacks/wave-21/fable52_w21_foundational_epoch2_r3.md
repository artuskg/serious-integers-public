# Wave 21 permanent foundational arithmetic-geometry seat — epoch 2, round 3 of 3

**Seat.** Fable 5.2 Bedrock, pure mathematics, final round of epoch 2. Date 2026-12-13. Repository HEAD when this report was frozen: `f524dac`.

**Inputs read.** The round 3 brief with its three boundary guards, my round 1 and round 2 reports and verifiers, the 41 Lean statements as before. For the requested claim block I read the field list and validator of `tools/claims.py` and seven records of `attacks/wave-20/claims.jsonl` (format only; among them the round 1 records of this seat). No strategic memo, wiki page or `private-archive` directory was opened. Section 9 lists every other file touched.

**Outputs.** This report, the verifier `attacks/checks/fable52_w21_foundational_epoch2_r3_check.py` (47 checks, of which 16 adversarial mutations, 0.1 s, stdlib only) and one inbox card. No tracked file was edited and nothing was committed.

**Conventions.** E_t: y^2 + (1-t)xy - ty = x^3 - t x^2, P = (0,0) of order 5, psi: E_t -> E'' = E_t/<P>. h_p is the canonical p-adic height in the Mazur-Stein-Tate normalisation. C_even: y^2 = f(x) = x^6 - 26x^4 - 30x^3 + 61x^2 + 90x + 29, J its Jacobian, K the splitting field of f (group A_5, totally real). T denotes an endomorphism with T^2 + T - 1 = 0. Every theorem of rounds 1 and 2 that is used here (P1, I, S, E, Lemma F) is single-lineage and unaudited; statements below that depend on them inherit that status (boundary guard C).

## 0. Verdict

1. **Wall 3, first digit of the 5-adic height (Q11): yes, and it is more than the baton's coordinate.** q(R) = 5 h_5(R) mod 5 is a quadratic form on E_t(Q)/5E_t(Q) with the torsion in its radical, hence a quadratic function of the Kummer class (Proposition Q). It is computed without any sigma function from the image point on E''. On 23 curves q(2R) = 4q(R) and q(3R) = 9q(R); at t = 22 two points give polar form 3 and Gram determinant 1, so q has rank 2 there. It is not a function of the one-dimensional Kummer coordinate mu(R) of the baton: the linear class Lambda(R) = (1/5) log_5 mu(R) vanishes on ten curves where q does not, and where both are non-zero the ratio q/Lambda^2 takes all four values.
2. **Wall 3, integrality for all odd torsion primes (Q12): yes.** For an elliptic curve over Q with a rational point of order p in {3, 5, 7}, multiplicative at its bad primes and good at p, the argument of round 2 gives p h_p(R) in Z_p up to the explicit constant c (Theorem I'). Its elementary form needs no sigma function: for the least m with mR in the formal group and non-singular at the bad primes, if p divides m then the unit u = -a/b of mR = (a/d^2, b/d^3) satisfies u^(p-1) = 1 mod p^2. Verified on 15 curves for p = 5, 6 for p = 7, 12 for p = 3. It fails on all five anomalous curves without a rational 5-torsion point that were tried; there the height has valuation -2.
3. **Wall 2 (Q13, Q14): constructed, and the answer to the decisive question is a barrier.** The Galois-stable total of the six roots is the F_4-structure of J[2]: its five synthemes are the five F_4-lines, and T modulo 2 is one of the two additive maps that rotate every syntheme (Proposition T). This labels the trace of Frobenius in F_4 at the ten primes of order 5 up to 151 and fixes the signs in A_7 = -1 - T, A_19 = -2 + 3T, A_29 = -6 - T, A_31 = -6 - 3T. C_even has good reduction at 2 and two nodes at 33413, so the conductor of J is 33413^2 and the newform has prime level 33413 (Proposition N). On the decisive question: J(C_even) supplies no inequality that excludes Theta. Three statements make this precise (Theorem B): the tensor category of J contains no non-trivial Artin representation; at every finite level the inflated packet stays honest on every subgroup that does not surject onto A_5, and on surjecting subgroups only the base change of rho_4 itself can detect it; and the one link that exists, the congruence modulo 2 between L(rho_4, s) and the entire Rankin-Selberg L-function L(f x f^sigma, s), is analytically inert, with an explicit pair of Artin L-functions congruent modulo 2 of which exactly one has a pole.

## 1. Boundary guards

- **Guard A.** Checked directly (stage A): at (t, p) = (11, 61) both kappa and lambda = 1/t are 5th powers, #E_t(F_61) = 50, the 5-torsion is C_5 x C_5, 5E(F_61) has two elements and P is not in it. So a statement about v_5(#E) is not a statement about divisibility of P. The label `HU-f` of the guard is not defined in my inputs and was not re-derived. Nothing in rounds 2 and 3 uses the joint law: Theorem I uses only that E_t(F_5) has order 5 or 10 and that P reduces to a point of order 5.
- **Guard B.** No class group statement is made in this round. The baton records that any use of the quintic extensions of round 1 must aim at a pointwise bound.
- **Guard C.** All theorem tags below are `unchecked`.

## 2. Objective 1: the first digit as a quadratic form

### 2.1 Proposition Q

Let t be an integer, not 0 or 3 modulo 5, and let c be the least common multiple of 2 and the exponents of the primes in t(t^2 - 11t - 1); assume 5 does not divide c (for example t(t^2 - 11t - 1) squarefree). By Theorem I of round 2, 5 h_5(R) lies in Z_5 for every R in E_t(Q).

**Proposition Q.** (a) q(R) = 5 h_5(R) mod 5 depends only on the class of R in E_t(Q)/5E_t(Q) and vanishes on torsion. (b) q is a quadratic form with values in F_5: q(aR) = a^2 q(R), and B(R,S) = q(R+S) - q(R) - q(S) is bilinear. (c) For any n prime to 5 such that Q = n psi(R) lies in the formal group of E'' at 5 and is non-singular at the bad primes,

    q(R) = n^-2 ( -q_5(u) + (a_1/2)(t_Q/5) )  mod 5,   u = t_Q/d(Q),  q_5(u) = (u^4 - 1)/5,  a_1 = 1 - t.

(d) Through the injection of E_t(Q)/5E_t(Q) into H^1(Q, E_t[5]), q is a quadratic function on the image of the Kummer map.

*Proof.* h_5 is a quadratic function with h_5(R+S) - h_5(R) - h_5(S) = 2<R,S>, and 2<R,S> lies in (1/5) Z_5 because each of the three heights does. So 5 h_5(R + 5S) = 5 h_5(R) + 25 (2<R,S>) + 125 h_5(S) = 5 h_5(R) modulo 5 Z_5, and heights vanish on torsion and are unchanged by adding torsion. This gives (a), (b), (d). (c) is Theorem I (a) with Lemma F of round 2 applied on E''. QED.

The formula (c) uses only the coordinates of one rational point on E''; the non-singularity condition is essential (at t = -56 = -2^3 * 7 the point 2 psi(R) is singular at a bad prime and the formula with n = 2 gives a wrong value; mutation in stage Z).

### 2.2 Tests

Stage Q evaluates (c) on 23 curves t in [-56, 57] with a point of infinite order and small abscissa.

- q(R) for t = -3, -11, -31, -21, -14, 37, 22 is 2, 1, 3, 2, 1, 0, 3: equal to the values 42, 26, 43, 22, 11, 95, 103 of 5 h_5(R) modulo 125 that round 2 obtained from the sigma function.
- q(2R) = 4 q(R) and q(3R) = 9 q(R) on all 23 curves, with 2R and 3R pushed through psi separately.
- The parallelogram law q(R1 + R2) + q(R1 - R2) = 2q(R1) + 2q(R2) holds on four curves with two visible points (t = 22, 39, 57, -23).
- t = 22, R1 with x = -44, R2 with x = -20: q = 3, 0, and q(R1 + R2) = 1, q(R1 - R2) = 0, so B(R1, R2) = 3 and 4 q(R1) q(R2) - B^2 = 1. A point combination a R1 + b R2 that is torsion, with (a, b) not both divisible by 5, would lie in the radical. So R1 and R2 are independent and q has rank 2 on E_22(Q)/5.

The tests of quadraticity are not vacuous as arithmetic (each value is a Fermat quotient of a different rational number), but they are forced by Proposition Q; they test the implementation and Lemma F, not a new law.

### 2.3 The coordinate mu is not enough

The baton's class mu(R) = y^2 (y - tx)/(x - t)^2 in Q*/Q*^5 is a homomorphism of R. Composing with x -> (1/5) log_5(x) mod 5 (Iwasawa's logarithm, log_5(5) = 0) gives a linear function Lambda: E_t(Q) -> F_5. Stage Q confirms Lambda(2R) = 2 Lambda(R) on the 23 curves.

- On ten curves (t = -56, -36, -31, -29, -23, -21, -11, 17, 19, 22) Lambda(R) = 0 and q(R) is not 0.
- On the eleven curves with Lambda(R) not 0 the ratio q(R)/Lambda(R)^2, which does not change when R is replaced by a multiple, is 2, 4, 4, 1, 1, 2, 2, 1, 3, 2, 2 for t = -48, -24, -16, -14, -13, -8, -3, 27, 39, 42, 57.

So q is not c Lambda^2 for a universal constant, nor for a constant up to squares. The first digit of the height is a function of the full Kummer class in H^1(Q, E[5]) and not of its image mu under the map to H^1(Q, mu_5). This closes question Q11 and hunch U1 of round 2 in the form: quadratic yes, expressible through the baton's coordinate no.

### 2.4 Theorem I': the three torsion primes

Let p be 3, 5 or 7 and E an elliptic curve over Q with a rational point P of order p, in one of the normal forms

    p = 3:  y^2 + xy + a3 y = x^3,                                  Delta = a3^3 (1 - 27 a3),             3 not dividing a3;
    p = 5:  E_t,                                                     Delta = t^5 (t^2 - 11t - 1),          t not 0, 3 mod 5;
    p = 7:  y^2 + (1 + d - d^2) xy + (d^2 - d^3) y = x^3 + (d^2 - d^3) x^2,  Delta = d^7 (d-1)^7 (d^3 - 8d^2 + 5d + 1),  d not 0, 1, 5 mod 7,

with integer parameter and c4 prime to Delta (checked for every curve used). At a prime l where P meets the node, put k_l = v_l(Delta)/p; at the other bad primes put k_l = v_l(Delta). Let c be the least common multiple of the k_l and of 2 (for p = 7: of the k_l only).

**Theorem I'.** For p = 5, 7 and every R in E(Q): v_p(h_p(R)) >= -1 - 2 v_p(c). In particular p h_p(R) lies in Z_p when p does not divide c.

*Proof.* As for Theorem I. The point P is not in the formal group at p (the formal group over Z_p has no torsion for p odd), so E(F_p) has order p or 2p (p = 3, 5) or 7 (p = 7), and psi(R) has order at most 2, respectively 1, modulo p on E'' = E/<P>. At a prime where P meets the node, E is a Tate curve with v(q) = p k_l, P corresponds to a p-th root of q up to a root of unity, and E'' has v(q'') = k_l; at the other bad primes P corresponds to a p-th root of unity, E'' has v(q'') = p k_l, and psi is u -> u^p. In both cases c psi(R) lies on the identity component. Hence c psi(R) is in the formal group at p and non-singular at the bad primes, its height lies in Z_p, and h_p(R) = h_p(c psi(R))/(p c^2). QED.

For p = 3 the same proof applies wherever the Mazur-Stein-Tate formula does. I did not check that their construction covers p = 3, so for p = 3 only the congruence below is claimed, as verified data.

**Corollary W (the elementary form).** Let m be the least positive integer with mR in the formal group at p and non-singular at the bad primes, and suppose v_p(m) = 1 and p does not divide c. Write mR = (a/d^2, b/d^3). Then (a/b)^(p-1) = 1 mod p^2.

*Proof.* mR = p Q_1 with Q_1 in the formal group over Z_p, because E(Q_p) is the product of the formal group and a finite group containing <P>. So v_p(t) >= 2 for t = t(mR), and sigma(t)/d = u (1 + O(t)) with u = t/d = -a/b gives p h_p(mR) = log_p(u) modulo p^2. Theorem I' says p h_p(mR) = p m^2 h_p(R) lies in p^2 Z_p. So log_p(u) is divisible by p^2, which is the congruence. QED.

Stage W:

| p | curves | multiples m | result |
|---|---|---|---|
| 5 | 15 curves E_t (t = -43, -36, -31, -29, -23, -21, -14, -13, -11, -3, 17, 19, 22, 39, 57) | 5 or 10 | u^4 = 1 mod 25 in all 15 |
| 5 | t = 37 | 2 (5 does not divide m) | no claim; q = 0 |
| 7 | d = -10, -8, 13, 16, 17, 20 with R = (20, 1400), (-16, 80), (-84, -1584), (-10, 1100), (42, 15484), (-100, -2800) | 14, 21, 7, 28, 28, 14 | u^6 = 1 mod 49 in all 6 |
| 3 | a3 = -29, -25, -16, -7, -4, 10, 11, 13, 17, 23, 25, 26 | 3 or 6 | u^2 = 1 mod 9 in all 12 |
| 5, contrast | y^2 = x^3 - x^2 + a4 x + a6 with (a4, a6) = (-5,-6), (-5,3), (-5,4), (-5,6), (0,-2): 5 or 10 points modulo 5, no rational 5-torsion | 5 | u^4 is not 1 mod 25 in all 5 |

A random unit satisfies the congruence with probability 1/p, so 33 successes are not chance. On the contrast curves v_5(t(5R)) = 1 and the height of R has valuation -2. The rational torsion point is what forces the extra divisibility: with it, mR is p times a point of the formal group; without it, mR is only p times a point of E(Q_p). Conversely v_5(t(5R)) = 1 certifies that these curves have no rational point of order 5.

Two qualifications, both checked in stage W. The contrast curves have additive reduction at 2 (minimal models, c4 even), so they differ from the hypotheses of Theorem I' in a second respect; this plays no role at 5, where only non-singularity of 5R at the bad primes is used. And the second curve, (a4, a6) = (-5, 3), has point counts divisible by 5 at 7, 11, 13 and 17, as a curve 5-isogenous to one with a point of order 5 would (not proved); the other four each have a count prime to 5. The congruence fails on it as well. This matches the theory: on the quotient side of the isogeny only v_5(h_5) >= -2 follows, so the integrality belongs to the curve that carries the point and not to its isogeny class.

## 3. Objective 2: the even sextic

### 3.1 Proposition N: reduction and conductor

**Proposition N.** (a) f = h^2 + 4g with h = x^3 + x + 1 and g = -7x^4 - 8x^3 + 15x^2 + 22x + 7, so C_even has the model y^2 + h y = g of discriminant 33413^2 and good reduction at 2. (b) 33413 is prime, and modulo 33413, f = q1^2 q2 with q1 = x^2 + 18335x + 5097 split with two distinct roots and q2 = x^2 + 30156x + 1876 squarefree and prime to q1: the reduction is a curve of genus 0 with two nodes. (c) Hence J has good reduction outside 33413 and purely toric reduction of rank 2 at 33413; its conductor is 33413^2. (d) J is the abelian surface of a newform f of weight 2, level 33413 and trivial character with coefficients in Z[phi], and f^sigma is not a twist of f.

*Proof.* (a), (b) are computations (stage C). (c) is the conductor formula for semistable reduction. (d): J is of GL_2-type over Q by Theorem E of round 2, hence modular (Khare-Wintenberger, Ribet); the level is the square root of the conductor (Carayol); the character is trivial because the coefficients are real and f has no complex multiplication; a twist relation would enlarge the endomorphism algebra over the algebraic closure, against Theorem E (b). QED.

### 3.2 Proposition T: the total is the F_4-structure

The non-zero elements of J[2] are the 15 duads {i, j} of roots, with {i,j} + {i,k} = {j,k} and {i,j} + {k,l} = the complementary duad. The Weil pairing of two duads is the parity of their intersection. A syntheme is a set of three disjoint duads; a total is a set of five synthemes containing every duad once. There are six totals.

**Proposition T.** (a) Each syntheme together with 0 is an isotropic plane of J[2], and a total is a partition of J[2] minus 0 into five such planes. (b) For each total there are exactly two additive maps of J[2] that rotate each of its five synthemes; they are inverse to each other, satisfy tau^2 + tau + 1 = 0 and are self-adjoint for the Weil pairing. So {0, 1, tau, tau^2} is a field F with four elements, and the five planes are the F-lines. (c) For C_even the total stable under Galois is the one with sum over its synthemes of (sum of the three duad products)^3 equal to -6260 (round 1). Its field F is the commutant of the Galois action on J[2] and equals End(J)/2 End(J). So T modulo 2 is tau or tau^2 for this total. (d) For a rotation tau of the stable total put Omega(tau) = sum over its synthemes {p1, tau p1, tau^2 p1} of (m1 - m2)(m2 - m3)(m3 - m1), m_i the product of the two roots of the i-th duad. Then Omega(tau) is a rational integer, Omega(tau^2) = -Omega(tau), and Omega = +1453 or -1453.

*Proof.* (a), (b) are finite checks (stage C). (c) A permutation of the roots that stabilises a total permutes its two rotations by conjugation; this is a homomorphism to a group of order 2, so it is trivial on the Galois group A_5, and the rotations of the stable total commute with Galois. The commutant of the Galois action on J[2] is a finite field because the action is irreducible (the Galois group is 2-transitive on the roots, hence transitive on the 15 non-zero points); it contains F, and it is not larger, since over a field with 16 elements J[2] would be a line and the image abelian. End(J)/2 End(J) has four elements, acts faithfully on J[2] and commutes with Galois by Theorem E, so it equals F. (d) The Galois group permutes the synthemes of the stable total and commutes with tau, so Omega is fixed by Galois; it is an algebraic integer. Reversing tau reverses each cyclic order. The value: the roots lie in (-5.5, 5.5), so |m_i| < 30.3 and |Omega| < 5 * 61^3 < 1.2 * 10^6; at each of ten primes of Frobenius order 5 (stage C) Omega^2 = 1453^2 modulo p, and the product of these primes exceeds 10^15. QED.

Let tau_+ be the rotation with Omega = +1453 and T_+ the root of X^2 + X - 1 in End(J) that reduces to tau_+. This is a canonical labelling: it uses only f.

### 3.3 Labelled traces

For a good prime p let A_p in Z[T_+] be the trace of Frobenius, so that the L-polynomial is X^4 + a1 X^3 + a2 X^2 + p a1 X + p^2 with a1 = -(A_p + A_p'), a2 = 2p + A_p A_p'. Its reduction modulo 2 is the F-trace of Frobenius on J[2], which equals Frob + Frob^-1 as a map of J[2]. At a prime where Frobenius has order 5 this is tau_+ or tau_+^2, and Omega decides which.

| p | 7 | 19 | 29 | 31 | 43 | 71 | 101 | 131 | 149 | 151 |
|---|---|---|---|---|---|---|---|---|---|---|
| F-trace | tau_+^2 | tau_+ | tau_+ | tau_+ | tau_+ | tau_+ | tau_+ | tau_+^2 | tau_+^2 | tau_+^2 |

With the point counts of round 2 this fixes the sign of the sqrt5-part:

    A_7 = -1 - T_+,   A_19 = -2 + 3 T_+,   A_29 = -6 - T_+,   A_31 = -6 - 3 T_+.

In the embedding T_+ = (-1 + sqrt5)/2 these are (-1 - sqrt5)/2, (-7 + 3 sqrt5)/2, (-11 - sqrt5)/2, (-9 - 3 sqrt5)/2. The eigenvalue system of the newform is now determined up to one global conjugation at these primes, which point counts alone cannot do. Label chi_3 so that chi_3(Frob_p) = phi exactly when the F-trace is tau_+. Then the value of Theta at a Frobenius of order 5 is 3 + phi where the F-trace is tau_+ and 3 + phi' where it is tau_+^2.

The mod sqrt5 representation of J is unrelated to K: at p = 3 Frobenius has eigenvalues 2 and 4 modulo sqrt5, of projective order 4, and A_5 has no element of order 4.

### 3.4 Theorem B: why J(C_even) cannot exclude Theta

Theta = 2*1 + chi_3 - rho_4 + chi_5 is the formal packet of round 1: a vector of orders at a point s_0 with a pole of L(rho_4, s), honest on every proper subgroup of A_5. Excluding it at every s_0 means proving that L(rho_4, s) is entire, where rho_4 is the degree 4 character with zeta of the quintic field equal to zeta(s) L(rho_4, s).

**Theorem B.** (a) *No relation in characteristic 0.* Every representation of the Galois group of Q with finite image that is a subquotient of a tensor construction on the l-adic Tate module of J (sums, tensor products, duals, Tate twists) is trivial. Consequently an identity between an Euler product built from such constructions and a product of Artin L-functions of K, valid at almost all primes, involves only the trivial character on the Artin side.

(b) *Finite level.* Let L be a finite Galois extension of Q containing K, for example K(J[N]), with group G onto A_5, and let Theta_G be the inflation of Theta. For every subgroup H of G whose image in A_5 is proper, the restriction of Theta_G to H is a genuine character. For every subgroup H that maps onto A_5 and every irreducible character psi of H other than the restriction of rho_4, the multiplicity of psi in the restriction of Theta_G is non-negative. So the only holomorphy statements at finite level that Theta_G violates are those for rho_4 restricted to a subgroup mapping onto A_5, that is, for a base change of rho_4.

(c) *The congruence modulo 2 exists.* For every good prime p, det(1 - X Frob_p | rho_4) = det(1 - X Frob_p | V_f tensor V_f^sigma) modulo 2 in Z[X]. The right side is the Euler factor of the Rankin-Selberg L-function L(f x f^sigma, s), which is entire. In the notation of round 2 this is rho_4 = V tensor V' = T(J) modulo 2: the negative coefficient of Theta is the multiplicity of the transcendental lattice of J modulo 2.

(d) *The congruence is analytically inert.* Let kappa = 1 - chi_3 - chi_3' + chi_5, the generator of the kernel of reduction modulo 2 on the character ring of A_5. Its Euler factor is 1 at primes of Frobenius order 1, 3, 5 and ((1 + X)/(1 - X))^2 at primes of order 2, which is 1 modulo 2. So zeta(s) L(rho_4, s) L(chi_5, s) and L(rho_4, s) L(chi_3, s) L(chi_3', s) are Artin L-functions of degree 10 with Euler factors congruent modulo 2 at every good prime, and exactly one of them has a pole at s = 1. Hence no argument whose only inputs are a congruence modulo 2 of Euler factors and analytic properties of one side can give analytic properties of the other, and (c) cannot give that L(rho_4, s) is entire.

*Proof.* (a) By Theorem E of round 2 the endomorphism algebra of J over the algebraic closure is Q(sqrt5), so the Zariski closure of the image of Galois on the l-adic Tate module is the group of pairs (g1, g2) in GL_2 x GL_2 with equal determinants (Ribet), which is connected. A subquotient of a tensor construction is a representation of this group; if the image of Galois in it is finite, so is the image of the algebraic group, hence trivial. For the consequence: the Zariski closure of Galois in the product of this group with A_5 projects onto both factors and its identity component lies in the first, so it is the whole product; by Chebotarev an identity at almost all primes is an identity of virtual characters of the product, and its irreducible characters are the external products. (b) If the image H' of H is proper, Theta restricted to H' is a genuine character (round 1) and the restriction of Theta_G to H is its inflation. If H maps onto A_5, the inflations of 1, chi_3, chi_3', rho_4, chi_5 restrict to distinct irreducible characters of H, so the restriction of Theta_G has multiplicities 2, 1, 0, -1, 1 on them and 0 on every other irreducible character. (c) Both polynomials depend only on the class of Frobenius: for orders 1, 2, 3, 5 the left side is (1-X)^4, (1-X)^2 (1+X)^2, (1-X)^2 (1+X+X^2), 1+X+X^2+X^3+X^4, and the right side is 1 - N X + (p (a1^2 - 2N) - 2p^2) X^2 - p^2 N X^3 + p^4 X^4 with N = a2 - 2p, which modulo 2 is 1 + a2 X + a1 X^2 + a2 X^3 + X^4; insert the parities of Proposition M of round 2. Entireness is Rankin-Selberg theory, since f^sigma is not a twist of f. (d) The Euler factors are computed from the character table (stage C). The first function has a simple pole at s = 1 from zeta, and Artin L-functions of non-trivial irreducible characters are holomorphic and non-zero at s = 1. QED.

**Answer to the decisive question.** J(C_even), its newform and all their finite-level data give no inequality that excludes Theta. What they give is exact but of another kind: the class of Frobenius in A_5 including the distinction between the two classes of order 5 (Section 3.3), the value of every packet at every Frobenius, and a degree 4 entire L-function congruent to L(rho_4, s) modulo 2. To exclude Theta one needs a theorem that produces analytic information for an even representation of weight 0 from a congruence with a form of weight 2; (d) shows that the congruence alone cannot carry it, and (a), (b) show there is no other link. The symmetry under the conjugation of Z[phi] is not where the obstruction sits: rho_4 itself is symmetric.

## 4. What changed

- The quadratic class that the baton asked for exists, is computable from one rational point on the quotient curve, and is strictly finer than the baton's Kummer coordinate.
- Integrality of p h_p holds at every odd prime that can occur as a rational torsion order, with an elementary congruence as witness and an explicit failure without torsion.
- The even test curve has prime level 33413, an explicit F_4-structure on its 2-torsion read off the six roots, and labelled Frobenius traces.
- For Wall 2 the round ends in a barrier with a verified witness, not in an inequality. No statement of the archive is proved or disproved.

## 5. Epoch 3 pure-math baton

```text
OBJECTS
 E_t: y^2+(1-t)xy-ty = x^3-t x^2, P=(0,0) of order 5, Delta = t^5(t^2-11t-1).  psi: E_t -> E'' = E_t/<P>,
 E'': y^2+(1-t)xy-ty = x^3-t x^2-5(t^3+2t^2-t)x-((1-t)^2-4t)(t^3+2t^2-t)-7(2t^4+t^3+t^2), Delta'' = t(t^2-11t-1)^5.
 Kummer coordinate mu(R) = y^2(y-tx)/(x-t)^2 mod 5th powers (a homomorphism in R).
 C: y^2 = x^6-26x^4-30x^3+61x^2+90x+29 = (x^3+x+1)^2 + 4(-7x^4-8x^3+15x^2+22x+7); six real roots, Galois group A_5.
 Theta = 2*1 + chi_3 - rho_4 + chi_5, a virtual character of A_5 that is genuine on every proper subgroup.
VERIFIED (single lineage, exact arithmetic; proofs unaudited)
 1. t integer, t not 0,3 mod 5, t(t^2-11t-1) squarefree: h_5(psi R) = 5 h_5(R) and 5 h_5(R) in Z_5 for all R in E_t(Q).
 2. For Q in the formal group, non-singular at bad primes: h_5(Q) = -q_5(t_Q/d_Q) + (a_1/2)(t_Q/5) mod 5, q_5(u) = (u^4-1)/5.
 3. q(R) = 5 h_5(R) mod 5 is a quadratic form on E_t(Q)/5E_t(Q), torsion in the radical; rank 2 at t = 22
    (x = -44, x = -20: q = 3, 0, polar form 3).  q is NOT a function of (1/5)log_5 mu(R) mod 5 (t = -31).
 4. Rational point of order p in {3,5,7}, multiplicative bad primes, m least with mR in the formal group and
    non-singular, p | m, mR = (a/d^2, b/d^3):  (a/b)^(p-1) = 1 mod p^2.  Fails without the torsion point.
 5. Igusa-Clebsch surface w^2 = I4, I10 L = 4 m^2, L = (I2-8w)/6, m = I6/36 - w^3/12 - w^2 L/18 contains C and every
    y^2 = x^2(x-t)^2(X_t(x)-a), X_t = x+(t^2-t)/x+t^2/x^2+(t^3+t^2)/(x-t)+t^4/(x-t)^2.
 6. End J(C) = Z[phi] over Q; conductor 33413^2 (two nodes at the prime 33413, good at 2); level 33413 by modularity (cited).
 7. J(C)[2]: 15 duads of roots; the total with sum of (sum of duad products)^3 = -6260 is Galois-stable; its five
    synthemes are the lines of an F_4-structure; T mod 2 rotates each syntheme; orientation invariant +-1453.
 8. Frobenius order 1,2 / 3 / 5 <=> (a1,a2) mod 2 = (0,0)/(0,1)/(1,1).  With T the rotation of invariant +1453:
    A_7 = -1-T, A_19 = -2+3T, A_29 = -6-T, A_31 = -6-3T (T^2+T-1 = 0; a1 = -(A+A'), a2 = 2p+AA').
 9. det(1-X Frob | rho_4) = det(1-X Frob | V_f (x) V_f^sigma) mod 2 at all good p; L(f x f^sigma) is entire (cited).
10. sum_p (carries of a+b in base p) log p = log C(a+b,a); carries do not bound the radical (5 + 27 = 32).
EXACT BARRIERS
 B1. Every sigma-height (1/p)log_p(sigma_W(z)exp(s z^2/2)/d) is quadratic; scaling does not certify s = E_2/12.
 B2. Tensor constructions on H^1(J(C)) contain no non-trivial Artin representation (connected monodromy, cited).
 B3. kappa = 1 - chi_3 - chi_3' + chi_5 has Euler factors 1 mod 2 and L(kappa,s) has a pole at s = 1: a congruence
     mod 2 with an entire L-function proves nothing about poles.
 B4. Inflations of Theta stay genuine on every subgroup not mapping onto A_5, at every finite level.
 B5. 25 | #E(F_p) does not give P in 5E(F_p): (t,p) = (11,61).  No lower bound for h_5 here: |h_5|_5 <= 5.
OPEN KILL QUESTIONS
 K1. Is q the cup product of the Kummer class with the first cyclotomic Z_5-layer?  Kill: a curve where it vanishes, q not.
 K2. Does p h_p in Z_p fail when p divides an exponent of the discriminant?  Find t with v_5(h_5(R)) < -1.
 K3. Is the trace A_p rational at every Frobenius of order 3 on C (true at 3, 11, 17, 23)?  Kill: one prime.
 K4. What datum beyond Euler factors mod 2 could transfer holomorphy from weight 2 to rho_4?  B3 kills the rest.
 K5. Pointwise, not on average: do the cyclic quintic fields of y^2 = x^2(x-t)^2(X_t(x)-a) bound 5-torsion of class groups?
```

## 6. Epistemic buckets

### 6.1 LOAD-BEARING PROVED

Each entry carries `[logical_type | verification_status | validity_scope]`. Nothing here has had an independent audit; everything that rests on rounds 1 and 2 inherits their unaudited status.

- **L1** `[theorem | unchecked | class]` Proposition Q: q = 5 h_5 mod 5 is a quadratic form on E_t(Q)/5E_t(Q) with torsion in the radical, given by the Fermat-quotient formula on E''. Rests on Theorem I and Lemma F of round 2. Stage Q: 23 curves, parallelogram law on 4, rank 2 at t = 22.
- **L2** `[theorem | unchecked | class]` Theorem I' for p = 5, 7 and Corollary W: v_p(h_p(R)) >= -1 - 2 v_p(c); (a/b)^(p-1) = 1 mod p^2 for mR. Rests on the functoriality of the Mazur-Tate height (cited from memory) and the Mazur-Stein-Tate formula. Stage W: 15 + 6 curves, and 5 contrast curves where it fails.
- **L3** `[theorem | unchecked | instance]` Proposition N (a), (b), (c): model at 2, two nodes at the prime 33413, conductor 33413^2 (stage C, exact).
- **L4** `[theorem | unchecked | instance]` Proposition T: the stable total is the F_4-structure of J[2]; exactly two rotations; self-adjoint; orientation invariant of absolute value 1453 (stage C, exact; uses Theorem E of round 2 for End(J)/2).
- **L5** `[theorem | unchecked | instance]` The labelled F-traces at ten primes and the four labelled traces A_7, A_19, A_29, A_31 (stage C; three mutations rejected).
- **L6** `[obstruction | unchecked | class]` Theorem B (b), (c), (d): finite-level honesty of Theta, the congruence modulo 2 with the Rankin-Selberg factor, and its inertness with the witness kappa. (b) is elementary; (c), (d) are checked on the class polynomials and at ten primes (stage C); entireness of the Rankin-Selberg L-function and non-vanishing at s = 1 are cited.
- **L7** `[theorem | unchecked | finite_test]` Boundary guard A at (t, p) = (11, 61) (stage A, exact).

### 6.2 CONDITIONAL / PARTIAL / NUMERIC

- **C1** `CONDITIONAL` Theorem B (a) uses Ribet's determination of the l-adic monodromy of abelian surfaces with real multiplication, cited from memory, and Theorem E of round 2.
- **C2** `CONDITIONAL` Proposition N (d) (newform of level 33413, trivial character) uses modularity of abelian varieties of GL_2-type and Carayol's conductor theorem, cited from memory.
- **C3** `NUMERIC` p = 3: the congruence u^2 = 1 mod 9 holds on 12 curves; the theorem is not claimed because I did not check that the Mazur-Stein-Tate construction covers p = 3.
- **C4** `PARTIAL` "Rank 2 at t = 22" means rank at least 2, and rests on Proposition Q. No descent was done.
- **C5** `PARTIAL` On the contrast curves the valuation -2 of the height is read from Lemma F at 5R (v_5(t) = 1, a_1 = 0). They are additive at 2, and one of them looks 5-isogenous to a curve with a point of order 5 (four point counts; no isogeny was computed).
- **C6** `PARTIAL` The label `HU-f` of boundary guard A is not defined in my inputs; the two failures quoted in the brief were not re-derived.
- **C7** `PARTIAL` The identification of tau_+ with a specific correspondence on C_even was not made; T_+ is defined by its reduction, which is canonical, and no equation of a correspondence is given.

### 6.3 HUNCHES & UNEXPLORED BRIDGES

- **U1** `HUNCH` q is the Bockstein of the Kummer class along the first layer of the cyclotomic Z_5-extension (the degree 5 subfield of the 25th cyclotomic field). This is the standard description of the p-adic height pairing modulo p; it would make q a secondary operation on H^1(Q, E[5]), which is what the baton looked for in the Heisenberg entry. Test: baton K1.
- **U2** `HUNCH` The curves with q(R) = 0 (t = -43, 37) are those where R becomes divisible by 5 over the first cyclotomic layer, or where the image point has an extra congruence; t = 37 is also the non-squarefree case 37 * 31^2.
- **U3** `HUNCH` The integer 1453 (a prime) is an invariant of the oriented A_5-structure of f; its square should be expressible through the invariants of the resolvent quintic.
- **U4** `HALF-PROOF` Theorem B (d) extends to every prime l: the kernel of reduction modulo l on the character ring always contains virtual characters whose L-functions have poles or zeros at s = 1, so congruences modulo l of Euler factors are analytically inert in general. Written here only for A_5 and l = 2.

### 6.4 FAILED / REFUTED / NEGATIVE REGISTER

No row was added to `attacks/wave-20/ACTIVE_ERRATA.md`, because this seat may not edit tracked files.

- **R1** `REFUTED` "The first digit of 5 h_5(R) is a function of the baton's Kummer coordinate mu(R)" (one reading of Q11 and of hunch U1 of round 2). Counterexample: t = -31, Lambda(R) = 0, q(R) = 3; the ratio q/Lambda^2 takes all four values. Scope: the family E_t; the statement with the full Kummer class is true (Proposition Q).
- **R2** `REFUTED` "p h_p(R) in Z_p for anomalous p in general." It fails on five curves without rational 5-torsion (valuation -2), one of which has the point counts of a curve 5-isogenous to a torsion curve. Scope: shows the torsion hypothesis of Theorem I' is needed, on the curve itself and not only in its isogeny class.
- **R3** `BARRIER` "J(C_even) supplies a global inequality excluding Theta." Theorem B. Scope: tensor constructions on J, all finite levels, and the congruence modulo 2; not a proof that Theta cannot be excluded by other means.
- **R4** `BARRIER` "Conjugation-symmetric data are the obstruction." No: rho_4 is symmetric; the obstruction is the absence of any characteristic 0 relation (Theorem B (a)).
- **R5** `REFUTED` Applying Lemma F to n psi(R) without checking non-singularity: at t = -56 it gives q(2R) different from 4 q(R).
- **R6** `REFUTED` "K is the field of the mod sqrt5 representation of J": Frobenius at 3 has projective order 4.

### 6.5 DO-NOT-REDO & KILL CRITERIA

- Do not look for q in the coordinate mu alone.
- Do not expect p h_p integral without a rational p-torsion point.
- Do not try to exclude Theta from point counts, torsion fields or tensor constructions of J(C_even).
- Do not use Lemma F on a point that is singular at a bad prime.
- IF a point R with q(2R) different from 4 q(R) is found with all conditions of Proposition Q satisfied, THEN Theorem I or Lemma F is false.
- IF a curve with a rational point of order 5 or 7, p not dividing c, violates Corollary W, THEN Theorem I' is false.
- IF a prime of Frobenius order 5 gives Omega different from +1453 and -1453 modulo p, THEN Proposition T (d) is false.
- IF an argument excludes Theta using only Euler factors modulo 2 and analytic facts about J, THEN it also excludes the pole of zeta(s) L(rho_4, s) L(chi_5, s) at s = 1 and is wrong.
- IF Theorem P1 of round 1 or Theorem E of round 2 fails audit, THEN Propositions N (d), T (c) and Theorem B (a), (c) fall back to conditional status; the finite checks remain.

## 7. Claim block

One record per line, in the schema of `attacks/wave-20/claims.jsonl`. The field `proof_commit` cannot be known before landing and is set to seven zeros; the spans are line ranges of this report with the SHA-256 of exactly those lines. Each record passes `validate_record` of `tools/claims.py` with deferred span check.

```claim-json
{"id": "CLM-W21-E2R3-001", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "Epoch 2 R3 · first digit of the 5-adic height is a quadratic form on E(Q)/5", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$E_t:y^2+(1-t)xy-ty=x^3-tx^2$ with $P=(0,0)$ of order five, $t\\in\\mathbb Z$, $t\\not\\equiv0,3\\pmod 5$, and $5\\nmid c$, where $c$ is the least common multiple of $2$ and the prime exponents of $t(t^2-11t-1)$. $h_5$ is the Mazur--Tate canonical $5$-adic height. Theorem I and Lemma F of Epoch 2 R2 are assumed (unaudited).", "statement_tex": "$q(R)=5h_5(R)\\bmod 5$ is an $\\mathbb F_5$-valued quadratic form on $E_t(\\mathbb Q)/5E_t(\\mathbb Q)$ with torsion in its radical, hence a quadratic function of the Kummer class in $H^1(\\mathbb Q,E_t[5])$. For $Q=n\\psi(R)$ in the formal group of $E_t/\\langle P\\rangle$, non-singular at the bad primes, $5\\nmid n$: $q(R)=n^{-2}\\bigl(-(u^4-1)/5+\\tfrac{1-t}{2}\\,t_Q/5\\bigr)\\bmod 5$ with $u=t_Q/d_Q$. At $t=22$ the points with $x=-44,-20$ have $q=3,0$ and polar form $3$, so $q$ has rank $2$ there.", "open_gap_tex": "Whether $q$ is the cup product of the Kummer class with the first layer of the cyclotomic $\\mathbb Z_5$-extension is untested. The rank at $t=22$ is a lower bound only.", "constants_exact": ["5h_5(R)\\bmod 5", "E_t(\\mathbb Q)/5E_t(\\mathbb Q)", "t=22", "x=-44,-20", "q=3,0"], "scope_counterexample": "The formula may not be applied to a multiple that is singular at a bad prime: at $t=-56$ the choice $n=2$ gives $q(2R)\\ne4q(R)$.", "next_target": "Compare $q$ with the cyclotomic cup product at $t=-3$ and $t=22$ (§5, K1).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch2_r3.md", "proof_commit": "0000000", "proof_span": {"start": 25, "end": 48, "sha256": "bc56526be96920a2e3d0072564a419dd667204a6528bed3b219585d435ab36af"}, "audit_path": "fable52_w21_epoch2_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": ""}
{"id": "CLM-W21-E2R3-002", "rev": 1, "rows": [25], "bin": 2, "wall": "W3", "title": "Epoch 2 R3 · p·h_p integrality and a Wieferich-type congruence at rational torsion primes", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$E/\\mathbb Q$ in Tate normal form with a rational point $P$ of order $p\\in\\{5,7\\}$, integer parameter, $p\\nmid\\Delta$, $c_4$ prime to $\\Delta$. $c$ is the least common multiple of the exponents $k_\\ell$ ($v_\\ell(\\Delta)/p$ where $P$ meets the node, $v_\\ell(\\Delta)$ otherwise) and, for $p=5$, of $2$. Functoriality of the Mazur--Tate height under isogeny is cited.", "statement_tex": "$v_p(h_p(R))\\ge-1-2v_p(c)$ for every $R\\in E(\\mathbb Q)$. If $p\\nmid c$, $m$ is least with $mR$ in the formal group at $p$ and non-singular at the bad primes, $v_p(m)=1$ and $mR=(a/d^2,b/d^3)$, then $(a/b)^{p-1}\\equiv1\\pmod{p^2}$. Verified on $15$ curves for $p=5$ and $6$ curves for $p=7$; the congruence also holds on $12$ curves with a point of order $3$.", "open_gap_tex": "For $p=3$ only the congruence is observed; whether the Mazur--Stein--Tate formula covers $p=3$ was not checked. The case $p\\mid c$ is untested.", "constants_exact": ["v_p(h_p(R))\\ge-1-2v_p(c)", "(a/b)^{p-1}\\equiv1\\pmod{p^2}", "$15$", "$12$"], "scope_counterexample": "Without a rational $5$-torsion point the congruence fails: on $y^2=x^3-x^2-5x-6$ with $R=(6,12)$ and $5$ points modulo $5$, $5R$ has $u^4\\not\\equiv1\\pmod{25}$ and $v_5(h_5(R))=-2$.", "next_target": "Find $t$ with $5$ dividing an exponent of $t(t^2-11t-1)$ and test $v_5(h_5(R))<-1$ (§5, K2).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch2_r3.md", "proof_commit": "0000000", "proof_span": {"start": 59, "end": 91, "sha256": "4abd59bd345ebec5efaca9e025b65e451e33fd7854024a27abe776f008896c03"}, "audit_path": "fable52_w21_epoch2_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": ""}
{"id": "CLM-W21-E2R3-003", "rev": 1, "rows": [25], "bin": 4, "wall": "W3", "title": "Epoch 2 R3 · first digit of the 5-adic height is not a function of the Kummer coordinate mu", "three_axis": "[counterexample | refuted | instance]", "status": "refuted", "exec": false, "hypotheses_tex": "On $E_t$ let $\\mu(R)=y^2(y-tx)/(x-t)^2\\in\\mathbb Q^\\times/\\mathbb Q^{\\times5}$ and $\\Lambda(R)=\\tfrac15\\log_5\\mu(R)\\bmod 5$, a linear function of $R$; $q(R)=5h_5(R)\\bmod 5$ as in CLM-W21-E2R3-001.", "statement_tex": "The proposal that $q$ factors through $\\Lambda$, or equals $c\\Lambda^2$ with $c$ constant even up to squares, is false. At $t=-31$ and $R$ with $x=-1$: $\\Lambda(R)=0$ and $q(R)=3$. On eleven curves with $\\Lambda(R)\\ne0$ the ratio $q/\\Lambda^2$ takes each of the values $1,2,3,4$.", "open_gap_tex": "What further structure relates $q$ to the full Kummer class in $H^1(\\mathbb Q,E_t[5])$ beyond quadraticity is open.", "constants_exact": ["t=-31", "\\Lambda(R)=0", "q(R)=3", "1,2,3,4"], "scope_counterexample": "$t=-31$, $x(R)=-1$: $\\Lambda=0$, $q=3$. Ten of the $23$ curves tested have $\\Lambda(R)=0\\ne q(R)$.", "next_target": "Use the full class in $H^1(\\mathbb Q,E_t[5])$, not $\\mu$, in any secondary operation (§5, K1).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch2_r3.md", "proof_commit": "0000000", "proof_span": {"start": 50, "end": 57, "sha256": "77add0fe3c1adb1af2932df0e4f0007b8fee840e2239ffde09a6df7163ebcfd9"}, "audit_path": "fable52_w21_epoch2_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": ""}
{"id": "CLM-W21-E2R3-004", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Epoch 2 R3 · even A_5 sextic: conductor 33413^2, F_4-structure from the stable total, labelled Frobenius traces", "three_axis": "[theorem | unchecked | instance]", "status": "qualified", "exec": false, "hypotheses_tex": "$C:y^2=f(x)=x^6-26x^4-30x^3+61x^2+90x+29$ and $J$ its Jacobian, with $\\operatorname{End}(J)=\\mathbb Z[\\varphi]$ (Epoch 2 R2 Theorem E, unaudited). Duads, synthemes and totals refer to the six roots of $f$.", "statement_tex": "$f=(x^3+x+1)^2+4(-7x^4-8x^3+15x^2+22x+7)$, so $C$ has good reduction at $2$; modulo the prime $33413$ it has two nodes, so $J$ has conductor $33413^2$. The Galois-stable total is a symplectic spread of $J[2]$ whose two rotations $\\tau,\\tau^2$ span $\\operatorname{End}(J)/2=\\mathbb F_4$; its orientation invariant is $\\Omega=\\pm1453$. With $T^2+T-1=0$ reducing to the rotation of invariant $+1453$: $A_7=-1-T$, $A_{19}=-2+3T$, $A_{29}=-6-T$, $A_{31}=-6-3T$.", "open_gap_tex": "The newform level $33413$ uses cited modularity and Carayol. No explicit correspondence realising $T$ is given. Rationality of $A_p$ at Frobenius of order $3$ is observed at four primes only.", "constants_exact": ["33413^2", "\\Omega=\\pm1453", "A_7=-1-T", "A_{19}=-2+3T", "A_{29}=-6-T", "A_{31}=-6-3T"], "scope_counterexample": "Point counts give $A_p$ only up to conjugation. For a total that is not Galois-stable, $\\mathrm{Frob}_7+\\mathrm{Frob}_7^{-1}$ is not one of its two rotations.", "next_target": "Decide rationality of $A_p$ at Frobenius of order $3$ (§5, K3).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch2_r3.md", "proof_commit": "0000000", "proof_span": {"start": 95, "end": 125, "sha256": "0412515cb88ce37c8bf7eb860aba33fecd17a4017b20045ec19e7a4536353e7f"}, "audit_path": "fable52_w21_epoch2_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": ""}
{"id": "CLM-W21-E2R3-005", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Epoch 2 R3 · barrier: data of J(C_even) cannot exclude the packet Theta", "three_axis": "[obstruction | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$K$ is the $A_5$ splitting field of the even sextic, $\\Theta=2\\cdot\\mathbf 1+\\chi_3-\\rho_4+\\chi_5$, and $J$ has real multiplication by $\\mathbb Z[\\varphi]$ with newform $f$. Ribet's monodromy theorem and Rankin--Selberg entireness are cited.", "statement_tex": "(a) Tensor constructions on the Tate module of $J$ contain no non-trivial Artin representation. (b) For every finite Galois $L\\supset K$ the inflation of $\\Theta$ is a genuine character on each subgroup whose image in $A_5$ is proper, and on subgroups mapping onto $A_5$ it has non-negative multiplicity at every irreducible character other than $\\rho_4$. (c) $\\det(1-X\\mathrm{Frob}_p\\mid\\rho_4)\\equiv\\det(1-X\\mathrm{Frob}_p\\mid V_f\\otimes V_{f^\\sigma})\\pmod 2$ at good $p$. (d) $\\kappa=1-\\chi_3-\\chi_3'+\\chi_5$ has Euler factors $\\equiv1\\pmod 2$ while $L(\\kappa,s)$ has a simple pole at $s=1$, so (c) cannot yield holomorphy of $L(\\rho_4,s)$.", "open_gap_tex": "This bars arguments from $J$, its finite-level data and Euler-factor congruences modulo $2$; it does not prove that $\\Theta$ cannot be excluded by other means. A transfer theorem using data beyond Euler factors is not ruled out.", "constants_exact": ["\\Theta=2\\cdot\\mathbf 1+\\chi_3-\\rho_4+\\chi_5", "\\kappa=1-\\chi_3-\\chi_3'+\\chi_5", "s=1"], "scope_counterexample": "$\\zeta(s)L(\\rho_4,s)L(\\chi_5,s)$ and $L(\\rho_4,s)L(\\chi_3,s)L(\\chi_3',s)$ have Euler factors congruent modulo $2$ at every good prime; only the first has a pole at $s=1$.", "next_target": "Name a datum beyond Euler factors modulo $2$ that a transfer from weight $2$ to $\\rho_4$ could use (§5, K4).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch2_r3.md", "proof_commit": "0000000", "proof_span": {"start": 127, "end": 141, "sha256": "8102cf920d0c8a3fdcca33723995a58dd8113c3975b41e42e23163f5bbe87144"}, "audit_path": "fable52_w21_epoch2_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": ""}
```

## 8. Baton status

Questions Q11 to Q14 of round 2: Q11 answered (Section 2.1 to 2.3); Q12 answered for p = 5, 7 and as data for p = 3 (Section 2.4); Q13 answered for the level, open for the rationality of traces at order 3 (baton K3); Q14 answered (Section 3.2, 3.3). The epoch 3 baton is Section 5.

## 9. Validation and hygiene

- Verifier: `python3 -B attacks/checks/fable52_w21_foundational_epoch2_r3_check.py` prints 47 of 47 checks passed, 16 of 16 mutations rejected, in 0.1 s (stages Q 8, W 7, C 12, A 3, Z 17). `--json` adds the tables quoted here. SHA-256 of the verifier: `8345880988e6b65a6005db4e808a87fdb0b1e4bf3c04ea8c1a16234af9df82fc`.
- Everything in the verifier is integer or rational arithmetic. The real roots of f were used only in exploration, to find the stable total and the value 1453; the verifier establishes both modulo ten primes.
- Not run: `tools/land_result.py --preflight` (as instructed). Its privacy pattern and the whitespace rules were applied to the three deliverables by the build script; the inbox card was dry-run through `validate_wiki.entry` and the canonical Markdown check; the claim records were passed through `validate_record`.
- Files opened besides the inputs named at the top: my own procedure notes; the build scripts and templates of rounds 1 and 2; the line count and the last matching line of `attacks/wave-20/ACTIVE_ERRATA.md` (to confirm that the round 2 row is being entered; its text was truncated on display).
- HEAD moved during the round: the landing of round 2 and several checkpoint commits of another seat. One of them, whose subject line reads "cross-wall fifth-power height defect", landed after the mathematics of this report was complete. Under the clean-room rule it was not opened, so a possible overlap with Section 2 is not assessed here.
- Exploration scripts are kept outside the repository in the agent scratch volume. Nothing was deleted. Every script of this round ran in under 0.3 s.
- Rounds 1 and 2 are tracked at this HEAD; the card links both reports and the Lean statements, and names the round 3 files without linking them.

```yaml
completion_record:
  proved: "Proposition Q [theorem|unchecked|class]: 5 h_5 mod 5 is a quadratic form on E_t(Q)/5E_t(Q), computed by a Fermat quotient on E_t/<P>; rank 2 at t = 22. Theorem I' and Corollary W [theorem|unchecked|class]: p h_p integral for rational torsion order p = 5, 7, with the congruence (a/b)^(p-1) = 1 mod p^2 for mR (also observed for p = 3). Proposition N [theorem|unchecked|instance]: C_even good at 2, two nodes at the prime 33413, conductor 33413^2. Proposition T [theorem|unchecked|instance]: the Galois-stable total is the F_4-structure of J[2]; labelled Frobenius traces A_7, A_19, A_29, A_31. Theorem B [obstruction|unchecked|class]: no characteristic 0 relation, finite-level honesty of Theta, and a congruence modulo 2 with an entire L-function that is analytically inert (witness kappa)."
  open_assumptions: "All of rounds 1 and 2 used here (Theorems P1, I, S, E, Lemma F) are unaudited; functoriality of the Mazur-Tate height, Ribet's monodromy theorem, modularity of GL_2-type and Carayol cited from memory; p = 3 only as data; rank at t = 22 is a lower bound."
  hunches: "U1 q is the Bockstein of the Kummer class along the first cyclotomic layer; U2 q = 0 cases as divisibility over that layer; U3 1453 as an invariant of the oriented A_5-structure; U4 inertness of congruences modulo l in general."
  refuted: "R1 q as a function of the Kummer coordinate mu (t = -31); R2 p h_p integral without rational p-torsion (five curves); R3 barrier: J(C_even) gives no inequality excluding Theta; R4 conjugation symmetry is not the obstruction; R5 Lemma F on a singular point (t = -56); R6 K is not the mod sqrt5 field of J."
  do_not_redo: "No search for q in mu alone; no integrality without torsion; no exclusion of Theta from J(C_even) data; no Lemma F on singular points. IF Corollary W fails on a torsion curve with p not dividing c THEN Theorem I' is false. IF an Euler-factor argument modulo 2 excludes Theta THEN it also removes the pole of zeta L(rho_4) L(chi_5) and is wrong."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM - closes the four open questions of the round 2 baton, replaces the search for an exclusion of Theta on the test curve by a barrier with an explicit witness, and hands epoch 3 a baton of eleven verified items; no anchor moved."
  audit_needed: "Proposition Q (through Theorem I and Lemma F of round 2); Theorem I' at non-split primes and for the cusp types of X_1(7); Proposition T (c); Theorem B (a) citation and (d) wording."
  next_attack: "Epoch 3: test baton K1 (cup product with the first cyclotomic layer against q) on t = -3 and t = 22; second-family audit of Theorems P1, I, S, E."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_foundational_epoch2_r3.md 90bdb7f72a91ab3f81af856d117fbdc87892322f03a610b40e20a4e437023b14"
    verifier: "attacks/checks/fable52_w21_foundational_epoch2_r3_check.py 8345880988e6b65a6005db4e808a87fdb0b1e4bf3c04ea8c1a16234af9df82fc"
    inbox: "wiki/inbox/20261213-191500_fable52-w21_foundational-epoch2-r3_e203.md 6552cccb53362f17744e1ad2a9e651082c1e48b2bef779068328edc601e7a19b"
```
