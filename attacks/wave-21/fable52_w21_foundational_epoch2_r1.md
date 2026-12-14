# Wave 21 permanent foundational arithmetic-geometry seat — epoch 2, round 1 of 3

**Seat.** Fable 5.2 Bedrock, fresh context, pure mathematics. Date 2026-12-13. Repository HEAD when this report was frozen: `d1db534`.

**Inputs read.** The 41 Lean statements in `statements_only/statements_only/*.lean` (read only: the final `Statement` of each file, and `ArtinHolomorphy`, `DedekindConjecture`, `ExtendedRiemannHypothesis`, `ClassGroupsAndFields` in full), the pure-math baton of the brief, the format file `tools/LANE_COMPLETION_SCHEMA.md` and the validators. No strategic memo, ledger, wiki page or web-UI directory was read. Section 8 lists every other file opened.

**Outputs.** This report, the verifier `attacks/checks/fable52_w21_foundational_epoch2_r1_check.py` (70 checks, of which 12 adversarial mutations, 0.5 s, stdlib only) and one inbox card. No tracked file was edited and nothing was committed.

## 0. Verdict

All four tests of the brief were run. Three of them end in a proved statement, one in an explicit test instance.

1. **Test 3 (spectral functionals on a triangle): independence, with an exact range.** Two functionals that satisfy every axiom of the brief and agree on all diagonal tensors take different values on the tensor W_3, for every non-degenerate triangle. On the equilateral triangle the set of attainable values of log_2 F(W_3) is exactly the interval from 0.9183 to 1 times half the perimeter. The value is forced exactly when the three terminals are collinear. A by-product: the normalisation "half the perimeter" of the brief holds for every monotone multiplicative functional if and only if the exponent of matrix multiplication is 2 (Section 2).
2. **Test 1 (Heisenberg central entry): it collapses.** In a basis-free form the Heisenberg datum of a point R is its Kummer class in H^1(Q, E[5]), which is additive in R. All three matrix entries of nR are n times those of R. The datum depends on R only modulo 5E(Q), so it cannot follow the canonical height. For t = -3, R = (-6,12) the Galois group is the full Heisenberg group of order 125 and the central entry is non-zero at the Frobenius of 431 (Section 3).
3. **Test 2 (real multiplication by Z[phi] and A_5): the baton's object is the Poncelet datum of the Humbert surface, and it is blind to A_5.** For every (t, a) the curve C_{t,a}: y^2 = x^2 (x-t)^2 (X_t(x) - a), built from the 5-isogeny coordinate X_t of the baton's curve E_t, has real multiplication by Z[phi] over Q. Its 2-torsion field is the field of a 5-isogeny descent on E_t, with Galois group inside D_5. Every Galois group that the baton's object produces is solvable with monomial characters, so the signed Artin wall is a known theorem on all of it. A genuine A_5 needs a surface whose Poncelet datum is irrational. There the virtual character Theta is excluded by known modularity theorems exactly when the A_5 field is not totally real. I give an explicit totally real A_5 sextic whose Jacobian passes the RM test: this is the open door, as one concrete curve (Section 4).
4. **Wildcard.** The nominated common object is the Poncelet fibration of the Humbert surface over X_1(5). It passed two of its kill tests and failed one (its sqrt5-torsion is not a Kummer extension). It reaches the Artin wall only at the solvable level, so it does not unify the three walls (Section 5).

The incumbent frame is therefore not made obsolete as an object, but two of its open questions are settled in the negative (Q3) or reduced to a known open problem (Q4), and one new exact equivalence is added (Test 3).

## 1. What the three walls ask

Read from the statements only. Wall 1 (effective heights): `AbcInequalityRationals`, `EffectiveSubspace`, `EffectiveRoth`, `EffectiveMordell` and their relatives ask for explicit height bounds. Wall 2 (signed analytic statements): `ArtinHolomorphy` asks that every non-trivial irreducible Artin L-series is entire; `DedekindConjecture` asks that zeta_K / zeta_k is entire for every extension K/k and that zeta_{KM} zeta_{K cap M} / (zeta_K zeta_M) is entire for any two number fields; `ExtendedRiemannHypothesis` asks that the zeros of every Dedekind zeta function in the half-plane Re s > 0 lie on the line Re s = 1/2. Wall 3 (uniformity): `LangSilvermanConjecture`, `SerreUniformityQuestion`, `ClassGroupsAndFields` (which bounds l-torsion in class groups and counts fields), `BogomolovMiyaokaYau`.

The signs matter in Wall 2. A packet of integers n(chi), one for each irreducible character of a Galois group, is a possible vector of zero orders at a point only if n(chi) >= 0. The baton's packet Theta = 2*1 + chi_3 - rho_4 + chi_5 on A_5 has n(rho_4) = -1, which would be a pole of zeta_{K_5} / zeta_Q for the quintic subfield K_5.

## 2. Test 3: spectral functionals on a metric triangle

### 2.1 Setting

Tensors are non-zero elements of U_1 (x) U_2 (x) U_3 with finite-dimensional complex spaces U_i; party i sits at the terminal s_i. Restriction T <= T' means T = (A_1 (x) A_2 (x) A_3) T' for linear maps A_i. D_S(d) is the diagonal tensor of size d on all three parties (the unit tensor). D_{ij}(d) is the diagonal tensor of size d on parties i and j with a fixed vector at the third party. W = e_1 e_0 e_0 + e_0 e_1 e_0 + e_0 e_0 e_1. The matrix multiplication tensor is M(d) = D_{12}(d) (x) D_{13}(d) (x) D_{23}(d).

A functional F with positive real values is **admissible** if (M) T <= T' implies F(T) <= F(T'), and (P) F(T (x) T') = F(T) F(T'). No additivity under direct sums is assumed; the brief's normalisation with exponent different from 1 rules it out.

For an admissible F put l_I = log_2 F(D_I(2)) for I = S or a pair. Then F(D_I(d)) = d^(l_I) for every d, because d -> F(D_I(d)) is non-decreasing and completely multiplicative. A tensor of rank one has F = 1, so every l_I >= 0.

Degeneration is respected: if T is a degeneration of T' with error degree e, then T^(x N) <= T'^(x N) (x) D_S(eN + 1), so F(T)^N <= F(T')^N (eN+1)^(l_S) and F(T) <= F(T').

### 2.2 Theorem T1: the three edge exponents form a metric, and half the perimeter is the largest possible value on the unit tensor

For every admissible F:

- (a) l_12 <= l_13 + l_23, and likewise for the other two pairs. Proof: D_13(d) (x) D_23(d) >= D_12(d) (party 3 contracts its two indices).
- (b) max l_ij <= l_S <= l_ij + l_jk for each middle party j. Proof: D_S(d) >= D_ij(d), and D_ij(d) (x) D_jk(d) >= D_S(d) (party j keeps the diagonal of its two indices).
- (c) l_S <= (l_12 + l_13 + l_23) / 2. Proof: M(n) degenerates to D_S(ceil(3 n^2 / 4)) (Strassen 1987), so (3n^2/4)^(l_S) <= n^(l_12 + l_13 + l_23) for all n.
- (d) The following are equivalent: (i) the exponent omega of matrix multiplication is 2; (ii) l_S = (l_12 + l_13 + l_23)/2 for every admissible F with l_S > 0.

Proof of (d). If omega = 2, then M(n) <= D_S(C n^(2+eps)) for every eps, so n^(l_12+l_13+l_23) <= (C n^(2+eps))^(l_S), which with (c) gives equality. If omega > 2, Strassen's spectral theorem gives a point phi of the asymptotic spectrum with phi(M(2)) = 2^omega. This phi is admissible with l_S = 1 and l_12 + l_13 + l_23 = omega > 2.

So the three numbers l_ij are the side lengths of a (possibly degenerate) triangle for every admissible functional, the brief's normalisation log_2 F(D_S(d)) = (perimeter / 2) log_2 d is the extremal case of (c), and no functional with a smaller exponent on D_S is known, since one would prove omega > 2. The four restrictions used in (a) and (b) are checked on explicit tensors by the verifier (stage T).

### 2.3 Theorem T2: W is not forced, with the exact range on the equilateral triangle

Let the triangle have sides l_12, l_13, l_23, half-perimeter y and Gromov products x_1 = (l_12 + l_13 - l_23)/2, x_2, x_3 (the tangent lengths of the incircle; x_i + x_j = l_ij, x_1 + x_2 + x_3 = y). Let M(S) be the set of admissible F with these l_ij and with l_S = y. Let h be the binary entropy and

    rho(theta) = max { theta_1 h(p_1) + theta_2 h(p_2) + theta_3 h(p_3) : p_i >= 0, p_1 + p_2 + p_3 = 1 }.

- (a) M(S) is not empty. F_B = zeta_1^(x_1) zeta_2^(x_2) zeta_3^(x_3), with zeta_i the rank of the flattening at party i, lies in M(S). So does F_A = (F^theta)^y with theta = x / y, where F^theta is the quantum functional of Christandl, Vrana and Zuiddam, which is monotone and multiplicative on all complex tensors and equals 2^(rho(theta)) on W, d^(theta_i + theta_j) on D_ij(d) and d on D_S(d). More generally, for a finite positive measure mu on the simplex with first moment x, F_mu = exp of the integral of log F^theta against mu lies in M(S).
- (b) Every F in M(S) satisfies max( max l_ij , y h(1/3) ) <= log_2 F(W) <= y. Proof: W >= D_ij(2); W^(x n) restricts to D_S(2^(n h(1/3) - o(n))) (Strassen 1991, the asymptotic subrank of W); and W is a degeneration of D_S(2).
- (c) log_2 F_B(W) = y and log_2 F_A(W) = y rho(x/y). Since rho is convex, the values log_2 F_mu(W) fill exactly the interval [ y rho(x/y), y ].
- (d) F(W) is the same for all F in M(S) if and only if the triangle is degenerate (some x_i = 0), and then F(W) = 2^y. Proof: if x_3 = 0 then l_12 = y and (b) gives equality. If all x_i > 0 then rho(x/y) < 1, because h(p_i) = 1 for all three i is impossible on the simplex.
- (e) On the equilateral triangle rho(x/y) = h(1/3) = log_2 3 - 2/3 = 0.918295..., so by (b) and (c) the set of values of log_2 F(W) over M(S) is exactly [ y h(1/3), y ].

Numbers from the verifier (log_2 of the value on W):

| triangle | y | F_B | F_A | lower bound proved for all F |
|---|---|---|---|---|
| 2, 2, 2 | 3 | 3 | 2.754888 | 2.754888 |
| 3, 4, 5 | 6 | 6 | 5.593448 | 5.509775 |
| 5, 6, 10 | 10.5 | 10.5 | 10.163478 | 10 |
| 3, 4, 7 (collinear) | 7 | 7 | 7 | 7 |

### 2.4 What stays open in Test 3

For a triangle that is neither equilateral nor degenerate the infimum of log_2 F(W) over M(S) lies between max(max l_ij, y h(1/3)) and y rho(x/y). It equals the upper value if W^(x n) restricts asymptotically to D_S(2^(g n)) (x) D_12(2^(r_12 n)) (x) D_13(2^(r_13 n)) with g = h_2 + h_3 - h_1, r_12 = h_1 - h_3, r_13 = h_1 - h_2, where h_i = h(p_i) at the maximiser p of rho(x/y) and party 1 has the largest x_i. This target has no triangle of pairs, so the question is not tied to omega.

The functional F_A is the only power of a single quantum functional in M(S). Whether other points of the asymptotic spectrum exist is open, so uniqueness inside the class "power of one spectral point" is also open.

Reading for the height walls: the axioms fix a scale on diagonal tensors only. On the smallest off-diagonal tensor the scale is free within a factor h(1/3) in the exponent. No canonical finite-level height comes out of these axioms.

## 3. Test 1: the Heisenberg central entry is linear in R

### 3.1 Lemma H1

Let E be an elliptic curve over Q with a rational point P of order 5, let G be the absolute Galois group of Q(zeta_5), and let P, Q be a basis of E[5]. Then sigma Q = Q + a(sigma) P on G. For R in E(Q) and S with 5S = R write sigma S - S = c(sigma) P + b(sigma) Q.

- (i) b is a homomorphism and c(sigma tau) = c(sigma) + c(tau) + a(sigma) b(tau). So sigma -> (a, b, c) is a homomorphism to the Heisenberg group of F_5.
- (ii) Replacing S by S + uP + vQ leaves b unchanged and replaces c by c + v a.
- (iii) If 5S = R and 5S' = R', then S + S' divides R + R' and (b, c) for it is the sum, as functions on G. For an integer n, nS divides nR and its pair is n (b, c).
- (iv) If R lies in 5E(Q), then S can be taken rational and (b, c) = 0.

Proof: sigma(S + S') - (S + S') = (sigma S - S) + (sigma S' - S'), and the rest is substitution. Basis-free, the datum is the Kummer class of R in H^1(Q, E[5]), and E(Q)/5E(Q) -> H^1(Q, E[5]) is an injective homomorphism.

**Consequence.** The isomorphism class of the Heisenberg datum of R, and every invariant computed from the field Q(zeta_5, kappa^(1/5), mu(R)^(1/5), S), depends on R only through its class in E(Q)/5E(Q), a finite group. Along the multiples nR it has period 5 in n, while the canonical height of nR is n^2 times that of R. So the central entry is not a secondary quadratic class. It gives no inequality between the canonical height and log|t^5 (t^2 - 11t - 1)| beyond the statement that a non-zero class means R is not divisible by 5. The baton's sentence "not a homomorphism in R" is true only for the matrix entry c as a function on the Galois group; as a function of R the datum is additive.

### 3.2 The instance t = -3, R = (-6, 12)

Exact, from the verifier (stage H):

- mu(R) = -96 = 3 * (-2)^5, class 3. mu(nR) / mu(R)^n is a rational 5th power for n = 1, ..., 7. The naive heights log max(|num x|, den x) of nR are 1.79, 4.65, 8.92, 14.22, 20.98, 30.89, 42.37, so h(nR)/n^2 settles near 0.86 while the class of nR repeats with period 5.
- Among the 225 primes p = 1 mod 5 below 7000 (41 excluded) the four patterns (kappa(-3) a 5th power or not, 3 a 5th power or not) occur 156, 32, 23, 14 times. So kappa(-3) and 3 are independent modulo 5th powers in Q(zeta_5), the map (a, b) is onto F_5^2, and the image of G is the full Heisenberg group of order 125 (a subgroup that maps onto the quotient by the centre is the whole group).
- At the 14 primes where both are 5th powers, 25 divides #E(F_p), and the central entry at Frobenius is zero exactly when R lies in 5E(F_p). This happens at p = 1051 only; at p = 431, 1871, 2131, 2281, 2591, 2621, 3851, 4051, 4111, 5351, 6301, 6421, 6991 it is non-zero.
- Control: 5R lies in 5E(F_431) although R does not.

### 3.3 Where a quadratic secondary class does live

The class that is quadratic in R and built from the same Kummer class is the 5-adic height: the central coordinate of the mixed extension with graded pieces Q_5(1), V_5 E, Q_5 (Nekovar). For E_{-3} the prime 5 is good and ordinary, and anomalous since E has a rational 5-torsion point. This was not computed. It is listed as a hunch in Section 6.3.

## 4. Test 2: real multiplication by Z[phi], A_5, and the Poncelet dictionary

### 4.1 Theorem P1: the Mestre-Poncelet curve over the baton's family

Let t be rational and non-zero, E_t and P = (0,0) as in the baton, 2P = (t, t^2). Velu's sum over the kernel gives the coordinate of the isogeny pi: E_t -> E_t / <P>:

    X_t(x) = x + (t^2 - t)/x + t^2/x^2 + (t^3 + t^2)/(x - t) + t^4/(x - t)^2.

X_t(x(R)) is invariant under R -> R + P and R -> -R and has degree 10 on E_t, so it is a coordinate on the quotient of E_t / <P> by -1. For a rational a put

    f_{t,a}(x) = x^2 (x - t)^2 (X_t(x) - a)
               = x^5 - (2t + a) x^4 + (t^3 + 3t^2 - t + 2at) x^3 - t^2 (3t - 3 + a) x^2 + t^3 (t - 3) x + t^4,
    C_{t,a}:  y^2 = f_{t,a}(x).

When f_{t,a} is squarefree, C_{t,a} has genus 2 and:

- (i) J(C_{t,a}) has an endomorphism T defined over Q with T^2 + T - 1 = 0, hence real multiplication by Z[phi].
- (ii) The Weierstrass points are the point at infinity and (x(Q + iP), 0) for i in Z/5, where Q is a point of E_t with X_t(x(Q)) = a. The Galois group of f_{t,a} over Q lies in D_5, so the discriminant of f_{t,a} is a square. The 2-torsion field of J(C_{t,a}) is the field generated by the x-coordinates of the fibre of pi over the point Q' with coordinate a: it is the field of the 5-isogeny descent of Q'.
- (iii) C_{t,a} has the rational points (0, +-t^2) and (t, +-t^3) for every a. If a = X_t(x(R)) with R in E_t(Q), then f_{t,a} = prod over i of (x - x(R + iP)) splits over Q.

Proof of (i). Write w = y / (x (x - t)), so C_{t,a} is the curve w^2 = X_t(x) - a. The map g: (x, w) -> (X_t(x), w) has degree 5 onto the conic w^2 = x' - a, of genus 0. For a point (x(R), w) let T send it to (x(R + P), w) + (x(R - P), w) and T_2 to (x(R + 2P), w) + (x(R - 2P), w). These are symmetric correspondences defined over Q because the set {P, -P} is rational. The fibre of g is 1 + T + T_2, which factors through the Jacobian of the conic, so 1 + T + T_2 = 0 on J. Composing, T^2 = 2 + T_2. Hence T^2 + T - 1 = 0. This is Mestre's construction (1991) applied to (E_t, <P>).

Proof of (ii). The zeros of y are the zeros of X_t(x) - a. A Galois element sends Q to +-Q + jP, so it acts on the index i by i -> +-i + j.

Checks (stage M): the coefficients of X_t are verified exactly for t = -3 on 30 distinct points of E_{-3}(Q) (the difference X(x(R + P)) - X(x(R)) has at most 20 poles), and for every good t modulo 101 on 988 cosets. For t = -3 and R = (-6, 12): a = 29/4 and the five roots are -6, -1, -3/4, 3, 6. The discriminant is an exact square for 7 pairs (t, a). The RM test (the real quadratic of Frobenius has discriminant 0, a square or 5 times a square) passes for these 7 curves at all good primes up to 23, and the factorisation types modulo p < 120 are only (5), (1,2,2), (1,1,1,1,1).

In Humbert's language the five finite Weierstrass points are a Poncelet pentagon and (E_t, P) is the elliptic curve with its 5-torsion point that closes it. So the baton's object is the Poncelet datum of a rational curve on the Humbert surface of discriminant 5.

### 4.2 The dictionary between the primes 2 and 5

Under the exceptional isomorphism SL_2(F_4) = PSL_2(F_5) = A_5, the group D_5 is the Borel subgroup on the PSL_2(F_5) side and the normaliser of a non-split torus on the SL_2(F_4) side. Theorem P1 realises this: a Borel structure at 5 on E_t (the rational subgroup <P>) becomes the mod 2 image of the surface J(C_{t,a}), which is non-Borel in SL_2(F_4) (the Borel there is A_4) but dihedral.

### 4.3 Proposition P2: the baton's object is monomial on Wall 2

Every Galois group attached to the baton's data is solvable with all irreducible characters monomial: the image on E_t[5] lies in the group of matrices (1, *; 0, chi), of order dividing 20; the Heisenberg groups of Section 3 are 5-groups extended by a cyclic group; the image on J(C_{t,a})[2] lies in D_5. For such fields every Artin L-series is a Hecke L-series and is entire, by class field theory. So no statement about these objects can meet the packet Theta, and the incumbent frame carries no information about the part of `ArtinHolomorphy` and of the quotient statement in `DedekindConjecture` that is open.

### 4.4 Genuine A_5: the parity criterion and two explicit curves

Let f be a sextic over Q with Galois group A_5 acting transitively on the six roots (the action of PSL_2(F_5) on the projective line), K its splitting field. Complex conjugation is trivial or an involution of A_5, with cycle type (2,2,1,1) on the roots. So f has 6 or 2 real roots.

- **Two real roots (odd case).** The projective representation lifts to an odd icosahedral representation of dimension 2, which is modular (Khare-Wintenberger, Kisin). Then L(chi_3) and L(chi_3') are adjoint L-functions of non-dihedral cusp forms (Gelbart-Jacquet), L(rho_4) is a twisted Rankin-Selberg product of two cusp forms that are not twists of each other's duals (Jacquet), and L(chi_5) is a Hecke L-function of the quintic subfield, since chi_5 is induced from a cubic character of A_4. All are entire. The packet Theta cannot occur, with no assumption.
- **Six real roots (even case).** Monomial characters give that L(chi_5), L(chi_3) L(chi_3'), L(chi_3) L(rho_4) L(chi_5) and the like are entire. L(chi_3), L(chi_3') and L(rho_4) = zeta_{K_5} / zeta_Q separately are open, as far as I know. Theta satisfies every inequality that comes from induction from proper subgroups (Section 4.5).

Explicit instances, with exact certificates (stage X):

- F_67: y^2 = x^6 + 2x^5 + x^4 - 2x^3 + 2x^2 - 4x + 1 (the model I recall for X_0(67) modulo its Atkin-Lehner involution). Discriminant a square, total-resolvent with exactly one integer root (217, simple), Frobenius types (1,5) and (3,3) present: the Galois group is A_5. Two real roots. RM test passes at 9 primes.
- **C_even: y^2 = x^6 - 26x^4 - 30x^3 + 61x^2 + 90x + 29.** Six real roots, all in (-5.5, 5.5]. Discriminant a non-zero square. The resolvent of the six totals, computed exactly by Chinese remaindering over 13 completely split primes, is z^6 + 62916 z^5 + ... and has exactly one integer root, -6260, which is simple. Types (1,5) and (3,3) occur. Hence the Galois group is A_5 and K is totally real. The quintic cofactor of the resolvent is irreducible with five real roots: it defines the totally real quintic field K_5 for which zeta_{K_5} / zeta_Q is the open L(rho_4). The RM test passes at the 8 primes 3, ..., 23.

Proof that the certificate gives A_5: a square discriminant puts the group in A_6; a simple rational root of the total-resolvent puts it in the stabiliser of a total, which is PGL_2(F_5); the intersection is PSL_2(F_5) = A_5; elements of order 3 and 5 force the whole group.

**Answer to Q4.** The 2-torsion of an abelian surface with multiplication by Z[phi] does not exclude Theta. What excludes Theta is the real place: complex conjugation being a non-trivial element of the Galois group. The surface C_even has the geometric structure asked for in Q4 (numerically, see Section 6.2) and an even A_5 field, where nothing is known. Shepherd-Barron and Taylor (1997) state, as I recall it, that every representation of the Galois group of Q into SL_2(F_4) is the 2-torsion of such a surface over Q; if so, the geometric carrier exists for every A_5 field and can add no restriction at all.

### 4.5 The packets Theta, A, B (stage C, exact)

Coefficients are listed on (1, chi_3, chi_3', rho_4, chi_5).

- Theta = (2, 1, 0, -1, 1) has degree 6. Restricted to A_4 it is 1 + omega + omega-bar + psi_3; to D_5 it is 3*1 + sgn + tau; to S_3 it is 2*1 + 2 std. It is an honest character on every proper subgroup. The Heilbronn-Stark inequality reads 7 <= 36 and does not exclude it.
- A = (3, -1, 1, 0, 2) and B = (3, 0, 2, 1, 0) have degree 13 and equal values 3 - sqrt5, 3 + sqrt5 on the two classes of order 5. They differ on involutions (5 against 1) and on elements of order 3 (1 against 4). Both are honest on every proper subgroup.
- Modulo 2, with Brauer characters 1, [2], [2*], [4] of SL_2(F_4): chi_3 = 1 + [2], chi_3' = 1 + [2*], rho_4 = [4], chi_5 = 1 + [2] + [2*]. So Theta reduces to 4 + 2[2] + [2*] - [4], A to 5 + [2] + 3[2*], B to 5 + 2[2*] + [4], and A - B to [2] + [2*] - [4].

So the 2-torsion module does see the difference between A and B, through the elements of order 3 (the split torus of SL_2(F_4), the primes where the sextic has type (3,3)). The cyclic group of order 5, which is all that a 5-isogeny or a Poncelet datum sees, does not. This separates the two packets as virtual characters. It does not decide which one can be a vector of zero orders: A has n(chi_3) = -1, and excluding it is the holomorphy of L(chi_3), known in the odd case and open in the even case.

### 4.6 A failed guess about the sqrt5-torsion

I expected J(C_{t,a})[sqrt5] to be an extension of mu_5 by Z/5 up to a quadratic twist, with a Kummer class extending kappa(t). It is not: for (t, a) = (-3, 1) and p = 17 the trace of Frobenius on J[sqrt5] is 0 modulo sqrt5, while +-(1 + p) = +-3. The link between the surface and the 5-torsion of E_t goes through the 2-torsion (Section 4.1 (ii)), not through the sqrt5-torsion.

## 5. Wildcard: the nominated object and its kill tests

**Object.** The Poncelet fibration: the family C_{t,a} over the (t, a)-plane, a rational surface mapping to the Humbert surface of discriminant 5, fibred over the baton's X_1(5) family.

| kill test, fixed before the run | outcome |
|---|---|
| K1: RM test must pass at every good prime up to 23 for 7 pairs (t, a) | passed |
| K2: for a = X_t(x(R)) the quintic must split over Q with roots x(R + iP) | passed (t = -3, a = 29/4) |
| K3: the sqrt5-torsion must be 1 + chi up to quadratic twist | failed at (-3, 1, 17): this part of the object is dead |
| K4: some (t, a) must give Galois group A_5 on the 2-torsion | impossible by Theorem P1 (ii): the object does not reach A_5 |

**Reach.** Wall 2: only the solvable level (K4). Wall 3: one unexplored bridge to 5-torsion in class groups of quadratic fields (Section 6.3). Wall 1: none found. The object explains the baton's family geometrically but does not unify the three walls.

## 6. Epistemic buckets

### 6.1 LOAD-BEARING PROVED

Each entry carries `[logical_type | verification_status | validity_scope]`. Nothing here has had an independent audit. Entries that use published theorems name them; I cite them from memory.

- **L1** `[theorem | unchecked | universal]` Theorem T1 (a), (b), (c) of Section 2.2: for every monotone multiplicative functional the edge exponents satisfy the triangle inequality and max l_ij <= l_S <= (l_12 + l_13 + l_23)/2. Uses Strassen 1987 (matrix multiplication degenerates to a unit tensor of size 3n^2/4). The four elementary restrictions are checked on explicit tensors (stage T).
- **L2** `[equivalence | unchecked | universal]` Theorem T1 (d): l_S = half the perimeter for every monotone multiplicative functional with l_S > 0, if and only if omega = 2. Uses Strassen's spectral theorem for the asymptotic rank.
- **L3** `[theorem | unchecked | universal]` Theorem T2: for a non-degenerate triangle, F_A and F_B agree on all diagonal tensors and differ on W; the values of the family F_mu fill [y rho(x/y), y]; every admissible F satisfies max(max l_ij, y h(1/3)) <= log_2 F(W) <= y; the value is forced if and only if the triangle is degenerate; on the equilateral triangle the exact range is [y h(1/3), y]. Uses the quantum functionals of Christandl-Vrana-Zuiddam and Strassen 1991. Mutations Z7, Z8, Z9, Z12 rejected.
- **L4** `[theorem | unchecked | universal]` Lemma H1 of Section 3.1 and its consequence: the Heisenberg datum of R is additive in R, is n-fold for nR and depends only on R modulo 5E(Q).
- **L5** `[theorem | unchecked | instance]` For t = -3, R = (-6,12), granting the baton's identification of the entries a and b with kappa and mu(R): the Galois group over Q(zeta_5) is the full Heisenberg group of order 125; the central entry at Frobenius is non-zero at p = 431 and zero at p = 1051; mu(nR) = mu(R)^n modulo 5th powers for n <= 7 (stage H, mutations Z10, Z11 rejected).
- **L6** `[theorem | unchecked | class]` Theorem P1 (i), (ii), (iii): real multiplication by Z[phi] over Q on J(C_{t,a}), Galois group of the 2-torsion inside D_5, four rational points, splitting for a = X_t(x(R)). The coefficients of X_t are verified exactly for t = -3; for other t the proof uses Velu's formula as stated (stage M, mutations Z1, Z2 rejected).
- **L7** `[theorem | unchecked | instance]` The character computations of Section 4.5 (stage C, mutations Z5, Z6 rejected).
- **L8** `[theorem | unchecked | instance]` The sextic of C_even has Galois group A_5 and six real roots; the sextic F_67 has Galois group A_5 and two real roots (stage X, exact; mutation Z4 rejected).
- **L9** `[implication | unchecked | class]` Parity criterion of Section 4.4: an A_5 sextic over Q has 2 or 6 real roots; with 2 real roots every Artin L-series of its splitting field is entire. Uses Khare-Wintenberger and Kisin, Gelbart-Jacquet, Jacquet, Hecke.
- **L10** `[theorem | unchecked | class]` Proposition P2: all Galois groups attached to the baton's data are monomial, so their Artin L-series are entire.

### 6.2 CONDITIONAL / PARTIAL / NUMERIC

- **C1** `NUMERIC` J(C_even) has real multiplication by Z[phi]. Evidence: the RM test at the 8 primes 3, ..., 23, and the origin of the curve in a two-parameter slice of a family I recalled from Brumer's work (b = 7, c = 0 in y^2 + (x^3 + c x^2 + (1+c) x + 1) y = -b x^4 - (b+1) x^3 + (1+2b) x^2 + (1+3b) x + b). Missing: a proof for this slice. Gate: exhibit the correspondence or check Humbert's criterion on the six roots.
- **C2** `CONDITIONAL` Every A_5 field over Q is the 2-torsion field of a surface with multiplication by Z[phi] over Q. Missing: the exact statement of Shepherd-Barron and Taylor 1997 (I recall it together with Hermite's theorem that the twisted Clebsch cubic has a rational point). Gate: read the theorem.
- **C3** `CONDITIONAL` For a scalene non-degenerate triangle the infimum of log_2 F(W) over M(S) equals y rho(x/y). Missing lemma: the asymptotic restriction of W to the star target of Section 2.4. Proved bounds: 5.509775 <= infimum <= 5.593448 on the 3-4-5 triangle.
- **C4** `NUMERIC` F_67 is a model of X_0(67) modulo its involution. Not checked; only the Galois group, the real roots and the RM test of this sextic are verified. Nothing in the report depends on the identification.
- **C5** `PARTIAL` "L(rho_4) is open for totally real A_5 quintic fields" is my knowledge of the literature, not a search.
- **C6** `PARTIAL` The rank of E_{-3}(Q) was not computed, so E(Q)/5E(Q) has order 5^(1+r) with r >= 1 unknown. Lemma H1 does not need it.
- **C7** `NUMERIC` The formula for X_t at general t: exact at t = -3, verified for all good t modulo 101, and implied by Velu's formula. A symbolic identity in t was not run.

### 6.3 HUNCHES & UNEXPLORED BRIDGES

- **U1** `HUNCH` The quadratic secondary class that Q3 looked for is the 5-adic height of R (the central coordinate of Nekovar's mixed extension). For E_{-3} the prime 5 is anomalous. Test: compute the 5-adic height of R = (-6,12) by the Mazur-Stein-Tate algorithm and compare its valuation with the Frobenius table of Section 3.2.
- **U2** `HUNCH` Class groups. The 2-torsion field of J(C_{t,a}) is a cyclic quintic extension of the quadratic field of the point Q' above a. Mestre used exactly such extensions to build quadratic fields with large 5-rank. This connects the family to the l = 5 case of the torsion bound in `ClassGroupsAndFields`. Test: for t = -3 and integers a, decide where the extension is unramified and compare with 5 dividing the class number.
- **U3** `HALF-PROOF` The S_5 version of the dictionary. For an elliptic curve E over Q without a 5-isogeny the six cyclic subgroups of order 5 give six points on X_0(5) above j(E), with Galois group in PGL_2(F_5) = S_5. If the genus 2 curve branched at these six points lies on the Humbert surface (with multiplication defined over a quadratic field), then every E over Q carries a surface whose 2-torsion is the projective 5-torsion of E. Test: run the RM test over the quadratic field for one E.
- **U4** `HUNCH` The identities prod over i of x(R + iP) = -t^4 and prod over i of (x(R + iP) - t) = -t^6 for every R (the rational points of Theorem P1 (iii)) are norm relations from E_t to its quotient. The classes of the four rational points in J(C_{t,a})(Q) modulo the image of T may carry the baton's classes kappa and lambda.
- **U5** `HUNCH` Equality in C3 for all triangles would say that the quantum functionals are the only spectral points seen by W and the pair tensors.

### 6.4 FAILED / REFUTED / NEGATIVE REGISTER

No row was added to `attacks/wave-20/ACTIVE_ERRATA.md`, because this seat may not edit tracked files. Rows R1 and R2 qualify sentences of the baton and should be entered by the coordinator.

- **R1** `REFUTED` "The central Heisenberg entry is a secondary class of R that can track the canonical height" (baton Q3). It is linear in R and 5-periodic along nR (Lemma H1). Scope: every elliptic curve with a rational 5-torsion point, every R.
- **R2** `REFUTED` "The axioms (monotone, multiplicative, half-perimeter normalisation on diagonal tensors) force F(W_3)" (Test 3). Counterexample: F_A and F_B on any non-degenerate triangle; on 3-4-5 the exponents are 5.593448 and 6. Scope: all non-degenerate triangles; the statement is true for collinear terminals.
- **R3** `REFUTED` "J(C_{t,a})[sqrt5] is 1 + chi up to a quadratic twist." Counterexample (t, a, p) = (-3, 1, 17). Scope: this one curve is enough to kill the general statement; it says nothing about special a.
- **R4** `BARRIER` "A geometric invariant of J[2] of a surface with multiplication by Z[phi] excludes Theta without Artin holomorphy" (baton Q4). The Mestre-Poncelet slice never has A_5 on the 2-torsion (Theorem P1). For genuine A_5 the only exclusion found is modularity in the odd case; C_even is an explicit instance where no mechanism applies. Scope: no impossibility theorem is claimed for the even case.
- **R5** `REFUTED` My recalled three-parameter form of Brumer's family (with a third parameter d) is wrong for d outside {0, 1}: it fails the RM test at (b, c, d) = (2, 1, -1). Only the slice d = 1 was used.
- **R6** `REFUTED` The sums over a total of prod (r_i + r_j) and of m_s^2 as resolvent invariants: both are symmetric in the six roots, the resolvent is a sixth power (control in stage X). Use m_s^3.

### 6.5 DO-NOT-REDO & KILL CRITERIA

- Do not compute further Heisenberg entries of multiples nR to study heights: they are n times those of R.
- Do not search the family C_{t,a} for A_5: its 2-torsion is dihedral for every (t, a).
- Do not look for a canonical value of F(W_3) from monotonicity, multiplicativity and diagonal normalisation: the range is an interval.
- Do not use J(C_{t,a})[sqrt5] as a carrier of kappa.
- IF a proposed exclusion of Theta gives the same verdict for F_67 and for C_even, THEN it proves Artin holomorphy for an even icosahedral field or it is wrong: audit it as a claim of that size.
- IF a monotone multiplicative functional with l_S below half the perimeter is exhibited, THEN omega > 2: treat as a major claim.
- IF the 5-adic height of R = (-6,12) is computed and shows no relation to the Frobenius table, THEN drop U1.
- IF the RM test fails for the six-point curve of one elliptic curve E in U3, THEN drop U3.
- IF a functional in M(S) is found on the 3-4-5 triangle with exponent on W below 5.593448, THEN C3 is false and U5 with it.

## 7. Baton for round 2

```text
(a) OBJECTS.  E_t, P, kappa, lambda, mu as before.  X_t(x) = x + (t^2-t)/x + t^2/x^2 + (t^3+t^2)/(x-t) + t^4/(x-t)^2
    is the coordinate of E_t -> E_t/<P>.  C_{t,a}: y^2 = x^5 - (2t+a)x^4 + (t^3+3t^2-t+2at)x^3 - t^2(3t-3+a)x^2
    + t^3(t-3)x + t^4  has an endomorphism T over Q with T^2 + T - 1 = 0; its finite Weierstrass points are
    x(Q + iP), X_t(x(Q)) = a; Galois group of the 2-torsion inside D_5; rational points (0, +-t^2), (t, +-t^3).
    t = -3, R = (-6,12): a = 29/4, roots -6, -1, -3/4, 3, 6.
    C_even: y^2 = x^6 - 26x^4 - 30x^3 + 61x^2 + 90x + 29: six real roots, Galois group A_5 (exact), RM test passes.
(b) PROVED.
 1. Heisenberg datum of R = Kummer class in H^1(Q, E[5]): additive in R, depends on R mod 5E(Q).  Full group of
    order 125 for t = -3, R = (-6,12); central entry at Frobenius non-zero at 431, zero at 1051.
 2. Monotone multiplicative functionals F on 3-tensors: l_ij = log_2 F(pair tensor) is a metric, and
    max l_ij <= l_S <= (l_12+l_13+l_23)/2 on the unit tensor.  Equality on the right for all F  <=>  omega = 2.
 3. With l_S = half perimeter y: log_2 F(W) ranges over an interval containing [y rho(x/y), y], x the Gromov
    products, rho(theta) = max sum theta_i h(p_i).  Forced iff collinear.  Equilateral: exactly [0.918296 y, y].
 4. A_5 sextic over Q: 2 real roots => all Artin L entire (modularity); 6 real roots => L(chi_3), L(chi_3'),
    L(rho_4) open.  Theta = 2*1 + chi_3 - rho_4 + chi_5 honest on A_4, D_5, S_3.
 5. A = (3,-1,1,0,2), B = (3,0,2,1,0): equal on classes of order 5, differ on orders 2 and 3;
    A - B = [2] + [2*] - [4] modulo 2.
(c) OPEN.
 Q1, Q2, Q5 of the previous baton, unchanged.
 Q6. Compute the 5-adic height of R = (-6,12) on E_{-3} (5 is anomalous).  Is it the quadratic class missing in Q3?
 Q7. For which integers a is the cyclic quintic extension cut out by C_{-3,a} unramified over its quadratic field?
 Q8. Six points of X_0(5) above j(E): does the genus 2 curve branched there have multiplication by Z[phi]?
 Q9. Does W^(x n) restrict to unit (x) two pair tensors at rates (h_2+h_3-h_1, h_1-h_3, h_1-h_2)?
 Q10. Prove multiplication by Z[phi] on J(C_even); find its level; is there any handle on L(rho_4) of its field?
```

## 8. Validation and hygiene

- Verifier: `python3 -B attacks/checks/fable52_w21_foundational_epoch2_r1_check.py` prints 70 of 70 checks passed, 12 of 12 mutations rejected, in 0.5 s (stages T 18, C 10, M 10, X 12, H 7, Z 13). `--json` adds the tables quoted here. SHA-256 of the verifier: `5275395e980a3f5bf90b5a14cd904adeb68ef5b6b4f211c6905abefccece1c09`.
- Floating point is used only for rho and for naive heights. Everything in stages C, M, X, H that is called exact uses integers or rationals; the resolvents are certified by a coefficient bound and Chinese remaindering.
- Not run: `tools/land_result.py --preflight` (the brief asks to leave it to the joint landing). Its privacy pattern and the whitespace rules were applied to the three deliverables by the build script, and the inbox card was dry-run through `validate_wiki.entry` and the canonical Markdown check.
- Files opened besides the inputs named at the top: my own procedure notes from earlier sessions; `tools/land_result.py` (schema parser only); `wiki/inbox/README.md` and `wiki/tools/validate_wiki.py`; the twelve frontmatter lines of my previous inbox card, which include the one-line title of the earlier round; the build script of that round. A search for the name of the report format printed nine lines of governance and planning text. Directory listings showed file names in `attacks/wave-21` and `wiki/pages`. None of this entered the mathematics.
- Exploration scripts are kept outside the repository in the agent scratch volume. Nothing was deleted.
- The discrepancy with the baton (Q3, "not a homomorphism in R") is reported in Section 3.1 and row R1.

```yaml
completion_record:
  proved: "T1 [theorem|unchecked|universal]: for monotone multiplicative F on 3-tensors the pair exponents form a metric and max l_ij <= l_S <= half perimeter; T1(d) [equivalence|unchecked|universal]: equality for all F iff omega = 2. T2 [theorem|unchecked|universal]: F(W_3) is forced iff the triangle is degenerate; equilateral range exactly [y h(1/3), y]. H1 [theorem|unchecked|universal]: the Heisenberg datum of R is additive and depends on R mod 5E(Q). P1 [theorem|unchecked|class]: J(C_{t,a}) has multiplication by Z[phi] over Q and dihedral 2-torsion. L8 [theorem|unchecked|instance]: C_even has Galois group A_5 and six real roots. L9 [implication|unchecked|class]: A_5 sextic with 2 real roots has entire Artin L-series."
  open_assumptions: "C1 RM of J(C_even) is numeric (8 primes); C2 Shepherd-Barron-Taylor statement cited from memory; C3 infimum for scalene triangles needs the star restriction of W; published theorems (Strassen 1987/1991, CVZ, Khare-Wintenberger, Gelbart-Jacquet, Mestre) cited from memory."
  hunches: "U1 5-adic height is the quadratic class missing in Q3; U2 2-torsion fields of C_{t,a} as unramified quintic extensions (class groups, l = 5); U3 six points of X_0(5) above j(E) as a Humbert sextic; U4 norm identities -t^4, -t^6 and the classes of the four rational points; U5 completeness of quantum functionals on W."
  refuted: "R1 the central Heisenberg entry tracks the canonical height (it is linear, 5-periodic); R2 the axioms force F(W_3) (false off collinear triangles); R3 J(C_{t,a})[sqrt5] is 1 + chi up to twist (fails at (-3,1,17)); R4 barrier: no J[2] invariant found that excludes Theta in the even case; R5 recalled three-parameter Brumer formula wrong off d in {0,1}; R6 symmetric resolvent invariants."
  do_not_redo: "No more Heisenberg entries of nR for heights; no A_5 search in C_{t,a}; no canonical F(W_3) from these axioms; no kappa in J[sqrt5]. IF an exclusion of Theta does not separate F_67 from C_even THEN audit it as a proof of even Artin. IF l_S below half perimeter is exhibited THEN omega > 2."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM - one sharp equivalence (half-perimeter law iff omega = 2), one exact independence theorem, two baton questions closed or reduced, one explicit even A_5 test curve; no anchor moved."
  audit_needed: "Section 2.2 (c), (d) and 2.3 (b): the cited theorems of Strassen and of Christandl-Vrana-Zuiddam; Section 4.1 proof of (i); Section 4.4 parity criterion citations; C2."
  next_attack: "Compute the 5-adic height of R = (-6,12) on E_{-3} and test U1; in parallel prove RM for J(C_even) and identify its newform."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_foundational_epoch2_r1.md e44ef1d0c7cc14f4b09a98b90a620a3c347c5ccc35eef1a85e5a854beab16f0d"
    verifier: "attacks/checks/fable52_w21_foundational_epoch2_r1_check.py 5275395e980a3f5bf90b5a14cd904adeb68ef5b6b4f211c6905abefccece1c09"
    inbox: "wiki/inbox/20261213-174500_fable52-w21_foundational-epoch2-r1_e201.md cf9a92781dc0e0deeb18a7bc6f27701d42596dca12fabc386cee11adbc79b2e4"
```
