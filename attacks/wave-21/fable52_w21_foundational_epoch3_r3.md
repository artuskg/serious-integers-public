# Wave 21 permanent foundational discovery seat A — epoch 3, round 3 of 3

**Seat.** Fable 5.2 Bedrock, pure mathematics, closing epoch 3. Date 2026-12-13. Repository HEAD when this report was frozen: `53a63265`.

**Inputs read.** The round 3 brief; Section 1.3 and the lines on W2-MIN of `attacks/coach_reviews/review_05_fable_20261213.md` (Lemma S1, Theorem S2, Proposition S3), for the definitions of (R6), (R10) and W2-MIN; the two archive statements `ArtinHolomorphy.lean` and `DedekindConjecture.lean`; my round 2 report and verifier (tracked since the round 2 landing), for the two corrections of Section 4. Section 9 lists what else was touched.

**Outputs.** This report, the verifier `attacks/checks/fable52_w21_foundational_epoch3_r3_check.py` (17 exact checks, of which 3 are boundary instances, 0.05 s, standard library only; one optional floating-point mode that is not part of the default run) and one inbox card. No tracked file was edited and nothing was committed.

**Conventions.** g = x^5 - x^4 - 11x^3 + x^2 + 12x - 4, K_5 = Q[x]/g, K its Galois closure with group A_5. K_6, K_10, K_12 are the fixed fields of D_5, S_3, C_5. G~ = SL_2(F_5) is the binary icosahedral group, with genuine characters chi_2, chi_2' (conjugate under sqrt5 -> -sqrt5), chi_4g = Sym^3 chi_2, chi_6 = Sym^5 chi_2 and with the characters 1, chi_3 = Sym^2 chi_2, chi_3', chi_4 = chi_2 chi_2', chi_5 of A_5. Dic_5, Dic_3, C_10 are the preimages of D_5, S_3, C_5; psi_4, psi_4', chi_10 are faithful characters of their cyclic quotients of order 4, 4, 10. The type of an unramified prime p is the order 1, 2, 3, 5 of its Frobenius in A_5; its sign is +1 if the Frobenius in G~ has odd order, -1 if it has order 2, 6 or 10 (type 2 has no sign). Gamma_R(s) = pi^(-s/2) Gamma(s/2). "Certified" for a class group means PARI/GP 2.17.4 `bnfinit` followed by `bnfcertify` = 1. Every theorem tag is `unchecked`: nothing here has had an independent audit.

## 0. Verdict

1. **The field data of the brief are confirmed, with one correction to the argument.** g has group A_5, five real roots and field discriminant 1762^2; the sextic of the brief is the Cayley resolvent up to t -> 2t + 11; the class groups of K_6, K_10, K_12 are C_4, C_4, C_10 (certified). The correction: the narrow class group of K_6 is C_4 x C_2 x C_2, so a unit of norm -1 does not show that the quartic character of the lift is the ordinary one. It is the ordinary one, by a different argument: Serre's obstruction vanishes (exact), exactly one lift is unramified at all finite primes, and the three candidates that ramify at infinity are excluded at p = 1109 by explicit generators (exact). So the splitting field of the lift is totally real and complex conjugation acts trivially (Proposition P).
2. **The sign laws hold on every prime tested.** (R6) and (R10) at all 2260 unramified primes below 20000, with the left side of each law computed in the other field; the regression values eps(1109) = +1, eps(2437) = -1 are confirmed and are certified in the verifier by explicit generators. A third law over K_12, with chi_10, gives the trace a_p in Q(sqrt5) itself, including the distinction of the two classes of order five; it also holds at all 2260 primes (Section 2.4).
3. **Exact analytic data.** chi_2, chi_2', chi_3, chi_3', chi_4, chi_4g have conductor 1762^2; chi_5, chi_6 = Ind psi_4 have conductor 1762^4; the gamma factor is Gamma_R(s)^dim; all root numbers are +1, the genuine ones because the differents of K_6, K_10, K_12 are principal (Proposition L).
4. **First numerical test of the open even icosahedral case in this programme: it passes.** With 38 digits the theta functional equation of each of the six open Artin L-functions of this field (chi_2, chi_2', chi_3, chi_3', chi_4, chi_4g) holds to 122 bits or better, from at most 105420 Dirichlet coefficients; for the two doublets the residual is below 2 * 10^-35 where the theta function is about 25. One switched central sign at p = 1109, or one exchanged pair of classes of order five at p = 5, raises the residual to 10^-2 and 10^-1. This is floating point and not a certificate; it is not a proof of holomorphy for any of the six (Section 3.2).
5. **Zeros of L(s, psi_4) and W2-MIN.** The lowest zeros of the degree 6 Hecke L-function are at height 0.40956, 0.79649, 1.19750, 1.69038, 1.88093, 2.42926, 2.57860, 2.9427. At these points L(s, chi_2) and L(s, chi_2') computed from their functional equations are finite and non-zero, and the theta test bounds a residue of the completed L-function at any of them by about 10^-35. So numerically each of these zeros is a zero of L(s, tau) of the same multiplicity, as W2-MIN requires (Section 3.3).
6. **What separates genuine from switched and from virtual.** A switched sign is excluded by the abelian laws (Theorem S2 (c) of the coach review) and, independently, by the theta test. A virtual character is not: 2 chi_4g - chi_6 has integer coefficients, the functional equation of a level one form, and satisfies every sign law, because the laws are identities of class functions. It fails only analytically: its theta residual at t = 2 is 0.118, computed from the Frobenius classes of the primes up to 13, and the residual is reproduced by poles at the zeros of L(s, psi_4) (Section 3.4). Hence no identity among the three abelian laws can prove holomorphy; the input must be a positivity or a converse theorem. One structural fact was found on the way: the twist chi_2 x chi_881 has the same conductor and root number -1, so it has a central zero (Section 3.5).
7. **Round 2 corrections.** Both catches of the audit are patched in Section 4, and my own re-check found that the clause of Proposition E needs one more hypothesis; the corrected statement is an identity.
8. **Not attempted:** the optional extension of the Row 2 to Row 18 arrow off the conic. **Gate C and Gate D change by zero.**

## 1. Guardrails

- The verifier has 17 checks and no mutation quota. Each check is a statement of this report in exact arithmetic or a boundary instance on which a weaker statement fails.
- Computation: PARI/GP 2.17.4 from an existing local scratch installation (class groups, class fields, L-functions at 38 digits) and numpy through `uv run --offline` (the degree 6 L-function in double precision). The longest runs: the table of Frobenius classes of the 788060 primes below 1.2 * 10^7 (141 s), the certification of the class group of K_12 (55 s), the first field script (30 s). No remote machine was used.
- No `.ee/` call, no file removal, no commit, no edit of a tracked file, nothing under `private-prompt-archive/`, `private-response-archive/` or the other quarantined directories, and `land_result.py --preflight` was not run. Scratch is outside the repository.
- One process of mine was stopped by me: a PARI run that waited on standard input. Nothing else was stopped.
- The 41 Lean statements were not modified.

## 2. The field and the lift

### 2.1 Proposition G: the fields

**Proposition G.** `[theorem | unchecked | instance]`
(a) disc(g) = 7048^2 = 2^6 881^2; g has five real roots, in (-3,-2), (-2,-1), (0,1/2), (1/2,1), (3,4); its factor degrees modulo 3, 5, 17 are (1,2,2), (5), (1,1,3). Hence the Galois group is A_5 and K is totally real.
(b) Let theta = r_1r_2 + r_2r_3 + r_3r_4 + r_4r_5 + r_5r_1 - (r_1r_3 + r_3r_5 + r_5r_2 + r_2r_4 + r_4r_1) for an ordering of the roots. Its six conjugates under A_5 are the roots of R(X) = X^6 - 611X^4 + 58659X^2 - 225536X + 58559, and R(2t + 11) = 64 (t^6 + 33t^5 + 301t^4 - 33t^3 - 10332t^2 - 38178t - 39042). So the sextic of the brief defines K_6 = K^{D_5}.
(c) (PARI) disc K_5 = 1762^2, disc K_6 = 1762^4, disc K_10 = 1762^6, disc K_12 = 1762^8, where K_10 is generated by a sum of two roots, with polynomial x^10 - 4x^9 - 27x^8 + 96x^7 + 225x^6 - 606x^5 - 753x^4 + 1248x^3 + 902x^2 - 734x - 384, and K_12 is the quadratic subfield of the Hilbert class field of K_6. All are totally real. Cl(K_6) = C_4, Cl(K_10) = C_4, Cl(K_12) = C_10, all three certified. The narrow class groups of K_6 and K_10 are C_4 x C_2 x C_2. The different is principal in K_6, K_10 and K_12.
(d) The inertia groups at 2 and 881 have order 3 and the decomposition groups are S_3 (the factorisation (e,f) = (3,1), (1,2) in K_5 of the brief; 2 and 881 are 2 modulo 3). Hence K/K_6 is unramified at every finite prime, and K_12/K_6 is the unique unramified quadratic extension of K_6.

**Proof.** (a) Exact: the discriminant, eight signs, three factorisations; a transitive subgroup of A_5 containing elements of order 2, 3 and 5 has order divisible by 30 and is A_5. (b) g splits modulo 1109. Lift the five roots to precision 1109^6 and form theta on the 60 reorderings of one parity: six values, with product polynomial congruent to R; the other parity gives R(-X). The coefficients of the true polynomial are integers bounded by 137^6 < 1109^5 / 2, since every root has absolute value below 3.7 and theta has ten terms, so the congruence is an equality. theta is fixed by the dihedral group of the pentagon r_1, ..., r_5 and has six conjugates, so its stabiliser is D_5. The substitution is a polynomial identity. (c) is computation. (d) A group of order 3 meets D_5 trivially. Stage F of the verifier checks (a), (b). QED

**Earlier work.** The field (as d_K = 1762^2) and the oriented labels of its five-cycles through 101 are already in the repository from Wave 14, prompt P05 (`attacks/wave-14/opus_audit_w14_p01_p06_swarm.md`). My labels agree with that table: the primes up to 101 with s_p = -1 in Section 2.3 are 5, 11, 23, 41, 53, 59, 97. The class groups, the lift and everything analytic below are not in that source.

### 2.2 Proposition P: the lift and its quartic character

**Proposition P.** `[theorem | unchecked | instance]`
(a) The Hasse-Witt invariant of the trace form Tr_{K_5/Q}(x^2) is +1 at every prime. By Serre's theorem (cited) the homomorphism G_Q -> A_5 lifts to rho: G_Q -> SL_2(F_5).
(b) Exactly one lift is unramified over K at all finite primes. For it, the fixed field of C_5 in K~ is a cyclic quartic extension of K_6, unramified at all finite primes, whose quadratic subfield is K_12. Call its character psi.
(c) psi is unramified at the six real places as well: psi = psi_4^{+-1} is a character of the ordinary class group C_4. Hence K~ is totally real, rho(c) = 1 for complex conjugation c, and for every prime p split in K and every prime P of K_6 above p the central sign is eps(p) = psi_4(P).
(d) eps(1109) = +1 and eps(2437) = -1.

**Proof.** (a) In the power basis the Gram matrix of the trace form consists of the power sums of the roots; its diagonalisation has positive entries with product 7048^2, and the product of the Hilbert symbols of the pairs is +1 at 2 and at every prime dividing an entry (stage F). The discriminant is a square, so the second term of Serre's formula vanishes and the obstruction is this invariant.
(b) Let rho_0 be a lift. At a prime p the image of inertia in A_5 has order 1 or 3, so rho_0(I_p) lies in a cyclic group of order 2 or 6, and its component of order 2 is a character kappa_p of I_p that is invariant under conjugation by G_{Q_p}. Since H_2 of the unramified quotient vanishes, I_p modulo commutators with G_{Q_p} injects into the abelianisation, so kappa_p extends, and it is the local component of a quadratic Dirichlet character chi_p of p-power conductor. rho = rho_0 x prod chi_p has inertia images of odd order at every prime, which is the claim. If rho and rho x chi both have this property then chi is trivial on every inertia group, so chi = 1. The inertia groups of K~/K_6 are conjugates of groups of odd order 1 or 3 and meet Dic_5 trivially.
(c) By (b), psi is a character of the narrow class group with psi^2 the character of K_12/K_6, and nu = psi/psi_4 is a character of order at most 2 of the narrow class group. On a principal ideal (pi), nu is a product of signs of pi at a set S of real places, and the product over S is +1 on every unit. The verifier takes -1 and the five fundamental units from PARI (each checked to have norm +-1) and finds exactly three non-empty sets S that pass on these six; the true list is a subset. Above 1109 the six primes of K_6 are principal, with explicit generators pi_1, ..., pi_6 of norm +-1109. psi(P_i) = eps(1109) does not depend on i, and psi_4(P_i) = 1, so nu(P_i) is constant in i. For each of the three sets the sign product takes both values on pi_1, ..., pi_6. So S is empty, nu is a character of the ordinary class group, and psi is too.
(d) At 1109 all six primes are principal, so psi_4 = 1 there. For 2437 take l = 31, of type 2, and the prime L of K_6 of degree one above it given by the root 27 of the sextic modulo 31. Its Frobenius in D_5 is a reflection, so psi_4(L)^2 = -1. Each of the six primes above 2437 times L^2 is principal, with an explicit generator of norm +-2437 * 31^2 that vanishes modulo 31^2 at the lifted root. Hence psi_4(P) = psi_4(L)^(-2) = -1 (stage S). QED

**Remark (correction to the brief).** The brief derives "ordinary" from a unit of norm -1. The units of K_6 realise only a subgroup of index 4 of the 64 sign vectors (the rank of the sign matrix with -1 is 4), and the narrow class group has order 16. The conclusion is nevertheless true, by (c). The existence of the lift is confirmed by a route different from the local Brauer computation of the brief.

### 2.3 The Frobenius class of a prime

For an unramified prime p the class of Frob_p in SL_2(F_5) is given by three data.

- **Type.** The factor degrees of g modulo p: (1,1,1,1,1), (1,2,2), (1,1,3), (5) for type 1, 2, 3, 5.
- **Sign.** psi_4 on a prime of K_6 above p of degree one (types 1 and 5) or of degree three (type 3): +1 if the prime is principal, -1 if it lies in the class of order two. Equivalently psi_4' on a prime of K_10 of degree 1 (types 1 and 3) or 5 (type 5).
- **Orientation (type 5).** With r a root of g in F_{p^5}: prod_{i<j} (r^(p^i) - r^(p^j)) = s_p * 7048 with s_p = +-1. The product is unchanged by a cyclic shift and by reversal and changes sign under squaring of the cycle, so s_p separates the two classes of five-cycles.

The trace is a_p = 2 eps (type 1), 0 (type 2), -sign (type 3), sign * (-1 + s_p sqrt5)/2 (type 5), and a_p' is obtained by sqrt5 -> -sqrt5. This fixes which of the two doublets is called chi_2.

| p | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| type | 2 | 5 | 5 | 5 | 5 | 3 | 5 | 5 | 3 | 2 | 2 | 5 | 5 | 3 |
| sign | | - | - | + | - | + | + | + | - | | | - | - | - |
| s_p | | - | + | - | + | | + | - | | | | - | + | |
| a_p | 0 | (1+r)/2 | (1-r)/2 | (-1-r)/2 | (1-r)/2 | -1 | (-1+r)/2 | (-1-r)/2 | 1 | 0 | 0 | (1+r)/2 | (1-r)/2 | 1 |

Here r = sqrt5. The split primes below 10000 and their central signs: 1109 +, 1259 +, 1993 +, 2437 -, 3709 +, 5003 +, 5419 +, 5849 +, 6793 +, 7211 +, 7673 -, 8963 +, 9011 +, 9257 +, 9619 +, 9923 +.

Counts for the 9590 primes 3 <= p < 10^5 other than 881: classes 1, -1: 82, 66 (expected 80 each); order 4: 2404 (2398); order 3, 6: 1618, 1621 (1598 each); the four classes of order 5 and 10: 972, 928, 938, 961 (959 each).

**A third computation of the sign.** The Hilbert class field H of K_6 has degree 24 and is totally real with discriminant 1762^16. For the 2255 primes below 20000 not dividing the discriminant of its defining polynomial, the factor degrees of that polynomial are 1^24, 2^12, 4^6, 3^8, 6^4, 1^4 5^4, 2^2 10^2 exactly as the class computed above predicts for the action of SL_2(F_5) on the cosets of C_5; no other pattern occurs.

### 2.4 The sign laws

**Proposition S.** `[theorem | unchecked | instance]` For every unramified prime p:
(R6) the sum of psi_4(P) over the primes P of K_6 of degree one above p is 6 eps(p) at type 1, the sign at type 5, and 0 at types 2 and 3;
(R10) the sum of psi_4'(Q) over the primes Q of K_10 of degree one above p is 10 eps(p) at type 1, the sign (= -a_p) at type 3, and 0 at types 2 and 5;
(R12) the sum of chi_10(P) over the primes P of K_12 of degree one above p is a_p at every type (12 eps(p) at type 1, 0 at types 2 and 3), for the generator chi_10 with Ind chi_10 = chi_2 + chi_4g + chi_6; with chi_10^3 the sum is a_p'.

(R6) and (R10) are Theorem S2 (b) of the coach review at a single prime; (R12) is the same reading of the third identity of its Lemma S1, with the guard of the second-family audit that the exponents +-1 and +-3 of chi_10 give chi_2 and chi_2'. They are identities of class functions once Proposition P identifies the characters; the content of a test is that the three class groups, computed independently, give the same lift.

**Tests (PARI).** For the 2260 primes 3 <= p < 20000 other than 881: (R6) with the left side taken from K_10, (R10) with the left side taken from K_6: no failure, and the two fields give the same sign at every prime. (R12) with the left side from K_6 and the orientation rule of Section 2.3: no failure (926 primes of type 5, 27 split primes); with chi_10^3 the sums are a_p' at all primes of type 5 below 3000. Regression: at 1109 the sums are 6 and 10, at 2437 they are -6 and -10, as in the brief. Exact in the verifier: the two regression primes, and a_5 = (1+sqrt5)/2 (the prime above 5 times L^2 is principal, s_5 = -1), a_11 = (-1-sqrt5)/2 (the prime above 11 is principal, s_11 = -1).

**Boundary.** The laws do not hold with a narrow character in place of psi_4: at 1109 each of the three candidates of Proposition P (c) gives a sum different from +-6.

## 3. The L-functions of the even icosahedral field

### 3.1 Proposition L: conductors, gamma factors, Euler factors, root numbers

**Proposition L.** `[theorem | unchecked | instance]` Let rho be the lift of Proposition P and X = p^(-s).
(a) Conductors: 1762^2 for chi_2, chi_2', chi_3, chi_3', chi_4, chi_4g; 1762^4 for chi_5 and chi_6. So L(s, psi_4) = L(s, chi_6) has conductor 1762^4 = disc K_6, L(s, chi_2) L(s, chi_2') has conductor 1762^4, and L(s, tau) = L(s, chi_2) L(s, chi_2') L(s, psi_4) has conductor 1762^8, where tau is the restriction of chi_2 to the preimage of A_4, a representation of G_{K_5}.
(b) Gamma factors: Gamma_R(s)^dim for every character, since rho(c) = 1. In particular Gamma_R(s)^6 for L(s, psi_4), Gamma_R(s)^4 for the pair, Gamma_R(s)^10 for L(s, tau).
(c) Euler factors at p = 2 and p = 881 (inverse): 1 for chi_2 and chi_2'; 1 + X for chi_3, chi_3'; 1 - X^2 for chi_4; 1 + X^2 for chi_4g and for chi_6; 1 - X for chi_5.
(d) Euler factors at an unramified prime (inverse), by class of Frobenius, with e the sign: chi_2: 1 - a_p X + X^2. chi_6: (1 - eX)^6 at type 1, (1 + X^2)^3 at type 2, (1 - eX^3)^2 at type 3, (1 - eX)(1 - eX^5) at type 5. chi_3: (1 - X)(1 - (a_p^2 - 2)X + X^2). chi_4g: (1 - a_p X + X^2)(1 - (a_p^3 - 3a_p)X + X^2). chi_4: 1 - a_p a_p' X + (a_p^2 + a_p'^2 - 2)X^2 - a_p a_p' X^3 + X^4.
(e) Root numbers: W = +1 for all nine irreducible characters. For the genuine ones: W(chi_6) = psi_4(d_6), W(chi_4g) W(chi_6) = psi_4'(d_10), W(chi_2) W(chi_4g) W(chi_6) = chi_10(d_12), where d_6, d_10, d_12 are the differents of K_6, K_10, K_12, and all three are principal ideals. The same with chi_10^3 gives W(chi_2') = +1.
(f) The functional equations are Lambda(s, chi) = N^(s/2) Gamma_R(s)^dim L(s, chi) = Lambda(1 - s, chi) for each chi, as identities of meromorphic functions. Lambda is known to be entire for chi_5, chi_6, chi_3 chi_3' (as a product) and for the three induced characters of Lemma S1; for chi_2, chi_2', chi_3, chi_3', chi_4, chi_4g it is not known.

**Proof.** (a) Inertia at 2 and 881 is tame of order 3 and lifts to order 3. On chi_2 an element of order 3 has eigenvalues omega, omega^-1 and no invariants: exponent 2. The traces of an element of order 3 on chi_3, chi_4, chi_4g, chi_5, chi_6 are 0, 1, 1, -1, 0, so the invariants have dimension 1, 2, 2, 1, 2 and the exponents are 2, 2, 2, 4, 4. (b) Proposition P (c). (c) The decomposition group is S_3 in A_5 and Dic_3 in G~; Frobenius maps to an element of order 4. On the inertia invariants: chi_3 restricted to S_3 is sign plus the 2-dimensional character, so Frobenius acts by -1; chi_4 gives trivial plus sign; chi_5 gives trivial; chi_4g and chi_6 give the two faithful characters of Dic_3/C_3, with values +-i. Consistency: zeta_{K_5}/zeta has the factor (1 - X^2)^-1 from the primes (3,1), (1,2); the two primes of K_6 above 2 lie in the classes of order 4. (d) Eigenvalues of the symmetric powers. (e) For an unramified Hecke character of a totally real field the root number is the value of the character on the different (Hecke, Tate; cited, and the choice between the different and its inverse does not matter here). By Lemma S1 the three induced characters are chi_6, chi_4g + chi_6 and chi_2 + chi_4g + chi_6, and root numbers are multiplicative and invariant under induction for characters of this kind (cited). The three ideal classes are trivial by PARI. For chi_3, chi_3', chi_4, chi_5 the root number of an orthogonal character is +1 (Froehlich-Queyrut, cited). (f) Brauer. QED

The local structure behind (a): at p = 2 and p = 881 the inertia has order 3 and p = 2 modulo 3, so the local representation is induced from a character of the unramified quadratic extension; it is of depth zero. The object that Artin's conjecture predicts is a Maass form of eigenvalue 1/4, even, on Gamma_0(1762^2) with trivial character.

### 3.2 The theta test on the six open L-functions

For an L-function with coefficients a_n, conductor N and gamma factor gamma(s) put theta(t) = sum a_n K(nt/sqrt N), K the inverse Mellin transform of gamma. If Lambda is entire then theta(1/t) = W t theta(t) for all t > 0. In general, with D(t) = theta(1/t) - W t theta(t),

    D(t) = - W sum over the poles rho of Lambda of Res_{s = rho} ( Lambda(s) t^(1-s) ),            (3.1)

by shifting the contour of the inverse Mellin transform; a simple pole of L at 1/2 + i gamma with residue r contributes a term of size N^(1/4) |gamma(1/2 + i gamma)| |r| t^(1/2).

**Result (PARI 2.17.4, 38 digits, class table for p < 2 * 10^5; floating point, not a certificate).** With W = +1 and N = 1762^2:

| character | degree | coefficients used | `lfuncheckfeq` (bits) | L(1/2) | lowest zeros |
|---|---|---|---|---|---|
| chi_2 | 2 | 27065 | -123 | 1.38413 | 0.43855, 1.06222, 2.02954 |
| chi_2' | 2 | 27065 | -124 | 2.14072 | 0.58367, 1.11707, 1.66219 |
| chi_3 | 3 | 58048 | -122 | 0.80541 | 0.99809, 1.31998, 1.90757 |
| chi_3' | 3 | 58048 | -122 | 0.67741 | 0.93615, 1.34991, 1.69747 |
| chi_4g | 4 | 105420 | -123 | 0.39002 | 1.26688, 2.04465, 2.48887 |
| chi_4 | 4 | 105420 | -126 | 0.43930 | 1.35802, 2.00578, 2.56552 |

Explicit residuals for the doublets: D(t) for chi_2 is -3.8e-37, -3.2e-36, -3.0e-36, 1.3e-35 at t = 1.05, 1.2, 1.5, 2, where theta(t) = 31.0, 28.7, 24.3, 18.6; for chi_2' it is -3.0e-36, 1.9e-35, 1.5e-35, 9.0e-36. The values L(1/2) and the zeros are computed from the functional equation and therefore assume it; `lfunzeros` can miss zeros.

**Controls (same test, chi_2 unless stated).** Central sign at 1109 switched: -8 bits (chi_4g: -17). Sign at p = 5 switched: -2. Sign at p = 101 switched: -7. Orientation s_5 switched: -4 (chi_3: -5). Orientation ignored (s_p = +1 everywhere): -4. Orientation switched at the single prime 19001: -97. So the test separates the genuine data from one wrong local class by more than a hundred bits when the prime is small, and still by 25 bits at p near 2 * 10^4.

**What the test covers.** By (3.1) and the weights N^(1/4) |Gamma_R(1/2 + i gamma)|^d: for chi_2 a pole of L with residue of modulus 1 would change D by 177 at height 0.41, by 1.2 at height 2.94 and by 2 * 10^-33 at height 50. For chi_4, where a pole can only sit at a zero of zeta, the same number is 4 * 10^-18 at the first zero of zeta and 3 * 10^-33 at the third. A residual below 2 * 10^-35 is therefore numerical evidence against poles of the doublets at every zero of L(s, psi_4) up to height about 50, and against poles of zeta_{K_5}/zeta at the first three zeros of zeta. It is evidence only: the sum (3.1) could in principle cancel on an interval only if it vanishes identically, but the computation is not interval arithmetic and the tail of the theta series is PARI's estimate.

**Reproduction without PARI.** The verifier's optional mode `--theta` evaluates the same residual for chi_2 and chi_2' at t = 1.2 in double precision from an embedded table of the classes of the 1652 primes below 14000 and a quadrature for K_0: the relative residuals are 5e-16 and 2e-16, against 1e-2 (sign at 1109 switched), 1e-1 (orientation at 5 switched) and 1e-1 (orientation ignored).

### 3.3 The zeros of L(s, psi_4) and W2-MIN

W2-MIN for this field: chi_2 + chi_2' = Ind_{K_5} tau - Ind_{K_6} psi_4, so L(s, chi_2) L(s, chi_2') is entire if and only if every zero of the Hecke L-function L(s, psi_4) is a zero of L(s, tau) of at least the same multiplicity. L(s, tau) has conductor 1762^8 and is out of reach of a direct evaluation (its approximate functional equation needs about 10^13 terms). L(s, psi_4) needs about 10^7.

**Zeros (numpy, double precision, not a certificate).** Smoothed approximate functional equation as in round 2, gamma factor Gamma_R(s)^6, sqrt N = 1762^2, W = +1, Dirichlet coefficients from the classes of the 664579 primes below 10^7 (class counts: type 2: 166314; split with sign +, -: 5457, 5571; order 3, 6: 110610, 110775; order 5, 10: 132820, 133030). Z(0) = 0.24168, so L(1/2, psi_4) is not zero. Zeros of Z on [0, 3]:

    0.40956   0.79649   1.19750   1.69038   1.88093   2.42926   2.57860   2.9427

The first seven agree to 10^-5 and the eighth to 3 * 10^-4 among the runs (X, theta) = (10^7, 1.5), (5 * 10^6, 1.5), (1.2 * 10^7, 1.0), (1.2 * 10^7, 2.2) and a run with a different quadrature step; the Dirichlet sum and the Euler product agree to 12 digits at s = 3. Six further sign changes lie at 3.1147, 3.1847, 3.4007, 3.5780, 3.8611, 4.1469, with agreement 10^-4. The unsmoothed run (theta = 0) is unstable above height 2.4 and is not used.

**The test of W2-MIN at these zeros.** (i) By Section 3.2 the residue of Lambda(s, chi_2) and of Lambda(s, chi_2') at each of these points is below about 10^-35 in modulus, where a pole coming from a simple zero of L(s, psi_4) would have a residue of order 1 (compare Section 3.4, where the amplitudes at the first two zeros are 2.46 and 1.04 for a virtual character). (ii) The values computed from the functional equations are finite and non-zero:

| zero of L(s, psi_4) | 0.40956 | 0.79649 | 1.19750 | 1.69038 | 1.88093 | 2.42926 | 2.57860 | 2.9427 |
|---|---|---|---|---|---|---|---|---|
| abs L(s, chi_2) | 0.2064 | 2.2587 | 2.4405 | 3.9701 | 1.2258 | 0.5189 | 0.1700 | 0.9736 |
| abs L(s, chi_2') | 1.2661 | 1.3566 | 0.7856 | 0.3302 | 1.9311 | 0.3848 | 1.5023 | 4.7856 |

So, numerically, each of the eight zeros is a simple zero of L(s, tau), and none is a zero of the doublets. The zeros of chi_2, chi_2' and psi_4 below height 3 are pairwise distinct. I found no relation among the three sets of zeros.

### 3.4 Proposition V: a virtual character passes every algebraic test and fails the analytic one

**Proposition V.** `[theorem | unchecked | instance]` Let V = 2 chi_4g - chi_6, a virtual character of degree 2 of SL_2(F_5).
(a) L(s, V) = L(s, psi_4', K_10)^2 / L(s, psi_4, K_6)^3 has integer Dirichlet coefficients, an Euler product whose factors are functions of the Frobenius class, conductor 1, gamma factor Gamma_R(s)^2 and root number +1: Lambda(s, V) = Gamma_R(s)^2 L(s, V) = Lambda(1 - s, V). Its coefficients begin 1, 0, 0, -1, 3, 0, 3, 0, -1, 0, -3, 0.
(b) The sign laws (R6), (R10), (R12) are statements about the Frobenius classes, so they hold for the data of V as they do for chi_2.
(c) Lambda(s, V) is meromorphic with poles only at zeros of L(s, psi_4, K_6), and it is not entire: some zero rho of the sextic Hecke L-function has 3 ord_rho L(s, psi_4) > 2 ord_rho L(s, psi_4', K_10).

**Proof.** (a) The conductors 1762^2 and 1762^4 cancel, the degrees are 8 - 6, the root numbers are +1 by Proposition L. (b) Clear. (c) The poles are among the zeros of the denominator. Two arguments that it is not entire. First (cited theorems): an entire Lambda(s, V) with this functional equation would, by Maass's converse theorem at level one, give a cusp form of eigenvalue 1/4 on SL_2(Z), and the smallest eigenvalue there is far above 1/4. Second (computation): if Lambda(s, V) were entire it would be of order 1 and bounded in vertical strips, so theta_V(1/t) = t theta_V(t). But theta_V(t) = sum a_n 4 K_0(2 pi n t), and at t = 2 the difference is D_V(2) = theta_V(1/2) - 2 theta_V(2) = 0.11802, to which the terms with n > 13 contribute less than 10^-15. The first thirteen coefficients are determined by the classes of 3, 5, 7, 11, 13 (signs -, -, +, - at 5, 7, 11, 13) and the factors at 2. QED (the second argument is a floating-point evaluation of an absolutely convergent series with integer coefficients, not run in interval arithmetic)

**The residual is explained by the zeros of L(s, psi_4).** If the poles are simple, (3.1) gives D_V(t)/sqrt t = - sum over the zeros gamma_j > 0 of 2 r_j sin(gamma_j log t), with r_j = |Gamma_R(1/2 + i gamma_j)|^2 |L(1/2 + i gamma_j, chi_4g)|^2 / Z'(gamma_j), Z the function of Section 3.3. The amplitudes -2 r_j at the first four zeros are 2.459, -1.042, 0.011, -0.060; at the zeros near 3.11 and 3.18 they are 0.050 and -0.128, because Z' is small there. With the fourteen zeros below 4.2:

| t | 1.05 | 1.2 | 1.5 | 2 | 3 |
|---|---|---|---|---|---|
| D_V(t)/sqrt t, computed | 0.002261 | 0.009366 | 0.029364 | 0.083453 | 0.234194 |
| sum over 14 zeros | 0.001836 | 0.007936 | 0.027457 | 0.083340 | 0.236083 |

The differences, at most 2 * 10^-3, are of the size of the omitted terms. This ties three independent computations together: the theta series of V (thirteen coefficients), the zeros and derivative of the degree 6 function (10^7 coefficients, numpy), and the values of L(s, chi_4g) (PARI).

**Consequence.** `[obstruction | unchecked | class]` Any criterion that is a function of the Frobenius classes prime by prime, or a linear relation among sums of abelian characters over primes of degree one, holds for V whenever it holds for chi_2 and chi_4g. So no such criterion can prove that L(s, chi_2) is entire. What separates chi_2 from V is that chi_2 is a character and V is not: a positivity. For V the analytic failure is provable by a finite computation because the level is 1; for chi_2 at level 1762^2 the corresponding statement is the existence of the Maass form.

### 3.5 Twists at the same conductor

`[conjecture | unchecked | instance]` (numerical) chi_881, the quadratic character of conductor 881, is even, and chi_2 x chi_881 has again conductor 1762^2 and gamma factor Gamma_R(s)^2 (inertia at 881 acts through order 6, still without invariants). Its theta test passes at -122 bits with W = -1 and fails with W = +1. Hence L(1/2, chi_2 x chi_881) = 0; numerically the zero is simple, L'(1/2) = 6.61135, and the next zeros are at 0.99904, 1.44124. The twist by chi_{-4} has conductor 2^4 881^2, gamma factor Gamma_R(s+1)^2 (the lift with rho(c) = -1) and passes at -120 bits with W = -1.

So the two lifts of conductor 1762^2, with central signs eps and eps * chi_881, differ in their root number. This is consistent with a local constant -1 at each prime where inertia has order 3 and +1 where it has order 6 (two primes of the first kind for rho, one for the twist); I have not derived the local constants and state this as an observation. Theorem S2 (c) of the coach review allows exactly these quadratic twists as switched sign functions; the root number is a global invariant that tells them apart.

### 3.6 The archive interfaces

**`ArtinHolomorphy.lean`.** The statement quantifies over Galois extensions L/K and irreducible non-trivial representations, with the Euler factor defined on the inertia invariants (lines 34 to 40) and the conclusion that the product extends to an entire function (lines 42 to 52). For this field the instances are K = Q with L = K~ and rho one of chi_2, chi_2', chi_4g, chi_6, or L = K (the A_5 field) and rho one of chi_3, chi_3', chi_4, chi_5. The Euler factors of Proposition L (c), (d) are the ones the Lean definition produces; for chi_2 at 2 and 881 the invariants are zero and the factor is 1. Known: chi_5, chi_6 (monomial). Open: the other six, which are the six rows of Section 3.2.

**`DedekindConjecture.lean`, clause `Quotient` (lines 10 to 13).** For k = Q and K' an intermediate field of K the quotient zeta_{K'}/zeta is the L-function of the permutation character minus 1:

| K' | K_5 | K_6 | K_10 | K_12 | K^{V_4} | K^{C_3} | K^{C_2} | K |
|---|---|---|---|---|---|---|---|---|
| character | chi_4 | chi_5 | chi_4 + chi_5 | chi_3 + chi_3' + chi_5 | chi_4 + 2chi_5 | chi_3 + chi_3' + 2chi_4 + chi_5 | chi_3 + chi_3' + 2chi_4 + 3chi_5 | regular - 1 |

Since L(s, chi_5) and L(s, chi_3) L(s, chi_3') are entire, every instance over Q inside this field follows from the single open function L(s, chi_4) = zeta_{K_5}/zeta of conductor 1762^2 and degree 4, and the instance k = Q, K' = K_5 is equivalent to it. Its data need only the factor degrees of g modulo p, not the lift. This is the last row of the table of Section 3.2: -126 bits. In the clause `Compositum`, K_5 and a conjugate have compositum K^{C_3} and intersection Q, and the quotient is L(s, chi_3) L(s, chi_3') L(s, chi_5): entire, with chi_4 cancelling.

**What W2-MIN is in these terms.** Row 04 for chi_2 and chi_2' together is the statement that the zeros of the Hecke function L(s, psi_4, K_6) are zeros of the automorphic function L(s, tau) over K_5. By Lemma S1 there are two purely abelian forms as well: L(s, chi_4g) = L(s, psi_4', K_10)/L(s, psi_4, K_6) and L(s, chi_2) = L(s, chi_10, K_12)/L(s, psi_4', K_10). So Row 04 for the whole genuine sector of this field is the divisibility chain L(psi_4, K_6) | L(psi_4', K_10) | L(chi_10, K_12) of three Hecke L-functions of degrees 6, 10, 12 and conductors 1762^4, 1762^6, 1762^8.

## 4. Corrections to round 2 and the optional item

### 4.1 Erratum to Proposition E and to the witness of Theorem W (b)

These correct `attacks/wave-21/fable52_w21_foundational_epoch3_r2.md`; that file is tracked and was not edited.

**E1. Proposition E, last clause.** As printed: "min(v_l(psi_2(Q)), N/2) = min(r, N - r)". The audit's catch: the clause needs v_l(d_Q) = 0. My re-check found a second failure, on the identity component. The correct statement is an identity:

    for v_l(d_Q) = 0:    v_l(psi_2(Q)) = min(r, N - r) + v_l(d_{2Q}).                          (E1)

It is the first formula of Proposition E at n = 2, since 4c(r) - c(2r) = min(r, N - r). The printed clause therefore holds when v_l(d_Q) = 0 and either r is not 0, or 2Q is integral at l; it fails when Q reduces to the point at infinity and when Q lies on the identity component and reduces to a point of order 2 of the non-singular locus. The use made of the clause in round 2, the component of the torsion point P = (0,0) of order 5 or 7, is not affected: P and 2P are integral. Instances on E_t, N = 5 (stage E): t = 22, l = 2, Q = (-66, -396): r = 2, v(psi_2) = 2, 2Q integral. t = 22, l = 2, Q = 5 * (-20, -48): v(d_Q) = 1 and v(psi_2) = -1 (the audit's case). t = -14, l = 7, Q = (-30, 400): v(d_Q) = 0, r = 0, v(psi_2) = 1 = v(d_{2Q}) (the new case).

**E2. Theorem W (b), witness.** The test instance d = -10 lies outside the hypothesis "d^3 - 8d^2 + 5d + 1 squarefree": the value is -1849 = -43^2. The witness of Theorem W (b) is d = -38, R = (-156, 4680): d = 4 modulo 7, d(d-1) = 2 * 3 * 13 * 19, the cubic is -66613 = -29 * 2297, the direct digit is 4 and equals the weighted sum, and the unweighted sum is 6. The round 2 verifier already contains this instance. The instance d = -10 remains true as a computation (digits 5 and 5) and suggests that the hypothesis can be weakened to "7 does not divide the exponent of any prime in the cubic"; that is not proved. d = 115 also satisfies every hypothesis (cubic 1415651, squarefree).

### 4.2 The optional Row 2 to Row 18 item

Not attempted. The extension of Proposition A2 of the coach review off the conic and the window n >= 44 are untouched by this seat.

## 5. Epoch 4 baton

```text
OBJECTS
 g = x^5-x^4-11x^3+x^2+12x-4: A_5, totally real, disc K_5 = 1762^2, inertia C_3 and decomposition S_3 at 2 and 881.
 K_6 = Q[t]/(t^6+33t^5+301t^4-33t^3-10332t^2-38178t-39042) = K^{D_5}; K_10: sums of two roots; K_12 = K^{C_5}.
 Cl = C_4, C_4, C_10 (certified); narrow Cl(K_6) = C_4 x C_2 x C_2; the three differents are principal.
 rho: G_Q -> SL_2(F_5), the lift unramified at all finite primes; psi_4, psi_4', chi_10: its characters on K_6, K_10, K_12.
 Class of Frob_p: type = factor degrees of g mod p; sign = psi_4 on a prime of degree 1 (types 1, 5) or 3 (type 3);
 type 5: prod_{i<j}(r^(p^i) - r^(p^j)) = s_p 7048.  a_p = 2 eps | 0 | -sign | sign (-1 + s_p sqrt5)/2.
 theta test: D(t) = theta(1/t) - W t theta(t), theta(t) = sum a_n K(n t/sqrt N) = - W sum over poles of Res(Lambda t^(1-s)).
PROVED OR CERTIFIED (single lineage)
 1. Hasse-Witt of the trace form of K_5 is +1 everywhere, so a lift exists; exactly one is unramified at finite primes.
 2. That lift has rho(c) = 1: the three narrow candidates for psi_4 are non-constant on the six primes above 1109.
 3. eps(1109) = +1, eps(2437) = -1 by explicit generators; a_5 = (1+sqrt5)/2, a_11 = (-1-sqrt5)/2.
 4. Sum of chi_10 over the primes of degree one of K_12 above p equals a_p: 2260 primes below 20000, no failure.
 5. Conductor 1762^2 for chi_2, chi_2', chi_3, chi_3', chi_4, chi_4g and 1762^4 for chi_5, chi_6; gamma Gamma_R(s)^dim;
    Euler factors at 2, 881: 1, 1+X, 1-X^2, 1+X^2, 1-X, 1+X^2 for chi_2, chi_3, chi_4, chi_4g, chi_5, chi_6; all W = +1.
 6. 2 chi_4g - chi_6 has conductor 1, integer coefficients, satisfies every sign law, and is not entire (D(2) = 0.118).
 7. Tate curve, v_l(d_Q) = 0: v_l(psi_2(Q)) = min(r, N-r) + v_l(d_2Q).
NUMERIC (PARI, 38 digits; numpy for psi_4; not certified)
 8. The theta test passes at 122 bits or better for the six open characters; one wrong sign or orientation: 2 to 17 bits.
 9. Zeros of L(s, psi_4): 0.40956 0.79649 1.19750 1.69038 1.88093 2.42926 2.57860 2.9427; L(chi_2), L(chi_2') finite there.
 10. chi_2 x chi_881: conductor 1762^2, W = -1, simple central zero, L'(1/2) = 6.61135.
EXACT BARRIERS
 B13. Laws that are functions of Frobenius classes hold for virtual characters too; they cannot prove holomorphy.
 B14. A passed theta test bounds residues numerically only; holomorphy at level 1762^2 needs a positivity or a converse theorem.
OPEN KILL QUESTIONS
 F1. Certify item 8 in ball arithmetic as: no pole of L(s, chi_2) with residue above c below height T.  Kill: certified D(t) != 0.
 F2. Prove W(chi_2 x chi_881) = -1 from the local constants at 881 and 2. Kill: a local computation giving +1.
 F3. Is there an inequality (Rankin-Selberg type, positivity of a Dirichlet series) true for characters of SL_2(F_5)
     and false for 2 chi_4g - chi_6, checkable on the first 13 coefficients?  Kill: every such test passes for both.
 F4. Frozen by the reassessment, untouched: third digit of 5 h_5; third cusp at order 7.
```

## 6. Five buckets

### 6.1 LOAD-BEARING PROVED

Each entry carries `[logical_type | verification_status | validity_scope]`. Nothing here has had an independent audit.

- **L1** `[theorem | unchecked | instance]` Proposition G (a), (b) (Section 2.1): group, signature, discriminant, and the sextic of the brief as the Cayley resolvent. Exact; stage F.
- **L2** `[theorem | unchecked | instance]` Proposition P (Section 2.2): Serre's obstruction vanishes, the lift unramified at finite primes is unique, its quartic character is the ordinary class character, K~ is totally real; eps(1109) = +1, eps(2437) = -1. Exact given Serre's theorem and the class group C_4 of K_6; stages F and S.
- **L3** `[theorem | unchecked | instance]` Proposition L (Section 3.1): conductors, gamma factors, Euler factors at 2 and 881, root numbers +1. Uses PARI for the three different classes.
- **L4** `[theorem | unchecked | instance]` Proposition V (a), (b) (Section 3.4): the virtual character 2 chi_4g - chi_6 has conductor 1 and satisfies every sign law.
- **L5** `[theorem | unchecked | class]` Identity (E1) of Section 4.1, replacing the last clause of Proposition E of round 2. Stage E: two instances, two instances where the printed clause fails.
- **L6** `[obstruction | unchecked | class]` The consequence in Section 3.4: no criterion that is a function of Frobenius classes, and no linear relation among abelian sums over primes of degree one, can prove that L(s, chi_2) is entire, because it holds for a virtual character whose L-function is not entire (Proposition V (c): by the converse theorem at level one, cited, and independently by the computed residual).

### 6.2 CONDITIONAL / PARTIAL / NUMERIC

- **C1** `CONDITIONAL` Class groups, narrow class groups, discriminants of K_10, K_12, H and the principal differents are PARI computations; the class groups are certified by `bnfcertify`, the rest is not re-derived. Proposition P (c), (d) are independent of PARI's unit and class group computations except for the existence of an ordinary quartic character with square the character of K_12/K_6.
- **C2** `CONDITIONAL` Serre's theorem on the trace form, the formula W = psi(different) for unramified Hecke characters, inductivity of root numbers, and Froehlich-Queyrut are cited from memory as theorems.
- **C3** `NUMERIC` The theta test of Section 3.2 (38 digits, PARI): passed at 122 bits or better for chi_2, chi_2', chi_3, chi_3', chi_4, chi_4g. Not interval arithmetic. It does not prove holomorphy, and a passed test at finite precision bounds residues only up to height about 50 for the doublets.
- **C4** `NUMERIC` The zeros of L(s, psi_4) below 3 (double precision, observed stability 10^-5, eighth zero 3 * 10^-4) and the values of the doublets there. `lfunzeros` and my sign-change search can miss pairs of close zeros.
- **C5** `NUMERIC` Proposition V (c), second argument: D_V(2) = 0.11802 is a floating-point value of a convergent series with integer coefficients, not enclosed in interval arithmetic; the first argument rests on two cited theorems. The explanation of the residual by fourteen zeros agrees to 2 * 10^-3.
- **C6** `NUMERIC` Section 3.5: root number -1 and a simple central zero for chi_2 x chi_881; root number -1 for the twist by chi_{-4}.
- **C7** `PARTIAL` (R6), (R10), (R12) were tested for p < 20000 only; the table of classes was computed to 1.2 * 10^7 through K_6 alone.

### 6.3 HUNCHES & UNEXPLORED BRIDGES

- **U1** `HUNCH` The root number of a lift of this kind is the product over the ramified primes of -1 where inertia has order 3 and +1 where it has order 6. Fits rho and its twist by chi_881; local constants not derived.
- **U2** `HUNCH` The first thirteen coefficients already separate V from a character through some positivity (for example the sign of a short Rankin-Selberg sum). Not tested. Kill: F3 of the baton.
- **U3** `HUNCH` Since chi_2 x chi_881 has a forced central zero at the same conductor, a comparison of the two lifts at s = 1/2 (one vanishes, one does not) may be the cheapest place to look for an arithmetic meaning of the central sign. No computation behind this.
- **U4** `HUNCH` The divisibility chain of Section 3.6 suggests testing the two abelian quotients L(psi_4')/L(psi_4) and L(chi_10)/L(psi_4') separately at the zeros of Section 3.3; the first is the theta test of chi_4g, already passed.

### 6.4 FAILED / REFUTED / NEGATIVE REGISTER

No row was added to `attacks/wave-20/ACTIVE_ERRATA.md`, because this seat may not edit tracked files.

- **R1** `REFUTED` "A unit of norm -1 makes the quartic character of the lift an ordinary class character" (the brief's argument). The narrow class group of K_6 is C_4 x C_2 x C_2. The conclusion holds for another reason (Proposition P (c)).
- **R2** `REFUTED` The last clause of Proposition E of round 2 as printed. It fails for v_l(d_Q) > 0 (audit) and for r = 0 with 2Q reducing to the point at infinity (found here): t = -14, l = 7, Q = (-30, 400).
- **R3** `REFUTED` d = -10 as a witness of Theorem W (b) of round 2: the cubic is -43^2. Replaced by d = -38.
- **R4** `REFUTED` "The sign laws distinguish the genuine doublet from every other completion." They exclude switched signs but hold for the virtual character 2 chi_4g - chi_6 (Proposition V).
- **R5** `BARRIER` L(s, tau) over K_5 has conductor 1762^8; W2-MIN cannot be tested by evaluating it. The test goes through the theta function of the quotient instead.
- **R6** `BARRIER` The unsmoothed approximate functional equation for the degree 6 function loses all precision above height 2.4 in double precision; rotation of the contour is needed.
- **R7** `NEGATIVE` No relation was found among the low zeros of L(chi_2), L(chi_2'), L(psi_4): they are pairwise distinct below height 3.

### 6.5 DO-NOT-REDO & KILL CRITERIA

- Do not derive the parity of the lift from units of K_6; use the exclusion at 1109.
- Do not use the printed last clause of Proposition E of round 2; use (E1).
- Do not test W2-MIN through L(s, tau) directly.
- Do not look for a further law of the type (R6), (R10), (R12) as a route to holomorphy.
- Do not run numerical common-zero tests on the field x^5 - x^4 + 2x^2 - 2x + 2 of round 2: it is not totally real and the statement is known there (coach review, Proposition S4).
- IF a prime p split in K has six primes of K_6 with different values of psi_4, THEN Proposition P is false.
- IF an independent computation finds a factor pattern of g, of the sextic and of the decic at some p < 20000 that violates (R6) or (R10), THEN the table of Section 2.3 is wrong.
- IF a ball-arithmetic evaluation gives |D(t)| > 10^-30 for chi_2 at some t in [1.05, 2] with the classes of Section 2.3, THEN either the table is wrong or L(s, chi_2) has a pole of low height.
- IF a certified evaluation gives |D_V(2) - 0.11802| > 10^-4, THEN Proposition V (c) as stated is unsupported.
- IF the class of the different of K_6, K_10 or K_12 is not trivial, THEN Proposition L (e) is wrong.

## 7. Claim block

One record per line, in the schema of `attacks/wave-20/claims.jsonl` with the three optional list fields `requires`, `kills`, `aliases`. The field `proof_commit` cannot be known before landing and is set to seven zeros; the spans are line ranges of this report with the SHA-256 of exactly those lines. Each record passes `validate_record` of `tools/claims.py` with deferred span check. The claim identifiers named in `requires` and `kills` exist in the register at the HEAD above.

```claim-json
{"id": "CLM-W21-E3R3-001", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Epoch 3 R3 · the minimal totally real A_5 quintic: resolvent fields, the unique lift unramified at finite primes is totally real, central signs and three abelian trace laws", "three_axis": "[theorem | unchecked | instance]", "status": "qualified", "exec": false, "hypotheses_tex": "$g=x^5-x^4-11x^3+x^2+12x-4$, $K_5=\\mathbb Q[x]/g$, $K$ its Galois closure, $K_6,K_{10},K_{12}$ the fixed fields of $D_5,S_3,C_5$, $\\widetilde G=\\mathrm{SL}_2(\\mathbb F_5)$ with genuine characters $\\chi_2,\\chi_2',\\chi_{4g},\\chi_6$. Cited as theorems: Serre's formula for the obstruction to $\\widetilde A_n$ as the Hasse--Witt invariant of $\\operatorname{Tr}(x^2)$; class field theory. Computed with PARI and certified by \\texttt{bnfcertify}: $\\operatorname{Cl}(K_6)=C_4$, $\\operatorname{Cl}(K_{10})=C_4$, $\\operatorname{Cl}(K_{12})=C_{10}$.", "statement_tex": "(G) $\\operatorname{disc}g=7048^2$, the group is $A_5$, $K$ is totally real, and $t^6+33t^5+301t^4-33t^3-10332t^2-38178t-39042$ defines $K_6$: with $R=X^6-611X^4+58659X^2-225536X+58559$ the minimal polynomial of the Cayley invariant, $R(2t+11)=64\\cdot$ that sextic. (P) The Hasse--Witt invariant of the trace form of $K_5$ is $+1$ at every prime; exactly one lift $\\rho:G_{\\mathbb Q}\\to\\widetilde G$ is unramified over $K$ at all finite primes; its quartic character on $K_6$ is a character of the ordinary class group, although the narrow class group is $C_4\\times C_2\\times C_2$; hence $\\widetilde K$ is totally real and $\\rho(c)=1$. $\\varepsilon(1109)=+1$, $\\varepsilon(2437)=-1$. (S) At every unramified $p$: $\\sum\\psi_4(\\mathfrak p)$ over primes of degree one of $K_6$ is $6\\varepsilon$, the sign, $0$ at types $1,5$, else; $\\sum\\psi_4'(\\mathfrak q)$ over $K_{10}$ is $10\\varepsilon$, the sign, $0$ at types $1,3$, else; $\\sum\\chi_{10}(\\mathfrak P)$ over $K_{12}$ is $a_p=\\operatorname{tr}\\rho(\\mathrm{Frob}_p)\\in\\mathbb Q(\\sqrt5)$, and $a_p'$ for $\\chi_{10}^3$.", "open_gap_tex": "The three laws are tested for $p<20000$ only ($2260$ primes, no failure). Discriminants of $K_{10},K_{12}$, the narrow class groups and the class of each prime are PARI output. Serre's theorem is cited.", "constants_exact": ["7048^2", "R(2t+11)=64\\cdot", "\\varepsilon(1109)=+1", "\\varepsilon(2437)=-1", "C_4\\times C_2\\times C_2", "2260"], "scope_counterexample": "A unit of norm $-1$ does not give the parity: the units of $K_6$ realise $16$ of the $64$ sign vectors. Each of the three sign characters that are trivial on the units takes both values on the six generators above $1109$, so with a narrow character in place of $\\psi_4$ the first law fails there.", "next_target": "Certify the numerical functional equation of $L(s,\\chi_2)$ built from these classes (§5, F1).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r3.md", "proof_commit": "0000000", "proof_span": {"start": 32, "end": 93, "sha256": "e20bf8b1131ed3fb2596b2c9ed18e9a493eb00bd6a9b410228585f422a222c99"}, "audit_path": "fable52_w21_epoch3_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["Lemma S1 and Theorem S2 of attacks/coach_reviews/review_05_fable_20261213.md, with the exponent guard for chi_10 of its second-family audit", "Serre 1984: the obstruction to the double cover is the Hasse-Witt invariant of the trace form (cited)", "Class groups of K_6, K_10, K_12 by PARI/GP 2.17.4 bnfinit and bnfcertify"], "kills": [{"target": "Round 3 brief of seat A: a unit of norm -1 in K_6 makes the quartic character of the lift an ordinary Hilbert class character", "instance": "the narrow class group of K_6 is C_4 x C_2 x C_2; sign matrix of -1 and five fundamental units has rank 4", "keeps": "the character is ordinary and the lift is totally real, by the exclusion of three sign characters at p = 1109", "drops": "the inference from the norm of one unit"}], "aliases": [["object", "minimal totally real A_5 quintic"], ["object", "x^5-x^4-11x^3+x^2+12x-4"], ["object", "psi_4"], ["invariant", "central sign"], ["statement", "(R6)"], ["statement", "(R10)"], ["statement", "(R12)"], ["object", "even icosahedral representation of conductor 1762^2"]]}
{"id": "CLM-W21-E3R3-002", "rev": 1, "rows": [4, 10], "bin": 2, "wall": "W2", "title": "Epoch 3 R3 · exact analytic data of the even icosahedral field of conductor 1762^2 and a numerical test of the six open Artin L-functions and of W2-MIN at eight zeros", "three_axis": "[theorem | unchecked | instance]", "status": "qualified", "exec": false, "hypotheses_tex": "$g=x^5-x^4-11x^3+x^2+12x-4$, $K_5=\\mathbb Q[x]/g$, $K$ its Galois closure, $K_6,K_{10},K_{12}$ the fixed fields of $D_5,S_3,C_5$, $\\widetilde G=\\mathrm{SL}_2(\\mathbb F_5)$ with genuine characters $\\chi_2,\\chi_2',\\chi_{4g},\\chi_6$, $\\rho$ the lift of CLM-W21-E3R3-001, $\\tau$ the restriction of $\\chi_2$ to the preimage of $A_4$. Cited: the root number of an unramified Hecke character of a totally real field is its value on the different; inductivity of root numbers; Fr\\\"ohlich--Queyrut. PARI: the differents of $K_6,K_{10},K_{12}$ are principal.", "statement_tex": "Conductors: $1762^2$ for $\\chi_2,\\chi_2',\\chi_3,\\chi_3',\\chi_4,\\chi_{4g}$, $1762^4$ for $\\chi_5,\\chi_6$; gamma factor $\\Gamma_{\\mathbb R}(s)^{\\dim}$; inverse Euler factors at $2$ and $881$: $1$, $1+X$, $1-X^2$, $1+X^2$, $1-X$, $1+X^2$ for $\\chi_2,\\chi_3,\\chi_4,\\chi_{4g},\\chi_5,\\chi_6$; every root number is $+1$. $L(s,\\psi_4)=L(s,\\chi_6)$ has conductor $1762^4$ and gamma factor $\\Gamma_{\\mathbb R}(s)^6$; $L(s,\\tau)$ has conductor $1762^8$. Every instance of the quotient clause of the Dedekind statement over $\\mathbb Q$ inside $K$ follows from the holomorphy of $L(s,\\chi_4)=\\zeta_{K_5}/\\zeta$. Numerically (not certified): the theta functional equation holds to $122$ bits for the six open characters; the lowest zeros of $L(s,\\psi_4)$ have ordinates $0.40956,\\,0.79649,\\,1.19750,\\,1.69038,\\,1.88093,\\,2.42926,\\,2.57860,\\,2.9427$, and $L(s,\\chi_2)$, $L(s,\\chi_2')$ are finite and non-zero there.", "open_gap_tex": "The numerical statements are floating point ($38$ digits PARI, double precision for $\\psi_4$) without interval arithmetic and do not prove holomorphy of any of the six functions. The values at the zeros are computed from the functional equation and assume it. The twist $\\chi_2\\otimes\\chi_{881}$ has the same conductor and numerically root number $-1$ with a simple central zero; the local constants were not derived.", "constants_exact": ["1762^2", "1762^4", "1762^8", "\\Gamma_{\\mathbb R}(s)^6", "0.40956,\\,0.79649,\\,1.19750,\\,1.69038,\\,1.88093,\\,2.42926,\\,2.57860"], "scope_counterexample": "The test is not vacuous: with the central sign at $1109$ switched it passes at $8$ bits instead of $123$; with the orientation of the five-cycle at $p=5$ switched, at $4$ bits; with the root number $-1$ for $\\chi_2$ it fails, and for $\\chi_2\\otimes\\chi_{881}$ it passes only with $-1$.", "next_target": "A ball-arithmetic version stated as a pole-free region (§5, F1); the root number of the twist from local constants (§5, F2).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r3.md", "proof_commit": "0000000", "proof_span": {"start": 97, "end": 155, "sha256": "7bd22897bcdce6d73a16aec4fa7c0d049c1f0e7536e266c9e7f0d439899090d2"}, "audit_path": "fable52_w21_epoch3_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R3-001", "Lemma S1 and Theorem S2 of attacks/coach_reviews/review_05_fable_20261213.md, with the exponent guard for chi_10 of its second-family audit", "Root number of an unramified Hecke character is its value on the different (cited)", "Froehlich-Queyrut: orthogonal root numbers are +1 (cited)"], "kills": [{"target": "M3 of the epoch 3 round 2 baton on the field x^5-x^4+2x^2-2x+2", "instance": "that field has signature (1,2), where the statement is known; replaced by the totally real field of discriminant 1762^2", "keeps": "the numerical method (smoothed approximate functional equation, theta test)", "drops": "the round 2 field as a test of an open statement"}], "aliases": [["object", "L(s, psi_4)"], ["object", "L(s, chi_2)"], ["statement", "W2-MIN"], ["statement", "Artin holomorphy for the totally real A_5 quintic"], ["invariant", "theta functional equation residual"], ["object", "zeta_K5/zeta"]]}
{"id": "CLM-W21-E3R3-003", "rev": 1, "rows": [4, 10], "bin": 1, "wall": "W2", "title": "Epoch 3 R3 · a virtual character of conductor 1 satisfies every abelian sign law and is not entire: laws on Frobenius classes cannot prove holomorphy", "three_axis": "[obstruction | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$g=x^5-x^4-11x^3+x^2+12x-4$, $K_5=\\mathbb Q[x]/g$, $K$ its Galois closure, $K_6,K_{10},K_{12}$ the fixed fields of $D_5,S_3,C_5$, $\\widetilde G=\\mathrm{SL}_2(\\mathbb F_5)$ with genuine characters $\\chi_2,\\chi_2',\\chi_{4g},\\chi_6$; $V=2\\chi_{4g}-\\chi_6$. Cited: Maass's converse theorem at level one and the spectral gap of $\\mathrm{SL}_2(\\mathbb Z)$.", "statement_tex": "$L(s,V)=L(s,\\psi_4',K_{10})^2/L(s,\\psi_4,K_6)^3$ has integer coefficients $1,0,0,-1,3,0,3,0,-1,0,-3,0,3,\\dots$, conductor $1$, gamma factor $\\Gamma_{\\mathbb R}(s)^2$ and root number $+1$; its local data satisfy the three sign laws of CLM-W21-E3R3-001; its poles lie at zeros of $L(s,\\psi_4,K_6)$ and it is not entire. Hence a criterion that is a function of the Frobenius classes prime by prime, or a linear relation among sums of abelian characters over primes of degree one, cannot imply that $L(s,\\chi_2)$ is entire.", "open_gap_tex": "Non-entirety has two supports: the cited converse theorem with the absence of the eigenvalue $1/4$ at level one, and the value $\\theta_V(1/2)-2\\theta_V(2)=0.11802$ computed in floating point from thirteen coefficients, not enclosed by interval arithmetic. The identification of the residual with poles at the zeros of $L(s,\\psi_4)$ agrees to $2\\cdot10^{-3}$ with fourteen zeros.", "constants_exact": ["V=2\\chi_{4g}-\\chi_6", "0.11802", "1,0,0,-1,3,0,3,0,-1,0,-3,0,3"], "scope_counterexample": "The obstruction does not cover switched central signs: those violate the first law (Theorem S2 (c) of the coach review) and fail the theta test at $8$ bits.", "next_target": "A positivity that holds for characters and fails for $V$ on its first thirteen coefficients (§5, F3).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r3.md", "proof_commit": "0000000", "proof_span": {"start": 157, "end": 175, "sha256": "9b934529ffb41346403019274f755c129cd095c846fafe9d492769201d396e6a"}, "audit_path": "fable52_w21_epoch3_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R3-001", "CLM-W21-E3R3-002", "Maass converse theorem at level one and lambda_1 > 1/4 on SL_2(Z) (cited)"], "kills": [{"target": "Y3 of attacks/coach_reviews/review_05_fable_20261213.md read as: the laws (R6), (R10) used as hard inputs single out the genuine object", "instance": "V = 2 chi_4g - chi_6 on the field of discriminant 1762^2: all three laws hold, D_V(2) = 0.118", "keeps": "the laws exclude every switch of central signs that is not a quadratic twist", "drops": "any use of the laws as a criterion for holomorphy; virtual characters satisfy them"}], "aliases": [["object", "virtual character 2 chi_4g - chi_6"], ["statement", "virtual completion"], ["invariant", "theta residual D(t)"], ["statement", "sign reciprocity cannot prove holomorphy"]]}
{"id": "CLM-W21-E3R3-004", "rev": 1, "rows": [25], "bin": 1, "wall": "W3", "title": "Epoch 3 R3 · corrections to round 2: the component identity for psi_2 on a Tate curve and the squarefree witness of the order 7 law", "three_axis": "[theorem | unchecked | class]", "status": "qualified", "exec": false, "hypotheses_tex": "$\\ell$ a prime of split multiplicative reduction of a minimal model, $N=v_\\ell(\\Delta)$, $Q\\in E(\\mathbb Q_\\ell)$ on the component $r\\in\\mathbb Z/N$, $x(Q)=A/d_Q^2$, $\\psi_2=2y+a_1x+a_3$, $2Q\\ne O$. Tate uniformisation as in CLM-W21-E3R2-001.", "statement_tex": "If $v_\\ell(d_Q)=0$ then $v_\\ell(\\psi_2(Q))=\\min(r,N-r)+v_\\ell(d_{2Q})$. The clause $\\min(v_\\ell(\\psi_2(Q)),N/2)=\\min(r,N-r)$ printed in round 2 holds if and only if in addition $r\\ne0$ or $2Q$ is integral at $\\ell$. For the order $7$ law of CLM-W21-E3R2-003 the witness inside the hypotheses is $d=-38$, $R=(-156,4680)$, with cubic value $-29\\cdot2297$: direct digit $4$, weighted sum $4$, unweighted sum $6$.", "open_gap_tex": "Whether the hypothesis of the order $7$ law can be weakened to exponents prime to $7$ in the cubic, as the instance $d=-10$ (cubic value $-43^2$) suggests, is not proved.", "constants_exact": ["v_\\ell(\\psi_2(Q))=\\min(r,N-r)+v_\\ell(d_{2Q})", "-29\\cdot2297", "-43^2"], "scope_counterexample": "$E_{22}$, $\\ell=2$, $Q=5\\cdot(-20,-48)$: $v(d_Q)=1$, $v(\\psi_2)=-1$. $E_{-14}$, $\\ell=7$, $Q=(-30,400)$: $r=0$, $v(d_Q)=0$, $v(\\psi_2)=1=v(d_{2Q})$.", "next_target": "None; the third digit and the third cusp are frozen (§5, F4).", "proof_path": "attacks/wave-21/fable52_w21_foundational_epoch3_r3.md", "proof_commit": "0000000", "proof_span": {"start": 199, "end": 209, "sha256": "89275c7cacf7e8018ad7a1fcba355a493a08ff7dc20b4e52fd3bedeee94d56f6"}, "audit_path": "fable52_w21_epoch3_r3", "audit_families": ["Fable"], "supersedes": [], "errata_ref": "", "requires": ["CLM-W21-E3R2-001", "CLM-W21-E3R2-003"], "kills": [{"target": "CLM-W21-E3R2-001", "instance": "E_{-14}, l = 7, Q = (-30, 400): identity component, 2Q reduces to the point at infinity, v(psi_2) = 1; and E_22, l = 2, Q = 5(-20,-48)", "keeps": "the exponent formula n^2 c(Q) - c(nQ) and the use for the torsion point", "drops": "the printed clause min(v(psi_2(Q)), N/2) = min(r, N - r) without the hypotheses v(d_Q) = 0 and (r != 0 or 2Q integral)"}, {"target": "CLM-W21-E3R2-003", "instance": "d = -10: d^3 - 8d^2 + 5d + 1 = -43^2 is not squarefree", "keeps": "the law, with the witness d = -38, R = (-156, 4680)", "drops": "d = -10 as a witness inside the stated hypotheses"}], "aliases": [["statement", "Proposition E of epoch 3 round 2"], ["statement", "Theorem W (b) of epoch 3 round 2"], ["invariant", "component of a point on a Tate curve"]]}
```

## 8. Epoch 3 in one page

- **Round 1** (landed): the first-digit theorem for the 5-adic height on E_t, the torsion law, the exact boundary of `CP-W1-003`, and the common-zero criterion for rho_4.
- **Round 2** (landed, audited with two qualifications): the two memory-cited formulas derived; the formal coordinate of Q_0 is determined by the components; the second digit of the height and of the fifth-power defect; the weight (1/2) a_l^2 at levels 5 and 7; the Eisenstein coincidence killed; a first numerical test of the common-zero criterion on a field that turned out to be in the known case.
- **Round 3** (this report): the reassessment moved the seat to the open totally real case. The field, its three resolvent fields and class groups are verified; the parity of the unramified lift is settled by an exact argument; the three abelian laws hold on 2260 primes; conductors, gamma factors, local factors and root numbers are exact; the six open L-functions pass the theta test at 122 bits; the zeros of the sextic Hecke function are located and W2-MIN holds numerically at the first eight; a virtual character shows that the abelian laws alone cannot give holomorphy; both audit catches of round 2 are patched and one more was found.
- **Gates.** Gate C and Gate D change by zero in all three rounds. Nothing of this epoch has had an independent audit except the round 1 and round 2 statements covered by the audit named in the brief.
- **Baton.** Of the round 2 baton, M1 and M2 were frozen and M3 was replaced by the totally real field, as the brief directs. The epoch 4 baton is Section 5 (30 lines).

## 9. Validation and hygiene

- Verifier: `python3 -B attacks/checks/fable52_w21_foundational_epoch3_r3_check.py` prints 17 of 17 checks passed in 0.05 s (stages F 8, S 6, E 3; 3 of the checks are boundary instances). `--json` gives the counts. Stage E imports the tracked round 2 verifier from the same directory as a library. SHA-256 of the verifier: `a0523797d39d78efbc94b615499d59094c3ef068808d6a559b5b4de96afe6689`.
- The default run is integer and rational arithmetic only. The optional mode `--theta` is double precision; it reproduces the doublet rows of Section 3.2 with three controls and D_V(2) of Section 3.4, and is not counted among the checks.
- Not reproducible from the verifier: everything marked PARI or numpy (class groups, the laws on 2260 primes, the six theta tests at 38 digits, the zeros of L(s, psi_4)). The scripts are in the agent scratch volume outside the repository; the generators, units and class table embedded in the verifier were produced by them.
- Not run: `tools/land_result.py --preflight` (as instructed). Its privacy pattern and the whitespace rules were applied to the three deliverables by the build script; the inbox card was dry-run through `validate_wiki.entry` and the canonical Markdown check; the claim records were passed through `validate_record`.
- Files opened besides the inputs named at the top: my own procedure notes; `tools/claims.py` for the allowed tags; the file lists of the two commits named in the brief; search hits for this field in the errata ledger, the frontier file and the claim register; the scope lines of `CP-W2-023` to `CP-W2-029` and a keyword search of them; the lines of `attacks/wave-14/opus_audit_w14_p01_p06_swarm.md` and of one wiki page that mention this field; twenty lines of an untracked Wave 22 prompt draft that names the same field (a prompt, not a result; I took nothing from it).
- Novelty: a keyword search of `attacks/` and `wiki/pages` for the polynomial and the discriminant found the Wave 14 source named in Section 2.1 and no class group, lift, L-function or zero of this field. The search was by keyword only. The numerical test of Artin L-functions by their functional equation is a known technique in the literature (Booker; cited from memory, not consulted), and I claim no novelty for the method.
- HEAD moved during the round through checkpoints of other seats. No Tier 0 or Tier 1 query was made, so there is no feedback note.
- Eight ad hoc alterations of verifier inputs were tried on a scratch copy (a generator, a unit, the root of the reference prime, the orientation rule, the resolvent, a diagonal entry of the trace form, the order 7 digits, a sample point): seven are rejected; the eighth replaces the sample point 3 by 2 and leaves a true statement. They are not part of the verifier.
- The card name carries a six-digit time and a four-character suffix, as the inbox validator requires; the brief's pattern had neither.
- The card links only tracked files. Nothing was deleted.

```yaml
completion_record:
  proved: "Proposition G [theorem|unchecked|instance]: g has group A_5, signature (5,0), and the sextic of the brief is the Cayley resolvent (exact). Proposition P [theorem|unchecked|instance]: Serre's obstruction vanishes, exactly one lift to SL_2(F_5) is unramified at finite primes, its quartic character on K_6 is the ordinary class character although the narrow class group is C_4 x C_2 x C_2, the lift is totally real, eps(1109) = +1, eps(2437) = -1. Proposition L [theorem|unchecked|instance]: conductors 1762^2 and 1762^4, gamma Gamma_R(s)^dim, Euler factors at 2 and 881, all root numbers +1 from principal differents. Proposition V [theorem|unchecked|instance]: 2 chi_4g - chi_6 has conductor 1 and satisfies every sign law. Identity E1 [theorem|unchecked|class]: v_l(psi_2(Q)) = min(r, N-r) + v_l(d_2Q) for v_l(d_Q) = 0."
  open_assumptions: "Serre's theorem, the root number formula for unramified Hecke characters, inductivity and Froehlich-Queyrut are cited from memory; class groups are PARI with bnfcertify, other PARI output is not re-derived; all L-function values are floating point (38 digits PARI, double precision numpy) without interval arithmetic; the theta test is evidence and not a proof of holomorphy; no independent audit of anything."
  hunches: "U1 the root number of such a lift is a product of -1 over ramified primes with inertia of order 3; U2 a positivity on the first thirteen coefficients separates the virtual character; U3 the forced central zero of the twist by chi_881 as a place to read the central sign; U4 test the two abelian quotients of the divisibility chain separately."
  refuted: "R1 the brief's argument that a unit of norm -1 gives the ordinary character (narrow class group of order 16; conclusion true by another argument); R2 the last clause of Proposition E of round 2 as printed (also fails at r = 0 when 2Q reduces to infinity); R3 d = -10 as witness of Theorem W (b) (cubic -43^2); R4 the sign laws as a test separating genuine from virtual (2 chi_4g - chi_6 passes them); R5 barrier: L(s, tau) has conductor 1762^8; R6 barrier: the unsmoothed approximate functional equation fails above height 2.4."
  do_not_redo: "No parity argument from units of K_6; no use of the printed clause of Proposition E; no direct evaluation of L(s, tau); no further abelian sign law as a route to holomorphy; no common-zero numerics on fields that are not totally real. IF six primes of K_6 above a split prime have different psi_4 THEN Proposition P is false. IF a certified |D(t)| > 10^-30 for chi_2 on [1.05, 2] THEN the class table is wrong or L(s, chi_2) has a low pole. IF a certified D_V(2) differs from 0.11802 by more than 10^-4 THEN Proposition V (c) is unsupported."
  gate_c_delta: "0/6"
  research_leverage: "MEDIUM - first explicit, cheap and reproducible numerical object for the open even icosahedral case in the programme (conductor 1762^2, 27065 coefficients for 38 digits), with exact local data, an exact parity argument and a calibrated test; shows that abelian sign laws cannot reach holomorphy; no anchor moved, Gate C and Gate D +0."
  audit_needed: "Proposition P (b), (c) (the extension of the inertia character and the sign-character exclusion); Proposition L (c), (e) (local factors at 2 and 881, root numbers through the differents); an independent recomputation of the class table and of one theta test; an interval-arithmetic evaluation of D_V(2); the corrected identity E1."
  next_attack: "Epoch 4: certify the theta test in ball arithmetic as a pole-free region (F1); prove the root number -1 of the twist by chi_881 from local constants (F2); find or exclude a positivity that separates 2 chi_4g - chi_6 from characters on thirteen coefficients (F3)."
  deliverables_sha256:
    report: "attacks/wave-21/fable52_w21_foundational_epoch3_r3.md 6042ea88eaccedd6ddb3593f25b3fa73615513b46ee9d8dd139efbfffa078643"
    verifier: "attacks/checks/fable52_w21_foundational_epoch3_r3_check.py a0523797d39d78efbc94b615499d59094c3ef068808d6a559b5b4de96afe6689"
    inbox: "wiki/inbox/20261213-235500_fable52-w21_foundational-epoch3-r3_e303.md b3bf37ccb4ec138a876485caa86f3f9985a9296c109f2b1cc5daa35dd68a133b"
```
