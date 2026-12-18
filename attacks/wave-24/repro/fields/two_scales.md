# Two scales for ordinary ideal classes

The hypotheses (IC) and (IM) below are external numerical prime estimates. All support counts use embedded fields. The curve estimate in the final section is conditional.


### 1.1 Conventions

Throughout Sections 1.1 to 1.6, `K` is an imaginary quadratic field of discriminant `−D` (`D ≥ 3`), `χ` is its quadratic character, `Cl = Cl(K)` its class group and `h = |Cl|`. An *ideal* is a non-zero integral ideal of `O_K`; `N𝔞` is its norm and `𝔞̄` its complex conjugate, so `𝔞𝔞̄ = (N𝔞)` and `[𝔞̄] = [𝔞]^{−1}` in `Cl`. For an integer `ℓ ≥ 1`, `Cl[ℓ] = {c : c^ℓ = 1}` and `Cl^ℓ = {c^ℓ}`, so `|Cl[ℓ]| · |Cl^ℓ| = h`.

An ideal is *primitive* if no rational integer `n > 1` divides it. Three classical facts are used.

- (P1) An ideal is primitive if and only if its factorisation contains no inert prime, at most one of the two primes above each split prime `p`, and each ramified prime with exponent at most `1`. (The ideal `(p)` is prime, a product of two distinct primes, or the square of a prime.)
- (P2) The primitive ideals of norm `a` are the modules `Z a + Z (−b + √−D)/2` with `b` modulo `2a` and `b² ≡ −D mod 4a`. To such an ideal belongs the binary quadratic form `(a, b, c)`, `c = (b² + D)/(4a)`, of discriminant `−D`.
- (P3) A primitive ideal is *reduced* if its form satisfies `−a < b ≤ a ≤ c`, and `b ≥ 0` when `a = c`. Every ideal class contains exactly one reduced ideal (Gauss). A reduced ideal has `3a² ≤ 4ac − b² = D`. A primitive ideal with `4a² < D` is reduced, because then `c ≥ D/(4a) > a`.

Counting functions. `ρ(a)` is the number of primitive ideals of norm `a`, and `ρ^s(a) = ρ(a)` if `gcd(a, D) = 1`, `ρ^s(a) = 0` otherwise (primitive ideals without ramified prime factor). By (P1), `ρ` is multiplicative with `ρ(p^k) = 1 + χ(p)` for `p ∤ D`, `ρ(p) = 1` and `ρ(p^k) = 0` (`k ≥ 2`) for `p | D`; so `Σ ρ(a) a^{−s} = ζ(s) L(s, χ)/ζ(2s)`. Put

`R(x) = Σ_{a ≤ x} ρ(a)`, `R^s(x) = Σ_{a ≤ x} ρ^s(a)`, and `R_ℓ = R` for odd `ℓ`, `R_ℓ = R^s` for even `ℓ`.

### 1.2 Theorem 1: the two-scale inequality

**Lemma 1.1 (gap).** If `γ ∈ O_K` and `N(γ) < D/4`, then `γ ∈ Z`.

*Proof.* `γ = (x + y√−D)/2` with integers `x, y` and `N(γ) = (x² + D y²)/4 ≥ D/4` if `y ≠ 0`. ∎

**Lemma 1.2 (sandwich).** `R(x) ≤ h` for every `x` with `4x² < D`, and `h ≤ R(√(D/3))`.

*Proof.* By (P3) the primitive ideals of norm at most `x` are reduced, hence in pairwise different classes; and every class contains a reduced ideal, which has norm at most `√(D/3)`. ∎

**Lemma 1.3 (injectivity below the gap).** Let `ℓ ≥ 1` and let `𝔟, 𝔟'` be primitive ideals with `(N𝔟 · N𝔟')^ℓ < D/4` and `[𝔟]^ℓ = [𝔟']^ℓ`. If `ℓ` is odd then `𝔟 = 𝔟'`. If `ℓ` is even then `𝔟` and `𝔟'` have the same exponents at all primes above split primes.

*Proof.* The ideal `(𝔟 𝔟̄')^ℓ` is principal, `= (γ)`, with `N(γ) = (N𝔟 · N𝔟')^ℓ < D/4`. By Lemma 1.1, `γ = n ∈ Z`. For a split prime `(p) = 𝔭𝔭̄`, the ideal `(n)` has equal exponents at `𝔭` and `𝔭̄`, so `ℓ(v_𝔭(𝔟) + v_𝔭̄(𝔟')) = ℓ(v_𝔭̄(𝔟) + v_𝔭(𝔟'))`, that is `v_𝔭(𝔟) − v_𝔭̄(𝔟) = v_𝔭(𝔟') − v_𝔭̄(𝔟')`. By (P1) at most one of `v_𝔭(𝔟), v_𝔭̄(𝔟)` is non-zero, and likewise for `𝔟'`; so the difference determines both exponents, and they agree. For a ramified prime `(p) = 𝔭²` the exponent of `(n)` at `𝔭` is even, so `ℓ(v_𝔭(𝔟) + v_𝔭(𝔟'))` is even; for odd `ℓ` and exponents in `{0, 1}` this forces `v_𝔭(𝔟) = v_𝔭(𝔟')`. ∎

**Theorem 1 (two-scale inequality).** Let `ℓ ≥ 1` and let `Z ≥ 1` be real with `Z^{2ℓ} < D/4`. Then the map `𝔟 ↦ [𝔟]^ℓ` is injective on the primitive ideals of norm at most `Z` (for even `ℓ`: on those without ramified prime factor). Consequently

`|Cl[ℓ]| · R_ℓ(Z) ≤ h ≤ R(√(D/3))`.

*Proof.* Lemma 1.3 gives the injectivity, hence `|Cl^ℓ| ≥ R_ℓ(Z)`; then `|Cl[ℓ]| = h/|Cl^ℓ|`, and Lemma 1.2 bounds `h`. ∎

So the `ℓ`-torsion of the class group is bounded by the quotient of one counting function at two scales, `√D` and `D^{1/(2ℓ)}`. No `L`-function enters. Four immediate consequences:

- (a) If `M` primes `p ≤ Z` split in `K`, then `R_ℓ(Z) ≥ 2M + 1` and `|Cl[ℓ]| ≤ h/(2M + 1)`. This is the lemma of Ellenberg and Venkatesh on small split primes, in the one case where it needs no Arakelov class group.
- (b) If `p_1` is the least split prime, then `R_ℓ(Z) ≥ 1 + 2⌊log Z/log p_1⌋`; for example `|Cl[ℓ]| ≤ h · ℓ/(log_2 (D/4) − 2ℓ)` whenever `D ≡ 7 mod 8` and `D > 4^{ℓ+1}`.
- (c) The scale `Z` may be spent on any exponent: for every `n ≥ 1`, `|Cl[n]| ≤ h/R_n(Z)` for `Z^{2n} < D/4`, and `Cl[n]` contains `Cl[ℓ]` for every `ℓ | n`.
- (d) (Pigeonhole in `ℓ`, pure group theory.) For pairwise coprime `ℓ_1, …, ℓ_k`, `∏ |Cl[ℓ_i]| ≤ h`. So for a fixed field and a fixed `g`, at most `g/2 + 1` pairwise coprime exponents `ℓ` can have `|Cl[ℓ]| > D^{1/(g+1)}` once `h ≤ D^{1/2 + 1/(2g+2)}`. This is the only statement "independent of `ℓ`" that I can prove; it is trivial.

### 1.3 Theorem 2: every torsion subgroup of a quadratic class group is `O_ℓ(√D)`

The class number can exceed any fixed multiple of `√D`, so the clause `ClassGroupTorsionWith` at `d = 2`, `g = 1` (bound `C · |disc|^{1/2}`) does not follow from `|Cl[ℓ]| ≤ h`. Theorem 1 gives it for every `ℓ`, because a field without small split primes has few ideals at every scale.

Use the following two prime estimates as hypotheses.

- (IC) `π(x) < c_0 · x/log x` for `x > 1`, with `c_0 = 1.25506` (Rosser and Schoenfeld).
- (IM) `Σ_{p ≤ x} 1/p < log log x + B + 1/log² x` for `x > 1`, with `B = 0.26149…` (Rosser and Schoenfeld). Used only for even `ℓ`.

For a real `Z ≥ 1` call a primitive ideal *`Z`-smooth* if all its prime factors have norm at most `Z`, and *`Z`-rough* if all its prime factors have norm greater than `Z` (the unit ideal is both). Every primitive ideal is uniquely a product of a smooth and a rough one, and both factors are primitive by (P1).

**Lemma 2.1 (rough ideals).** Let `1 < Z < X`, `K = ⌊log X/log Z⌋`, `σ = c_0 (log(log X/log Z) + 1/log X)` and `A = 2c_0 Σ_{j=0}^{K−1} (2σ)^j`. For `1 ≤ y ≤ X` let `T(y)` be the number of `Z`-rough primitive ideals of norm at most `y`. Then `T(y) = 1` for `y ≤ Z` and `T(y) ≤ 1 + A · y/log Z` for `y > Z`.

*Proof.* A rough ideal other than `(1)` has norm `n > Z` with all prime factors above `Z`, hence with `k ≤ K` prime factors counted with multiplicity, and there are at most `2^{ω(n)} ≤ 2^k` primitive ideals of norm `n`. Let `N_k(y)` be the number of such `n ≤ y` with exactly `k` prime factors. Removing the largest prime factor `p` of `n` leaves `m` with `k − 1` prime factors above `Z`, and `Z < p ≤ y/m`. So `N_k(y) ≤ Σ_m π(y/m) ≤ (c_0 y/log Z) Σ_m 1/m` by (IC), and `Σ_m 1/m ≤ (Σ_{Z < p ≤ X} 1/p)^{k−1}`. By partial summation and (IC), `Σ_{Z < p ≤ X} 1/p = π(X)/X − π(Z)/Z + ∫_Z^X π(t) t^{−2} dt ≤ c_0/log X + c_0 log(log X/log Z) = σ`. Hence `T(y) − 1 ≤ Σ_{k=1}^{K} 2^k N_k(y) ≤ (c_0 y/log Z) Σ_{k=1}^{K} 2^k σ^{k−1} = A y/log Z`. ∎

**Lemma 2.2 (smooth ideals).** Let `Z ≥ 1` and let `r = R(Z)`.

- (i) `Π := Σ 1/N𝔰`, summed over all `Z`-smooth primitive ideals, satisfies `Π ≤ 3r`.
- (ii) For `X ≥ Z`, the number of `Z`-smooth primitive ideals of norm at most `X` is at most `r · (1 + R(X/√Z))`.
- (iii) `R(y) ≤ y(1 + log y)` for `y ≥ 1`.

Statements (i) and (ii) also hold for smooth ideals without ramified prime factor, with `r` replaced by `R^s(Z)`.

*Proof.* (i) `Π = ∏_{p ≤ Z} Σ_k ρ(p^k) p^{−k}`; the factor is `(p+1)/(p−1)` at a split prime, `1 + 1/p` at a ramified prime and `1` at an inert prime. Let `k` be the number of primes `p ≤ Z` that are split or ramified. Since `(p+1)/(p−1)` decreases in `p`, `Π ≤ P_k := ∏_{i ≤ k} (p_i + 1)/(p_i − 1)` with `p_i` the `i`-th prime. By induction `P_k ≤ 3k` for `k ≥ 1`: `P_1 = 3`, and `P_{k+1} ≤ 3k(1 + 2/(p_{k+1} − 1)) ≤ 3(k+1)` because `p_{k+1} ≥ 2k + 1`. There is at least one prime ideal of norm `p` for each such `p`, so `r ≥ 1 + k` and `Π ≤ 3r` (also when `k = 0`). (ii) A smooth ideal `𝔰` with `N𝔰 > Z` has a divisor `𝔟` with `√Z < N𝔟 ≤ Z`: multiply its prime factors one at a time until the norm first exceeds `√Z`; if it then exceeds `Z`, the last prime factor alone has norm in `(√Z, Z]`. The map `𝔰 ↦ (𝔟, 𝔰/𝔟)` is injective, `𝔟` is one of the `r` ideals of norm at most `Z`, and `𝔰/𝔟` is primitive of norm below `X/√Z`. (iii) `ρ(n) ≤ 2^{ω(n)} ≤ d(n)` and `Σ_{n ≤ y} d(n) = Σ_{m ≤ y} ⌊y/m⌋ ≤ y(1 + log y)`. ∎

**Theorem 2.** Let `ℓ ≥ 1`, `σ_ℓ = c_0 (log(ℓ+1) + 1/2)` and `A_ℓ = 2c_0 Σ_{j=0}^{ℓ−1} (2σ_ℓ)^j` (so `A_1 < 2.52`, `A_2 < 12.6`, `A_3 < 70.7`, and `A_ℓ ≤ 1.27 · (2.52 log(ℓ+1) + 1.26)^ℓ`). Assume (IC), and (IM) for even `ℓ`. Let `K` be an imaginary quadratic field of discriminant `−D`, `X = √(D/3)` and `Z = (D/5)^{1/(2ℓ)}`.

- (a) If `ℓ` is odd and `D > 5e^{4ℓ}`, then `|Cl(K)[ℓ]| ≤ 1 + X(1 + log X)/√Z + 3A_ℓ · X/log Z`. The last term is `2√3 · ℓ A_ℓ · √D/log(D/5)`, and the middle term is of smaller order, so `|Cl(K)[ℓ]| ≪_ℓ √D/log D`.
- (b) If `ℓ` is even and `D > 5e^{4ℓ}`, then `|Cl(K)[ℓ]| ≤ 3X(1 + 1.67 A_ℓ)`.
- (c) For all `D` and all `ℓ`: `|Cl(K)[ℓ]| ≤ C_ℓ · √D` with `C_ℓ = 2 + 2ℓ + 3A_ℓ`.

*Proof.* `Z^{2ℓ} = D/5 < D/4`, so Theorem 1 applies with this `Z`. The hypothesis `D > 5e^{4ℓ}` gives `log Z > 2`, `log X > 2` and `Z^{ℓ+1} > X` (the last is `D > 5(5/3)^ℓ`), hence `K ≤ ℓ`, `σ ≤ σ_ℓ` and `A ≤ A_ℓ` in Lemma 2.1.

(a) Split every primitive ideal of norm at most `X` into its smooth part `𝔰` and its rough part. By Lemma 2.1, `R(X) = Σ_𝔰 T(X/N𝔰) ≤ #{𝔰 : N𝔰 ≤ X} + (A_ℓ X/log Z) · Π`. By Lemma 2.2 this is at most `r(1 + R(X/√Z)) + 3r A_ℓ X/log Z`, with `r = R(Z)`. Theorem 1 gives `|Cl[ℓ]| ≤ R(X)/r`, and Lemma 2.2(iii) gives `R(X/√Z) ≤ X(1 + log X)/√Z`.

(b) Split every primitive ideal as `𝔰 𝔢 𝔱` with `𝔰` smooth without ramified factor, `𝔢` a product of distinct ramified primes of norm at most `Z`, and `𝔱` rough. Different `𝔢` have different norms, so at most `y` of them have norm at most `y`; and `Σ_𝔢 1/N𝔢 ≤ Π_r := ∏_{p | D, p ≤ Z} (1 + 1/p)`. So `R(X) ≤ Σ_𝔰 Σ_𝔢 (1 + A_ℓ X/(N𝔰 N𝔢 log Z)) ≤ Σ_𝔰 (X/N𝔰)(1 + A_ℓ Π_r/log Z) ≤ 3 R^s(Z) · X (1 + A_ℓ Π_r/log Z)` by Lemma 2.2(i). By (IM), `Π_r ≤ exp(Σ_{p ≤ Z} 1/p) < e^{B + 1/4} log Z < 1.67 log Z`. Theorem 1 gives `|Cl[ℓ]| ≤ R(X)/R^s(Z)`.

(c) If `D ≤ 5e^{4ℓ}` then `|Cl[ℓ]| ≤ h ≤ R(X) ≤ X(1 + log X) ≤ √(D/3)(1.26 + 2ℓ)`. If `D > 5e^{4ℓ}` and `ℓ` is odd, write `u = log(D/5) > 4ℓ`; then `(1 + log X)/√Z ≤ (1.256 + u/2) e^{−u/(4ℓ)}`, which decreases for `u > 4ℓ`, so it is at most `(1.256 + 2ℓ)/e`; also `1 ≤ 0.11 X` and `3A_ℓ/log Z < 1.5 A_ℓ`. So `|Cl[ℓ]| ≤ √(D/3)(0.58 + 0.74 ℓ + 1.5 A_ℓ)`. If `ℓ` is even use (b). In all three cases the bound is below `(2 + 2ℓ + 3A_ℓ)√D`. ∎

**Proposition 2.3 (real quadratic fields, classical).** For a real quadratic field of discriminant `D`, `h ≤ √D (log D + 2)/log(D/4) ≤ 17 √D`.

*Proof.* The class number formula `h · log ε = (√D/2) L(1, χ)`; the elementary bound `L(1, χ) ≤ log D + 2` (the first `D` terms give at most `1 + log D`, and the tail is at most `1` by partial summation, since character sums over an interval are at most `D` in absolute value); and `ε = (t + u√D)/2 > √D/2`. The quotient `(log D + 2)/log(D/4)` is largest at `D = 5`, where it is below `16.2`. ∎

**Corollary 2.4 (the bound at `d = 2`, derived again).** Assume (IC) and (IM). For every `l ≥ 1` and every quadratic field `K`, `|Cl(K)[l]| ≤ max(17, C_l) · |disc K|^{1/2}`.

### 1.4 Corollary 3: twist pairs share their small primes

Theorem 1 needs split primes below `D^{1/(2ℓ)}`, and no unconditional supply is known for a single field. For two fields that differ by a fixed real quadratic twist the supply is automatic for one of them.

**Corollary 3 (twist pairs).** Let `K_1` be an imaginary quadratic field with character `χ_1` and discriminant `−D_1`, let `F` be a real quadratic field with character `ψ`, and let `K_2` be the third quadratic subfield of `K_1 F`; it is imaginary, with character induced by `χ_1 ψ` and discriminant `−D_2`. Let `ℓ ≥ 1`, let `Y ≥ 1` with `Y^{2ℓ} < min(D_1, D_2)/4`, and let `I` be the number of primes `p ≤ Y` with `ψ(p) = −1` and `p ∤ D_1`. Then for at least one `i ∈ {1, 2}`,

`|Cl(K_i)[ℓ]| ≤ h(K_i)/(I + 1)`.

*Proof.* For a prime `p` with `ψ(p) = −1` and `p ∤ D_1` we have `χ_1(p) = ±1` and `χ_2(p) = χ_1(p) ψ(p) = −χ_1(p)`, so `p` splits in exactly one of `K_1, K_2`. One of the two fields therefore has `M ≥ I/2` split primes up to `Y`, and consequence (a) of Theorem 1 gives `|Cl[ℓ]| ≤ h/(2M + 1)` for it. ∎

### 1.5 Theorem 5: the dihedral slice of the support count at `g ≤ 1`

The support clause `UnramifiedOutsideWith` asks, for every degree `d`, every `g` and every `m ≥ 1`, for at most `C(d, g) · m^{1/(g+1)}` subfields of a fixed algebraic closure of `Q` of degree `d` whose discriminant is divisible only by primes dividing `m`. This section proves the inequality at `g ≤ 1` for the fields of odd prime degree with dihedral Galois closure. Two things are needed: a bound for `|Cl(E)[ℓ]|` of a quadratic field `E` without a logarithm, and a factor `2^{−ω}` in that bound. The square-root bound at the even exponent `2ℓ` supplies both. It is taken here from Theorem 2(c).

**Corollary 2.5 (Theorem 2 with the genus factor).** Assume (IC) and (IM). For every quadratic field `E` of discriminant `Δ` and every odd `ℓ ≥ 1`,

`|Cl(E)[ℓ]| ≤ c'_ℓ · √|Δ| / 2^{ω(Δ)}`, with `c'_ℓ = 4 + 8ℓ + 6A_{2ℓ}`.

*Proof.* Let `t = ω(Δ)`. By genus theory (Gauss) the narrow class group of `E` has exactly `2^{t−1}` elements of order dividing `2`. The class group is the narrow class group if `E` is imaginary, and its quotient by a subgroup of order at most `2` if `E` is real; so `|Cl(E)[2]| ≥ 2^{t−1}` in the imaginary case and `≥ 2^{t−2}` in the real case. Since `ℓ` is odd, `Cl[2] ∩ Cl[ℓ] = 1` and `Cl[2] · Cl[ℓ] ⊂ Cl[2ℓ]`, hence `|Cl[ℓ]| · |Cl[2]| ≤ |Cl[2ℓ]| ≤ h`. Imaginary case: Theorem 2(c) at the even exponent `2ℓ` gives `|Cl[2ℓ]| ≤ C_{2ℓ} √D`, so `|Cl[ℓ]| ≤ 2C_{2ℓ} √D/2^t`, and `2C_{2ℓ} = c'_ℓ`. Real case: Proposition 2.3 gives `|Cl[ℓ]| ≤ 17√Δ/2^{t−2} = 68 √Δ/2^t`, and `c'_ℓ ≥ 4 + 8 + 6A_2 > 68`. ∎
**Theorem 5 (dihedral fields unramified outside `S`).** Assume (IC) and (IM). Let `ℓ` be an odd prime, `S` a finite set of primes, and `N_ℓ(S)` the number of subfields `K` of a fixed algebraic closure of `Q` with `[K : Q] = ℓ`, with Galois closure of group `D_ℓ` (dihedral of order `2ℓ`), and unramified at every prime outside `S`. Then

`N_ℓ(S) ≤ 6ℓ² c'_ℓ · ∏_{p ∈ S} (ℓ + √p/2) ≤ C_dih(ℓ) · (∏_{p ∈ S} p)^{1/2}`, with `C_dih(ℓ) = 6ℓ² c'_ℓ G(ℓ)` and `G(ℓ) = ∏_{p < 4ℓ²} (1/2 + ℓ/√p)`.

In particular, for every `m ≥ 1` at most `C_dih(ℓ) · m^{1/2}` fields of degree `ℓ` with dihedral closure have a discriminant divisible only by primes dividing `m`.

*Proof.* Step 1 (resolvent). Let `L` be the Galois closure of `K`. A prime unramified in `K` is unramified in `L`, so `L` is unramified outside `S`. `L` contains exactly one quadratic field `E`, the fixed field of the rotation subgroup; `L/E` is cyclic of degree `ℓ`, and the non-trivial automorphism `σ` of `E` acts on `Gal(L/E)` by inversion. Let `T_E ⊂ S` be the set of primes ramified in `E`.

Step 2 (lines). Let `𝒢` be the Galois group over `E` of the maximal abelian extension of `E` of exponent `ℓ` unramified outside the primes above `S`. It is an `F_ℓ[σ]`-module, and since `ℓ` is odd it is the direct sum of its parts `𝒢^+` and `𝒢^−` on which `σ` acts by `+1` and `−1`; the same holds for every `F_ℓ[σ]`-module, and passing to the minus part is exact. The field `L` is the fixed field of the kernel of a non-zero homomorphism `χ : 𝒢 → F_ℓ`, unique up to a scalar; `L` is Galois over `Q` if and only if `χ ∘ σ = ±χ`, and its group is dihedral if and only if the sign is `−`. So the fields `L` with resolvent `E` correspond injectively to lines in `X_E = Hom(𝒢, F_ℓ)^−`, a space of dimension `n_E = dim 𝒢^−`. Each `L` contains exactly `ℓ` subfields of degree `ℓ`, the fixed fields of the `ℓ` reflections, and `K` determines `L`. Hence the number of `K` with resolvent `E` is at most `ℓ (ℓ^{n_E} − 1)/(ℓ − 1) ≤ (3/2) ℓ^{n_E}`.

Step 3 (dimension). Write `U_p = (O_E ⊗ Z_p)^×`. Class field theory gives an exact sequence of `F_ℓ[σ]`-modules

`∏_{p ∈ S} U_p/U_p^ℓ → 𝒢 → Cl(E)/Cl(E)^ℓ → 0`

(the archimedean places play no role because `ℓ` is odd). Therefore `n_E ≤ dim (Cl(E)/ℓ)^− + Σ_{p ∈ S} dim (U_p/U_p^ℓ)^−`, and the terms are as follows.

- `σ` acts on `Cl(E)` by inversion, because `𝔞 · σ(𝔞) = (N𝔞)`. So `(Cl(E)/ℓ)^− = Cl(E)/ℓ`, of dimension `r` with `ℓ^r = |Cl(E)[ℓ]|`.
- `p ≠ ℓ`. The principal units form a pro-`p` group, so `U_p/U_p^ℓ` is the quotient modulo `ℓ`-th powers of the unit group of `O_E/rad(p)`. If `p` ramifies in `E` this is `F_p^×/ℓ` with trivial action of `σ`, and the minus part is `0`. If `p` splits it is `(F_p^× × F_p^×)/ℓ` with `σ` exchanging the factors, and the minus part has dimension at most `1`. If `p` is inert it is the cyclic group `F_{p²}^×/ℓ`, of dimension at most `1`.
- `p = ℓ`. `U_ℓ/U_ℓ^ℓ = V/V^ℓ` for the group `V` of principal units, a finitely generated `Z_ℓ`-module, and `(V/V^ℓ)^− = V^−/(V^−)^ℓ`. The logarithm identifies `V ⊗ Q_ℓ` with `E ⊗ Q_ℓ` as a `σ`-module, so `V^−` has rank `1`. Its torsion consists of roots of unity of `ℓ`-power order in `E ⊗ Q_ℓ`; it is trivial unless `ℓ = 3` and `E ⊗ Q_3 = Q_3(√−3)`, where it is `μ_3`. So the dimension is at most `1` if `ℓ` is unramified in `E`, and at most `2` if `ℓ` ramifies in `E`.

Altogether `n_E ≤ r + |S ∖ T_E| + 2`: a prime of `S` unramified in `E` costs a factor `ℓ`, a prime ramified in `E` costs nothing, except that `ℓ` itself may cost `ℓ²`.

Step 4 (sum over `E`). By Steps 2 and 3 and Corollary 2.5 the number of `K` with resolvent `E` is at most `(3/2) ℓ² c'_ℓ · ℓ^{|S ∖ T_E|} √|Δ_E| / 2^{|T_E|}`. Write `E = Q(√d)` with `d` squarefree and let `T' ⊂ S` be the set of primes dividing `d`. In each of the three cases `Δ_E = d`; `Δ_E = 4d` with `d` even; `Δ_E = 4d` with `d` odd (where `T_E = T' ∪ {2}`) one finds

`ℓ^{|S ∖ T_E|} √|Δ_E| / 2^{|T_E|} ≤ 2 · ℓ^{|S ∖ T'|} · ∏_{p ∈ T'} (√p/2)`.

At most two fields `E` belong to each `T'` (`d = ±∏_{p ∈ T'} p`). Summing over all subsets `T'` of `S`,

`N_ℓ(S) ≤ 6ℓ² c'_ℓ · Σ_{T' ⊂ S} ∏_{p ∈ T'} (√p/2) ∏_{p ∈ S ∖ T'} ℓ = 6ℓ² c'_ℓ · ∏_{p ∈ S} (ℓ + √p/2)`.

Step 5. `∏_{p ∈ S} (ℓ + √p/2) = (∏_{p ∈ S} p)^{1/2} · ∏_{p ∈ S} (1/2 + ℓ/√p)`, and `1/2 + ℓ/√p ≤ 1` for `p ≥ 4ℓ²`. So the second product is at most `G(ℓ)`. ∎

Both properties of Corollary 2.5 are used. Without the factor `2^{−ω}` the last product would be `∏ (1 + ℓ/√p)`, which is unbounded in `S`. With the class number bound `h ≪ √D log D` in place of Theorem 2 a factor `log ∏ p` would remain. In the minus part the two effects cancel prime by prime: a prime ramified in `E` contributes `√p/2` and no ray class character, a prime unramified in `E` contributes `ℓ`.

**Proposition 5.2 (the dihedral slice is the quadratic torsion problem).** Fix an odd prime `ℓ`. For `0 < θ ≤ 1/2` let `(T_θ)` be the statement "there is `C` with `|Cl(E)[ℓ]| ≤ C |Δ_E|^θ` for all quadratic fields `E`", and `(U_θ)` the statement "there is `C'` with `N_ℓ(S) ≤ C' (∏_{p ∈ S} p)^θ` for all finite sets `S` of primes". Then `(U_θ)` implies `(T_θ)`, and `(T_θ)` implies `(U_{θ'})` for every `θ' > θ`.

*Proof.* `(U_θ) ⟹ (T_θ)`. Let `S` be the set of primes dividing `Δ_E`. A subgroup of index `ℓ` of `Cl(E)` is stable under `σ`, which acts by `−1` on the quotient; its class field `L` is unramified over `E`, Galois over `Q` with group `D_ℓ`, and unramified outside `S`. There are `(|Cl(E)[ℓ]| − 1)/(ℓ − 1)` such subgroups, and each `L` contains `ℓ` fields `K`. So `|Cl(E)[ℓ]| − 1 ≤ N_ℓ(S) ≤ C' |Δ_E|^θ`. `(T_θ) ⟹ (U_{θ'})`. Steps 1 to 4 with `(T_θ)` in place of Corollary 2.5 give `N_ℓ(S) ≤ 3ℓ² · 4^θ C · ∏_{p ∈ S} (ℓ + p^θ)`, and `ℓ + p^θ ≤ p^{θ'}` for all `p` beyond a bound depending on `ℓ, θ, θ'`. ∎

So the dihedral slice of the support clause for all `g` is equivalent to the bound `|Cl(E)[ℓ]| ≪_ε |Δ_E|^ε` for quadratic fields, and for each single `g` the two clauses differ by an arbitrarily small loss in the exponent, which Theorem 5 removes at `g = 1`.


### 1.6 Proposition 4: beyond the gap, collisions are integral points

Theorem 1 stops at `Z^{2ℓ} < D/4`. Beyond that scale two small ideals can have the same `ℓ`-th power class, and each such collision is an integral point of one explicit surface.

**Proposition 4.** Let `D > 4`, `ℓ ≥ 1` and `Z ≥ 2`. Let `𝒜` be a set of prime ideals of `K` consisting of exactly one prime ideal above each of `M` rational primes `p ≤ Z` that split in `K`. Let `Coll_1` be the set of ordered pairs `(𝔭, 𝔮) ∈ 𝒜²` with `𝔭 ≠ 𝔮` and `[𝔭]^ℓ = [𝔮]^ℓ`, let `Coll_2` be the set of ordered pairs with `𝔭 ≠ 𝔮` and `[𝔭]^ℓ [𝔮]^ℓ = 1`, and let

`𝒫(Z) = {(x, y, n) ∈ Z³ : x ≠ 0, y ≥ 1, x² + D y² = 4n^ℓ, n = pq with p < q primes up to Z that split in K}`.

- (a) `|Coll_1| + |Coll_2| ≤ |𝒫(Z)|`.
- (b) Every point of `𝒫(Z)` has `y ≤ 2Z^ℓ/√D`. In particular `𝒫(Z)` is empty if `4Z^{2ℓ} < D`.
- (c) For M > 0, `|Cl^ℓ| ≥ #{[𝔭]^ℓ : 𝔭 ∈ 𝒜} ≥ M²/(M + |𝒫(Z)|)`, hence `|Cl[ℓ]| ≤ h · (M + |𝒫(Z)|)/M²`.

*Proof.* (a) Take an unordered pair `{𝔭, 𝔮}`, above `p ≠ q`, that collides in the first sense. Then `(𝔭 𝔮̄)^ℓ = (γ)` with `γ = (x + y√−D)/2`, determined up to sign because the units are `±1`, and `x² + D y² = 4(pq)^ℓ`. Here `y ≠ 0`: a rational generator would give an ideal invariant under conjugation, but `(𝔭 𝔮̄)^ℓ` has exponent `ℓ` at `𝔭` and `0` at `𝔭̄`. And `x ≠ 0`: otherwise `D y² = 4(pq)^ℓ`; an odd prime factor of `D` would divide `pq`, which is impossible for split primes, so `D = 8`, `2 | pq`, and `2` is ramified. The conjugate ideal `(𝔭̄ 𝔮)^ℓ` is generated by `γ̄`. Choosing signs with `y ≥ 1`, the pair of ideals gives the two points `(x, y, pq)` and `(−x, y, pq)` of `𝒫(Z)`. A pair that collides in the second sense gives in the same way the ideals `(𝔭𝔮)^ℓ` and `(𝔭̄ 𝔮̄)^ℓ` and two points. Conversely the two points determine the pair of conjugate ideals `{(γ), (γ̄)}`, hence their `ℓ`-th roots `{𝔠, 𝔠̄}`. If exactly one prime factor of `𝔠` lies in `𝒜`, the collision is of the first kind, otherwise of the second; and `{𝔭, 𝔮}` consists of the primes of `𝒜` above the two prime factors of `N𝔠`. So different unordered collisions give disjoint pairs of points, and every unordered collision is two ordered ones. (b) `D y² ≤ 4n^ℓ ≤ 4Z^{2ℓ}`. (c) Let `n_c` be the number of `𝔭 ∈ 𝒜` with `[𝔭]^ℓ = c`. Then `Σ n_c = M`, `Σ n_c² = M + |Coll_1|`, and by Cauchy and Schwarz `M² ≤ #{c : n_c > 0} · (M + |Coll_1|)`. ∎

### 1.7 Theorems 6 and 7: the two-scale inequality in every number field

In this section `K` is any number field, of degree `d ≥ 2`, with `r_1` real and `r_2` complex places, `r = r_1 + r_2 − 1`, `D = |disc K|`, class number `h` and regulator `Reg`. For an infinite place `v` put `d_v = 1` or `2` and `‖x‖_v = |x|_v^{d_v}`, so that `∏_v ‖x‖_v = |N(x)|`. Let `H_0 = {x ∈ R^{r_1+r_2} : Σ_v x_v = 0}`, with the Lebesgue measure of any `r` of its coordinates; `λ(x) = (log ‖x‖_v)_v`; `Λ = λ(O_K^×)`, a lattice in `H_0` of covolume `Reg`; and `λ^0(γ) = λ(γ) − (log |N(γ)|/d) · (d_v)_v ∈ H_0`. The Arakelov class group (of degree zero) is

`ArCl = (I_K × H_0)/{((γ), λ^0(γ)) : γ ∈ K^×}`, with `I_K` the group of fractional ideals.

It is a compact group, the sequence `0 → T → ArCl → Cl → 0` with `T = H_0/Λ` is exact, and the Haar measure `μ` with `μ(T) = Reg` has `μ(ArCl) = h · Reg`. For `ℓ ≥ 1` the subgroup `ℓ · ArCl` contains `T` (a torus is divisible) and maps onto `Cl^ℓ`, so `μ(ℓ · ArCl) = h · Reg/|Cl[ℓ]|`. Write `B_δ = {x ∈ H_0 : |x_v| ≤ δ for all v}`, and `N_δ` for the number of points of `Λ` in `B_δ`. As before an ideal is primitive if no integer `m ≥ 2` divides it; `P_K(t)` is the number of primitive ideals of norm at most `t`, and `M = (2/π)^{r_2} √D`.

**Lemma 6.1 (gap).** If `β ∈ O_K` has all conjugates of absolute value at most `A` and `d^d A^{d(d−1)} < D`, then `Q(β) ≠ K`.

*Proof.* If `Q(β) = K`, then `Z[β]` has finite index in `O_K`, so `|disc(1, β, …, β^{d−1})| ≥ D`. This discriminant is the square of the determinant of the matrix `(β_i^j)` (`β_i` the conjugates, `0 ≤ j < d`), and by Hadamard's inequality `|disc| ≤ ∏_{j<d} Σ_i |β_i|^{2j} ≤ ∏_{j<d} d A^{2j} = d^d A^{d(d−1)}`. ∎

For an imaginary quadratic field this is Lemma 1.1.

**The supply.** For `ℓ ≥ 1` call a prime ideal `𝔭` of `K` *`ℓ`-bad* if there is a subfield `F ≠ K` with `[K : F]` dividing `ℓ` such that `𝔭` is totally ramified over `F`. Let `𝒮_ℓ(Z)` be the set of squarefree products `𝔟` of prime ideals of degree one that are not `ℓ`-bad, with at most one prime ideal above each rational prime, and with `N𝔟 ≤ Z`. Let `ι(𝔟) ∈ ArCl` be the class of `(𝔟, 0)`.

**Lemma 6.2 (separation).** Let `ℓ ≥ 1`, `Z ≥ 1` and `δ > 0` with `d^d (Z^ℓ e^δ)^{d(d−1)} < D`. For distinct `𝔟, 𝔟' ∈ 𝒮_ℓ(Z)` the element `ℓ ι(𝔟) − ℓ ι(𝔟')` of `ArCl` is not in the image of `B_δ`.

*Proof.* Suppose it is the image of `x ∈ B_δ`. Then there is `γ ∈ K^×` with `(γ) = (𝔟/𝔟')^ℓ` and `λ^0(γ) = −x`, so every conjugate of `γ` has absolute value `|N(γ)|^{1/d} e^{−x_v/d_v} ≤ (N𝔟/N𝔟')^{ℓ/d} e^δ`. The number `β = γ · (N𝔟')^ℓ` is an algebraic integer, because `(β) = 𝔟^ℓ · (N𝔟' · 𝔟'^{−1})^ℓ`, and its conjugates are at most `N𝔟^{ℓ/d} N𝔟'^{ℓ(d−1)/d} e^δ ≤ Z^ℓ e^δ`. By Lemma 6.1 the field `F = Q(β)` is not `K`. Now `γ ∈ F`, so `(𝔟/𝔟')^ℓ = 𝔡 O_K` for the fractional ideal `𝔡 = γ O_F` of `F`. Choose a prime ideal `𝔭` that divides exactly one of `𝔟, 𝔟'`, say `𝔟` (otherwise exchange the two and replace `γ` by `γ^{−1}`), and let `𝔮 = 𝔭 ∩ F`. The valuation of `𝔡 O_K` at `𝔭` is `ℓ = e(𝔭/𝔮) · v_𝔮(𝔡)`, so `v_𝔮(𝔡) > 0`. Then every prime ideal `𝔓` of `K` above `𝔮` has positive valuation in `(𝔟/𝔟')^ℓ`, so it divides `𝔟`; it lies above the same rational prime as `𝔭`, so `𝔓 = 𝔭`. Hence `𝔭` is the only prime ideal above `𝔮`, and since `𝔭` has degree one, `[K : F] = e(𝔭/𝔮)`, which divides `ℓ`. So `𝔭` is `ℓ`-bad, against the definition of `𝒮_ℓ(Z)`. ∎

**Lemma 6.3 (covering; every number field).** `h · Reg ≤ Σ log^r(M/N𝔞)/r!`, summed over the primitive ideals `𝔞` with `N𝔞 ≤ M`. For `r = 0` this reads `h ≤ P_K(M)`.

*Proof.* Take a class of `ArCl`, represented by `(𝔠, x)`. In `K ⊗ R = R^{r_1} × C^{r_2}` the lattice `𝔠` has covolume `2^{−r_2} N𝔠 √D`, and the convex body `{ξ : |ξ_v| ≤ ρ e^{x_v/d_v} for all v}` has volume `2^{r_1} π^{r_2} ρ^d`. By Minkowski's theorem the body contains a non-zero point of `𝔠` when `ρ^d = M · N𝔠`. Let `α` be a non-zero element of `𝔠` for which `max_v |α|_v e^{−x_v/d_v}` is least; this maximum is at most `ρ`. Then `𝔞 = α 𝔠^{−1}` is an integral ideal of norm `|N(α)|/N𝔠 ≤ ρ^d/N𝔠 = M`, and it is primitive: if `m ≥ 2` divided `𝔞`, then `α/m` would be an element of `𝔠` with a smaller maximum. The class of `(𝔠, x)` is the class of `(𝔞^{−1}, w)` with `w = x − λ^0(α)`, and from `log ‖α‖_v ≤ d_v log ρ + x_v` one gets `w_v ≥ −(d_v/d) log(M/N𝔞)` for every `v`. The set of these `w ∈ H_0` is a simplex of volume `log^r(M/N𝔞)/r!`. So `ArCl` is covered by the images of these simplices, one for each primitive ideal of norm at most `M`. ∎

**Theorem 6 (two-scale inequality for number fields).** Let `K` be a number field, `ℓ ≥ 1`, `Z ≥ 1` and `δ > 0` with `d^d (Z^ℓ e^δ)^{d(d−1)} < D`. Then

`|Cl(K)[ℓ]| · |𝒮_ℓ(Z)| · (δ/r)^r ≤ N_δ · h · Reg ≤ N_δ · Σ_{𝔞 primitive, N𝔞 ≤ M} log^r(M/N𝔞)/r!`

(for `r = 0` read `(δ/r)^r = 1`). If `K` has no subfields other than `Q` and `K`, then `N_δ = 1`. In general `N_δ ≤ d · ∏_{j=1}^{d} (2 \binom{d}{j} e^{jδ} + 1)`.

*Proof.* The set `B_{δ/2}` contains a cube of side `δ/r` in `r` of the coordinates, so its volume is at least `(δ/r)^r`. The map `B_{δ/2} → T` is at most `N_δ` to one, because two points with the same image differ by a point of `Λ` in `B_δ`; so the image of `B_{δ/2}` in `T` has measure at least `(δ/r)^r/N_δ`. By Lemma 6.2 the translates of this image by the points `ℓ ι(𝔟)`, `𝔟 ∈ 𝒮_ℓ(Z)`, are pairwise disjoint (two translates that meet give a difference in the image of `B_{δ/2} − B_{δ/2} = B_δ`), and they lie in `ℓ · ArCl`, of measure `h · Reg/|Cl[ℓ]|`. This is the first inequality; the second is Lemma 6.3. A point of `Λ` in `B_δ` is `λ(u)` for a unit `u` all of whose conjugates are at most `e^δ` in absolute value. If `K` has no subfield except `Q` and itself, Lemma 6.1 gives `u ∈ Q`, so `u = ±1` and `λ(u) = 0`. In general the characteristic polynomial of `u` has integer coefficients bounded by `\binom{d}{j} e^{jδ}`, and each polynomial has at most `d` roots in `K`. ∎

For an imaginary quadratic field `r = 0`, the condition is `4Z^{2ℓ} < D`, and Theorem 6 is Theorem 1 with a smaller supply and with `(2/π)√D` in place of `√(D/3)`. For a real quadratic field it reads `|Cl[ℓ]| · |𝒮_ℓ(Z)| · δ ≤ h · Reg ≤ Σ_{N𝔞 ≤ √D} log(√D/N𝔞)` whenever `4Z^{2ℓ} e^{2δ} < D`.

**Lemma 7.1 (rough ideals of `K`).** Let `1 < Z_1 < X`, `k_0 = ⌊log X/log Z_1⌋`, `σ = c_0 (log(log X/log Z_1) + 1/log X)` and `A' = d c_0 Σ_{j<k_0} (dσ)^j`. Assume (IC). For `1 ≤ y ≤ X` the number of ideals of norm at most `y`, all of whose prime factors lie above rational primes greater than `Z_1`, is at most `1 + A' y/log Z_1`.

*Proof.* As for Lemma 2.1. The norm `n` of such an ideal is a product of at most `k_0` primes greater than `Z_1`; there are at most `d^{Ω(n)}` ideals of norm `n` (at most `\binom{a+d−1}{d−1} ≤ d^a` of norm `p^a`); and the number of such `n ≤ y` with `Ω(n) = k` is at most `(c_0 y/log Z_1) σ^{k−1}`. ∎

**Theorem 7 (the torsion subgroups are `O(√D)`).** Assume (IC) and (IM). For all `d ≥ 2` and `ℓ ≥ 1` there is an explicit constant `C(d, ℓ)` such that every number field `K` of degree `d` satisfies:

- (a) if no subfield `F ≠ K` has `[K : F]` dividing `ℓ` (for example if `gcd(ℓ, d) = 1`), then `|Cl(K)[ℓ]| ≤ C(d, ℓ) √D`;
- (b) if `K` has no subfields other than `Q` and `K` (for example if `d` is prime), then `|Cl(K)[ℓ]| ≤ C(d, ℓ) √D` for every `ℓ`;
- (c) in every case `|Cl(K)[ℓ]| ≤ C(d, ℓ) √D · ∏_{p | D} (1 − 1/p)^{−d}`.

One may take `C(d, ℓ) = N_1 d^d (2d)^d ζ(2)^{d/2} (1 + 2.25 A_{d,ℓ}) + (1 + c_1/2 + Λ_0)^{d−1}`, where `Λ_0 = ℓ d² (d−1)`, `c_1 = log(2 d^d e^{d(d−1)})`, `σ_{d,ℓ} = c_0 (log Λ_0 + 1/2)`, `A_{d,ℓ} = d c_0 Σ_{j<Λ_0} (d σ_{d,ℓ})^j`, and `N_1 = d ∏_{j ≤ d} (2\binom{d}{j} e^j + 1)`.

*Proof.* Let `D_0 = 2 d^d e^{d(d−1)} e^{2Λ_0}`. If `D < D_0`: by Lemma 6.3 (its proof) every class contains the inverse of a primitive ideal of norm at most `M`, so `|Cl[ℓ]| ≤ h ≤ P_K(M) ≤ M (1 + log M)^{d−1} ≤ √D (1 + c_1/2 + Λ_0)^{d−1}`; here the number of ideals of norm `n` is at most the number of factorisations of `n` into `d` ordered factors.

Let `D ≥ D_0`. Take `δ = 1`, `Z = (D/(2 d^d e^{d(d−1)}))^{1/(ℓ d (d−1))}` and `Z_1 = Z^{1/d}`. Then the condition of Theorem 6 holds, `log Z_1 ≥ 2`, and `log M/log Z_1 ≤ Λ_0/2 + c_1/4 ≤ Λ_0`; so Lemma 7.1 with `X = M` holds with `A' ≤ A_{d,ℓ}`.

Call a rational prime `p ≤ Z_1` *supplied* if some prime ideal above it has degree one and is not `ℓ`-bad, and let `k` be the number of supplied primes. Choose one such prime ideal above each supplied prime; the squarefree products of at most `d` of them have norm at most `Z_1^d = Z` and lie in `𝒮_ℓ(Z)`, so `|𝒮_ℓ(Z)| ≥ Σ_{j ≤ d} \binom{k}{j} ≥ ((k+1)/(2d))^d`. Write a primitive ideal as `𝔞 = 𝔰 𝔢 𝔱`, where `𝔰` is supported above the primes `p ≤ Z_1` that are supplied or have no prime ideal of degree one, `𝔢` above the other primes `p ≤ Z_1`, and `𝔱` above the primes greater than `Z_1`. A supplied prime contributes at most `(1 − 1/p)^{−d}` to `Σ_𝔰 1/N𝔰`, and a prime without a prime ideal of degree one at most `(1 − p^{−2})^{−d/2}`. Since the `i`-th prime is at least `i + 1`, the first factors multiply to at most `(k+1)^d`, and so `Σ_𝔰 1/N𝔰 ≤ (k+1)^d ζ(2)^{d/2} ≤ (2d)^d ζ(2)^{d/2} |𝒮_ℓ(Z)|`.

(a) No prime ideal of degree one is `ℓ`-bad, so `𝔢 = (1)`, and Lemma 7.1 gives `P_K(t) ≤ Σ_{N𝔰 ≤ t} (1 + A' t/(N𝔰 log Z_1)) ≤ t (1 + A'/2) Σ_𝔰 1/N𝔰` for `1 ≤ t ≤ M`.

(b) By (a) we may assume `d | ℓ`. Then the `ℓ`-bad prime ideals are the totally ramified ones, and `𝔢` is a product of powers `𝔭^a`, `a < d`, of prime ideals with `𝔭^d = (p)`. Different `𝔢` have different norms, so at most `y` of them have norm at most `y`; and `Σ_𝔢 1/N𝔢 ≤ ∏_{p ≤ Z_1} p/(p−1) ≤ 2.25 log Z_1` by (IM) (by (IM) and the identity `B = γ + Σ_p (log(1 − 1/p) + 1/p)` for the Mertens constant, the product is at most `e^{γ + 1/log² x} log x`, which is below `2.25 log x` for `x ≥ 8`; and it equals `4.375` for `e² ≤ x < 11`). So `P_K(t) ≤ Σ_𝔰 Σ_𝔢 (1 + A' t/(N𝔰 N𝔢 log Z_1)) ≤ t (1 + 2.25 A') Σ_𝔰 1/N𝔰`.

(c) The primes below `𝔢` are ramified in `K`, so `Σ_𝔢 1/N𝔢 ≤ ∏_{p | D} (1 − 1/p)^{−d}`, and `P_K(t) ≤ t (1 + A'/2) Σ_𝔰 1/N𝔰 · ∏_{p | D} (1 − 1/p)^{−d}`.

So in each case `P_K(t) ≤ C_E |𝒮_ℓ(Z)| t` for `1 ≤ t ≤ M`, with `C_E = (2d)^d ζ(2)^{d/2} (1 + 2.25 A_{d,ℓ})`, times the product over `p | D` in case (c). For `r ≥ 1`, Lemma 6.3 and partial summation give `h · Reg ≤ ∫_1^M P_K(t) log^{r−1}(M/t)/((r−1)! t) dt ≤ C_E |𝒮_ℓ(Z)| M`; for `r = 0`, `h ≤ P_K(M) ≤ C_E |𝒮_ℓ(Z)| M`. Theorem 6 with `δ = 1` now gives `|Cl[ℓ]| ≤ N_1 r^r C_E M ≤ N_1 d^d C_E √D`. ∎

### 2.3 Corollary 4′ (CONDITIONAL on Row 37, and on a supply of split primes)

Row 37 (`UniformMordellCount`) states that a smooth proper geometrically integral curve of genus at least `2` over a number field `F` has at most `degreeBound(genus + [F : Q])` rational points.

**Corollary 4′.** Assume Row 37. Let `ℓ ≥ 5`, `γ = ⌊(ℓ−1)/2⌋` and `B = degreeBound(γ + 1)`. Let `K` be imaginary quadratic with `D > 4`, let `Z ≥ 2` with `2B · Z^{ℓ−1} ≤ √D`, and let `M` be the number of primes `p ≤ Z` that split in `K`. Require M > 0. Then

`|Cl(K)[ℓ]| ≤ h · (M + Z)/M²`.

*Proof.* For fixed `y ≥ 1` the points `(x, y, n)` of `𝒫(Z)` are integral points of the affine curve `x² = 4n^ℓ − D y²`. The polynomial on the right is separable, so the curve is smooth, and its smooth projective model has genus `γ ≥ 2`; by Row 37 it has at most B rational points for this y. By Proposition 4(b), `|𝒫(Z)| ≤ B · ⌊2Z^ℓ/√D⌋ ≤ Z`, and Proposition 4(c) gives the claim. ∎

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

The strict primitive gap yields the two-scale inequality and the stated conditional estimates.

### CONDITIONAL inputs

Keep the prime estimates, even ramification exclusion, product in Theorem 7(c) and curve premise.

### UNEXPLORED BRIDGE

Find a uniform bound on the number of collisions beyond the gap.

### NEGATIVE REGISTER

Division fails for an empty split set. The smaller rounding constant 1.2554 fails.

### DO-NOT-REDO

Charge the point bound for each ordinate. Retain the larger converse exponent.

```yaml
completion_record:
  version: 2
  proved: "The strict primitive gap yields the two-scale inequality and the stated conditional estimates."
  open_assumptions: "Keep the prime estimates, even ramification exclusion, product in Theorem 7(c) and curve premise."
  hunches: "Find a uniform bound on the number of collisions beyond the gap."
  refuted: "Division fails for an empty split set. The smaller rounding constant 1.2554 fails."
  do_not_redo: "Charge the point bound for each ordinate. Retain the larger converse exponent."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Find a uniform bound on the number of collisions beyond the gap."
  audit_needed: "Review any stronger conclusions separately."
  next_attack: "Find a uniform bound on the number of collisions beyond the gap."
  deliverables_sha256: {}
```

</details>
