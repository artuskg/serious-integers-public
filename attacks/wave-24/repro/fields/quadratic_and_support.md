# Quadratic torsion, support and collisions

The rational construction associates to each ordinary class killed by an odd integer a point in the unit interval. The estimates keep the size of the exceptional grid explicit. They can be read as inequalities in the extended reals. The numerical upper bound required for the original quadratic fifth-torsion coefficient is open.

**Status.** These are paper implications, with independent mathematical findings in [the review](quadratic_review.md). No finite census, formal verification, priority or peer review is claimed. TV denotes the truncated height inequality with a proper exceptional set. EV denotes the effective inequality with a prescribed integer intercept in positive dimension. Their use assumes the height and contact identifications stated below. An unspecified positive intercept alone does not grant the latter hypothesis.

## 1.1 Conventions

All number fields are subfields of one fixed algebraic closure `Q̄` of `Q`. `S` is a finite set of rational primes, `s = |S|` and `m_S = ∏_{p ∈ S} p`. A number field is *unramified outside `S`* if every prime dividing its discriminant lies in `S`; nothing is asked at the infinite places. For squarefree `m` with set of prime factors `S`, the set counted by the support clause of Row 09 (`UnramifiedOutsideWith`) at `(d, g, m)` is the set of fields of degree `d` unramified outside `S`; its cardinality is written `N_d(S)`. The clause in the five-exponential family reads `N_d(S) ≤ c(d, g) · m^{1/(g+1)}` with `c(d, g) = T_5(2^{7(d+4)^4} (g+1)^6)`, where `T_0(x) = x` and `T_{k+1}(x) = 2^{T_k(x)}`. The torsion clause reads `|Cl(K)[l]| ≤ c((d+1)l, g) · |disc K|^{1/(g+1)}` for every field `K` of degree `d` and every integer `l ≥ 1`.

For a number field `E`, `E_S` is the maximal extension of `E` in `Q̄` that is unramified at all finite primes not above `S`, and `G_{E,S} = Gal(E_S/E)`. For a prime `ℓ`, `h_ℓ(E) = |Cl(E)/ℓ| = |Cl(E)[ℓ]|` (ordinary class group). The set of fields of degree `n` unramified outside `S` is finite (Hermite), and

`t(n, ℓ; S) = max{h_ℓ(E) : [E : Q] = n, E unramified outside S}`. Set this maximum to zero on an empty family. A nonempty marked fibre supplies E itself.

For a finite group `G`, `𝓕_G(S)` is the set of fields `L` that are Galois over `Q`, unramified outside `S`, with `Gal(L/Q) ≅ G`. A *chief series* of `G` is a chain `1 = N_0 < N_1 < … < N_r = G` of normal subgroups of `G` that cannot be refined by a normal subgroup of `G`. Its factors `V_j = N_j/N_{j−1}` are minimal normal subgroups of `G/N_{j−1}`. A chief factor is either *abelian*, and then `V_j ≅ F_{ℓ_j}^{k_j}` for a prime `ℓ_j` and conjugation makes it an irreducible `F_{ℓ_j}[G/N_j]`-module, or *non-abelian*, and then it is a product of isomorphic non-abelian simple groups with trivial centre.

*Orbit degree.* For an abelian chief factor let `V_j^* = Hom(V_j, F_{ℓ_j})`, on which `G/N_j` acts by `(gφ)(v) = φ(g^{-1} v g)`. Let `o_j` be the least size of an orbit of `G` on `V_j^* ∖ {0}`; fix `φ_j` in such an orbit and let `H_j ⊇ N_j` be its stabiliser in `G`, so `[G : H_j] = o_j`. The factor is *central* (`G` acts trivially on `V_j`) if and only if `o_j = 1`: a functional fixed by `G` has a kernel that is a submodule, so by irreducibility `k_j = 1` and the action is trivial. All chief factors are central exactly when `G` is nilpotent.

*Monolithic quotient.* For a non-abelian chief factor let `C_j` be the centraliser of `V_j` in `G/N_{j−1}` and `Γ_j = (G/N_{j−1})/C_j`.

### 1.2 Two lemmas

**Lemma B1 (cyclic extensions with restricted ramification).** For a number field `E` of degree `n`, a prime `ℓ` and a finite set `S` of `s` primes, `|Hom(G_{E,S}, F_ℓ)| ≤ h_ℓ(E) · ℓ^{2n(s+1)}`.

*Proof.* By class field theory `Hom(G_{E,S}, F_ℓ)` is the group of continuous characters of order dividing `ℓ` of the idele class group `J_E/E^×` that are trivial on `U^S = ∏ O_v^×`, the product over the finite places `v` not above `S`. Let `T` be the set of places of `E` that are infinite or above `S`. The quotient of `J_E/(E^× U^S)` by the image of `∏_{v ∈ T} E_v^×` is the quotient of `Cl(E)` by the classes of the primes above `S`. So a character as above that is trivial on every `E_v^×`, `v ∈ T`, is a character of a quotient of `Cl(E)`, and there are at most `h_ℓ(E)` of them. Therefore `|Hom(G_{E,S}, F_ℓ)| ≤ h_ℓ(E) · ∏_{v ∈ T} |E_v^×/(E_v^×)^ℓ|`. For a finite place `v` of residue characteristic different from `ℓ` the factor is `ℓ` or `ℓ²`. For `v | ℓ` it is at most `ℓ^{2 + [E_v : Q_ℓ]}`. For a real place it is `2` if `ℓ = 2` and `1` otherwise, and for a complex place it is `1`. At most `n` places lie above each prime, `Σ_{v | ℓ} [E_v : Q_ℓ] = n`, and there are at most `n` real places. The product is at most `ℓ^{2ns} · ℓ^{n} · ℓ^{n}`. ∎

**Lemma B2 (discriminants).** A number field `E` of degree `n` unramified outside `S` has `|disc E| ≤ n^{n²} · m_S^{n−1}`.

*Proof.* For a prime `𝔓` of `E` above `p` with ramification index `e` and residue degree `f`, the exponent of the different at `𝔓` is at most `e − 1 + e · v_p(e)`. So `v_p(disc E) ≤ Σ_{𝔓 | p} f (e − 1 + e v_p(e)) ≤ n − 1 + n log_p n`, and `v_p(disc E) ≤ n − 1` if `p > n`. Hence `|disc E| ≤ m_S^{n−1} · ∏_{p ≤ n} n^n ≤ m_S^{n−1} n^{n²}`. ∎

### 1.3 Theorem B: one factor of the count for every chief factor

**Theorem B.** Let `G` be a finite group with a chief series as in Section 1.1, and let `S` be a finite set of `s` primes. Then

`|𝓕_G(S)| ≤ ∏_{j abelian} a_j · ℓ_j^{2 o_j (s+1)} · t(o_j, ℓ_j; S) × ∏_{j non-abelian} |𝓕_{Γ_j}(S)|`,

where `a_j = |Aut(G/N_j)| · |H^2(H_j/N_j, F_{ℓ_j})|` depends only on `G`. Each `Γ_j` has a unique minimal normal subgroup, which is isomorphic to `V_j` and non-abelian.

*Proof.* Put `𝓕_j = 𝓕_{G/N_j}(S)`, so `𝓕_r = {Q}` and `𝓕_0 = 𝓕_G(S)`. It suffices to bound `|𝓕_{j−1}|` by `|𝓕_j|` times the `j`-th factor. For every `L ∈ 𝓕_{j−1}` fix an isomorphism `ι_L : Gal(L/Q) → G/N_{j−1}`, let `F(L)` be the fixed field of `ι_L^{-1}(V_j)`, and let `ψ_L : Gal(F(L)/Q) → G/N_j` be the isomorphism induced by `ι_L`. Then `F(L) ∈ 𝓕_j`.

*Abelian factor.* Write `ℓ = ℓ_j`, `V = V_j`. Fix `F ∈ 𝓕_j` and one of the `|Aut(G/N_j)|` isomorphisms `ψ : Gal(F/Q) → G/N_j`, and consider the `L` with `(F(L), ψ_L) = (F, ψ)`. Let `F'` be the maximal abelian extension of `F` of exponent `ℓ` unramified outside `S`. It is Galois over `Q`, and `A = Gal(F'/F)` is a finite `F_ℓ[Gal(F/Q)]`-module under conjugation, with `Hom(A, F_ℓ) = Hom(G_{F,S}, F_ℓ)`. Every `L` in question lies in `F'`, and `U_L = Gal(F'/L)` is a submodule of `A` with `A/U_L = Gal(L/F) ≅ V` as modules, when `Gal(F/Q)` acts on `V` through `ψ`: the isomorphism `ι_L` carries the conjugation action of `Gal(L/Q)` on `Gal(L/F)` to that of `G/N_{j−1}` on `V`. Since `L` is determined by `U_L`, and `U_L` is the kernel of a surjective module homomorphism `A → V`, the number of these `L` is at most `|Hom_{Gal(F/Q)}(A, V)|`.

Let `φ = φ_j` and `H = ψ^{-1}(H_j/N_j) ⊆ Gal(F/Q)`, the stabiliser of `φ`, and `E = F^H`, a field of degree `o_j` unramified outside `S`. The map `f ↦ φ ∘ f` from `Hom_{Gal(F/Q)}(A, V)` to `Hom(A, F_ℓ)` is injective: if `φ ∘ f = 0`, then `f(A)` is a submodule of `V` inside the kernel of `φ ≠ 0`, hence `f(A) = 0` because `V` is irreducible. Its image lies in the `H`-invariants: `(φ ∘ f)(h a) = φ(h f(a)) = (h^{-1} φ)(f(a)) = φ(f(a))` for `h ∈ H`. Because `F/E` is unramified outside `S`, `F_S = E_S` and `G_{F,S}` is normal in `G_{E,S}` with quotient `H`. Inflation and restriction give the exact sequence

`Hom(G_{E,S}, F_ℓ) → Hom(G_{F,S}, F_ℓ)^H → H^2(H, F_ℓ)`,

so `|Hom(A, F_ℓ)^H| ≤ |H^2(H, F_ℓ)| · |Hom(G_{E,S}, F_ℓ)| ≤ |H^2(H, F_ℓ)| · ℓ^{2 o_j (s+1)} · h_ℓ(E)` by Lemma B1. Summing over `F` and `ψ` gives `|𝓕_{j−1}| ≤ |𝓕_j| · a_j · ℓ^{2 o_j (s+1)} · t(o_j, ℓ; S)`.

*Non-abelian factor.* Write `Ḡ = G/N_{j−1}`, `N = V_j`, `C = C_j`. Since `N` has trivial centre, `N ∩ C = 1`. For `L ∈ 𝓕_{j−1}` let `L'` be the fixed field of `ι_L^{-1}(C)`; it lies in `𝓕_{Γ_j}(S)`. The compositum `F(L) · L'` is the fixed field of `ι_L^{-1}(N ∩ C)`, that is `L`. So `L ↦ (F(L), L')` is injective and `|𝓕_{j−1}| ≤ |𝓕_j| · |𝓕_{Γ_j}(S)|`.

*The group `Γ_j`.* The image `N̄` of `N` in `Γ = Ḡ/C` is isomorphic to `N`. A normal subgroup of `Γ` inside `N̄` is `M/C` with `C ≤ M ≤ NC` and `M` normal in `Ḡ`; then `M = C (M ∩ N)` and `M ∩ N` is `1` or `N` by minimality, so `N̄` is a minimal normal subgroup. If `xC` centralises `N̄` then `[x, N] ⊆ C ∩ N = 1`, so `x ∈ C`; thus `N̄` has trivial centraliser in `Γ`. A second minimal normal subgroup would meet `N̄` trivially, hence centralise it. ∎

**Lemma B5.** For real `Λ ≥ 2`, `η > 0` and every finite set `S` of `s` primes, `Λ^s ≤ Λ^{Λ^{1/η}} · m_S^η`.

*Proof.* A prime `p ≥ Λ^{1/η}` has `Λ ≤ p^η`, and fewer than `Λ^{1/η}` primes are smaller. ∎

## 1.5 Support with free constants

Consider the following three statements.

- **(Sup)** For all `d ≥ 1` and `ε > 0` there is `C` with `N_d(S) ≤ C · m_S^ε` for every finite set `S` of primes.
- **(T)** For all `n ≥ 1`, all primes `ℓ` and all `ε > 0` there is `C` with `h_ℓ(E) ≤ C · |disc E|^ε` for every number field `E` of degree `n`.
- **(A)** For all `n, B ≥ 1` and `ε > 0` there is `C` such that for every finite set `S` of primes there are at most `C · m_S^ε` isomorphism classes of irreducible continuous representations `ρ : Gal(Q̄/Q) → GL_n(C)` that are unramified outside `S`, have an image of order at most `B`, and whose image has no abelian normal subgroup other than `1`.

**Theorem D.** (Sup) holds if and only if (T) and (A) hold. The same proof shows: (Sup) restricted to the fields with solvable normal closure is equivalent to (T) restricted to the fields with solvable normal closure.

*Proof.* Assume (T) and (A), and let `d` and `ε` be given. A field `K` of degree `d` unramified outside `S` has a normal closure `L` unramified outside `S`, with a group `G` of order at most `d!`, and `K` is one of at most `2^{d!}` subfields of `L`. So `N_d(S) ≤ 2^{d!} Σ_G |𝓕_G(S)|` over the finitely many groups of order at most `d!`, and it suffices to bound each `|𝓕_G(S)|` by `C m_S^ε`. Theorem B writes it as a product of at most `log_2 |G|` factors. An abelian factor is at most `a_j ℓ_j^{2 o_j} · (ℓ_j^{2 o_j})^s · t(o_j, ℓ_j; S)`; the last term is `O(m_S^{ε'})` by (T) and Lemma B2, the middle term by Lemma B5. For a non-abelian factor, `Γ_j` has a faithful irreducible complex representation `ρ_0`: the regular representation is faithful, so some irreducible representation does not contain the unique minimal normal subgroup `N̄` in its kernel, and a normal subgroup that does not contain `N̄` is trivial. For `L' ∈ 𝓕_{Γ_j}(S)` compose `ρ_0` with an isomorphism `Gal(L'/Q) ≅ Γ_j`. This gives an irreducible representation whose kernel field is `L'`, so different `L'` give non-isomorphic representations. Its image `Γ_j` has no non-trivial abelian normal subgroup, because such a subgroup would contain `N̄`. So `|𝓕_{Γ_j}(S)|` is at most the count in (A) for `(n, B) = (dim ρ_0, |Γ_j|)`.

Conversely assume (Sup). For (T): let `E` have degree `n` and let `S` be the set of primes dividing `disc E`. The `(h_ℓ(E) − 1)/(ℓ − 1)` subgroups of index `ℓ` of `Cl(E)` give as many different unramified cyclic extensions of `E` of degree `ℓ`; they are fields of degree `nℓ` unramified outside `S`. So `h_ℓ(E) ≤ 1 + (ℓ − 1) N_{nℓ}(S) ≤ C' |disc E|^ε`. For (A): the kernel field of a representation as in (A) is Galois over `Q` of degree at most `B` and unramified outside `S`; there are at most `Σ_{d ≤ B} N_d(S)` such fields, and a group of order at most `B` has at most `B` irreducible representations.

For the last sentence of the theorem: if `G` is solvable, Theorem B has no non-abelian factor, and every field `E` that occurs in it lies in a field with group `G/N_j`; in the converse direction the extensions of `E` used have a solvable normal closure when `E` has one. ∎

## 1.7 Split-prime collisions

Throughout this subsection, `K` is an imaginary quadratic field of discriminant `−D` with `D > 4`, `Cl` its class group, `h = |Cl|`, `ℓ` an odd prime and `h_ℓ = |Cl[ℓ]|`. Use `Z ≥ 2`; `𝒜` contains exactly one prime ideal above each of the `M` primes `p ≤ Z` that split in `K`; `Coll_1` (`Coll_2`) is the set of ordered pairs `(𝔭, 𝔮) ∈ 𝒜²`, `𝔭 ≠ 𝔮`, with `[𝔭]^ℓ = [𝔮]^ℓ` (with `[𝔭]^ℓ [𝔮]^ℓ = 1`); `𝒫(Z)` is the set of `(x, y, n) ∈ Z³` with `x ≠ 0`, `y ≥ 1`, `x² + D y² = 4n^ℓ` and `n = pq` for split primes `p < q ≤ Z`. A point is *primitive* if `γ = (x + y√−D)/2` is not divisible in `O_K` by a rational prime; `𝒫'(Z)` is the set of primitive points. Further, `Coll_0` is the set of `𝔭 ∈ 𝒜` with `[𝔭]^{2ℓ} = 1`, and

`W_ℓ(Z) = {c ∈ Cl[ℓ] : c ≠ 1, the reduced ideal of c has norm pq for split primes p < q ≤ Z}`.

**Proposition F.** (a) (collisions are primitive points) `|Coll_1| + |Coll_2| = |𝒫'(Z)|` for every `Z`.

(b) (below `√D/2` they are torsion classes of small minimum) If `4Z⁴ < D`, then `|Coll_1| + |Coll_2| = |W_ℓ(Z)|`. The class of a point has the reduced ideal of norm `pq`, so the minimum of its quadratic form is `pq`.

(c) (second moment) For a character `ψ` of `Cl` put `T(ψ) = Σ ψ(𝔭)` over the `2M` prime ideals of `K` above the split primes `p ≤ Z`. Then `T(ψ)` is real and

`2M + 2|Coll_0| + 2|Coll_1| + 2|Coll_2| = (h_ℓ/h) · Σ_ψ T(ψ)²`,

where the sum runs over the `h/h_ℓ` characters that are trivial on `Cl[ℓ]`. The trivial character contributes `4M²`. In particular for M>0, `h_ℓ ≤ h · (M + |Coll_0| + |Coll_1| + |Coll_2|)/(2M²)`, with equality if and only if `T(ψ) = 0` for every non-trivial `ψ` that is trivial on `Cl[ℓ]`.

*Proof.* (a) Attach to an unordered collision `{𝔭, 𝔮}` of the first kind the ideal `(𝔭𝔮̄)^ℓ = (γ)` and the two points `(±x, y, pq)`, and to one of the second kind the ideal `(𝔭𝔮)^ℓ`. These ideals are primitive, because they contain no pair of conjugate primes, so the points are primitive. Conversely, for a primitive point the ideal `(γ)` is primitive of norm `(pq)^ℓ`, so it is `𝔭_1^ℓ 𝔮_1^ℓ` with one prime `𝔭_1` above `p` and one prime `𝔮_1` above `q`, and `[𝔭_1 𝔮_1]^ℓ = 1`; this is a collision of the pair of `𝒜` above `p, q`, of the first kind if exactly one of `𝔭_1, 𝔮_1` lies in `𝒜`, and of the second kind otherwise. The two constructions are inverse to each other; an unordered collision is two ordered ones and gives two points.

(b) The four ideals of norm `pq` above `p < q ≤ Z` are primitive with `4(pq)² ≤ 4Z⁴ < D`, hence reduced (choose the reduced form with middle coefficient of absolute value at most pq, resolving ties by the positive sign), hence in four different classes, none of them trivial. The pair above `p, q` collides in the first sense exactly when `[𝔭𝔮̄] ∈ Cl[ℓ]`, and in the second sense exactly when `[𝔭𝔮] ∈ Cl[ℓ]`. So `c ↦` (the pair of primes below the reduced ideal of `c`, and the kind) maps `W_ℓ(Z)` onto the unordered collisions, and the fibres are the pairs `{c, c^{-1}}`, which have two elements because `ℓ` is odd.

(c) `T(ψ)` is real because the set of primes is closed under conjugation and `ψ(𝔭̄) = ψ(𝔭)^{-1}`. The characters trivial on `Cl[ℓ]` are the characters `χ ∘ λ` for `χ` a character of `Cl^ℓ` and `λ(c) = c^ℓ`. By orthogonality on the group `Cl^ℓ`, of order `h/h_ℓ`, the right side equals the number of ordered pairs `(𝔭, 𝔮)` of the `2M` primes with `[𝔭]^ℓ = [𝔮]^ℓ`. These are the `2M` diagonal pairs; the pairs `(𝔭, 𝔭̄)`, which collide exactly when `[𝔭]^{2ℓ} = 1`, two ordered pairs for each element of `Coll_0`; and the pairs above two different rational primes. Among the latter, `(𝔭, 𝔮)` and `(𝔭̄, 𝔮̄)` with `𝔭, 𝔮 ∈ 𝒜` collide exactly when `(𝔭, 𝔮) ∈ Coll_1`, and `(𝔭, 𝔮̄)` and `(𝔭̄, 𝔮)` exactly when `(𝔭, 𝔮) ∈ Coll_2`. ∎

## 1.9 The rational constant and imaginary quadratic fields

*Eligible rationals (definition).* Let `m ≥ 1` be an integer. A rational number `z ∈ (0, 1)`, written `z = A/H` in lowest terms with `B = H − A`, is *eligible for `m`* if

`H ≤ 2^24 · m³` and `R³ ≤ 2^48 · A B H`,

where `R` is the product of the primes that divide `A B H` and do not divide `6m`.

*The constants `b_j` (definition).* For `j ≥ 1` let `t = j + 1`. The geometric construction uses a smooth projective threefold `X` from `(P¹)³` by blowing up the three points `(a, a, a)`, `a ∈ {0, 1, ∞}`, and then the strict transform of the small diagonal. With `D` the reduced inverse image of the nine coordinate divisors, `K_X + D = J + F`, where `J` is the pull-back of `O(1,1,1)` and `F` is the exceptional divisor over the diagonal. Then `b_j ∈ {1, 2, …} ∪ {∞}` is the largest size of a finite set `T ⊂ Q ∩ (0, 1)` such that every `3t`-tuple from `T` without a block of three equal entries violates one explicit inequality between heights on `X^t`: the degree-one truncated inequality for `K + D`, with the tolerance `1/(18jt)` and the constant `−64t`. Only the following is used here.

*Bin lemma (absolute bins).* Let `m, j ≥ 1` and `K = ⌊m^{1/j}⌋`. Each of the `K` intervals `[i/K, (i+1)/K)` contains at most `b_j` rationals that are eligible for `m`; so at most `b_j ⌊m^{1/j}⌋` rationals are eligible for `m`. This needs no hypothesis if the value `b_j = ∞` is allowed. Under the degree-one inequality of either grant named in the claim (EV or TV), `b_j < ∞` for every `j`.

In this definition the t blocks occupy successive disjoint triples. Repetitions within or across blocks are allowed, except for an all-equal block. Inequality (6) and the two lists are written explicitly in §1.12. For the absolute-bin estimate, the maximum in W at infinity is at most 1/K. The maximum in P is at least the geometric mean of the six cross terms. This adds log K plus one third of the sum of log(zᵢ(1−zᵢ)) in each block, and the other local differences are nonnegative. The cube condition pays each of these logarithmic losses in the contact estimate, with additional cost at most 16 log 2 per entry and log(6m) once. The remaining comparison is exactly the one in Y0(a). For finiteness under the respective height hypotheses use §1.11 at degree one.

Now let `k` be an imaginary quadratic field of discriminant `−q`, with class group `Cl`.

**Lemma V1 (a torsion class gives an eligible rational).** Let `q > 4`, let `ℓ ≥ 3` be odd, and let `I` be a primitive integral ideal of `k` of norm `a` with `3a² ≤ q`, not principal, with `I^ℓ` principal. Then `I^ℓ = (γ)` with `γ = (x + y√−q)/2`, where `x, y` are integers, `x ≠ 0`, `y ≠ 0` and `x² + q y² = 4a^ℓ`. The rational number

`z(I) = x²/(4a^ℓ)`, with `1 − z(I) = q y²/(4a^ℓ)`,

lies in `(0, 1)`. Write `z(I) = A/H` in lowest terms, `B = H − A`, and let `R` be the product of the primes of `A B H` that do not divide `6q`. Then

`H ≤ 4a^ℓ ≤ 4 (q/3)^{ℓ/2}` and `R ≤ (4a/√q) · √(AB) = (4a/√q) · H · √(z(1−z))`.

In particular `R³ ≤ 7 · A B H`, and `z(I)` is eligible for `m = q^u` with `u = ⌈ℓ/6⌉`. For `ℓ = 3` and `ℓ = 5` it is eligible for `m = q`.

*Proof.* The units of `k` are `±1`, so `γ` is determined up to sign and has the stated shape. If `x = 0` or `y = 0`, then `(γ)` is invariant under conjugation, so `I^ℓ = Ī^ℓ` and `I = Ī` by unique factorisation of ideals; then `I² = I Ī = (a)`, the class of `I` has an order dividing `2` and `ℓ`, and `I` is principal. Hence `x, y ≠ 0` and `0 < z < 1`.

*Factorisation.* Because `I` is primitive, no inert prime divides `a`; for a split prime `p | a` exactly one of the two primes above `p` divides `I`; and for a ramified prime `p | a` the prime `𝔭` above it divides `I` exactly once. Let `r` be the product of the ramified primes dividing `a`, so `a = r a_s` with `a_s` prime to `q`. Since `𝔭^ℓ = p^{(ℓ−1)/2} 𝔭` for a ramified prime, `γ = r^{(ℓ−1)/2} γ_1` with `γ_1` integral, so `r^{(ℓ−1)/2}` divides `x` and `y`. A split prime `p | a` does not divide `x`: `γ` lies in a prime `𝔭` above `p` and not in `𝔭̄`, so `γ̄ ∉ 𝔭` and `x = γ + γ̄ ∉ 𝔭`.

*The denominator.* `H = 4a^ℓ/g` with `g = gcd(x², 4a^ℓ)`, so `H ≤ 4a^ℓ`. By the last sentence `g` is prime to `a_s`, so `g` divides `4 r^ℓ` and `H ≥ a_s^ℓ`.

*The radical.* Let `p ∤ 6q` divide `A B H`. Then `p` divides `x²`, `q y²` or `4a^ℓ`, hence `x`, `y` or `a_s`. So `R ≤ x' y' a_s`, where `x'` and `y'` are the largest divisors of `|x|` and `|y|` prime to `q`; and `x' ≤ |x|/r^{(ℓ−1)/2}`, `y' ≤ |y|/r^{(ℓ−1)/2}` because `r | q`. Therefore

`R/H ≤ |xy| a_s/(r^{ℓ−1} a_s^ℓ) = |xy|/a^{ℓ−1} = (4a/√q) · √(z(1−z))`,

the last step because `x² · q y² = (4a^ℓ)² z(1−z)`. With `3a² ≤ q` and `z(1−z) ≤ 1/4` this gives `R³ ≤ (4/√3)³ H³ (z(1−z))^{3/2} ≤ 7 · H³ z(1−z) = 7 · A B H`. Finally `H ≤ 4 (q/3)^{ℓ/2} ≤ 2^24 q^{3u}` because `3u ≥ ℓ/2`. ∎

The bound for `R/H` does not depend on `ℓ`: the `ℓ`-th power of a primitive ideal of norm at most `√q` gives a triple `x² + q y² = 4a^ℓ` whose radical outside `q` is at most four times its height, for every `ℓ`.

**Lemma V2 (the rational determines the class up to inversion).** Let `I` and `I'` be as in Lemma V1, for the same `ℓ`. If `z(I) = z(I')`, then `[I'] = [I]` or `[I'] = [I]^{-1}`.

*Proof.* Let `γ, γ'` be the generators and `a, a'` the norms. Then `x'²/x² = y'²/y² = (a'/a)^ℓ`, so `γ' = λγ` or `γ' = λγ̄` with `λ ∈ Q^×`. In the second case replace `I` by `Ī`. Then `(λ) = J^ℓ` for the fractional ideal `J = I' I^{-1}`. For a rational prime `p` and a prime `𝔭` of `k` above it, with ramification index `e ∈ {1, 2}`, `e · v_p(λ) = ℓ · v_𝔭(J)`; as `ℓ` is odd, `ℓ` divides `v_p(λ)`. So `λ = ±μ^ℓ = (±μ)^ℓ` with `μ ∈ Q^×`, and `J^ℓ = (μ)^ℓ` gives `J = (μ)`. Hence `I' = μI`. ∎

**Theorem V (relative to the bin lemma).** Let `k` be an imaginary quadratic field of discriminant `−q`, let `ℓ ≥ 3` be odd, `u = ⌈ℓ/6⌉` and `j ≥ 1`. Then

`|Cl(k)[ℓ]| ≤ 1 + 2 b_j ⌊q^{u/j}⌋`.

For `ℓ = 3` and `ℓ = 5` this reads `|Cl(k)[ℓ]| ≤ 1 + 2 b_j ⌊q^{1/j}⌋`. The constants `b_j ∈ [1, ∞]` are those of the rational construction; they depend neither on `k` nor on `ℓ`, and they are finite under either of its grants.

*Proof.* For `q ≤ 4` the class group is trivial. Let `q > 4`. Every class `c ≠ 1` of `Cl[ℓ]` contains exactly one reduced ideal `I_c`; it is primitive, not principal, and its norm `a` satisfies `3a² ≤ q`. By Lemma V1 the number `z(I_c)` is eligible for `q^u`, and by Lemma V2 the map `c ↦ z(I_c)` has fibres of at most two elements. So there are at least `(|Cl[ℓ]| − 1)/2` different rationals that are eligible for `q^u`, and by the bin lemma there are at most `b_j ⌊q^{u/j}⌋`. ∎

**Corollary V4 (complex dihedral fields).** Let `ℓ` be an odd prime, `u = ⌈ℓ/6⌉`, `j ≥ 1`, and let `S` be a set of `s` primes. The number of fields of degree `ℓ` that are unramified outside `S`, have a Galois closure with group `D_ℓ` and are not totally real is at most

`ℓ · 2^s · ℓ^{4(s+1)} · (1 + 2 b_j ⌊(4 m_S)^{u/j}⌋)`.

*Proof.* For such a field complex conjugation is a reflection of `D_ℓ`, so the quadratic subfield `F` of the closure `L` is imaginary. `F` is unramified outside `S`, so it is one of at most `2^s` fields, and its discriminant is at most `4 m_S` in absolute value. By the abelian step in the proof of Theorem B (with `G/N_1 = C_2`, `H = 1`, `E = F`, `o = 2`) at most `ℓ^{4(s+1)} · h_ℓ(F)` fields `L` lie over `F`, and each `L` contains `ℓ` fields of degree `ℓ`. Theorem V bounds `h_ℓ(F)`. ∎

By Lemma B5 the bound of Corollary V4 is `O(m_S^η)` for every `η > 0` when the `b_j` are finite: under either grant the complex `D_ℓ`-fields satisfy the support clause in the form with `ε`.

## 1.10 The quintic comparison over the real quadratic base

Notation. `F = Q(√5)`, with ring of integers `O_F`, a principal ideal domain, and real embeddings `σ_1, σ_2`. `N` is the absolute norm of elements and ideals of `F`. A number `z ∈ F` is *totally in `(0, 1)`* if `0 < σ_i(z) < 1` for `i = 1, 2`. For such `z` write `(z) = 𝔄/ℌ` with coprime integral ideals; then `(1 − z) = 𝔅/ℌ` with `𝔅` integral and prime to `ℌ`. Heights are absolute logarithmic heights; for `z` totally in `(0, 1)`, `h(z) = (1/2) log N(ℌ)`.

*`F`-eligible numbers.* Let `m ≥ 1` be an integer and `R` the product of the prime ideals of `F` that divide `𝔄𝔅ℌ` and do not divide `6m`. The number `z` is *`F`-eligible for `m`* if

`N(ℌ) ≤ 2^48 · m^6` and `N(R)³ ≤ 2^96 · N(𝔄𝔅ℌ)`.

These are the two inequalities for the normalised quantities `N(·)^{1/2}`; a rational number that is eligible for `m` is `F`-eligible for `m`.

*The constants `b_j^F`.* Use two lists of forms of degree `(1, 1, 1)` on `(P¹)³`, with coordinates `[U_i : V_i]`: the list `W` of the six forms `(U_i V_k − U_k V_i) U_l` and `(U_i V_k − U_k V_i) V_l` (one pair `i < k` and the third index `l`), and the list `P`, which is `W` together with the six forms `U_i (V_k − U_k) V_l` (`i, k, l` distinct). For three numbers that are not all equal put `λ(z_1, z_2, z_3) = h(z_1) + h(z_2) + h(z_3) + h(P) − h(W)`, where `h(P)` and `h(W)` are the heights of the points whose coordinates are the values of the forms at `U_i = z_i`, `V_i = 1`. By the construction, `λ` is a Weil height for `K_X + D` on the threefold `X` of Section 1.9, away from the centres of the blow-ups. For `j ≥ 1` put `t = j + 1`, `ε = 1/(18jt)` and `C = −64t`, as in the construction. Let `b_j^F ∈ {1, 2, …} ∪ {∞}` be the largest size of a finite set `T` of numbers of `F`, totally in `(0, 1)`, such that every tuple in `T^{3t}`, read as `t` blocks of three and without a block of three equal entries, satisfies

`Σ_blocks λ > contact + ε Σ_i h(z_i) + C`, where `contact = (1/2) log N(rad ∏_i 𝔄_i 𝔅_i ℌ_i)`.

For rational tuples the left side and the heights are those of the construction, and the contact is at most the contact of the construction (it differs only at the prime `5`). So `b_j^F ≥ b_j`.

**Lemma W0 (the bin lemma over `F`).** Let `m, j ≥ 1` and `K = ⌊m^{1/j}⌋`. For each of the `K²` pairs `(i_1, i_2)` at most `b_j^F` numbers that are `F`-eligible for `m` have `σ_1(z) ∈ [i_1/K, (i_1+1)/K)` and `σ_2(z) ∈ [i_2/K, (i_2+1)/K)`. So at most `b_j^F ⌊m^{1/j}⌋²` numbers are `F`-eligible for `m`. Under the grant TV, `b_j^F < ∞` for every `j`.

*Proof.* The first part is the proof of the lemma, place by place. Let three `F`-eligible numbers, not all equal, lie in one box. At a finite place the local maximum for `P` is at least the one for `W`, because `W ⊂ P`. At the real place `σ` the values of `W` are `(z_i − z_k) z_l` and `z_i − z_k`, of absolute value less than `1/K` and not all zero, and the six values `z_i (1 − z_k)` of the other forms of `P` have the geometric mean `(∏_i σ(z_i)(1 − σ(z_i)))^{1/3}`. Each real place has the weight `1/2`, so

`h(P) − h(W) ≥ log K + (1/6) Σ_i log N(z_i (1 − z_i))`.

The second inequality of eligibility reads `(1/2) log N(ℌ_i) − (1/2) log N(R_i) ≥ −16 log 2 − (1/6) log N(z_i (1 − z_i))`. Hence `λ − (1/2) Σ_i log N(R_i) ≥ log K − 48 log 2` for the block. For a tuple of `t` such blocks the contact is at most `(1/2) log N(rad(6m)) + (1/2) Σ_i log N(R_i) ≤ log(6m) + (1/2) Σ_i log N(R_i)`, and `h(z_i) ≤ 24 log 2 + 3 log m` by the window. So

`Σ_blocks λ − contact − ε Σ_i h(z_i) ≥ t log K − 48t log 2 − log(6m) − 3tε (24 log 2 + 3 log m) ≥ (t/j − 1 − 9tε) log m − (49 + 72ε) t log 2 − log 6`,

using `K ≥ m^{1/j}/2`. As `t/j − 1 − 9tε = 1/(2j) > 0` and `72ε ≤ 2`, this is more than `−64t`. So the `F`-eligible numbers of one box form a set `T` as in the definition of `b_j^F`.

Finiteness under TV. Apply TV with the base field `Q`, the variety `X^t`, its boundary, the big line and the counting model of the construction, the degree cap `r = 2` and the tolerance `ε/2`. For a tuple whose field of definition is `F`, the discriminant term is `(1/2) log 5`, and the counting function is the sum of `(1/2) log N(𝔭)` over the primes of `F` at which some coordinate reduces to `0`, `1` or `∞`; this is the contact. For a rational tuple the discriminant term is `0`, and the counting function is the sum of `log p` over the rational primes with that property; this is the contact, plus `(1/2) log 5` if `5` is one of them. In both cases the two terms together are at most `(1/2) log 5 + contact`. So there are a proper closed subset `Z` of `X^t` and a constant `C'` such that every tuple of numbers of `F` outside `Z` has `Σ λ ≤ (1/2) log 5 + contact + (ε/2) Σ h(z_i) + C'`. If such a tuple also satisfies the displayed inequality in the definition of `b_j^F`, then `(ε/2) Σ h(z_i) < C' + (1/2) log 5 − C`, and there are only finitely many tuples of numbers of `F` of bounded height. So the whole grid `T^{3t}` lies in a proper closed subset of `(P¹)^{3t}`: the image of `Z`, finitely many points, and the block diagonals, which contain the tuples that the definition leaves out. The interpolation step of the construction then applies over `F` word for word: a non-zero polynomial of degree at most `δ` in each variable does not vanish on a grid `T^{3t}` with `|T| > δ`. ∎

What is taken from the geometric hypotheses in this proof: the description of the log canonical bundle of `X` (the identity displayed in Section 1.9, where the letter `F` is the exceptional divisor and not the field); that `λ` and the sum of the heights of the coordinates are Weil heights for the log canonical bundle and for a big line on `X^t` in the sense of the grant; that the contact is the counting function of the grant for the model of the construction; and the hypotheses of the grant for `X^t`. None of these depends on the field of the points. New here: the points are taken in `F`, the cap is `2`, and the places of `F` replace those of `Q`.

**Lemma W1 (a torsion class of a CM extension of `F` gives a number of `F` with a small radical).** Let `K'` be a totally imaginary quadratic extension of `F` with relative discriminant `𝔇`, and let `γ ↦ γ̄` be its automorphism over `F`. Let `ℓ ≥ 3` be odd and let `I` be an integral ideal of `K'` that is not principal, is not divisible by `𝔭 O_{K'}` for any prime `𝔭` of `F`, and has `I^ℓ = (γ)`. Put

`z = (γ + γ̄)²/(4γγ̄)`, so that `1 − z = −(γ − γ̄)²/(4γγ̄)`.

Then (a) `z` lies in `F` and is totally in `(0, 1)`; (b) its denominator `ℌ` divides `4 N_{K'/F}(I)^ℓ`, so `N(ℌ) ≤ 16 N(I)^ℓ`, where `N(I)` is the absolute norm; (c) if `R'` is the product of the primes of `F` that divide `𝔄𝔅ℌ` and do not divide `2𝔇`, then

`N(R') ≤ 16 · (N(I)/√N(𝔇)) · N(ℌ) · √(N(z(1 − z)))`.

*Proof.* (a) `γγ̄` is a totally positive element of `F`, and for an embedding `τ` of `K'` into `C`, `τ(z) = (Re τγ)²/|τγ|² ∈ [0, 1]`. If `γ + γ̄ = 0` or `γ = γ̄`, then `(γ) = (γ̄)`, so `I = Ī`. An ideal with `I = Ī` that is not divisible by any `𝔭 O_{K'}` is a product of distinct ramified primes, so `I² = 𝔯 O_{K'}` for an ideal `𝔯` of `F`, which is principal; then the class of `I` has an order dividing `2` and `ℓ`, and `I` is principal. So `z ≠ 0, 1`.

(b) Let `𝔞 = N_{K'/F}(I)`, so `(γγ̄) = 𝔞^ℓ`. Write `𝔞 = 𝔯 𝔞_s`, where `𝔯` is the product of the primes of `F` that ramify in `K'` and divide `𝔞`; each occurs once, and the primes of `𝔞_s` split in `K'`. Let `𝔯 = (ρ)`. As in Lemma V1, `γ = ρ^{(ℓ−1)/2} γ_1` with `γ_1` integral, and a prime of `𝔞_s` does not divide `X = γ + γ̄`. So `gcd((X²), 4𝔞^ℓ)` divides `4𝔯^ℓ`, and `ℌ = 4𝔞^ℓ/gcd((X²), 4𝔞^ℓ)` divides `4𝔞^ℓ` and is divisible by `𝔞_s^ℓ`.

(c) The discriminant of the `O_F`-lattice `O_F + O_F γ` in `O_{K'}` is `(γ − γ̄)²`, so `((γ − γ̄)²) = 𝔇 𝔣²` with an integral ideal `𝔣` of `F`, and `𝔣 = 𝔯^{(ℓ−1)/2} 𝔣_1` with `𝔣_1` integral. Also `X = ρ^{(ℓ−1)/2} X_1`. A prime of `F` that divides `𝔄𝔅ℌ` and not `2𝔇` divides `X²`, `(γ − γ̄)²` or `4𝔞^ℓ`, hence `X_1`, `𝔣_1` or `𝔞_s`. So `N(R') ≤ |N(X)| N(𝔣) N(𝔞_s)/N(𝔯)^{ℓ−1}`, and with `N(ℌ) ≥ N(𝔞_s)^ℓ`

`N(R')/N(ℌ) ≤ |N(X)| N(𝔣)/N(𝔞)^{ℓ−1}`.

Finally `N(X)² N(𝔣)² N(𝔇) = N(X²) N((γ − γ̄)²) = N(4γγ̄)² N(z(1 − z)) = 256 N(𝔞)^{2ℓ} N(z(1 − z))`, and `N(𝔞) = N(I)`. ∎

**Lemma W2 (the number determines the class up to inversion).** Let `(I, γ)` and `(I', γ')` be as in Lemma W1, for the same `K'` and `ℓ`. If they give the same `z`, then `[I'] = [I]` or `[I'] = [I]^{-1}`.

*Proof.* The quotients `(γ' + γ̄')/(γ + γ̄)` and `(γ' − γ̄')/(γ − γ̄)` lie in `F`, and their squares are both equal to `γ'γ̄'/(γγ̄)`. So `γ' + γ̄' = λ(γ + γ̄)` and `γ' − γ̄' = ±λ(γ − γ̄)` with `λ ∈ F^×`, that is `γ' = λγ` or `γ' = λγ̄`. In the second case replace `I` by `Ī`, whose class is `[I]^{-1}` because `I Ī = N_{K'/F}(I) O_{K'}` is principal. Then `(λ) = J^ℓ` with `J = I' I^{-1}`, and as in Lemma V2 `ℓ` divides the valuation of `λ` at every prime of `F`. So `(λ) = (μ)^ℓ` with `μ ∈ F^×`, `J = μ O_{K'}` and `I' = μ I`. ∎

**Lemma W3 (reflection; Leopoldt's theorem in the case needed, with a proof).** Let `d > 1` be a fundamental discriminant, `d ≠ 5`, and `K'_d = F(√(−d(5+√5)/2))`. Then `K'_d` is a cyclic quartic CM field, and `|Cl(Q(√d))[5]| ≤ |Cl(K'_d)[5]|`.

*Proof.* Let `k = Q(√d)`, `L = k(ζ_5)` and `G = Gal(L/Q) = ⟨ρ⟩ × ⟨τ⟩`, where `ρ` fixes `ζ_5` and moves `√d`, and `τ` fixes `√d` with `τ(ζ_5) = ζ_5²`. Let `χ` be the character of `G` with kernel `⟨τ⟩` and `ω : G → F_5^×` the character of the action on `ζ_5`; the order of `G` is `8`, prime to `5`. Let `M` be the largest unramified abelian extension of `k` of exponent `5`, of degree `5^r` with `r` the 5-rank of `Cl(k)`. Then `ML/L` is unramified of degree `5^r`, `ML/Q` is Galois, and `G` acts on `V = Gal(ML/L)`, which is `Gal(M/k)`, through `χ`: `τ` acts trivially because `Gal(ML/k) = Gal(M/k) × Gal(L/k)`, and `ρ` acts by inversion because the norm from `k` to `Q` kills `Cl(k)`. By Kummer theory `ML = L(B^{1/5})` for a subgroup `B` of `L^×/L^{×5}` of order `5^r`, with a perfect pairing `V × B → μ_5` that is compatible with `G`. So `G` acts on `B` through `ψ = ωχ`. For `β L^{×5} ∈ B` the extension `L(β^{1/5})/L` is unramified, so `(β) = 𝔟^5`, and `β ↦ [𝔟]` is a homomorphism from `B` to `Cl(L)[5]`, compatible with `G`. Its kernel consists of classes of units, and lies in the `ψ`-component of `E_L/E_L^5`. That component is zero: the roots of unity give the character `ω`, the free part of `E_L` gives the three non-trivial characters that are trivial on complex conjugation `τ²`, and `ψ` is neither (`ψ(τ²) = −1` and `ψ ≠ ω`). So `Cl(L)[5]` has a subgroup of order `5^r` on which `G` acts through `ψ`. The kernel of `ψ` is `⟨ρτ²⟩`, of order `2`; its fixed field is `F(√d (ζ_5 − ζ_5^{-1}))`, and `(ζ_5 − ζ_5^{-1})² = −(5+√5)/2`, so it is `K'_d`, which is cyclic over `Q` (through `ψ`) and not real (`ψ(τ²) = −1`). As `[L : K'_d] = 2` is prime to `5`, the part of `Cl(L)[5]` fixed by `ρτ²` is isomorphic to `Cl(K'_d)[5]`. ∎

**Theorem W (relative to Lemma W0).** Let `d > 1` be a fundamental discriminant. For every `j ≥ 1`

`|Cl(Q(√d))[5]| ≤ |Cl(K'_d)[5]| ≤ 1 + 2 b_j^F ⌊(5d)^{1/j}⌋²`     (`d ≠ 5`; for `d = 5` the class group is trivial).

*Proof.* The first inequality is Lemma W3. Let `c ≠ 1` be a class of `Cl(K'_d)[5]` and `I_c` an integral ideal of least norm in `c`. It is not divisible by any `𝔭 O_{K'}`, because `𝔭` is principal. By Minkowski's bound for a totally complex quartic field, and because the discriminant of `K'_d` is `25 N(𝔇)`, `N(I_c) ≤ (3/(2π²)) · 5 · √N(𝔇) < 0.76 √N(𝔇)`. As `K'_d = F(√δ)` with `δ = −d(5+√5)/2` and `(δ) = (d√5)`, the relative discriminant divides `(4d√5)`: its primes divide `10d`, and `N(𝔇) ≤ 80d²`. Choose a generator of `I_c^5` and let `z_c` be the number of Lemma W1. Then `N(ℌ) ≤ 16 · 0.76^5 · (80d²)^{5/2} < 2^18 d^5 ≤ 2^48 (5d)^6`. The primes of `2𝔇` divide `30d`, so the ideal `R` for `m = 5d` divides `R'`, and by Lemma W1(c), with `N(z(1 − z)) ≤ 1/16`,

`N(R)³ ≤ (16 · 0.76)³ N(ℌ)³ N(z(1 − z))^{3/2} ≤ 450 · N(ℌ)³ N(z(1 − z)) = 450 · N(𝔄𝔅ℌ)`.

So `z_c` is `F`-eligible for `m = 5d`. By Lemma W2 the map `c ↦ z_c` is at most two-to-one, and by Lemma W0 at most `b_j^F ⌊(5d)^{1/j}⌋²` numbers are `F`-eligible for `5d`. ∎

**Corollary W4 (all quadratic fields at `ℓ = 5`, under one grant).** Assume TV. Then for every `η > 0` there is a constant `C(η)` with `|Cl(k)[5]| ≤ C(η) |disc k|^η` for every quadratic field `k`: for real `k` by Theorem W with `j ≥ 2/η`, for imaginary `k` by Theorem V. In the form of the clause: for every `g ≥ 0` and every quadratic field, `|Cl(k)[5]| ≤ c' · |disc k|^{1/(g+1)}` with `c' = max(1 + 2 b_{g+1}, 1 + 2 · 5^{1/(g+1)} b^F_{2(g+1)})`. Consequently the number of fields of degree `5` with closure group `D_5` that are unramified outside `S` is `O_η(m_S^η)`, by the proof of Corollary V4 with the real resolvents included (at most `2^{s+1}` quadratic fields, of discriminant at most `4 m_S`).

## 1.11 Odd prime reflection over a fixed totally real base

The effective version assumes the same geometric problem is permitted at degree cap n and with a prescribed integer intercept. In X3 choose a generator of the cyclotomic Galois group using a primitive root modulo ℓ, which need not be 2. The character values lie in the prime field, distinguished from the totally real field denoted by F with a subscript.

Notation. `F` is a totally real number field of degree `n` and `N` the absolute norm. A number `z ∈ F` is totally in `(0, 1)` if all its conjugates are; then `(z) = 𝔄/ℌ` and `(1 − z) = 𝔅/ℌ` as in Section 1.10, and `h(z) = (1/n) log N(ℌ)`. For an integer `m ≥ 1` and a real number `κ ≥ 2^48`, the number `z` is *`F`-eligible for `(m, κ)`* if

`N(ℌ)^{1/n} ≤ 2^24 · m³` and `N(R)^{3/n} ≤ κ · N(𝔄𝔅ℌ)^{1/n}`,

where `R` is the product of the primes of `F` that divide `𝔄𝔅ℌ` and not `6m`. For `F = Q` and `κ = 2^48` this is the notion, and for `F = Q(√5)` and `κ = 2^48` it is the one of Section 1.10. With `t = j + 1`, `ε = 1/(18jt)` and `C_κ = −64t − t log(κ/2^48)`, let `b_j^F(κ)` be the largest size of a finite set `T` of numbers of `F`, totally in `(0, 1)`, such that every tuple in `T^{3t}` without a block of three equal entries satisfies

`Σ_blocks λ > contact + ε Σ_i h(z_i) + C_κ`, where `contact = (1/n) log N(rad ∏_i 𝔄_i 𝔅_i ℌ_i)`

and `λ` is defined as in Section 1.10, with the heights of `F`. So `b_j^Q(2^48) = b_j`, and `b_j^F(2^48)` for `F = Q(√5)` is the constant `b_j^F` of Section 1.10.

**Lemma X0 (the bin lemma over a totally real field).** Let `m, j ≥ 1`, `K = ⌊m^{1/j}⌋` and `κ ≥ 2^48`. Divide the cube `[0, 1)^n` of the real places into `K^n` boxes of side `1/K`. Each box contains the images of at most `b_j^F(κ)` numbers that are `F`-eligible for `(m, κ)`. Under either grant, `b_j^F(κ) < ∞`.

*Proof.* As for Lemma W0, with the weight `1/n` for every real place. For three eligible numbers of one box, not all equal, `h(P) − h(W) ≥ log K + (1/(3n)) Σ_i log N(z_i(1 − z_i))`. The second inequality of eligibility is `(1/n) log N(ℌ_i) − (1/n) log N(R_i) ≥ −(1/3) log κ − (1/(3n)) log N(z_i(1 − z_i))`. So `λ − (1/n) Σ_i log N(R_i) ≥ log K − log κ` for a block. For `t` blocks the contact is at most `log(6m) + (1/n) Σ_i log N(R_i)`, and `h(z_i) ≤ 24 log 2 + 3 log m`. With `K ≥ m^{1/j}/2`,

`Σ_blocks λ − contact − ε Σ_i h(z_i) ≥ (t/j − 1 − 9tε) log m − t log κ − (1 + 72ε) t log 2 − log 6 ≥ −t log κ − 3t log 2 − log 6 > C_κ`.

The last step holds because `64t − 51 t log 2 > log 6`.

Finiteness. Put `c_F = (1/n) log disc F + log rad(disc F)`. A tuple of numbers of `F` has a field of definition `F' ⊂ F`. The normalised logarithmic discriminant of `F'` is at most that of `F`. The count of the grants is taken over the primes `w` of `F'`, the contact over the primes `v` of `F`; the first exceeds the second by the sum of `(1/n) Σ_{v | w} (e_v − 1) f_v log N(w)` over the primes `w` that occur. A term vanishes unless `w` ramifies in `F`, and the sum is at most `log rad(disc F)`. So for a tuple outside the exceptional set the right side of either grant is at most `contact + c_F`, plus the tolerance term, plus the constant of the grant. Under TV, with the base field `Q`, the degree cap `n` and the tolerance `ε/2`: a tuple outside the exceptional set that satisfies the inequality in the definition of `b_j^F(κ)` has `(ε/2) Σ h(z_i) < C' + c_F − C_κ`, and there are finitely many tuples of numbers of `F` of bounded height. Under EV, for the problem of the construction with the degree bound `n`, the tolerance `ε` and the prescribed integer constant `⌊C_κ − c_F⌋`: no tuple outside the exceptional set satisfies that inequality. In both cases the grid `T^{3t}` lies in a proper closed subset of `(P¹)^{3t}` that does not depend on `T`, and the interpolation step of the construction bounds `|T|`. ∎

For `F = Q(√5)` the same argument shows that the constants of Section 1.10 are finite under EV as well (prescribe the integer `−64t − 1`). What is taken from the construction is listed after Lemma W0; for EV it includes, in addition, that the problem of the construction with the degree bound `n` in the place of `1` is an instance of the grant whose two heights are `Σ λ` and `Σ h(z_i)` at the points defined over `F`. The encoding of this instance is an assumption.

**Lemma X1 (eligibility, for classes inverted by the conjugation; no hypothesis on the class group of `F`).** Let `K'` be a totally imaginary quadratic extension of `F` with relative discriminant `𝔇` and conjugation `γ ↦ γ̄`. Let `ℓ ≥ 3` be odd and `c ≠ 1` an ideal class of `K'` with `c^ℓ = 1` and `c c̄ = 1`. Let `I` be an integral ideal in `c`, `I^ℓ = (γ)` and `z = (γ + γ̄)²/(4γγ̄)`. Then (a) `z` lies in `F` and is totally in `(0, 1)`; (b) `N(ℌ) ≤ 4^n N(I)^ℓ`; (c) with `R'` the product of the primes of `F` that divide `𝔄𝔅ℌ` and not `2𝔇`,

`N(R') ≤ 4^n · (N(I)/√N(𝔇)) · N(ℌ) · √(N(z(1 − z)))`.

*Proof.* Write `I = 𝔠 I_0`, where `𝔠` is an ideal of `F` and `I_0` is not divisible by `𝔭 O_{K'}` for any prime `𝔭` of `F`. Let `𝔞 = N_{K'/F}(I_0) = 𝔯 𝔞_s`, where `𝔯` is the product of the primes of `F` below the ramified primes that divide `I_0`; each occurs once, and a prime of `𝔞_s` splits in `K'`, with exactly one of the two primes above it dividing `I_0`. Then `(γγ̄) = 𝔠^{2ℓ} 𝔞^ℓ`. Put `𝔪 = 𝔠^ℓ 𝔯^{(ℓ−1)/2}`. Comparing valuations at the primes of `K'` shows `γ ∈ 𝔪 O_{K'}`. So `(γ + γ̄) = 𝔪 𝔛` with an integral ideal `𝔛` of `F`, and `𝔛` is prime to `𝔞_s`, because at a prime of `K'` above `𝔞_s` the valuations of `γ` and `γ̄` differ. The order `O_F + O_F γ` lies in `O_F + 𝔪 O_{K'}`, which has the index `𝔪` in `O_{K'}`; so `((γ − γ̄)²) = 𝔇 𝔪² 𝔣²` with an integral ideal `𝔣` of `F`. Therefore

`(z) = 𝔯^{ℓ−1} 𝔛²/(4𝔞^ℓ)` and `(1 − z) = 𝔇 𝔯^{ℓ−1} 𝔣²/(4𝔞^ℓ)`.

The factor `𝔠` has cancelled. So `ℌ` divides `4𝔞^ℓ` and is divisible by `𝔞_s^ℓ`, which gives (b) because `N(𝔞) ≤ N(I)`. A prime of `F` outside `2𝔇` that divides `𝔄𝔅ℌ` divides `𝔛`, `𝔣` or `𝔞_s`. So `N(R')/N(ℌ) ≤ N(𝔛) N(𝔣)/N(𝔞_s)^{ℓ−1}`, and the two displayed factorisations give `N(𝔛)² N(𝔣)² N(𝔇) N(𝔯)^{2(ℓ−1)} = 16^n N(𝔞)^{2ℓ} N(z(1 − z))`. Together these are (c).

(a) As in Lemma W1, `z` is totally in `[0, 1]`, and `z ∈ {0, 1}` only if `(γ) = (γ̄)`. Then `I = Ī`, so `I_0 = Ī_0` is a product of distinct ramified primes, and `I² = 𝔠² 𝔯 O_{K'}`. The class of an ideal of `F` is fixed by the conjugation, so `c̄² = c²`. With `c̄ = c^{-1}` this gives `c⁴ = 1`, and then `c = 1` because `ℓ` is odd. ∎

**Lemma X2 (the number determines the class up to inversion).** For the same `K'` and `ℓ`, let `c` and `c'` be classes as in Lemma X1, with ideals and generators that give the same `z`. Then `c' = c` or `c' = c^{-1}`.

*Proof.* As in Lemma W2, after replacing `(I, γ)` by `(Ī, γ̄)` if necessary, `γ' = λγ` with `λ ∈ F^×`, and `ℓ` divides the valuation of `λ` at every prime of `F`. So `(λ) = 𝔟^ℓ` for an ideal `𝔟` of `F`, and `I' = 𝔟 I`. The class `e = c' c^{-1}` of `𝔟 O_{K'}` satisfies `ē = e`, because it comes from `F`, and `ē = e^{-1}`, because `c` and `c'` are inverted by the conjugation. So `e² = 1`. Also `e^ℓ = 1`. Hence `e = 1`. ∎

**Lemma X3 (reflection for an odd prime).** Let `ℓ` be an odd prime, `F_ℓ = Q(ζ_ℓ)^+`, `θ = (ζ_ℓ − ζ_ℓ^{-1})²`, and let `d > 1` be a fundamental discriminant, `d ≠ ℓ`. Then `K'_{ℓ,d} = F_ℓ(√(dθ))` is a cyclic CM field of degree `ℓ − 1` with maximal real subfield `F_ℓ`, and `|Cl(Q(√d))[ℓ]|` is at most the number of classes `c` of `K'_{ℓ,d}` with `c^ℓ = 1` and `c c̄ = 1`.

*Proof.* The proof of Lemma W3 applies with `ℓ` in the place of `5`. `√d ∉ Q(ζ_ℓ)` because `d ≠ ℓ` (the only real quadratic field in `Q(ζ_ℓ)` is `Q(√ℓ)`, for `ℓ ≡ 1 mod 4`). The group `G = ⟨ρ⟩ × ⟨τ⟩` has the order `2(ℓ − 1)`, prime to `ℓ`, and the exponent `ℓ − 1`, so its characters have values in `F_ℓ^×`. Complex conjugation is `τ^n` with `n = (ℓ−1)/2`. The character `ψ = ωχ` has `ψ(τ^n) = −1` and `ψ ≠ ω`, so the `ψ`-component of `E_L/E_L^ℓ` is zero: the `ℓ`-part of the roots of unity of `L` is `μ_ℓ`, with the character `ω`, and the free part carries the non-trivial characters that are trivial on `τ^n`. The kernel of `ψ` is `⟨ρτ^n⟩`, with the fixed field `F_ℓ(√d (ζ_ℓ − ζ_ℓ^{-1})) = K'_{ℓ,d}`, which is cyclic over `Q` through `ψ`. The subgroup of order `ℓ^r` of `Cl(L)[ℓ]` on which `G` acts through `ψ` comes from `Cl(K'_{ℓ,d})[ℓ]`, and on it the complex conjugation acts by `ψ(τ^n) = −1`. Finally `θ` is totally negative (its conjugates are `−4 sin²(2πk/ℓ)`), so `K'_{ℓ,d}` is totally imaginary. ∎

For `ℓ = 3` this is the reflection of Scholz (`F_3 = Q`, `θ = −3`, `K' = Q(√(−3d))`). For `ℓ = 5`, `θ = −(5+√5)/2` and it is Lemma W3. For `ℓ = 7`, `θ` is a root of `x³ + 7x² + 14x + 7` and `K'_{7,d} = Q[y]/(y⁶ + 7d y⁴ + 14d² y² + 7d³)`.

**Theorem X (relative to Lemma X0).** Let `ℓ` be an odd prime, `n = (ℓ−1)/2`, `u = ⌈ℓ/6⌉` and `κ_ℓ = max(2^48, 9ℓ³)`, and let `d > 1` be a fundamental discriminant, `d ≠ ℓ`. For every `j ≥ 1`

`|Cl(Q(√d))[ℓ]| ≤ 1 + 2 b_j^{F_ℓ}(κ_ℓ) · ⌊(4ℓ²d)^{u/j}⌋^n`.

*Proof.* Let `K' = K'_{ℓ,d}`. The element `θ` generates the prime of `F_ℓ` above `ℓ`. So the relative discriminant `𝔇` of `K' = F_ℓ(√(dθ))` divides `(4dθ)`: `N(𝔇) ≤ 4^n d^n ℓ`, and the primes of `2𝔇` lie above primes that divide `2dℓ`. The discriminant of `K'` is `Δ² N(𝔇)` in absolute value, with `Δ = disc F_ℓ = ℓ^{n−1}`. By Minkowski's bound every class of `K'` contains an integral ideal `I` with `N(I) ≤ M Δ √N(𝔇)`, where `M = (4/π)^n (2n)!/(2n)^{2n} ≤ (2/π)^n`. For such an ideal

`N(I)^{1/n} ≤ (2/π) · ℓ^{(n−1)/n} · 2 √d · ℓ^{1/(2n)} < (4/π) ℓ √d` and `(N(I)/√N(𝔇))^{1/n} < (2/π) ℓ`.

Let `c ≠ 1` be a class of `K'` with `c^ℓ = 1` and `c c̄ = 1`, let `I` be such an ideal in `c`, and let `z_c` be the number of Lemma X1 for a generator of `I^ℓ`. Put `m = (4ℓ²d)^u`. Then `N(ℌ)^{1/n} ≤ 4 N(I)^{ℓ/n} < 4 (4/π)^ℓ ℓ^ℓ d^{ℓ/2} ≤ 2^24 (4ℓ²d)^{ℓ/2} ≤ 2^24 m³`. The primes of `2𝔇` divide `6m`, so `R` divides `R'`, and by Lemma X1(c), with `N(z(1 − z)) ≤ 4^{−n}`,

`N(R)^{3/n} ≤ (8ℓ/π)³ N(ℌ)^{3/n} N(z(1 − z))^{3/(2n)} ≤ (1/2)(8/π)³ ℓ³ · N(𝔄𝔅ℌ)^{1/n} < 9ℓ³ · N(𝔄𝔅ℌ)^{1/n}`.

So `z_c` is `F_ℓ`-eligible for `(m, κ_ℓ)`. By Lemma X2 the map `c ↦ z_c` is at most two-to-one, by Lemma X0 at most `b_j^{F_ℓ}(κ_ℓ) ⌊m^{1/j}⌋^n` numbers are eligible, and by Lemma X3 the number of classes `c` is at least `|Cl(Q(√d))[ℓ]| − 1`. ∎

For `ℓ = 3` the theorem is Scholz's reflection followed by Theorem V, with a weaker constant. For `ℓ = 5` it is Theorem W with `100d` in the place of `5d`. For `ℓ < 31500` the constant `κ_ℓ` is the `2^48`.

**Corollary X4 (statement (T) in degree 2, under either grant).** Assume EV or TV. For every integer `l ≥ 1` and every `η > 0` there is a constant `C(l, η)` with `|Cl(k)[l]| ≤ C(l, η) · |disc k|^η` for every quadratic field `k`.

*Proof.* `Cl(k)[l]` is the product of the groups `Cl(k)[p^a]` over the prime powers that divide `l` exactly, and `|Cl(k)[p^a]| ≤ |Cl(k)[p]|^a`. For `p = 2` genus theory gives `|Cl(k)[2]| ≤ 2^{ω(disc k)}`. For an odd prime `p` and imaginary `k` this is Theorem V. For an odd prime `p` and real `k` with `disc k ≠ p` it is Theorem X with `j ≥ un/η`; `Q(√p)` is a single field. ∎

In the form of the clause: for an odd prime `ℓ`, every `g ≥ 0` and every quadratic field `k` with `disc k ≠ ℓ`, `|Cl(k)[ℓ]| ≤ c' · |disc k|^{1/(g+1)}` with `c' = max(1 + 2 b_{u(g+1)}, 1 + 2 (4ℓ²)^{1/(g+1)} b^{F_ℓ}_{un(g+1)}(κ_ℓ))`. So under either grant the torsion clause of Row 09 holds at `d = 2` for every `l` and every level `g`, with these unpriced constants in the place of the printed ones.

**Corollary X5 (the support clause with `ε` for groups with a nilpotent subgroup of index 2).** Assume EV or TV. Let `G` be a finite group with a nilpotent subgroup of index at most `2`. Then `|𝓕_G(S)| = O(m_S^η)` for every `η > 0`, with a constant that depends on `G` and `η`. In particular, for every `d ≥ 3` the fields of degree `d` whose closure has the dihedral group of order `2d`, of any signature, satisfy the support clause in the form with `ε`.

*Proof.* Let `N` be the nilpotent subgroup; it is normal. Take a chief series of `G` through `N`. For a chief factor `V = H/K` with `H ≤ N` the subgroup `[H, N]K/K` is normal in `G/K` and properly contained in `V`, because `N/K` is nilpotent; so it is trivial, `N` acts trivially on `V`, and `G` acts on `V` through a group of order at most `2`. As `V` is irreducible, `V = F_ℓ` with `o ≤ 2`; and `o = 1` for `ℓ = 2` and for the factor `G/N`. By Theorem B, `|𝓕_G(S)| ≤ ∏_j a_j ℓ_j^{2 o_j (s+1)} t(o_j, ℓ_j; S)`, where `t(1, ℓ; S) = 1` and `t(2, ℓ; S)` is the largest `ℓ`-torsion of the class group of a quadratic field unramified outside `S`, whose discriminant is at most `4 m_S` in absolute value. Corollary X4 bounds it, and Lemma B5 bounds the powers of `ℓ_j^s`. For d≥3 a closure with the dihedral group of order `2d` is the closure of exactly `d` fields of degree `d`, the fixed fields of the `d` reflections; this is a bounded number. ∎

## 1.12 Relative bins and real quadratic fields

*Definitions.* Let `m ≥ 1` be an integer. A rational `z ∈ (0, 1)`, written `z = A/H` in lowest terms with `B = H − A`, is *of quality one for `m`* if

`H ≤ 2^24 · m³` and `R ≤ 2^16 · H`,

where `R` is the product of the primes that divide `A B H` and do not divide `6m`. A rational that is eligible for `m` is of quality one for `m`, because `A B < H²`. For a real number `K ≥ 1`, a finite set `T ⊂ (0, 1)` is a *relative bin of fineness `K`* if

`max T − min T ≤ (1/K) · min T · (1 − max T)`.

**Lemma Y0 (relative bins).** Let `m, j ≥ 1` be integers, `K = ⌊m^{1/j}⌋`, and let `b_j` be the constant of Section 1.9.

(a) A relative bin of fineness `K` that consists of rationals of quality one for `m` has at most `b_j` elements.

(b) At most `b_j · (2 + 2(2K + 1)(16 + 3 log m))` rationals are of quality one for `m`.

No hypothesis is needed if the value `b_j = ∞` is allowed.

*Proof.* (a) Let `t = j + 1` and `ε = 1/(18jt)`, and let `T` be such a set. If `T` has one element there is nothing to prove, since `b_j ≥ 1`. Otherwise I show that `T` has the property that defines `b_j`: every tuple in `T^{3t}` in which no block of three consists of three equal entries strictly violates the inequality (6) below,

`Σ_blocks (h_J + h(P) − h(W)) ≤ contact + ε · Σ_blocks h_J − 64t`.

The terms are as follows, for a block `(z_1, z_2, z_3)` with `z_i = A_i/H_i`. First, `h_J = log H_1 + log H_2 + log H_3`. The list `W` consists of the six forms `(U_i V_k − U_k V_i) U_l` and `(U_i V_k − U_k V_i) V_l`, for the three pairs `{i, k}` with `l` the remaining index; the list `P` consists of `W` and the six forms `U_i (V_k − U_k) V_l` with `{i, k, l} = {1, 2, 3}`. The numbers `h(P)` and `h(W)` are the sums, over all places of `Q`, of the logarithm of the largest absolute value that the forms of the list take at the point `([z_1 : 1], [z_2 : 1], [z_3 : 1])`. The contact of a tuple is the logarithm of the radical of the product of all its `A_i B_i H_i`.

Take a block that does not consist of three equal entries, and evaluate the forms at `U_i = z_i`, `V_i = 1`. At a finite place the largest value of `P` is at least that of `W`, since `W ⊂ P`. At the infinite place the forms of `W` take the values `(z_i − z_k) z_l` and `z_i − z_k`, so their largest absolute value is positive and at most `max T − min T`. The list `P` contains `z_i (1 − z_k)` with `i ≠ k`, which is at least `min T · (1 − max T)`. So `h(P) − h(W) ≥ log K`, by the hypothesis on `T`, and the left side of (6) is at least `Σ log H_i + t log K`, where the sum is over all `3t` entries.

On the right side, the primes of the contact that divide `6m` contribute at most `log(6m)`, and every other prime divides some `R_i`. So `contact ≤ log(6m) + Σ log R_i ≤ log(6m) + Σ log H_i + 48 t log 2`. Also `ε Σ h_J ≤ 3tε (24 log 2 + 3 log m)`. With `K ≥ m^{1/j}/2`, the left side of (6) minus the contact and minus the term with `ε` is at least

`(t/j − 1 − 9tε) log m − (49 + 72ε) t log 2 − log 6 = (1/(2j)) log m − (49 + 72ε) t log 2 − log 6 > −64t`,

because `72ε = 4/(jt) ≤ 2`, `51 log 2 < 36` and `log 6 < 2`. So the tuple strictly violates (6), and `|T| ≤ b_j` by the definition of `b_j`.

(b) Put `H_0 = 2^24 m³` and `θ = 1 + 1/(2K)`. A rational of quality one for `m` lies in `[1/H_0, 1 − 1/H_0]`. The intervals `[θ^i/H_0, θ^{i+1}/H_0)` with `0 ≤ i < N` cover `[1/H_0, 1/2]` when `N = 1 + ⌊log(H_0/2)/log θ⌋`. A finite subset `T` of one of them that lies in `(0, 1/2]` is a relative bin of fineness `K`: `max T − min T < min T/(2K)` and `1 − max T ≥ 1/2`. The images of these intervals under `z ↦ 1 − z` cover `[1/2, 1 − 1/H_0]`, and a finite subset `T` of one of the images that lies in `[1/2, 1)` is a relative bin as well: `max T − min T < (1 − max T)/(2K)` and `min T ≥ 1/2`. Since `1/log θ ≤ 2K + 1` and `log(H_0/2) = 23 log 2 + 3 log m < 16 + 3 log m`, there are at most `2N ≤ 2 + 2(2K + 1)(16 + 3 log m)` intervals, and (a) applies to the rationals of quality one in each of them. ∎

**Lemma Y1 (the torsion classes of a real quadratic field).** Let `d > 1` be a fundamental discriminant, `k = Q(√d)`, `ℓ ≥ 3` odd, `u = ⌈ℓ/6⌉`, and let `c` be an ideal class of `k` with `c ≠ 1` and `c^ℓ = 1`. Call an integral ideal *primitive* if no rational integer `n > 1` divides it. The conjugate of `γ` is written `γ̄`, and absolute values are taken in a fixed real embedding.

(a) There are a primitive ideal `I ∈ c` with `N(I) ≤ √d` and a generator `γ` of `I^ℓ` with `|γ| ≤ d^{ℓ/4}` and `|γ̄| ≤ d^{ℓ/4}`.

(b) Let `I ∈ c` be any primitive ideal and `γ = (x + y√d)/2` any generator of `I^ℓ`. Then `x ≠ 0` and `y ≠ 0`. Write `I = 𝔯 I_s`, where `𝔯` is the product of the ramified primes that divide `I`, and put `r = N(𝔯)` and `a_s = N(I_s)`. Then `r` is squarefree and divides `d`, `x = r^{(ℓ−1)/2} x_1` and `y = r^{(ℓ−1)/2} y_1` with integers `x_1, y_1`, and

`x_1² − d y_1² = ± 4 r a_s^ℓ`, `r` divides `x_1`, and no prime of `a_s` divides `x_1`.

Let `z(γ) = min(x², d y²)/max(x², d y²)`, a rational in `(0, 1)`; write it `A/H` in lowest terms and let `R` be the product of the primes of `A B H` that do not divide `6d`. Then

`H ≥ max(x_1², d y_1²)/(4r)` and `R ≤ (4 a_s/√d) · √z · H`.

(c) For a pair `(I, γ)` as in (a), the number `z(γ)` is of quality one for `m = d^u`: `H ≤ 4 d^{ℓ/2} ≤ 2^24 d^{3u}` and `R ≤ 4H`. Moreover `1 − z(γ) ≥ (N(I)/√d)^ℓ`.

*Proof.* (a) Let `I_0 ∈ c` be integral and `γ_0` a generator of `I_0^ℓ`. Let `σ_1, σ_2` be the two real embeddings and `c_i = d^{1/4} |σ_i(γ_0)|^{−1/ℓ}`. Then `c_1 c_2 = √d/N(I_0)`, which is the covolume of the lattice `I_0^{−1}` in `R²`. By Minkowski's theorem the box `|x_i| ≤ c_i`, whose area is four times the covolume, contains a non-zero `α ∈ I_0^{−1}`. The ideal `α I_0` is integral, lies in `c` and has norm `|N(α)| N(I_0) ≤ c_1 c_2 N(I_0) = √d`; and `α^ℓ γ_0` generates its `ℓ`-th power, with `|σ_i(α^ℓ γ_0)| ≤ c_i^ℓ |σ_i(γ_0)| = d^{ℓ/4}`. Write `α I_0 = n I` with a rational integer `n ≥ 1` and `I` primitive. Then `γ = α^ℓ γ_0/n^ℓ` generates `I^ℓ`, and the bounds only improve.

(b) If `x = 0` or `y = 0` then `γ̄ = ± γ`, so `I^ℓ` is equal to its conjugate, and by unique factorisation so is `I`. A primitive ideal that is equal to its conjugate is a product of distinct ramified primes, so its square is principal; with `c^ℓ = 1` and `ℓ` odd this gives `c = 1`, which was excluded. Next, `I_s` is a product of split primes, with at most one of the two primes above each rational prime because `I` is primitive, and `𝔯² = (r)`. So `γ_1 = γ/r^{(ℓ−1)/2}` generates `𝔯 I_s^ℓ`, which is again primitive, and its norm gives the equation. An odd prime `p` of `r` divides `d` and `4 r a_s^ℓ`, so it divides `x_1`. If `2` divides `r` then `4` divides `d`, and `x_1` is even because `γ_1` is an integer of `k`. Now let `p` be a prime of `a_s` and suppose that `p` divides `x_1`. Then `p` does not divide `d`, so by the equation `p` divides `y_1` when `p` is odd; when `p = 2`, `d` is odd, `y_1 ≡ x_1` modulo `2` is even, and the equation divided by `4` shows that `x_1/2` and `y_1/2` have the same parity. In both cases `γ_1 ∈ p O_k`, against the primitivity of `𝔯 I_s^ℓ`.

Put `X_1 = x_1²`, `Y_1 = d y_1²`, `W_1 = 4 r a_s^ℓ` and `g = gcd(X_1, Y_1)`, so that `X_1 − Y_1 = ± W_1`. Then `z = min(X_1, Y_1)/max(X_1, Y_1)`, `H = max(X_1, Y_1)/g`, `A = min(X_1, Y_1)/g` and `B = W_1/g`. The number `g` divides `W_1` and is prime to `a_s`, so it divides `4r`; this is the bound for `H`. A prime that divides `A B H` and not `6d` divides `x_1 y_1 a_s` and does not divide `r`, while `r` divides `x_1`; so `R ≤ (|x_1|/r) · |y_1| · a_s`. Hence

`R/H ≤ 4 a_s · |x_1 y_1|/max(X_1, Y_1) = (4 a_s/√d) · √(X_1 Y_1)/max(X_1, Y_1) = (4 a_s/√d) · √z`.

(c) From `x = γ + γ̄` and `y√d = γ − γ̄`, both `x²` and `d y²` are at most `4 d^{ℓ/2}`. So `H ≤ max(X_1, Y_1) ≤ 4 d^{ℓ/2}/r^{ℓ−1}`, and `ℓ/2 ≤ 3u`. By (b), `R ≤ 4 (a_s/√d) H ≤ 4H`, since `a_s ≤ N(I) ≤ √d`. Finally `1 − z = W_1/max(X_1, Y_1) ≥ 4 r a_s^ℓ · r^{ℓ−1}/(4 d^{ℓ/2}) = (r a_s/√d)^ℓ`. ∎

Only the radical bound admits the optional improvement to `R/H ≤ (2a_s/√d)√z`. Keep `H ≥ max(X_1,Y_1)/(4r)` in general. If `g` divides `2r`, the stronger height bound with denominator `2r` holds and gives the asserted radical improvement. Otherwise `g | 4r` forces its full 2-part, so `2r | x_1`. Since primes counted by `R` exclude 2 and the ramified primes, use `R ≤ (|x_1|/(2r)) |y_1| a_s` with the original height bound. Neither improvement is needed below.

**Lemma Y2 (fibres).** Let `c, c'` be classes as in Lemma Y1, let `I ∈ c` and `I' ∈ c'` be primitive ideals, and let `γ, γ'` be generators of `I^ℓ` and `I'^ℓ`. If `z(γ') = z(γ)`, then `c' = c` or `c' = c^{−1}`.

*Proof.* Let `w = γ̄/γ` and `f(w) = (1 + w)/(1 − w)`. Then `x/(y√d) = f(w)`, and `z(γ)` is `f(w)²` or its inverse. So `f(w') = ± f(w)^{±1}`. Now `−f(w) = f(1/w)`, `1/f(w) = f(−w)` and `−1/f(w) = f(−1/w)`, and `f` is injective; so `w' ∈ {w, −w, 1/w, −1/w}`. If `w' = ± w`, the number `γ'/γ` is equal to `±` its conjugate, so it lies in `Q^×` or in `Q^× · √d`. If `w' = ± 1/w`, the same holds for `γ'/γ̄`. Let `J = I' I^{−1}` in the first case and `J = I' Ī^{−1}` in the second. Then `J^ℓ` is generated by a rational number or by a rational number times `√d`, so `J^ℓ` is equal to its conjugate, and so is `J`. Then `J² = J J̄ = (N(J))` is principal, and `J^ℓ` is principal, so `J` is principal. This says `c' = c` in the first case and `c' = c^{−1}` in the second. ∎

**Theorem Y.** Let `d > 1` be a fundamental discriminant, `ℓ ≥ 3` odd, `u = ⌈ℓ/6⌉`, `j ≥ 1` and `K = ⌊d^{u/j}⌋`. With the constant `b_j`,

`|Cl(Q(√d))[ℓ]| ≤ 1 + 2 b_j · (2 + 2(2K + 1)(16 + 3u log d))`.

*Proof.* For each class `c ≠ 1` with `c^ℓ = 1` choose a pair `(I, γ)` as in Lemma Y1(a) and let `z_c = z(γ)`. By Lemma Y1(c) it is of quality one for `m = d^u`, and by Lemma Y2 at most two classes have the same `z_c`. Lemma Y0(b) with `m = d^u` bounds the number of values. ∎

**Corollary Y3.** Suppose that `b_j < ∞` for every `j ≥ 1`. By the rational construction this holds under the degree-one inequality of either grant.

(a) The conclusions of Corollaries X4 and X5 hold: statement (T) in degree 2, and the support clause in the form with `ε` for every finite group with a nilpotent subgroup of index at most `2`, in particular for dihedral fields of every degree and signature. In the proof of Corollary X4, Theorem Y with `j > u/η` replaces Theorem X.

(b) In the form of the clause: let `ℓ ≥ 3` be odd, `g ≥ 0` and `j = u(g+1) + 1`. For every quadratic field `k`,

`|Cl(k)[ℓ]| ≤ (1 + b_j) · (196 + 14 u (g+1) j) · |disc k|^{1/(g+1)}`.

(c) For `ℓ = 5` and `g = 2` this is `|Cl(k)[5]| ≤ 364 (1 + b_4) · |disc k|^{1/3}`. The torsion clause of Row 09 at `(d, l, g) = (2, 5, 2)` has the same shape with the printed constant `c(15, 2) = T_5(2^{912247} · 3^6)`. So this instance of the clause follows from the single inequality

`364 (1 + b_4) ≤ c(15, 2)`,

which is a statement about rational points: `b_4` is the largest size of a set of rationals all of whose 15-tuples without a constant block violate the inequality (6) on the fifth power of the threefold.

*Proof of (b).* Let `δ = 1/((g+1)j)`, so that `u/j + δ = 1/(g+1)`. For real `k` of discriminant `d`: `2K + 1 ≤ 3 d^{u/j}`, and `16 + 3u log d ≤ (16 + 3u/(eδ)) d^δ` because `log d ≤ d^δ/(eδ)`. So the bound of Theorem Y is at most `1 + 2 b_j (2 + 6 (16 + (3/e) u (g+1) j) d^{1/(g+1)})`, which is at most the bound stated, as `3/e < 1.11`. For imaginary `k` of discriminant `−q`, Theorem V gives `1 + 2 b_j ⌊q^{u/j}⌋ ≤ (1 + 2 b_j) q^{1/(g+1)}`. ∎

In particular 196+14·1·3·4=364. The degree parameter in the target coefficient is (2+1)·5=15. The scale 364(1+b₄) is a sufficient price. Finiteness does not give it.

## Additional conditional consequences

The two extensions have now received a separate independent reading. They retain the assumptions on the corresponding grid sizes. Neither is used in the preceding result. The absolute-bin variant for the imaginary case charges log(6q) once, uses the window 4(q/3)^(ℓ/2) and takes K=ceil(q^κ) for κ as in (v). This gives 1+2 bⱼ ceil(q^κ) by the same strict comparison.

(v) *A smaller index, from the height that the box gives.* Lemma Y0 is stated with the window `H ≤ 2^24 m³`, and with `m = d^u` it charges `log(6 d^u)` for the primes of `6d` and bounds each height by `24 log 2 + 3u log d`. For the numbers `z_c` of one field both charges are smaller, as in Remark (v) of Section 1.9: the primes of `6d` cost `log(6d)` once, and `H ≤ H_0 = 4 d^{ℓ/2}` by Lemma Y1(c). Let `K ≥ 1` be real and let `T` be a relative bin of fineness `K` that consists of numbers `z_c` of the field `Q(√d)`. For a tuple in `T^{3t}` without a constant block the proof of Lemma Y0(a), with `R_i ≤ 4 H_i`, gives

`Σ_blocks (h_J + h(P) − h(W)) − contact − ε Σ_blocks h_J ≥ t log K − log(6d) − 6t log 2 − (1/(6j)) log H_0 = t log K − (1 + ℓ/(12j)) log d − (6t + 1/(3j)) log 2 − log 6`,

and `(6t + 1/(3j)) log 2 + log 6 < 64t`. So the tuple strictly violates (6) as soon as `K ≥ d^{κ_j}`, where `κ_j = (12j + ℓ)/(12j(j+1))`, and then `|T| ≤ b_j`. Counting the intervals as in Lemma Y0(b), now with `log(H_0/2) = log 2 + (ℓ/2) log d`, gives for every `j ≥ 1`

`|Cl(Q(√d))[ℓ]| ≤ 1 + 2 b_j · (2 + 2 (2 d^{κ_j} + 1)(log 2 + (ℓ/2) log d))`.

Since `ℓ ≤ 6u`, one has `κ_j < u/j` for every `j`, so the exponent is smaller than in Theorem Y at every index. For `ℓ ≤ 11` one has `κ_{g+1} < 1/(g+1)`, because `12(g+1) + ℓ < 12(g+2)`; so the level `g` is reached with the constant `b_{g+1}`, the index that imaginary fields need (Theorem V for `ℓ = 3, 5`, Remark (v) of Section 1.9 for `ℓ = 7, 9, 11`). With `δ = 1/(g+1) − κ_{g+1} = (12 − ℓ)/(12(g+1)(g+2))` and `log d ≤ d^δ/(eδ)` the bound is at most `300 (g+1)(g+2) (1 + b_{g+1}) d^{1/(g+1)}`. For `ℓ = 5` and `g = 2`: `κ_3 = 41/144`, `δ = 7/144`, and the bound is at most `1 + 2 b_3 (2 + 6 (log 2 + 360/(7e)) d^{1/3}) ≤ (1 + 240 b_3) d^{1/3}`. With Theorem V at `j = 3` for the imaginary fields,

`|Cl(k)[5]| ≤ (1 + 240 b_3) · |disc k|^{1/3}` for every quadratic field `k`,

so the torsion clause at `(d, l, g) = (2, 5, 2)` also follows from `1 + 240 b_3 ≤ c(15, 2)`. The constant `b_3` concerns 12-tuples on the fourth power of the threefold. I do not know whether `b_3 ≤ b_4`, so this inequality and the one of Corollary Y3(c) are two sufficient conditions, and neither is known.

(vi) *More groups in Corollary Y3(a).* The proof of Corollary X5 uses the subgroup `N` only through two facts: `N` is nilpotent and normal, and `G` acts on every chief factor inside `N` through a character of order at most `2`. Both hold whenever `G` has a nilpotent normal subgroup `N` such that `G/N` is an elementary abelian 2-group: the chief factors between `N` and `G` are central, `N` acts trivially on a chief factor inside `N` as in that proof, and an irreducible module of an elementary abelian 2-group over `F_ℓ` has dimension one for odd `ℓ` and is trivial for `ℓ = 2`. So `o ≤ 2` for every chief factor, and the support clause in the form with `ε` holds for these groups under the same hypothesis. An example without a nilpotent subgroup of index `2` is `D_5 × D_5`, with `N = C_5 × C_5`.

## Scope of the results

### LOAD-BEARING conclusions

The odd-class projection and reflection formulas, the support equivalence with free constants and the split-prime identity hold with their stated hypotheses.

### UNRESOLVED questions

A uniform numerical grid price is open. The last two refinements give implications under the stated grid assumptions.

### HUNCHES

None.

### NEGATIVE REGISTER

The non-nilpotent converse fails for the simple group of order sixty.

### DO-NOT-REDO

Keep the exceptional cyclotomic overlap and all embeddings in the count.

```yaml
completion_record:
  version: 2
  proved: "The odd-class projection and reflection formulas, the support equivalence with free constants and the split-prime identity hold with their stated hypotheses."
  open_assumptions: "A uniform numerical grid price is open. The last two refinements give implications under the stated grid assumptions."
  hunches: "none"
  refuted: "The non-nilpotent converse fails for the simple group of order sixty."
  do_not_redo: "Keep the exceptional cyclotomic overlap and all embeddings in the count."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "The odd-class projection and reflection formulas, the support equivalence with free constants and the split-prime identity hold with their stated hypotheses."
  audit_needed: "A uniform numerical grid price is open. The last two refinements give implications under the stated grid assumptions."
  next_attack: "Bound the rational grid at the fourth index."
  deliverables_sha256:
    evidence: "attacks/wave-24/repro/fields/check_quadratic.py a87fab5a70b9a068ee920ac9481fe078dc95ff1bf74045436d9932b6b09db5ad"
```
