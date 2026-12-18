# Cubic projections and rational bins

H:1  Rational projection and arbitrary exponents. Natural logs unless a base is indicated. Count actual subfields inside one fixed algebraic closure of ℚ. For m a positive integer put s=rad(m), w=ω(m), with rad(1)=1. Let N(m) be the number of embedded cubic fields all of whose signed maximal-order discriminant primes divide m. D denotes absolute field discriminant.
H:2  I-E. For each integer j≥1 the intrinsic number bⱼ in T:81–85 is finite under E alone. I-V is the same conclusion under V alone. In each case every bin in T:59 contains at most bⱼ eligible rational values uniformly in m.
H:3  II. With either finiteness hypothesis the bin lemma gives N(m) ≤ 9 bⱼ ⌊s^(1/j)⌋ + (3/2)(3^w−1) simultaneously for every j≥1 and m≥1, without a class-group or rank bound. No maximality of the generator is assumed.
H:4  III. Write n=g+1≥1, Aₙ=2^16807·n^6, T₀(x)=x, T_{i+1}(x)=2^{T_i(x)}, Cₙ=T₅(Aₙ). Let eₙ be the supremum over squarefree s and individual bins for j=n of the number of distinct projected z from T:117–123 for a≠0 using all generators satisfying the length bound in those fields. We use eₙ≤bₙ and the SUFFICIENT implication
H:5     9 eₙ + (3/2)·3^(3^n) ≤ Cₙ  ⇒  N(m) ≤ Cₙ m^(1/n) for every m≥1.
H:6  For this implication use the stronger occupancy estimate directly. Split p|s at 3^n. At most 3^n small primes cost a factor 3 each, every remaining factor costs at most p^(1/n). No numerical upper bound on eₙ or bₙ other than finiteness is asserted. In particular at n=4 the dimension is 15, ε=1/360, C=−320. Distinguish arbitrary exponents from a specified coefficient.

Here E and V denote alternative hypotheses. EV denotes E and TV denotes V. H:9. We use the following dictionary and the numbered hypothesis excerpts at the end. No proof of either hypothesis is asserted. In V the normal crossings reference is V:284.

Dictionary. All applications have base ℚ, identity modification, rational points and degree bound one. Schemes and module sheaves are ordinary algebraic varieties and their sheaves where used. Projective has its usual closed-immersion meaning. Line means invertible. Tensor denotes the sheaf tensor product. Big is section growth as in E:350–352, also used by V. Crossing means a product of distinct parameters from a regular system, with the empty product allowed. HasNormalCrossings means étale locally Crossing. Canonical denotes the top exterior power of Kähler differentials, its rank fixed to the dimension for E. LineOf(D,B) means an invertible sheaf with a section cutting out the effective Cartier divisor D. Log canonical is their tensor product. For a chosen representative of an isomorphism class transport the presentations or metrics across an isomorphism. AlgPt means a geometric point. FieldOfDefinition is minimal by inclusion among descended intermediate fields. supp of a local point is its closed-point image.
E admits finite affine patch descriptions on the isomorphism locus, with the usual finite equations, coordinates for section data and model. Coverage grants existence of the code for each well-formed problem, with no need to compute that code here. The cut chooses one patch and an equation. Its exceptional set includes the complement and the equation's vanishing locus. The only consequence used is proper closedness and Correct for the SAME problem. The positive-intercept solver is not an admission. Fibre values are taken in one basis per generating list. The absolute projective logarithmic height over a number field sums the log max of the ordinary absolute values over all embeddings, subtracts Σ min ord times log norm at finite primes and divides by the field degree. A zero vector is assigned zero. Model contact counts a place once, by extension over the valuation ring away from the excluded finite places.
V uses the same normalizations, minimal-field and normalized discriminant definitions E:409–419. V.Good excludes the places over S₀. CountingModel is a proper model over the S₀-integers with the specified generic fibre. The metric model of a line is over all integers. In the formula, w.mult counts a complex pair twice. A metric scale is the positive norm of the selected local basis vector. IsOrder takes the order of a fibre vector divided by a generating model frame. A Weil height must agree up to a uniform bounded error for all geometric points and their fields of definition, even when the conclusion uses only rational points. The model target for V is the closure of the generic boundary. No extra exceptional set, intersection-theory heuristic, or unstated numerical height bound is granted.

## Projection argument

T:55  Fix j≥1, put t=j+1, ε=1/(18jt), C=−64t. For m≥1 put K=⌊m^(1/j)⌋≥1. For z=A/H in (0,1) reduced, B=H−A, write R for the product of primes in ABH outside 6m. Call a rational point eligible when
T:56
T:57      H ≤ 2²⁴ m³,             R³ ≤ 2⁴⁸ A B H.                      (3)
T:58
T:59  The second inequality is exactly log H−log R ≥ −16 log 2−(1/3)log(z(1−z)). There is no implicit constant. Partition (0,1) into K half-open bins with endpoints i/K. I prove that each bin contains at most bⱼ eligible rationals, uniformly in m. Here is the precise definition of bⱼ and the geometry proving it finite from the hub.
T:60
T:61  **Threefold.** On V=(ℙ¹)³ take the nine coordinate divisors at 0,1,∞ with coefficient one. Blow up the three points (a,a,a), a=0,1,∞, with reduced total boundary. Next blow up the strict small diagonal, keeping just the reduced inverse image of the preceding boundary. Denote this smooth projective threefold by X, boundary by D, first exceptionals pulled back by E (their sum), second exceptional by F, pullback of O(1,1,1) by J. The orders matter. The first blowups have coefficient 2+1−3=0 to K+D. Near a corner with three local parameters x,y,z the chart x,y/x,z/x meets the strict diagonal in y/x=z/x=1. It meets just the exceptional component, transversely at x=0. Elsewhere the diagonal misses the boundary. Thus the second smooth center has codimension two, is not contained in the boundary, and blowing up preserves simple normal crossings while adding F to K+D. In particular
T:62
T:63      K_X+D ≃ J+F.                                                (4)
T:64
T:65  The same charts work over ℤ including 2 and 3. D has support the inverse image of the original boundary, so no new finite contact is charged merely for meeting F. The proper model given by these blowups and its inverse boundary can be used with empty exclusions.
T:66
T:67  **Explicit generators and metric.** Write [Uᵢ:Vᵢ] for each factor. Let W consist of (UᵢVₖ−UₖVᵢ) times either coordinate of the remaining factor for all pairs. Let P add to W all six Uᵢ(Vₖ−Uₖ)Vₗ with distinct indices. W generates the diagonal ideal twisted by J, as seen in any common affine chart near equality. Off the diagonal a minor times an available coordinate is nonzero. Modulo the diagonal ideal the extra sections restrict to U(V−U)V, with three simple roots. Thus P generates the corner ideal twisted by J. In the displayed blowup chart the diagonal ideal pulls back to x times the ideal of the strict diagonal (and analogously in the other charts). After removal of the common exceptional factors the lists generate J−E−F and J−E respectively. This proves the identity also at their intersection.
T:68
T:69  Use h for absolute logarithmic projective max height and h_J=Σ h(zᵢ), via Segre. Present (4) by J⊗(J−E) minus (J−E−F), i.e. the Segre product with P minus W, and the error by J minus the trivial list. Outside the centers this gives exactly
T:70
T:71      h_{K+D} = h_J + h(P)−h(W).
T:72
T:73  At every finite place the difference of the two local log maxima is nonnegative because W⊂P, using the same raw representatives. For three rationals in one bin, not all equal, put Vᵢ=1. The maximum of W at infinity is positive and ≤1/K. The maximum of P is at least the geometric mean of the six zᵢ(1−zₖ), namely (∏ zᵢ(1−zᵢ))^(1/3). Therefore
T:74
T:75      h(P)−h(W) ≥ log K + (1/3) Σ log(zᵢ(1−zᵢ)).                (5)
T:76
T:77  The endpoint terms cancel those in (3). This is why all three corner corrections and the third coordinate are present.
T:78
T:79  **Instantiation.** Use X^t over ℚ with the sum of the pulled boundaries, f the identity, error the exterior product of J on the t blocks, and the tensor products of the lists above. It is smooth, projective and geometrically integral of dimension 3t. The error line is big by pulling back the (r+1)^(3t) independent monomials of multidegree r. Differential determinants give the exterior product of (4). Use a finite affine cover or one nonempty affine patch away from the centers. The E declarations below give coverage, and prescribed_correct gives a proper cut at this integer C, degree cap 1 and positive rational ε. Uniqueness of the lift is automatic. Each tuple has minimal field ℚ, log root discriminant zero. Contact is one log p per prime meeting the union, regardless of how many coordinates meet it. In particular it is ≤log(6m)+Σ log Rᵢ. The argument uses only the prescribed-intercept theorem.
T:80
T:81  Define bⱼ to be the largest cardinality of a finite T⊂ℚ∩(0,1) such that **every** ordered tuple in T^(3t) having no all-equal block of three strictly violates
T:82
T:83      Σ_blocks (h_J + h(P)−h(W)) ≤ contact + ε Σ_blocks h_J + C.   (6)
T:84
T:85  Here contact is log rad of the product of the reduced AᵢBᵢHᵢ. This definition is independent of solver padding, m, twists and any class-group input. Singletons qualify vacuously. Each violating tuple lifts inside the EV cut. Its projection to V^t lies in the image of that proper closed set. This image is closed by properness and has dimension <3t, so adjoining all block diagonals still gives a proper closed subset. On the affine chart take any nonzero polynomial vanishing there. If its maximum individual degree is d, no grid with |T|>d lies inside, by univariate interpolation one variable at a time. This proves bⱼ≤d<∞. The grid includes repetitions. Blocks where all three entries coincide were covered by the adjoined diagonals, never evaluated by (5).
T:86
T:87  TV alone also suffices for finiteness. The V theorem below uses a proper counting model, positive real tolerance, degree cap at least one, a proper Z containing the boundary and then a real intercept for each pair of Weil heights. The same integral generated line bundles with the reciprocal max of generating coordinates as the basis norm give continuous conjugation-invariant metrics. In a local frame the formula at a finite place uses minus the minimum valuation of generator coordinates in the selected fibre basis (one generator is a model unit in a model frame). At infinity it uses the log max, so tensor differences give precisely these Weil heights. Use ε/2. Rational violations of (6) off Z then have Σh_J < 2(C_TV−C)/ε, hence only finitely many projections by elementary rational height finiteness. Add their projections before interpolation.
T:88
T:89  **Bin lemma.** For a test tuple from a bin, (3) and (5) give per block at least log K−48 log 2 after subtracting the three log Rᵢ. For the full tuple the left side of (6) minus contact and the ε-term is therefore at least
T:90
T:91      (t/j−1−9tε) log m − (1+48+72ε)t log 2 − log 6 > −64t.
T:92
T:93  Indeed K≥m^(1/j)/2, t/j−1−9tε=1/(2j), 72ε≤4, and log 6<3 log 2<3. This includes m=1. Thus the bin itself witnesses the definition of bⱼ for every finite subset, proving the asserted bound. The total number of eligible rationals is at most bⱼ⌊m^(1/j)⌋. Only this lemma uses a height grant.
T:113  Direct application to all cubic fields at once
T:114
T:115  Let F be a cubic counted by N(m), D=|Δ_F|. The local different bound dᵥ≤eᵥ−1+eᵥv_p(eᵥ) gives v_p(D)≤2 away from 2,3, ≤3 at 2, ≤5 at 3, by the partitions of the local degree three. For this bound pass to the maximal unramified local subextension and differentiate a uniformizer's Eisenstein polynomial. The nonzero derivative terms have distinct valuations mod e, so the leading term bounds the different. Thus D divides 54s².
T:116
T:117  In the real Minkowski metric Σ|σx|², counting both complex embeddings, the integer lattice has covolume √D. The trace functional has norm √3 and image a nonzero subgroup of ℤ. Its kernel lattice in the plane has area ≤√(3D) by the spacing of the trace layers. A centered square of side 4D^(1/4) in orthonormal coordinates has area >4√(3D), so contains a nonzero trace-zero integer θ of length ≤3D^(1/4). It generates since the degree is prime. Write its polynomial T³−aT−b, with b≠0, |a|=|Tr θ²|/2≤5D^(1/2), |b|≤27D^(3/4). With I the index of its power order,
T:118
T:119      U=4a³,    V=27b²,    U−V=Δ_F I².
T:120
T:121  If a=0 then θ³=b. For p∤s unramifiedness forces 3|v_p(b). The nonzero cube classes supported on s have (3^w−1)/2 lines (the sign is a cube). Passing from b to its square or multiplying by a rational cube gives the same set of at most three embedded root fields. This pays at most 3(3^w−1)/2 even if a different choice of θ was available.
T:122
T:123  Otherwise let G=gcd(U,V)>0, M=max(|U|,V,|U−V|)≤2¹⁵D^(3/2). Send v=V/U to z=v, 1/v or v/(v−1) according as 0<v<1, v>1 or v<0. Then the three positive numbers |U|,V,|U−V|, divided by M, are 1,z,1−z in some order. The denominator H=M/G≤2²⁴s³. If v is the same for two cubics, (b′/b)²=(a′/a)³. With λ=(b′/b)/(a′/a) one has a′=λ²a, b′=λ³b. Rational scaling gives the same three roots up to that multiple, so at most three embedded fields per v and nine per z.
T:124
T:125  The essential cancellation including nonmaximal generators is
T:126
T:127      R G divides 6⁴ |ab| I,           R taken outside 6s.         (7)
T:128
T:129  Indeed put u=v_p(G), d=v_p(D). The valuation of |ab|I is at least the sum of the nonnegative ceilings of (u−v_p(4))/3, (u−v_p(27))/2, (u−d)/2. For p>3 and d≤2 this is ≥u (for u≥3 use 4u/3−1, check 0,1,2 directly). If also p∤s and u>0 it is ≥⌈4u/3⌉≥u+1. For u=0 a contact outside 6s divides one of a,b,I by the discriminant identity. At 2 and 3 the respective losses from 4u/3 are at most 2/3+3/2 and 3/2+5/2. This proves (7), without assuming I=1. Now
T:130
T:131      |ab|I ≤ M^(4/3) (z(1−z))^(1/3) / √D,
T:132      R/H ≤ 6⁴ M^(1/3) (z(1−z))^(1/3) / √D ≤ 2¹⁶ (z(1−z))^(1/3).
T:133
T:134  The first line uses exponents 1/3,1/2,1/2 on the three sizes, all at least 1/3. This proves (3) at m=s. Applying the bin lemma proves H:3, including the embedding factor. Taking j=n and splitting 3^w at 3^n gives H:5 when using the actual bin sizes.

## Hypothesis excerpts

These numbered extracts specify the assumptions and the normalizations. They are provided as text.

~~~text
E. Exact problem, heights and solver clauses
E:250  /-- Degree of the field generated by the family over ℚ (returns 0 if infinite). -/
E:251  def jointDegree (x : ι → K) : ℕ :=
E:252    Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
E:253
E:254  open Classical in
E:255  /-- Absolute logarithmic projective height, computed as Mathlib's height over the
E:256  field generated by the entries, divided by the degree of that field. The zero family
E:257  is assigned height 0. -/
E:258  def projectiveHeight (x : ι → K) : ℝ :=
E:259    let F := IntermediateField.adjoin ℚ (Set.range x)
E:260    if h : (Set.range x).Finite ∧ NumberField F then
E:261      letI : NumberField F := h.2
E:262      let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
E:263      Height.logHeight y / jointDegree x
E:264    else 0

E:350  def Big (π : X ⟶ sp k) (L : X.Modules) : Prop :=
E:351    ∃ d : ℕ, topologicalKrullDim X = d ∧
E:352      ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * dimensionOfSections π (tensorPow L n)

E:360  /-- Product of distinct members of a regular system of parameters. -/
E:361  def Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
E:362    ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
E:363      Function.Injective z ∧
E:364      IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
E:365      ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
E:366      ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

E:409  structure FieldOfDefinition (x : AlgPt π) where
E:410    F : IntermediateField k (AlgebraicClosure k)
E:411    num : NumberField F
E:412    finite : Module.Finite k F
E:413    desc : Pt π F
E:414    extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val
E:415    minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
E:416      spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E
E:417
E:418  def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
E:419    Real.log |NumberField.discr F| / Module.finrank ℚ F

E:432  /-- Canonical bundle with exterior rank fixed by the Krull dimension. -/
E:433  def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
E:434    IsLine K ∧ ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧
E:435      IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n
E:436
E:437  def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
E:438    ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)
E:439
E:440  def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
E:441    letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
E:442    Classical.epsilon (IsLogCanonicalBundle π D)

E:476  structure ReductionModel (π : X ⟶ Sp K) where
E:477    S : Finset (FinPlace K)
E:478    Y : Scheme.{0}
E:479    model : Y ⟶ Sp (countingBase S)
E:480    proper : IsProper model
E:481    j : X ⟶ Y
E:482    pb : IsPullback j π model (Sp.map (countingBase S).val.toRingHom)

E:638  structure Generator (Y : Scheme.{0}) where
E:639    L : Y.Modules
E:640    line : IsLine L
E:641    n : ℕ
E:642    s : Fin n → Γ(L, ⊤)
E:643    gen (y : Y) : ∃ i, Generates L (s i) y trivial
E:644
E:645  variable {Y : Scheme.{0}}
E:646
E:647  /-- Presentation of a line bundle as a difference pos - neg of generated
E:648  ones (additive notation). -/
E:649  structure Presentation (L : Y.Modules) where
E:650    pos : Generator Y
E:651    neg : Generator Y
E:652    presents : Nonempty (tensor L neg.L ≅ pos.L)
E:653
E:654  section
E:655  variable (G : Generator Y) {R : Type} [CommRing R] (y : Y.pt R)
E:656
E:657  /-- Values of the generating sections in a fibre basis. -/
E:658  def Generator.values (e : FixedRank.Fibre G.L y.hom ≃ₗ[R] R) : Fin G.n → R :=
E:659    fun i => e (FixedRank.value (G.s i) y.hom le_rfl)
E:660
E:661  /-- The allowed lists of coordinates. -/
E:662  def Generator.valueLists : Set (List R) :=
E:663    {vs | ∃ e, vs = List.ofFn (G.values y e)}
E:664
E:665  end
E:666
E:667  variable {F : Type} [Field F] [CharZero F]
E:668
E:669  /-- Absolute logarithmic projective height of a list of algebraic numbers. -/
E:670  def coordHeight (vs : List F) : ℝ :=
E:671    OAI.NumberTheory.Transcendence.Arith.projectiveHeight vs.get
E:672
E:673  /-- Absolute logarithmic projective height, using a choice of coordinates.
E:674  For algebraic fields only. -/
E:675  def Generator.height (G : Generator Y) (y : Y.pt F) : ℝ :=
E:676    coordHeight (Classical.epsilon (· ∈ G.valueLists y))
E:677
E:678  /-- Presented height, for algebraic fields. -/
E:679  def Presentation.height {L : Y.Modules} (P : Presentation L) (y : Y.pt F) : ℝ :=
E:680    P.pos.height y - P.neg.height y

E:776  /-- Model with closed target.
E:777  Inherits the finite set `S` of excluded finite places. -/
E:778  structure ModelContact (π : X ⟶ Sp k) (D : Set X)
E:779      extends OAI.NumberTheory.Vojta.Geometry.ReductionModel π where
E:780    target : Set Y
E:781    closed : IsClosed target
E:782    preimage : j ⁻¹' target = D
E:783
E:784  namespace ModelContact
E:785
E:786  /-- Nonexcluded contact. The existence test for a lift uses the
E:787  valuation subring (localization at w). -/
E:788  def hit (m : ModelContact π D)
E:789      {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : FinPlace F) : Prop :=
E:790    w.comap (π.pt x).toRingHom ∉ m.S ∧
E:791    ∃ y : m.Y.pt (w.valuation F).valuationSubring,
E:792      y.map (w.valuation F).valuationSubring.subtype = m.j.pt x ∧ y.support ∈ m.target

E:919  def Contact (π : X ⟶ Sp K) (D : Set X) :=
E:920    ModelContact π D ⊕ Homogeneous π D

E:929  def hit (t : Contact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
E:930    Sum.elim (fun m => m.hit x w) (fun m => m.hit x w) t

E:936  def count (t : Contact π D) (x : X.pt F) : ℝ :=
E:937    (∑ᶠ w : FinPlace F, if t.hit x w then Real.log w.asIdeal.absNorm else 0) /
E:938      Module.finrank ℚ F

E:949  /-- The mathematical problem represented by the input. `X` is the variety,
E:950  `f : Y ⟶ X` the projective modification, `D` the divisor. Use one or more
E:951  affine patches of `X` in the isomorphism locus, of which at least one is nonempty.
E:952  (In the purely projective case take `f` the identity and for example any finite
E:953  affine open cover of `X`.) -/
E:954  structure Problem where
E:955    K : Type
E:956    [field : Field K]
E:957    [nf : NumberField K]
E:958    X : Scheme.{0}
E:959    π : X ⟶ sp K
E:960    proper : IsProper π
E:961    smooth : Smooth π
E:962    integral : IsIntegral X
E:963
E:964    D : X.IdealSheafData
E:965    /-- The divisor has normal crossings étale locally. -/
E:966    nc : ∀ x, ∃ (U : Scheme.{0}) (p : U ⟶ X), Etale p ∧
E:967      ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)
E:968    err : X.Modules
E:969    line : IsLine err
E:970    big : Big π err
E:971
E:972    Y : Scheme.{0}
E:973    f : Y ⟶ X
E:974    integralY : IsIntegral Y
E:975    projective : OAI.NumberTheory.Vojta.Projective (f ≫ π)
E:976
E:977    patches : List (Patch π)
E:978    iso_over : ∀ p ∈ patches, IsIso (f ∣_ p.U)
E:979    nonempty : ∃ p ∈ patches, (p.U : Set X).Nonempty
E:980
E:981    hKD : Presentation (pb f (FixedRank.logCanonicalBundle π D))
E:982    hA : Presentation (pb f err)
E:983    contact : Contact π D.support
E:984
E:985    b : ℕ
E:986    ε : ℚ
E:987    degree_pos : 1 ≤ b
E:988    eps_pos : 0 < ε
E:989

E:1011  /-- For each eligible point, evaluate the section heights at its unique lift
E:1012  and the truncated count and discriminant in its field of definition. -/
E:1013  def Problem.Correct (P : Problem) (Z : Set P.X) (C : ℤ) : Prop :=
E:1014    ∀ (x : AlgPt P.π), supp x.val ∉ Z → supp x.val ∉ P.D.support →
E:1015    ∀ (F : FieldOfDefinition x), Module.finrank P.K F.F ≤ P.b →
E:1016      (∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val) ∧
E:1017      ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val →
E:1018        P.hKD.height y ≤
E:1019          P.contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F + (P.ε : ℝ) * P.hA.height y + C
E:1020
E:1021  /-- The cut is valid (patch index resolves, exceptional set is proper closed)
E:1022  and correct with the given integer. -/
E:1023  def Problem.Solved (P : Problem) (α : P.K) (e : Cut) (C : ℤ) : Prop :=
E:1024    ∃ p : Patch P.π, P.patches[e.1]? = some p ∧
E:1025      let Z := P.exception α p e.2
E:1026      IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C

E:1034  /-- Every geometric problem admits a finite encoding. -/
E:1035  theorem coverage (P : Problem) : ∃ α u, P.Encoded α u := by

E:1048  /-- In positive dimension, compute a proper exceptional set for any given integer constant. -/
E:1049  theorem prescribed_correct :
E:1050    ∃ f : Input × ℤ →. Cut, Partrec f ∧
E:1051      ∀ u (P : Problem) (α : P.K), P.Encoded α u →
E:1052        0 < topologicalKrullDim P.X →
E:1053        ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C := by

V. Independent alternative grant
V:192  def Good (M : CountingModel π) (w : Primes F) : Prop :=
V:193    ∀ v ∈ M.S₀, w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 F)) ≠ v.asIdeal
V:194
V:195  abbrev dvr (w : Primes F) := (w.valuation F).valuationSubring
V:196
V:197  def Hit (M : CountingModel π) (D : Set X) (x : Pt π F) (w : Primes F) : Prop :=
V:198    Good M w ∧ ∃ y : sp (dvr w) ⟶ M.Y,
V:199      spMap (dvr w).subtype ≫ y = x.val ≫ M.j ∧ supp y ∈ closure (M.j '' D)
V:200
V:201  def logAbsoluteNorm (w : Primes F) := Real.log w.asIdeal.absNorm
V:202
V:203  def count (M : CountingModel π) (D : Set X) (x : Pt π F) : ℝ :=
V:204    (∑ᶠ w, if Hit M D x w then logAbsoluteNorm w else 0) / Module.finrank ℚ F

V:206  structure Model (π : X ⟶ sp k) (L : X.Modules) where
V:207    Y : Scheme.{0}
V:208    base : Y ⟶ sp (𝓞 k)
V:209    proper : IsProper base
V:210    j : X ⟶ Y
V:211    genericFibre : IsPullback j π base (spMap (algebraMap (𝓞 k) k))
V:212    ext : Y.Modules
V:213    line : IsLine ext
V:214    ident : pb j ext ≅ L
V:215
V:216  /-- Use arbitrary bases at stalks, hence also in fibres. -/
V:217  abbrev StalkCoordinates (L : X.Modules) := ∀ x, stalk L x ≃ₗ[O x] O x
V:218
V:219  /-- Value of a section. -/
V:220  def value {E : Type} [CommRing E] [IsLocalRing E] (b : StalkCoordinates L) {U : X.Opens}
V:221      (s : Γ(L, U)) (x : sp E ⟶ X) (hx : supp x ∈ U) : E :=
V:222    Scheme.stalkClosedPointTo x (b _ (germ L s _ hx))
V:223
V:224  attribute [local instance high] NormedField.toNormedCommRing ValuationRing.isLocalRing in
V:225  /-- A continuous Hermitian metric at infinity. Scale is norm of the basis vector.
V:226  Continuity means continuity of the norm in local frames in the usual topology
V:227  (on affines: pointwise convergence on the ring). -/
V:228  structure Hermitian (π : X ⟶ sp k) (b : StalkCoordinates L) where
V:229    scale : (sp ℂ ⟶ X) → ℝ
V:230    pos : ∀ x, 0 < scale x
V:231    conj : ∀ x, scale (spMap (starRingEnd ℂ) ≫ x) = scale x
V:232    continuous (U : X.Opens) (s : Γ(L, U)) (frame : ∀ x hx, Generates L s x hx)
V:233        (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i y ∈ U)
V:234        (σ : sp ℂ ⟶ sp k) :
V:235      letI : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
V:236      ContinuousOn (fun p : R →+* ℂ =>
V:237        let x := spMap p ≫ i
V:238        scale x * ‖value b s x (hi _)‖) {p | (spMap p ≫ i) ≫ π = σ}
V:239
V:240  abbrev Kv (w : Primes F) := w.adicCompletion F
V:241  abbrev valV (w : Primes F) : Valuation (Kv w) (WithZero (Multiplicative ℤ)) := Valued.v
V:242  abbrev Ov (w : Primes F) := (valV w).valuationSubring
V:243
V:244  def restrictSection (m : Model π L) {U : m.Y.Opens} (s : Γ(m.ext, U)) :
V:245      Γ(L, m.j ⁻¹ᵁ U) :=
V:246    ((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom).app U s
V:247
V:248  def Extends (m : Model π L) (x : Pt π F) (w : Primes F) (y : sp (Ov w) ⟶ m.Y) : Prop :=
V:249    spMap (Ov w).subtype ≫ y = spMap (algebraMap F (Kv w)) ≫ x.val ≫ m.j
V:250
V:251  /-- Order of a nonzero fibre vector in the model lattice: for any local
V:252  frame at the reduction (its value generates the lattice), the vector divided
V:253  by that value has the given order. Valuation multiplicative, exp(−1)
V:254  on a uniformizer. -/
V:255  def IsOrder (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
V:256      (w : Primes F) (a : F) (n : ℤ) : Prop :=
V:257    ∀ y, Extends m x w y →
V:258      ∀ (U : m.Y.Opens) (_ : supp y ∈ U) (s : Γ(m.ext, U))
V:259        (_ : ∀ z hz, Generates m.ext s z hz),
V:260      ∃ hx, valV w (algebraMap F (Kv w) (a / value b (restrictSection m s) x.val hx)) =
V:261        WithZero.exp (-n)
V:262
V:263  def ord (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) (w : Primes F) (a : F) :=
V:264    Classical.epsilon (IsOrder m b x w a)
V:265
V:266  def formula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (x : Pt π F) (a : F) : ℝ :=
V:267    ((∑ᶠ w, logAbsoluteNorm w * ord m b x w a) -
V:268      (∑ w : InfinitePlace F, w.mult *
V:269        Real.log (H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖))) /
V:270      Module.finrank ℚ F
V:271
V:272  /-- Absolute logarithmic Weil height, up to bounded error. -/
V:273  def Weil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
V:274    ∃ (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (C : ℝ),
V:275      ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |h x - formula m b H P.desc 1| ≤ C

V:281  theorem truncated_height_inequality :
V:282    ∀ {K : Type} [Field K] [NumberField K]
V:283      (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
V:284      (D : X.IdealSheafData) (_ : HasNormalCrossings D)
V:285      (A : X.Modules) (_ : IsLine A) (_ : Big π A)
V:286      (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
V:287      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
V:288        ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
V:289          ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
V:290            supp x.val ∉ Z → Module.finrank K P.F ≤ r →
V:291            h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C := by
~~~

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING conclusions

The bin and projection arguments give the embedded cubic count with the extended supremum.

### CONDITIONAL inputs

Either degree-one height hypothesis with the stated dictionary gives finiteness.

### UNEXPLORED BRIDGE

Price the occupancy in actual bins uniformly.

### NEGATIVE REGISTER

A finite but unspecified exceptional degree supplies no prescribed tower coefficient.

### DO-NOT-REDO

Keep the pure branch and the embedding factor.

```yaml
completion_record:
  version: 2
  proved: "The bin and projection arguments give the embedded cubic count with the extended supremum."
  open_assumptions: "Either degree-one height hypothesis with the stated dictionary gives finiteness."
  hunches: "Price the occupancy in actual bins uniformly."
  refuted: "A finite but unspecified exceptional degree supplies no prescribed tower coefficient."
  do_not_redo: "Keep the pure branch and the embedding factor."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Price the occupancy in actual bins uniformly."
  audit_needed: "Review any stronger conclusions separately."
  next_attack: "Price the occupancy in actual bins uniformly."
  deliverables_sha256: {}
```

</details>
