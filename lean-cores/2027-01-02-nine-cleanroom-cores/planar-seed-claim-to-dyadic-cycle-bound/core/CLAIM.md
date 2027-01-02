# Frozen.Statement

If the planar crossing is not built in the sense below, then the dyadic cycle lower bound holds.

For each natural width n let X be the set of quadruples x = (x₀,x₁,x₂,x₃) in Fin(2^n). Let D(x) be the integer 1 when x₀ = x₂ and x₁ = x₃, and 0 otherwise. Natural numbers include zero.

## Planar crossing

An integer array F on X is thin at slack η and width n if there exist a real θ in [0,1] and six natural lengths ab, bc, cd, da, ac, bd with

    ab, cd ≤ 2^((θ+η)n)
    bc, da ≤ 2^((1−θ+η)n)
    ac, bd ≤ 2^(ηn).

The same witnesses must permit four Boolean functions A, B, C, E such that F(x) is the sum over i,j,k,l,r,s in the finite ranges of lengths ab,bc,cd,da,ac,bd respectively of the indicator that all four values

    A(x₀,l,i,r), B(x₁,i,j,s), C(x₂,j,k,r), E(x₃,k,l,s)

are true. All four functions accept the full visible alphabet in their first argument and the indicated finite ranges in their other arguments.

For a finite set S of integer arrays on X, an integer array Z is near at tolerance ε if there is one element u of the real linear span of S such that |Z(x)−u(x)| ≤ ε for every x. The rational near span is the rational linear span of all such Z, with each Z cast coordinatewise to the rationals.

The planar crossing is built if for every real η > 0 and every real B, for all sufficiently large natural n there exists a finite set S of at most 2^(ηn) integer arrays on X, each thin at slack η and width n, such that D cast to the rationals belongs to the rational near span at tolerance 2^(−Bn).

## Dyadic cycle lower bound

A signed table t at width n has natural parameters p ≤ n and h. Its entries t(v,x,i,j) lie in {−1,0,1}, for v in Fin 4, x in Fin(2^n), i in Fin(2^p), and j in Fin(2^(n−p)). Its real contraction T(x) is the following sum divided by 2^h.

    ∑ i,k in Fin(2^p) and l,j in Fin(2^(n−p)),
        t(0,x₀,i,l) t(1,x₁,i,j) t(2,x₂,k,j) t(3,x₃,k,l)

The bound says there exist a real δ > 0 and a natural C such that for arbitrarily large natural n, for every natural J ≤ 2^(δn), no pair consisting of a family of J signed tables at width n and an integer array Z on X satisfies the simultaneous inequalities

    |D(x)/2^(Cn) − ∑ a in Fin J, Tₐ(x) − Z(x)| ≤ 1/2^(2Cn)    for every x in X.

Each table has its own p and h. The cardinality comparisons are in the reals. The implication uses the negation of the entire planar crossing assertion as its hypothesis.
