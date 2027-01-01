# Equality wires and fixed cuts in characteristic zero

## C1

Assume that in every finite dimension N there is a modular tensor functional over ℚ on real Euclidean N-space whose induced distance is the Euclidean distance. The same assumption is made for both conclusions below. It is independent of the coefficient field.

Let F be any field of characteristic zero. Fix a finite loopless incidence graph G with a nonempty edge set. Parallel edges are distinct. Fix a finite set C of subsets of its vertices, and natural numbers b and k. Suppose that every U in C has at least b edges with exactly one endpoint in U, and that k + 1 < √b in ℝ.

There is a natural number N such that for every natural n ≥ N and every natural t, the following implication holds. Give each of the two ends of every edge an independent label in Fin n. The equality tensor is 1 when the labels match on each edge and 0 otherwise. For every U in C, split the ends according to whether their incident vertex belongs to U. A summand for U may be any tensor whose matrix for that split has rank at most t over F. If the equality tensor belongs to the affine Zariski closure over F of the sums of one such summand per U, then n^k < t.

Closure means satisfaction of every polynomial equation over F that vanishes on all those sums. The threshold precedes the choice of t. The set C may be empty and different vertex subsets may yield the same split of ends. No price or flat on F is assumed.

For every field K of characteristic zero, the grid consequence is the following. For each natural k there exist a fixed square grid of side h and a threshold N such that for every n ≥ N its contraction with edge alphabet Fin n has no border circuit of size at most n^k in the degree-component model over the algebraic closure of K. The growing family with side and alphabet size both n belongs to VNP over K, does not belong to VP over K and has no polynomial border-circuit bound in that model.

The closed Lean propositions quantify over fields in Type. The conditional theorems cutForField, gridHard and gridForField give the cut and grid conclusions for fields in any universe. The grid witness uses fixed-grid hardness over the bottom subfield of K.
