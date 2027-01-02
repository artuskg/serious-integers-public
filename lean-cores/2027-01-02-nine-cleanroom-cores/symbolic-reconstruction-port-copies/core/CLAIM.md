# One-round reconstruction with physical dart involutions

For a finite set of tags d, let each tag prescribe an inhabited finite set of positions, an anchor and directed links from which every position is reachable from the anchor. Each position has its own type of states. The input has a multiset of states per tagged position. There is no multiplicity bound. An index distinguishing two alternatives with the same table is part of the tag.

Use finite sets of name coordinates x and channels a. At each tag the following data are fixed before the input is chosen.

* Nonnegative integer hits at each x with at least one positive hit.
* A nonnegative integer number of roots and a nonnegative integer top at each x bounded by that number of roots.
* Signed integer flux at each channel and shared signed marks by channel and coordinate. For every d,x require hit(d,x) = top(d,x) + Σₐ flux(d,a) mark(a,x).

Require equal input cardinalities along each link. For anchor multiplicities k(d) require Σ_d k(d) roots(d) = 1 and Σ_d k(d) flux(d,a) = 0 for each channel. These three tests constitute admission.

Each tag also has finitely many numbered ordinary ports assigned to its positions. Its source keys are pairs (x,u) with u a natural number. Require positive hit at that x in the same tag and distinct source keys within that tag. Specify a demanded key at each port. Each port has a separate physical dart at every occurrence of its position, indexed by the full multiset cardinality. Stubs are outside this matching.

The conclusion for every admitted input includes all of the following.

1. The total weighted hit at each x equals the total weighted top and is at most one. There is a unique way to choose absence or one state per position at each tag so that absences flatten to empty multisets and present choices flatten to singletons giving the input.
2. Source keys on the actual physical darts are injective. This is a conclusion across all tags and copies.
3. Let an arbitrary directed predicate test two darts given the full record family. Two darts match if distinct, each demands the other's source key and the predicate holds both ways. If each dart separately has some match, there exists exactly one involution matching all physical darts.

The consumer allows any additional record predicate. It gives an equivalence between the admitted, covered, locally matchable indexed choices passing that predicate and the admitted physical multiset families with an actual matching involution passing the predicate. The forward map has exactly the flattened records. Finite weighted sums agree for every real weight on these records.

The application uses preorder intervals to produce hits, roots, tops and channel balance from the old local tests. Exterior ports use old named darts. Internal replacement ports can use a fixed old member and disjoint numbers for the prescribed replacement ends. Parsing, topology, partition and arithmetic budgets are separate from this theorem.
