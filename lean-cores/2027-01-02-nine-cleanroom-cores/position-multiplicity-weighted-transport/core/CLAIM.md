# Exact cover and one choice per indexed descriptor

In one finite catalog let d range over tags including both the old public block description and the alternative index. Each tag has a finite set of positions with one anchor and a directed link relation reaching every position from that anchor. Each position has its own type of numerical states, possibly empty. A record family is a multiset of states at every position of every tag. There is no bound on cardinalities in this definition.

For each tag and each name coordinate x the catalog gives natural hit(d,x), top(d,x) and a natural roots(d), with top(d,x) ≤ roots(d). Each tag has at least one positive hit. For each channel a there are integers flux(d,a) and mark(a,x). Require the following local identities.

    hit(d,x) = top(d,x) + Σ_a flux(d,a) mark(a,x).

A record family is admitted if linked positions have equal cardinalities and, writing k(d) for cardinality at the anchor,

    Σ_d k(d) roots(d) = 1,
    Σ_d k(d) flux(d,a) = 0 for each a.

For every such family and x, the total weighted hit equals the total weighted top and is at most one. There is a unique function assigning to each tag either absence or one state at every position whose flattening gives the family. Absence contributes empty multisets throughout a tag, and presence contributes the designated singletons.

The consumer restricts to an arbitrary further predicate on the full records. It gives an equivalence from admitted filtered choices with the cover property to admitted filtered record families, with forward map exactly flattening. For any finite instances for these two subtypes and any real weight function on record families, the weighted sums coincide. The statement does not ask the state types themselves to be finite.

The application uses the old preorder interval at a child as the channel. A hit is membership in the old list, top is the contribution from its old root interval, and opposite signed fluxes count old parent ports at the boundary. Mapping a port assembly to these data and proving that its remaining predicates and wiring are determined by the recovered records are separate mathematical steps.
