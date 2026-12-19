# A local obstruction and uniform auxiliary coordinates

## A singular pivot and its two charts

Work over a number field on the open set xybt ≠ 0. Include the projective coordinate hyperplanes in the arrangement and use the base chart h = 1. A packet for a flat W records t and a list spanning the linear equations of W in the base. In this chart the initial embedding and the target include a unit and recover the affine coordinates. A prefix g contributes the two entries [t,g]. We form the ordered products and take the algebra of their ratios to a fixed product entry in the function field. These local descriptions follow by dividing the homogeneous words by the appropriate pure h power. All linear factors here depend only on the base.

Let n=3, D=r≥2, base x,y,b, p=x−1 and L consist of r copies of p. Schedule every distinct nonempty flat of codimension at least two of the coordinate and p arrangement in inclusion order. No auxiliary blocks. Near x=b=1,y=t=0 on the affine chart, only p=y=0 among these flats passes through the point. Use y for its packet pivot, so ratios include p/y and t/y. For all other packets take a member nonzero there and invert the product s of these members and xb. Use the constant pivots from the initial embedding and target. For the first prefix use p and for all subsequent prefixes t, after removing common factors in the function field. The raw pivot is nonzero in the field. Changing a single tensor index recovers every factor ratio, and conversely products give all entries.

The normalized ratio ring localized at s has precisely generators y, v=p/y, z=t/p, w=p²/t, a=b−1, 1/s. Indeed t/y=vz and pⁱ/t=p^(i−2)w for i≥2, x=1+yv, b=1+a, t=yvz. Its sole relation before localization is zw=yv. Invert z to eliminate w and use independence of y,v,z,a by the rational inverse. The relation ideal is z-saturated since zw−yv is primitive irreducible. At the origin s is a unit, the quotient has dimension four and tangent dimension five. Thus unrefined simultaneous smoothness fails for this geometric input. No reachability in a separate dynamical process is assumed.

On that localized open take one auxiliary block [xybt,xyb·py] before the full pencil. Its ratio is [z:y]. On the z chart y=zu and w=uv, with free z,u,v,a. On the y chart z=yu and v=uw, with free y,u,w,a. Cancel inside the function field using the rational inverses, localizing at the substituted s. The target product up to a unit is respectively z³u²v and y³u²w. The opposite last ratio p^(r−2)w is respectively z^(r−2)(uv)^(r−1) and y^(r−2)u^(r−2)w^(r−1). At value −1 each is transverse to all passing coordinate branches by differentiating in a factor with positive exponent. This repairs these local charts for every r≥2.

## A common tuple in dimension three

Work over any number field K with a nonzero F∈K[x,y]. Set P=xyt. In the prescribed case H is a given ordered polynomial tuple of length four whose last entry is P. Otherwise H is absent. No construction of the model below is assumed beyond the listed hypotheses.

Write U for Spec K[x,y,t,1/P]. Suppose Y is a smooth integral projective threefold containing U densely, with the following data over K.

1. A map π to projective three-space extending [1,x,y,t], with inverse image of the coordinate torus exactly U.
2. Strict normal crossings for the **reduced** union of the complement E of U and the closure of the graph t+F=0 on U. Branches are strict over K, including at non-rational closed points.
3. A closed projective embedding j with a linear coordinate β nowhere zero on U.
4. In the prescribed case, a regular projective map η extending the four given rows H on U.

Seven ordered auxiliary polynomials suffice, with one literal power of P, to give a closed immersion by the resulting ordered Segre map including π. The tuple is chosen before any pivot or residue field.

Write j into projective N-space. First work over the algebraic closure. E has dimension at most two. In that projective space take the union of

* j(E) and the closure of the lines through the images of distinct geometric points of E,
* the embedded **full projective tangent spaces of Y** at the geometric points of E.

The first family of lines has parameter dimension at most 2+2 and the incidence with points on each line adds one. The second family consists of projective 3-spaces over a set of dimension at most two. Its incidence is projective over E, using the tangent spaces of the smooth embedding. Thus the closed union Z has dimension at most five. Including tangent directions normal to E matters even on its smooth locus. The construction of Z descends to K by taking the closures of these K-incidences.

Choose six linear forms l₁,…,l₆ with no simultaneous zero on Z. Indeed, for a fixed point, simultaneous vanishing has codimension six in the space of six-tuples of linear forms. The bad incidence has dimension at most that of this parameter space minus one. Its image is closed by projectivity of Z. The open complement has a K-point since K is infinite. This also works if N is small. The tuple is chosen once for every geometric point at once.

The linear system [β,l₁,…,l₆] has no base point on Y. Call its map λ. Its projection centre misses every indicated secant line, so λ separates distinct boundary points. The centre also misses every embedded projective tangent space there, so the differential on the full tangent space at every boundary point is injective. Explicitly the linear map on the vector space over an embedded tangent space has zero kernel, and remains injective modulo the source line and its image line. Inside U the projection π is already an isomorphism onto the coordinate torus. A boundary point and a torus point have different π-images. These facts suffice for (λ,π), even if λ alone identifies torus points.

Over the algebraic closure this map is proper, injective on closed points and injective on tangent spaces. All closed fibres are empty or have one point and dimension zero. The locus of positive-dimensional fibres is closed by properness and would have a closed point if nonempty. Thus the map is quasi-finite and proper, hence finite. The tangent kernel at a nonempty closed fibre is zero. Its local Artin algebra has zero cotangent space, so Nakayama kills its maximal ideal. The fibre algebra is the ground field. On an affine open of the target the ring map to the finite algebra now has zero cokernel by Nakayama at every maximal ideal. Its kernel is the ideal of the closed image. This proves a closed immersion, which descends by faithful flatness. Adding η as a graph preserves that property by separatedness. Apply Segre in the order η, λ, π, omitting η for the other case.

### Clearing denominators and counting entries

Use β to trivialize on U. The six functions lᵢ/β lie in K[x,y,t,1/P]. Choose one n≥0 clearing all their powers of P in the denominator. Take

    G = [Pⁿ, Pⁿ l₁/β, …, Pⁿ l₆/β]

as polynomials in the first three variables of x,y,t,w with Pw=1. The first polynomial is Pⁿ before reduction modulo any relation. The inverse torus variable is unused. The new tuple represents λ on U because P is invertible there. In the prescribed case retain the four rows in their original order and multiply each successively by the seven G entries. The fourth block includes P^(n+1). Multiplying the resulting list W by [1,x,y,t] row by row gives exactly the 4·4·7 slots. With W=G there are 4·7 slots. G depends on the original field, request and model, and precedes all pivots and all residue fields. The compression uses one terminal extension of H.

## Pivots and strict branches

For T=K[x,y,t,1/P] and each pivot, let zᵢ be the ordered product sections in this torus frame and w₀ the chosen entry. If w₀=0 in T, density gives an empty chart. Otherwise for width m the ring S=K[Z₀,…,Z_{m−1}] maps onto the chart algebra A with kernel I, normalized pivot one. Density injects A into T[1/w₀] by Zᵢ↦zᵢ/w₀. The four ratios varying just π give the normalized coordinates on the base. Multiply their product by an ordinary homogenization of t+F in these slots, allowing extra padding by the first slot. Its reduced zero locus on this chart is the stated boundary together with the closed graph. The factors are regular and on U padding is by a unit.

A is a smooth affine K-algebra of dimension three, hence formally smooth. At any maximal M of S over I with residue field k, the localized conormal map I/I²→Ω(S/K)⊗A is split injective. A section of S/I²→A exists by formal smoothness. Subtract that section after reduction from the natural map to S/I². The difference is a K-derivation into I/I² inducing a left inverse on the conormal classes. The differential projection has this conormal image as kernel and Ω(A/K) as target, with zero cokernel. Tensoring at k retains the splitting. The conormal image is the span N of the gradients of I over k and has dimension m−3. The quotient by N has dimension three.

Choose one equation in the local ring for each passing strict branch. Clear each denominator outside M and lift its numerator to S. They lie in M, and the gradients modulo N of the resulting list L are independent. Indeed each changes by an invertible scalar at the point, and the cotangent fibre is identified with the maximal ideal modulo its square since the residue extension is finite separable. The new rank is dim N+length L. In the regular local domain each chosen element is prime by smoothness of its component. The primes are pairwise nonassociated. The radical of the boundary ideal is their intersection, which is their product by successive prime divisibility, also for the empty list.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

The auxiliary ratio resolves the two local charts. Six linear forms and a fixed coordinate give the simultaneous threefold presentation.

### CONDITIONAL inputs

The projection argument uses the prescribed smooth projective model, strict boundary, embedding and extended rows.

### UNEXPLORED BRIDGE

Construct one simultaneous model with this data before choosing any pivot.

### NEGATIVE REGISTER

The unrefined ratio ring at the vertex has tangent dimension five in dimension four.

### DO-NOT-REDO

Check all pivots, including empty charts, with the same ordered tuple.

~~~yaml
completion_record:
  version: 2
  proved: "The auxiliary ratio resolves the two local charts. Six linear forms and a fixed coordinate give the simultaneous threefold presentation."
  open_assumptions: "The projection argument uses the prescribed smooth projective model, strict boundary, embedding and extended rows."
  hunches: "Construct one simultaneous model with this data before choosing any pivot."
  refuted: "The unrefined ratio ring at the vertex has tangent dimension five in dimension four."
  do_not_redo: "Check all pivots, including empty charts, with the same ordered tuple."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Construct one simultaneous model with this data before choosing any pivot."
  audit_needed: "Check all pivots, including empty charts, with the same ordered tuple."
  next_attack: "Construct one simultaneous model with this data before choosing any pivot."
  deliverables_sha256: {}
~~~

</details>
