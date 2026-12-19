# One ordered embedding for a transverse blowup

Let k be a number field and Y a smooth integral projective variety embedded by a fixed ordered tuple of sections of L. On a dense torus with coordinates x\_1,...,x\_d write P=product x\_i. In a common trivialization of L there every entry is an ordinary polynomial in the x\_i. One distinguished entry R equals P^a there for an integer a&gt;0. It vanishes along a closed boundary set E. The reduced boundary is strict normal crossings over k. Choose two distinct labelled smooth boundary divisors meeting transversely, with their whole scheme intersection Z contained in E. Allow Z to be empty or disconnected. At every point, all incident labels are distinct members of a common regular coordinate system. Assume the finite list of two-generated ideals to be tracked is locally of the form (unit times a monomial in these parameters, unit times another such monomial). For each ideal give each label its fixed signed difference of exponents. Assume that earlier required invertible ideals stay in the list or are pulled back directly.

## The common block

A single ordered block of polynomials on the torus, containing a literal nonnegative power of P, can be chosen before every chart, pivot and residue field so that the graph closure of its projective map in the old embedding times a projective space is the blowup of Z. The ordered products of old and new entries give a closed embedding there. One distinguished product is a positive power of P on the torus and vanishes above E. Both new charts for every component of the centre have the same exceptional order vector, namely the sum of the two replaced vectors. Each chart retains the other relevant old labels, and nothing is modified off the centre. Here the order vectors refer to the displayed generators pulled back and any common monomial cancelled, not just to the radicals of the ideals.

If Z is empty append \[1\]. Otherwise choose homogeneous generators over k for its homogeneous ideal in the ambient embedding. For m&gt;=2 at least the maximum degree, multiply every degree-j generator by all coordinate words of length m-j and add R^m. The latter belongs to the ideal sheaf since Z is reduced. In a coordinate chart a pure power of the invertible coordinate recovers each local generator after trivializing. Thus the block has base ideal exactly I\_Z, restricts to polynomials and contains P^{am}. Locally the polynomial algebra on the block maps onto the Rees algebra by sending variables to the corresponding generators times a degree-one variable. The degree-l kernel consists of the relations among the l-fold products. The Rees algebra embeds in a polynomial ring over the chart domain, hence the relative projective spectrum is the integral graph closure, already determined by the dense torus. The block map after removing the exceptional factor is regular. Taking the ordered products gives the closed product embedding by the Segre map. The distinguished product restricts to P^{a(m+1)} and has divisor (m+1) times the pullback divisor of R minus the exceptional divisor. Each exceptional component occurs in that pullback at least once, so vanishing over E persists.

## Both charts

Locally write x,y for the two central parameters. Substitute x=w, y=w v or y=w, x=w v. In the first chart the strict x divisor disappears and the strict y divisor uses v, and conversely in the second chart. Each job gets the same sum on w in both charts. Subtracting a common factor preserves the differences. All other coordinates persist, so strict normal crossings and previous invertibility are preserved. For a check take the pair (x^2,y^3) at the origin. On the x chart it becomes (1,w v^3) after cancellation and on the y chart (v^2,w). The ideal in the second chart is still nonprincipal at its origin. No assertion of termination or global choice of initial model is included.

<details>
<summary>Scope and verification</summary>

### LOAD-BEARING PROVED

One ordered block realizes the blowup, and the exceptional order vector is the same in both charts.

### CONDITIONAL inputs

The embedded smooth model, power section and transverse labelled parameters are inputs.

### UNEXPLORED BRIDGE

Iterate the construction with a decreasing invariant on the outstanding pairs.

### NEGATIVE REGISTER

A single move need not principalize the pair of a square and a cube.

### DO-NOT-REDO

Track the displayed generators with multiplicity through both charts.

~~~yaml
completion_record:
  version: 2
  proved: "One ordered block realizes the blowup, and the exceptional order vector is the same in both charts."
  open_assumptions: "The embedded smooth model, power section and transverse labelled parameters are inputs."
  hunches: "Iterate the construction with a decreasing invariant on the outstanding pairs."
  refuted: "A single move need not principalize the pair of a square and a cube."
  do_not_redo: "Track the displayed generators with multiplicity through both charts."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
  research_leverage: "Iterate the construction with a decreasing invariant on the outstanding pairs."
  audit_needed: "Track the displayed generators with multiplicity through both charts."
  next_attack: "Iterate the construction with a decreasing invariant on the outstanding pairs."
  deliverables_sha256: {}
~~~

</details>
