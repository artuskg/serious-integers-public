import Wave17_M94_Quartic78_Dim2Subadditivity_FreyCollapse_And_TypeII78

/-! # Module 94 · Importing signatures and positive controls -/

set_option autoImplicit false
set_option maxHeartbeats 2200000

section
noncomputable section
namespace Wave17.M94
namespace Order
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation K Γ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord w a ≤ ord w b ↔ w b ≤ w a :=
  le_iff (w := w) (a := a) (b := b) (ha := ha) (hb := hb)
example (w : Valuation K Γ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord w a < ord w b ↔ w b < w a :=
  lt_iff (w := w) (a := a) (b := b) (ha := ha) (hb := hb)
example (w : Valuation K Γ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord w (a*b) = ord w a + ord w b :=
  mul (w := w) (a := a) (b := b) (ha := ha) (hb := hb)
example (w : Valuation K Γ) : ord w 1=0 :=
  one (w := w)
example (w : Valuation K Γ) (a : K) : ord w (-a)=ord w a :=
  neg (w := w) (a := a)
example (w : Valuation K Γ) {a : K} (ha : a≠0) (n : ℕ) :
    ord w (a^n) = n • ord w a :=
  pow (w := w) (a := a) (ha := ha) (n := n)
example (w : Valuation K Γ) {a b c : K} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (e : a+b=c) :
    (ord w a=ord w b ∧ ord w b≤ord w c) ∨
    (ord w a=ord w c ∧ ord w c≤ord w b) ∨
    (ord w b=ord w c ∧ ord w c≤ord w a) :=
  triangle (w := w) (a := a) (b := b) (c := c) (ha := ha) (hb := hb) (hc := hc) (e := e)
example (w : Valuation K Γ) {a b : K} (ha : a≠0) (hb : b≠0) :
    ord w (a/b)=ord w a-ord w b :=
  div (w := w) (a := a) (b := b) (ha := ha) (hb := hb)
example (w : Valuation K Γ) {a : K} (ha : a≠0) (l : List K)
    (hn : ∀ b ∈ l, b≠0) (eq : a+l.sum=0) : ∃ b ∈ l, ord w b ≤ ord w a :=
  competing (w := w) (a := a) (ha := ha) (l := l) (hn := hn) (eq := eq)
example (w : Valuation K Γ) [CharZero K] (small : w 2<1) : ord w (3:K)=0 :=
  three (w := w) (small := small)
example (w : Valuation K Γ) (l : List K) (hn : ∀ a∈l, a≠0)
    (eq : l.sum=0) : Tied (l.map (ord w)) :=
  tropical (w := w) (l := l) (hn := hn) (eq := eq)
example {G : Type*} [LE G] (x a : G) (l : List G) :
    (∃ b ∈ a::l, b≤x) ↔ a≤x ∨ ∃ b ∈ l, b≤x :=
  exists_compete (G := G) (x := x) (a := a) (l := l)
end Order
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
example {x : L} (tx : Transcendental F x) {p : F[X]} (pn : p≠0) :
    aeval x p≠0 :=
  polynomial_ne (x := x) (tx := tx) (p := p) (pn := pn)
example {x y : L} (tx : Transcendental F x) (A B : F)
    (curve : y^2=x^3+algebraMap F L A*x+algebraMap F L B) (p q : F[X])
    (nonzero : p≠0 ∨ q≠0) : aeval x p+aeval x q*y≠0 :=
  affine_ne (x := x) (y := y) (tx := tx) (A := A) (B := B) (curve := curve) (p := p) (q := q) (nonzero := nonzero)
example {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ) (n : ℕ) : w (n:L)≤1 :=
  ordinary (Γ := Γ) (w := w) (n := n)
end Wave17.M94
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example {x u : L} (tx : Transcendental F x)
    (p : F⟮u⟯[X]) (pn : p≠0) (rel : aeval x p=0) : Transcendental F u :=
  gauss_parameter (x := x) (u := u) (tx := tx) (p := p) (pn := pn) (rel := rel)
example (w : Valuation L Γ) (v : AbsoluteValue F ℝ) (u : L) (H : gaussAt w v u)
    (T : F) (g : Γ) (step : ℕ) (vt : w (algebraMap F L T)=g^step)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v T)^n) :
    ∀ a:F,a≠0 → ∃ n:ℤ,w (algebraMap F L a)=g^((step:ℤ)*n) :=
  gauss_grid (w := w) (v := v) (u := u) (H := H) (T := T) (g := g) (step := step) (vt := vt) (grid := grid)
example (w : Valuation L Γ) (D : Derivation F L L) (r : Γ) {a:L}
    (h : bounded w D r a) (n : ℕ) : bounded w D r (a^n) :=
  bounded_pow (w := w) (D := D) (r := r) (a := a) (h := h) (n := n)
example (w : Valuation L Γ) (D : Derivation F L L) (r : Γ) {a:L}
    (h : bounded w D r a) : w (D a/a)≤r :=
  log_bound (w := w) (D := D) (r := r) (a := a) (h := h)
example [CharZero L] (w : Valuation L Γ) (g : Γ) {n m : ℕ} (npos : n≠0)
    (v2 : w 2=g^n) {x:L} (xn : x≠0) (eq : n • Order.ord w x=m • Order.ord w 2) :
    w x=g^m :=
  weight_of_order (w := w) (g := g) (n := n) (m := m) (npos := npos) (v2 := v2) (x := x) (xn := xn) (eq := eq)
example (w : Valuation L Γ) {a:L} (an:a≠0) (val : w a=1) : Order.ord w a=0 :=
  ord_unit (w := w) (a := a) (an := an) (val := val)
end Wave17.M94
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation L Γ) (D : Derivation F L L) (rate : Γ)
    (S : Subfield L) (base : ∀ a∈S, bounded w D rate a)
    (b c z : L) (mb : b∈S) (mc : c∈S) (eq : z^2+b*z+c=0)
    (zi : w z≤1) (bi : w b≤1) (sep : w (2*z+b)=1)
    (dz : w (D z)≤rate) :
    ∀ f∈(S⟮z⟯).toSubfield, bounded w D rate f :=
  etale_quadratic (w := w) (D := D) (rate := rate) (S := S) (base := base) (b := b) (c := c) (z := z) (mb := mb) (mc := mc) (eq := eq) (zi := zi) (bi := bi) (sep := sep) (dz := dz)
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
namespace Residue
example (w:Valuation L Γ) (a:L) : Near w a a :=
  refl (w := w) (a := a)
example (w:Valuation L Γ) {a b:L} (h:Near w a b) : Near w b a :=
  symm (w := w) (a := a) (b := b) (h := h)
example (w:Valuation L Γ) {a b c:L} (ab:Near w a b) (bc:Near w b c) : Near w a c :=
  trans (w := w) (a := a) (b := b) (c := c) (ab := ab) (bc := bc)
example (w:Valuation L Γ) {a b c d:L} (ab:Near w a b) (cd:Near w c d) : Near w (a+c) (b+d) :=
  add (w := w) (a := a) (b := b) (c := c) (d := d) (ab := ab) (cd := cd)
example (w:Valuation L Γ) {a b c d:L} (ab:Near w a b) (cd:Near w c d) (bi:w b≤1) (ci:w c≤1) :
    Near w (a*c) (b*d) :=
  mul (w := w) (a := a) (b := b) (c := c) (d := d) (ab := ab) (cd := cd) (bi := bi) (ci := ci)
example (w:Valuation L Γ) (a b:w.valuationSubring) :
    IsLocalRing.residue _ a=IsLocalRing.residue _ b ↔ Near w (a:L) (b:L) :=
  red_eq (w := w) (a := a) (b := b)
example (w:Valuation L Γ) {a b:L} (h:Near w a b) (hb:w b=1) : w a=1 :=
  norm (w := w) (a := a) (b := b) (h := h) (hb := hb)
end Residue
end Wave17.M94
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
namespace Residue
variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
example (w:Valuation L Γ) (g:Γ) {a b:L} {i j:ℕ} (u:w a≤g^i) (v:w b≤g^j) : w (a*b)≤g^(i+j) :=
  term_mul (w := w) (g := g) (a := a) (b := b) (i := i) (j := j) (u := u) (v := v)
example (w:Valuation L Γ) (g:Γ) {a:L} {i:ℕ} (u:w a≤g^i) (n:ℕ) : w (a^n)≤g^(i*n) :=
  term_pow (w := w) (g := g) (a := a) (i := i) (u := u) (n := n)
example (w:Valuation L Γ) (g:Γ) (n:ℕ) : w (n:L)≤g^0 :=
  term_int (w := w) (g := g) (n := n)
end Residue
end Wave17.M94
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
example (w:Valuation L Γ) (q:Γ) (qp:0<q) (ql:q<1)
    (S:Subfield L) (z:L) (P:S[X]) (mon:P.Monic) (deg:P.natDegree=8) (rel:aeval z P=0)
    (wz:w z=q^(13:ℤ)) (grid:∀ a∈S,a≠0 → ∃ n:ℤ,w a=q^(8*n))
    (f:L) (hf:f∈(S⟮z⟯).toSubfield) (unit:w f=1) : ∃ a:S, w (a:L)=1 ∧ Residue.Near w f (a:L) :=
  ramified_unit (w := w) (q := q) (qp := qp) (ql := ql) (S := S) (z := z) (P := P) (mon := mon) (deg := deg) (rel := rel) (wz := wz) (grid := grid) (f := f) (hf := hf) (unit := unit)
end Wave17.M94
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.TypeII
open Wave16.M93.ValuedChart
variable {F L Γ:Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w:Valuation L Γ) (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (D:Derivation F L L)
    (M:Subfield L) (U π σ:L) (mπ:π∈M) (H:gaussAt w v U) (g:Γ) (gp:0<g) (gl:g<1)
    (v2:w 2=g^8) (vπ:w π=g) (vσ:w σ=g^7) (dU:Residue.Near w (D U/σ) (U^2))
    (dπ:Residue.Near w (D π/(π*σ)) (U^2)) (base:∀ a∈(F⟮U⟯).toSubfield,a∈M)
    (bounds:∀ a∈M,bounded w D (g^7) a ∧ (a≠0 → ∃ n:ℤ,w a=g^n))
    (descend:∀ b∈M,w b=1 → ∃ a∈F⟮U⟯, w a=1 ∧ Residue.Near w b a) (f:L) (mf:f∈M) (nf:f≠0) :
    ∃ (n:ℤ) (p q:F[X]), w f=g^n ∧
      (∀ i,w (algebraMap F L (p.coeff i))≤1 ∧ w (algebraMap F L (q.coeff i))≤1) ∧
      w (aeval U p)=1 ∧ w (aeval U q)=1 ∧ Residue.Near w (f/π^n) (aeval U p/aeval U q) ∧
      Residue.Near w (D f/(f*σ)) (U^2*((n%2:ℤ)+aeval U p.derivative/aeval U p-aeval U q.derivative/aeval U q)) :=
  leading (w := w) (v := v) (na := na) (D := D) (M := M) (U := U) (π := π) (σ := σ) (mπ := mπ) (H := H) (g := g) (gp := gp) (gl := gl) (v2 := v2) (vπ := vπ) (vσ := vσ) (dU := dU) (dπ := dπ) (base := base) (bounds := bounds) (descend := descend) (f := f) (mf := mf) (nf := nf)
end Wave17.M94.TypeII
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
namespace Quartic
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]
example (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (t d h z:L)
    (ht:t^4=2) (hh:3*d^2-h-2*t*(t^2*(1+t^2))=0)
    (hz:3*z^2+6*((1+t^2+t)*d+t^2*(1+t^2))*z-d*(h-4*t*(t^2*(1+t^2)))+6*(1+t^2)*t*d^2=0)
    (v2:w 2=g^8) (vt':w t=g^2) (vd':w d=g^7) (vh':w h=g^17) (vz:w z≤g^12) :
    Residue.Near w ((z/t^6)^2+z/t^6) (1+1/(d*t^5/h)) :=
  artin_schreier (w := w) (g := g) (gp := gp) (gl := gl) (t := t) (d := d) (h := h) (z := z) (ht := ht) (hh := hh) (hz := hz) (v2 := v2) (vt' := vt') (vd' := vd') (vh' := vh') (vz := vz)
end Quartic
end Wave17.M94
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94
namespace TypeII
variable {F L Γ : Type} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (D:Derivation F L L) (x z k:L)
    (eq:z^2+2*x*z-(x-3)*k-6*x-8=0) (key:x^2+2*x+2-k=0)
    (dx:D x=2*(x+z)) (dz:D z=3*x^2+2-2*(x+z)) (dk:D k=4*(x+1)*(x+z))
    (v2:w 2=g^8) (vx':w x=g^4) (vz':w z=g^6) (vk':w k=g^13) :
    let T:=k^8/8192;let X:=64*x/k^4;let Z:=512*z/k^6
    let U:=4*x*z/k^2;let π:=k^5/256;let σ:=k^3/16
    Residue.Near w (T*X^2) 1 ∧ Residue.Near w (Z^2) (X^3) ∧
    Residue.Near w (U^2) X ∧ Residue.Near w (8*z/(x*k^2)) U ∧
    Residue.Near w (D U/σ) (U^2) ∧ Residue.Near w (D π/(π*σ)) (U^2) :=
  residue_coordinates (w := w) (g := g) (gp := gp) (gl := gl) (D := D) (x := x) (z := z) (k := k) (eq := eq) (key := key) (dx := dx) (dz := dz) (dk := dk) (v2 := v2) (vx' := vx') (vz' := vz') (vk' := vk')
end TypeII
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
namespace Quartic
example {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (t c e d z y b : K)
    (nt : t≠0) (nc : c≠0) (ne : e≠0) (nd : d≠0) (nz : z≠0) (ny : y≠0) (nb : b≠0)
    (ht : t^4=2) (hc : Order.ord w c=0) (he : Order.ord w e=0)
    (e1 : 2*t^3*c*d + 2*t^2*c*z + 2*t*c*d^2 + 2*e*d*z + -(d^3) + z^2 = 0)
    (e2 : 2*t^3*c + 2^2*t*c*d + 2*e*z + -(3*d^2) + b = 0)
    (e3 : -(t^4*c^2) + -(2*3*t^2*d) + -(3*c*d^2) + -(d^3) + -(2^3*d) + y^2 = 0)
    : 8 • (Order.ord w (2:K)+Order.ord w y-Order.ord w d) ≤ 5 • Order.ord w (2:K) ∨ 8 • (Order.ord w b-Order.ord w z) ≤ 5 • Order.ord w (2:K) :=
  bounds (K := K) (Γ := Γ) (w := w) (small := small) (t := t) (c := c) (e := e) (d := d) (z := z) (y := y) (b := b) (nt := nt) (nc := nc) (ne := ne) (nd := nd) (nz := nz) (ny := ny) (nb := nb) (ht := ht) (hc := hc) (he := he) (e1 := e1) (e2 := e2) (e3 := e3)
end Quartic
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
namespace Target
example {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (d q z b f : K)
    (nd : d≠0) (nq : q≠0) (nz : z≠0) (nb : b≠0) (nf : f≠0)
    
    (e1 : -(d) + q + -(2) = 0)
    (e2 : -(d^2*q) + 2^2*q*z + z^2 = 0)
    (e3 : -(2^2*q) + -(2*z) + b = 0)
    (e4 : -(3*d^2) + -(2^2*d) + 2^2*z + f = 0)
    : 4 • (Order.ord w b-Order.ord w d) ≤ 5 • Order.ord w (2:K) ∨ 4 • (Order.ord w f-Order.ord w z) ≤ 5 • Order.ord w (2:K) :=
  bounds (K := K) (Γ := Γ) (w := w) (small := small) (d := d) (q := q) (z := z) (b := b) (f := f) (nd := nd) (nq := nq) (nz := nz) (nb := nb) (nf := nf) (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4)
end Target
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
namespace TypeII
example {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (x y z k b f j l : K)
    (nx : x≠0) (ny : y≠0) (nz : z≠0) (nk : k≠0) (nb : b≠0) (nf : f≠0) (nj : j≠0) (nl : l≠0)
    
    (e1 : -(x^3) + -(2*x) + y^2 + -(2) = 0)
    (e2 : -(3*x^2) + f + -(2) = 0)
    (e3 : -(x) + b + 3 = 0)
    (e4 : -(x) + l + -(1) = 0)
    (e5 : 2*x*z + -(2*3*x) + z^2 + -(k*b) + -(2^3) = 0)
    (e6 : 2^3*x + 2*z + -(3*k) + j + 2^2 = 0)
    (e7 : -(x^2) + -(2*x) + k + -(2) = 0)
    : 8 • (Order.ord w f-Order.ord w y) ≤ 7 • Order.ord w (2:K) ∨ 8 • (Order.ord w j-Order.ord w z) ≤ 7 • Order.ord w (2:K) ∨ 8 • (2 • Order.ord w (2:K)+Order.ord w l+Order.ord w y-Order.ord w k) ≤ 7 • Order.ord w (2:K) :=
  bounds (K := K) (Γ := Γ) (w := w) (small := small) (x := x) (y := y) (z := z) (k := k) (b := b) (f := f) (j := j) (l := l) (nx := nx) (ny := ny) (nz := nz) (nk := nk) (nb := nb) (nf := nf) (nj := nj) (nl := nl) (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7)
end TypeII
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
  [LinearOrderedCommGroupWithZero Γ]
namespace Quartic
example (w : Valuation L Γ) (small : w 2<1) (D : Derivation F L L) (T:F) (root : T^4=2) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(-1)*x+(0))
    (dx : D x=2*y) (dy : D y=3*x^2+(-1)) :
    ∃ u ∈ ({-(algebraMap F L T)^2 + x - 1, -(algebraMap F L T)^2*((algebraMap F L T)^2 + 1) + y - (-(algebraMap F L T)^2 + x - 1)*((algebraMap F L T)^2 + (algebraMap F L T) + 1)} : Set L), w (2:L)^5 ≤ w (D u/u)^8 :=
  cover (w := w) (small := small) (D := D) (T := T) (root := root) (x := x) (y := y) (tx := tx) (curve := curve) (dx := dx) (dy := dy)
end Quartic
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
  [LinearOrderedCommGroupWithZero Γ]
namespace Target
example (w : Valuation L Γ) (small : w 2<1) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(4)*x+(0))
    (dx : D x=2*y) (dy : D y=3*x^2+(4)) :
    ∃ u ∈ ({x - 2, -2*x + y} : Set L), w (2:L)^5 ≤ w (D u/u)^4 :=
  cover (w := w) (small := small) (D := D) (x := x) (y := y) (tx := tx) (curve := curve) (dx := dx) (dy := dy)
end Target
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
open Polynomial
open scoped Polynomial IntermediateField
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
  [LinearOrderedCommGroupWithZero Γ]
namespace TypeII
example (w : Valuation L Γ) (small : w 2<1) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(2)*x+(2))
    (dx : D x=2*y) (dy : D y=3*x^2+(2)) :
    ∃ u ∈ ({y, -x + y, x^2 + 2*x + 2} : Set L), w (2:L)^7 ≤ w (D u/u)^8 :=
  cover (w := w) (small := small) (D := D) (x := x) (y := y) (tx := tx) (curve := curve) (dx := dx) (dy := dy)
end TypeII
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
namespace Target
example {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (d q z b f : K)
    (nd : d≠0) (nq : q≠0) (nz : z≠0) (nb : b≠0) (nf : f≠0)
    
    (e1 : -(d) + q + -(2) = 0)
    (e2 : -(d^2*q) + 2^2*q*z + z^2 = 0)
    (e3 : -(2^2*q) + -(2*z) + b = 0)
    (e4 : -(3*d^2) + -(2^2*d) + 2^2*z + f = 0)
    (unit : 3 • Order.ord w (2:K)+Order.ord w z=3 • Order.ord w d) : 4 • Order.ord w d=7 • Order.ord w (2:K) ∧ 4 • Order.ord w z=9 • Order.ord w (2:K) ∧ Order.ord w b=3 • Order.ord w (2:K) ∧ 2 • Order.ord w f=7 • Order.ord w (2:K) :=
  critical (K := K) (Γ := Γ) (w := w) (small := small) (d := d) (q := q) (z := z) (b := b) (f := f) (nd := nd) (nq := nq) (nz := nz) (nb := nb) (nf := nf) (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (unit := unit)
end Target
end Wave17.M94
end
end

section
noncomputable section
namespace Wave17.M94
namespace TypeII
example {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (small : w 2<1) (x y z k b f j l : K)
    (nx : x≠0) (ny : y≠0) (nz : z≠0) (nk : k≠0) (nb : b≠0) (nf : f≠0) (nj : j≠0) (nl : l≠0)
    
    (e1 : -(x^3) + -(2*x) + y^2 + -(2) = 0)
    (e2 : -(3*x^2) + f + -(2) = 0)
    (e3 : -(x) + b + 3 = 0)
    (e4 : -(x) + l + -(1) = 0)
    (e5 : 2*x*z + -(2*3*x) + z^2 + -(k*b) + -(2^3) = 0)
    (e6 : 2^3*x + 2*z + -(3*k) + j + 2^2 = 0)
    (e7 : -(x^2) + -(2*x) + k + -(2) = 0)
    (e8 : z+x-y=0) (unit : 2 • Order.ord w (2:K)+Order.ord w x+Order.ord w z=2 • Order.ord w k) : 2 • Order.ord w x=Order.ord w (2:K) ∧ 2 • Order.ord w y=Order.ord w (2:K) ∧ 4 • Order.ord w z=3 • Order.ord w (2:K) ∧ 8 • Order.ord w k=13 • Order.ord w (2:K) ∧ Order.ord w j=Order.ord w k ∧ Order.ord w l=0 :=
  critical (K := K) (Γ := Γ) (w := w) (small := small) (x := x) (y := y) (z := z) (k := k) (b := b) (f := f) (j := j) (l := l) (nx := nx) (ny := ny) (nz := nz) (nk := nk) (nb := nb) (nf := nf) (nj := nj) (nl := nl) (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7) (e8 := e8) (unit := unit)
end TypeII
end Wave17.M94
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (S : Subfield L) (z:L) (P:S[X]) (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (f:L) (hf:f∈(S⟮z⟯).toSubfield) : ∃ a b:S, f=(a:L)+b*z :=
  linear_pair (S := S) (z := z) (P := P) (mon := mon) (deg := deg) (rel := rel) (f := f) (hf := hf)
example (w : Valuation L Γ) (S : Subfield L) (z:L) (P:S[X])
    (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (apart : ∀ a b:S, b≠0 → w (a:L)≠w ((b:L)*z))
    (f:L) (hf:f∈(S⟮z⟯).toSubfield) (fu:w f=1) : ∃ a:S, w (a:L)=1 ∧ w (f-a)<1 :=
  unit_descends (w := w) (S := S) (z := z) (P := P) (mon := mon) (deg := deg) (rel := rel) (apart := apart) (f := f) (hf := hf) (fu := fu)
example (w : Valuation L Γ) (q:Γ) (qp:0<q) (ql:q<1)
    (S:Subfield L) (step weight:ℤ) (z:L) (wz:w z=q^weight)
    (grid:∀ a∈S, a≠0 → ∃ k:ℤ,w a=q^(step*k))
    (distinct:∀ m n:ℤ,step*m≠step*n+weight) :
    ∀ a b:S, b≠0 → w (a:L)≠w ((b:L)*z) :=
  disjoint_weights (w := w) (q := q) (qp := qp) (ql := ql) (S := S) (step := step) (weight := weight) (z := z) (wz := wz) (grid := grid) (distinct := distinct)
example (w : Valuation L Γ) (D : Derivation F L L) (rate : Γ)
    (S:Subfield L) (z:L) (P:S[X]) (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (unit:w z=1) (indep : ∀ a:S, ¬ w (z-a)<1)
    (base:∀ f∈S,bounded w D rate f) (dz:bounded w D rate z) :
    ∀ f∈(S⟮z⟯).toSubfield,bounded w D rate f :=
  residue_layer (w := w) (D := D) (rate := rate) (S := S) (z := z) (P := P) (mon := mon) (deg := deg) (rel := rel) (unit := unit) (indep := indep) (base := base) (dz := dz)
example (w:Valuation L Γ) (q:Γ) (S:Subfield L) (z:L) (P:S[X])
    (mon:P.Monic) (deg:P.natDegree=2) (rel:aeval z P=0)
    (unit:w z=1) (indep:∀ a:S,¬w (z-a)<1)
    (grid:∀ a∈S,a≠0 → ∃ n:ℤ,w a=q^n) (f:L) (hf:f∈(S⟮z⟯).toSubfield) (fn:f≠0) :
    ∃ n:ℤ,w f=q^n :=
  residue_grid (w := w) (q := q) (S := S) (z := z) (P := P) (mon := mon) (deg := deg) (rel := rel) (unit := unit) (indep := indep) (grid := grid) (f := f) (hf := hf) (fn := fn)
end Wave17.M94.Surface
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Quartic
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
example (T : F) (v : AbsoluteValue F ℝ) (root : T^4=2) (v2 : v 2=2⁻¹)
    (na : IsNonarchimedean v) (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v T)^n)
    (D : Derivation F L L) (x y : L) (curve : y^2=x^3-x) (yn : y≠0)
    (dx : D x=2*y) (dy : D y=3*x^2-1) :
    let t := algebraMap F L T
    let d := Wave16.M93.Quartic.d t x
    let H := Wave16.M93.Quartic.P t x
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w H=g^17 ∧ w d=g^7 ∧ w (D d/d)=g^5 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, w (D f/f)≤g^5) ∧
      gaussAt w v (d*t^5/H) ∧
      Residue.Near w ((Wave16.M93.Quartic.Y t x y/t^6)^2+Wave16.M93.Quartic.Y t x y/t^6) (1+1/(d*t^5/H)) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, f≠0 → ∃ n:ℤ,w f=g^n) :=
  divisor_data (T := T) (v := v) (root := root) (v2 := v2) (na := na) (grid := grid) (D := D) (x := x) (y := y) (curve := curve) (yn := yn) (dx := dx) (dy := dy)
example (T : F) (v : AbsoluteValue F ℝ) (root : T^4=2) (v2 : v 2=2⁻¹)
    (na : IsNonarchimedean v) (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v T)^n)
    (D : Derivation F L L) (x y : L) (curve : y^2=x^3-x) (yn : y≠0)
    (dx : D x=2*y) (dy : D y=3*x^2-1) :
    let t := algebraMap F L T
    let d := Wave16.M93.Quartic.d t x
    let H := Wave16.M93.Quartic.P t x
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w H=g^17 ∧ w d=g^7 ∧ w (D d/d)=g^5 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, w (D f/f)≤g^5) :=
  divisor (T := T) (v := v) (root := root) (v2 := v2) (na := na) (grid := grid) (D := D) (x := x) (y := y) (curve := curve) (yn := yn) (dx := dx) (dy := dy)
end Wave17.M94.Quartic
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Target
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
example (v : AbsoluteValue F ℝ) (v2 : v 2=2⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(4)*x+(0))
    (dx : D x=2*y) (dy : D y=3*x^2+(4)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ w (x-2)=g^7 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f)≤g^5) :=
  divisor (v := v) (v2 := v2) (na := na) (grid := grid) (D := D) (x := x) (y := y) (tx := tx) (curve := curve) (dx := dx) (dy := dy)
end Wave17.M94.Target
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.TypeII
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
example (v : AbsoluteValue F ℝ) (v2 : v 2=2⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(2)*x+(2))
    (dx : D x=2*y) (dy : D y=3*x^2+(2)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w (x^2+2*x+2)=g^13 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f)≤g^7) ∧
      (let k:=x^2+2*x+2;let z:=y-x;let U:=4*x*z/k^2;let π:=k^5/256;let σ:=k^3/16
       let T:=k^8/8192;let X₀:=64*x/k^4;let Z:=512*z/k^6
       gaussAt w v U ∧ w π=g ∧ w σ=g^7 ∧ Residue.Near w (T*X₀^2) 1 ∧ Residue.Near w (Z^2) (X₀^3) ∧
       Residue.Near w (U^2) X₀ ∧ Residue.Near w (8*z/(x*k^2)) U ∧
       ∀ f∈IntermediateField.adjoin F {x,y},f≠0 → ∃ (n:ℤ) (p q:F[X]),w f=g^n ∧
         (∀ i,w (algebraMap F L (p.coeff i))≤1 ∧ w (algebraMap F L (q.coeff i))≤1) ∧
         w (aeval U p)=1 ∧ w (aeval U q)=1 ∧ Residue.Near w (f/π^n) (aeval U p/aeval U q) ∧
         Residue.Near w (D f/(f*σ)) (U^2*((n%2:ℤ)+aeval U p.derivative/aeval U p-aeval U q.derivative/aeval U q))) :=
  divisor_data (v := v) (v2 := v2) (na := na) (grid := grid) (D := D) (x := x) (y := y) (tx := tx) (curve := curve) (dx := dx) (dy := dy)
example (v : AbsoluteValue F ℝ) (v2 : v 2=2⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D : Derivation F L L) (x y : L)
    (tx : Transcendental F x) (curve : y^2=x^3+(2)*x+(2))
    (dx : D x=2*y) (dy : D y=3*x^2+(2)) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^8 ∧ w (x^2+2*x+2)=g^13 ∧
      (∀ a, w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f ∈ IntermediateField.adjoin F {x,y}, w (D f/f)≤g^7) :=
  divisor (v := v) (v2 := v2) (na := na) (grid := grid) (D := D) (x := x) (y := y) (tx := tx) (curve := curve) (dx := dx) (dy := dy)
end Wave17.M94.TypeII
end
end

section
noncomputable section
open scoped LaurentSeries IntermediateField TensorProduct
namespace Wave17.M94.Native
open Wave16.M93 Wave16.M93.Native SharpMordellConjecture.Arithmetic KaehlerDifferential
variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective
example (x y : F⸨X⸩) (m : ℕ) (n : F) (v : AbsoluteValue F ℝ)
    (h : SmoothCurve.IsLogarithmic ((algebraMap F (field x y) n) • SmoothCurve.power F m (omega x y)) v) :
    MilnorWood.IsIntegralForm m (ring x y) ((algebraMap F F⸨X⸩ n)*differential x y^m) v :=
  integral_of_logarithmic (x := x) (y := y) (m := m) (n := n) (v := v) (h := h)
example (B C : F) (x y : F⸨X⸩) (curve : y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn : y≠0) (dxn : seriesD F x≠0) (m : ℕ) (n : F) (v : AbsoluteValue F ℝ)
    (h : MilnorWood.IsIntegralForm m (ring x y) ((algebraMap F F⸨X⸩ n)*differential x y^m) v) : SmoothCurve.IsLogarithmic ((algebraMap F (field x y) n) • SmoothCurve.power F m (omega x y)) v :=
  logarithmic_of_integral (B := B) (C := C) (x := x) (y := y) (curve := curve) (yn := yn) (dxn := dxn) (m := m) (n := n) (v := v) (h := h)
omit [CharZero F] in
example {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (x y : F⸨X⸩) (m : ℕ) (n : F⸨X⸩) (v : AbsoluteValue F ℝ) (w : Valuation F⸨X⸩ Γ)
    (base : ∀ a : F, w (algebraMap F F⸨X⸩ a) ≤ 1 ↔ v a ≤ 1)
    (frame : differential x y ≠ 0) (s : Γ)
    (rates : ∀ f ∈ field x y, w ((scaleD (differential x y)⁻¹ (seriesD F)) f / f) ≤ s)
    (cut : s^m < w (n:F⸨X⸩)) :
    ¬ MilnorWood.IsIntegralForm m (ring x y) ((n:F⸨X⸩)*differential x y^m) v :=
  reject (Γ := Γ) (x := x) (y := y) (m := m) (n := n) (v := v) (w := w) (base := base) (frame := frame) (s := s) (rates := rates) (cut := cut)
example (v : AbsoluteValue F ℝ) (v2 : v 2<1) (O : ValuationSubring F⸨X⸩)
    (base : ∀ a:F,algebraMap F F⸨X⸩ a∈O ↔ v a≤1) : O.valuation 2<1 :=
  small_two (v := v) (v2 := v2) (O := O) (base := base)
omit [CharZero F] in
example (v : AbsoluteValue F ℝ) (x y : F⸨X⸩) (m : ℕ) (n : F) (fn : differential x y≠0)
    (cover : ∀ O : ValuationSubring F⸨X⸩, (∀ a:F,algebraMap F F⸨X⸩ a∈O ↔ v a≤1) →
      ∃ u∈field x y, O.valuation (algebraMap F F⸨X⸩ n) ≤
        O.valuation (scaleD (differential x y)⁻¹ (seriesD F) u/u)^m) :
    MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ n*differential x y^m) v :=
  witness (v := v) (x := x) (y := y) (m := m) (n := n) (fn := fn) (cover := cover)
example {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {t j : Γ} (small : t≤1)
    {a b m k : ℕ} (bn : b≠0) (cover : t^a≤j^b) (cut : a*m≤b*k) :
    t^k≤j^m :=
  powers (Γ := Γ) (t := t) (j := j) (small := small) (a := a) (b := b) (m := m) (k := k) (bn := bn) (cover := cover) (cut := cut)
end Wave17.M94.Native
end
end

section
noncomputable section
namespace Wave17.M94.Quartic
open Wave16.M93.Native Wave16.M93.Quartic SharpMordellConjecture.Arithmetic
open scoped LaurentSeries IntermediateField TensorProduct
variable {F : Type} [Field F] [CharZero F]
local instance : CharZero F⸨X⸩ := charZero_of_injective_ringHom (HahnSeries.C (Γ:=ℤ) (R:=F)).injective
example (T : F) (v : AbsoluteValue F ℝ)
    (t4 : T^4=2) (v2 : v 2=(2:ℝ)⁻¹) (na : IsNonarchimedean v)
    (grid : ∀ a : F, a≠0 → ∃ k : ℤ, v a=(v T)^k)
    (x₀ y₀ : F⸨X⸩) (equation : y₀^2=x₀^3-2*x₀)
    (yn : y₀≠0) (deriv : seriesD F x₀≠0) (m k : ℕ) :
    (MilnorWood.IsIntegralForm m (ring x₀ y₀) (algebraMap F F⸨X⸩ (T^k)*differential x₀ y₀^m) v ↔ 7*m≤2*k) ∧
    (SmoothCurve.IsLogarithmic ((algebraMap F (field x₀ y₀) (T^k)) • SmoothCurve.power F m (omega x₀ y₀)) v ↔ 7*m≤2*k) :=
  threshold (T := T) (v := v) (t4 := t4) (v2 := v2) (na := na) (grid := grid) (x₀ := x₀) (y₀ := y₀) (equation := equation) (yn := yn) (deriv := deriv) (m := m) (k := k)
example (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX LocalField₄
    let y := Wave16.M93.Stratum.chartY (-2:LocalField₄) 0
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap _ _ (localRoot^k)*differential x y^m) localPlace ↔ 7*m≤2*k) ∧
    (SmoothCurve.IsLogarithmic ((algebraMap LocalField₄ (field x y) (localRoot^k)) •
      SmoothCurve.power LocalField₄ m (omega x y)) localPlace ↔ 7*m≤2*k) :=
  local_threshold (m := m) (k := k)
example :
    let x := Wave16.M93.Stratum.chartX LocalField₄
    let y := Wave16.M93.Stratum.chartY (-2:LocalField₄) 0
    localRoot^12=8 ∧ localRoot^14=8*localRoot^2 ∧
    ¬ MilnorWood.IsIntegralForm 4 (ring x y) (8*differential x y^4) localPlace ∧
    MilnorWood.IsIntegralForm 4 (ring x y) (algebraMap _ _ (localRoot^14)*differential x y^4) localPlace ∧
    SmoothCurve.IsLogarithmic ((algebraMap LocalField₄ (field x y) (localRoot^14)) •
      SmoothCurve.power LocalField₄ 4 (omega x y)) localPlace :=
  fourth_cutoff 
end Wave17.M94.Quartic
end
end

section
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Target
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
example (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX Q₂
    let y := Wave16.M93.Stratum.chartY (4:Q₂) 0
    let v := NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 5*m≤4*k) ∧
    (logTest x y m (2^k) v ↔ 5*m≤4*k) :=
  threshold (m := m) (k := k)
end Wave17.M94.Target
end
end

section
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.TypeII
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
example (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX Q₂
    let y := Wave16.M93.Stratum.chartY (2:Q₂) 2
    let v := NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) v ↔ 7*m≤8*k) :=
  threshold (m := m) (k := k)
end Wave17.M94.TypeII
end
end

section
noncomputable section
namespace Wave17.M94.Frey
variable {F K Γ : Type*} [Field F] [Field K] [Algebra F K]
  [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation K Γ) (v2 : w 2 < 1) (a₂ a₄ x y : K)
    (h₂ : w a₂ ≤ 1) (h₄ : w a₄ ≤ 1) (xn : x ≠ 0) (yn : y ≠ 0)
    (curve : y^2+x*y=x^3+a₂*x^2+a₄*x) :
    1 ≤ w ((2*y+x)/x) ∨ 1 ≤ w ((3*x^2+2*a₂*x+a₄-y)/y) :=
  cover (w := w) (v2 := v2) (a₂ := a₂) (a₄ := a₄) (x := x) (y := y) (h₂ := h₂) (h₄ := h₄) (xn := xn) (yn := yn) (curve := curve)
example (w : Valuation K Γ) (v2 : w 2<1) (δ : Derivation F K K)
    (a₂ a₄ x y : K) (h₂ : w a₂ ≤ 1) (h₄ : w a₄ ≤ 1) (xn : x≠0) (yn : y≠0)
    (curve : y^2+x*y=x^3+a₂*x^2+a₄*x)
    (dx : δ x=2*y+x) (dy : δ y=3*x^2+2*a₂*x+a₄-y) :
    ∃ u ∈ ({x,y} : Set K), 1≤w (δ u/u) :=
  logarithmic (w := w) (v2 := v2) (δ := δ) (a₂ := a₂) (a₄ := a₄) (x := x) (y := y) (h₂ := h₂) (h₄ := h₄) (xn := xn) (yn := yn) (curve := curve) (dx := dx) (dy := dy)
end Wave17.M94.Frey
end
end

section
noncomputable section
namespace Wave17.M94.Frey
open Wave16.M93.ValuedChart SharpMordellConjecture.Arithmetic KaehlerDifferential
open scoped IntermediateField TensorProduct Polynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K]
example (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (v2 : v 2<1)
    (δ : Derivation F K K) (a₂ a₄ : F) (x y : K) (tx : Transcendental F x)
    (i₂ : v a₂≤1) (i₄ : v a₄≤1)
    (curve : y^2+x*y=x^3+algebraMap F K a₂*x^2+algebraMap F K a₄*x)
    (dx : δ x=2*y+x) (dy : δ y=3*x^2+2*algebraMap F K a₂*x+algebraMap F K a₄-y) :
    ∃ O : ValuationSubring K,
      (∀ a:F, algebraMap F K a∈O ↔ v a≤1) ∧
      (∀ f∈IntermediateField.adjoin F {x,y}, O.valuation (δ f/f)≤1) :=
  divisor (v := v) (na := na) (v2 := v2) (δ := δ) (a₂ := a₂) (a₄ := a₄) (x := x) (y := y) (tx := tx) (i₂ := i₂) (i₄ := i₄) (curve := curve) (dx := dx) (dy := dy)
example (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (v2 : v 2<1)
    (δ : Derivation F K K) (a₂ a₄ : F) (x y : K) (tx : Transcendental F x) (yn : y≠0)
    (i₂ : v a₂≤1) (i₄ : v a₄≤1)
    (curve : y^2+x*y=x^3+algebraMap F K a₂*x^2+algebraMap F K a₄*x)
    (dx : δ x=2*y+x) (dy : δ y=3*x^2+2*algebraMap F K a₂*x+algebraMap F K a₄-y)
    (a : F) (m : ℕ) :
    (∀ O : ValuationSubring K, (∀ b:F, algebraMap F K b∈O ↔ v b≤1) →
      ∃ f∈IntermediateField.adjoin F {x,y}, O.valuation (algebraMap F K a)≤O.valuation (δ f/f)^m)
      ↔ v a≤1 :=
  scalar_iff (v := v) (na := na) (v2 := v2) (δ := δ) (a₂ := a₂) (a₄ := a₄) (x := x) (y := y) (tx := tx) (yn := yn) (i₂ := i₂) (i₄ := i₄) (curve := curve) (dx := dx) (dy := dy) (a := a) (m := m)
end Wave17.M94.Frey
end
end

section
noncomputable section
open scoped LaurentSeries IntermediateField TensorProduct
namespace Wave17.M94.Frey
open Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic
variable {F : Type} [Field F] [CharZero F]
example (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (v2 : v 2<1)
    (a₂ a₄ : F) (i₂ : v a₂≤1) (i₄ : v a₄≤1) (a : F) (m : ℕ) :
    let x := chartX F
    let y := chartY (shortB a₂ a₄) (shortC a₂ a₄)
    (MilnorWood.IsIntegralForm m (ring x y)
      (algebraMap F F⸨X⸩ a*differential x y^m) v ↔ v a≤1) ∧
    (SmoothCurve.IsLogarithmic ((algebraMap F (field x y) a) •
      SmoothCurve.power F m (omega x y)) v ↔ v a≤1) :=
  archive_threshold (v := v) (na := na) (v2 := v2) (a₂ := a₂) (a₄ := a₄) (i₂ := i₂) (i₄ := i₄) (a := a) (m := m)
end Wave17.M94.Frey
end
end

section
noncomputable section
namespace Wave17.M94.Models
open WeierstrassCurve SzpiroConjectureSharp.Corollaries.ConductorCount
example : IsTateForm star .typeII ∧ star.Δ=(-2240:Z₂) ∧
    star.Δ.valuation=6 ∧ 6 ∈ oggValues (star.baseChange Q₂) :=
  star_tate 
example : IsTateForm translated (.typeIStar 3) ∧
    target.Δ=(-4096:Z₂) ∧ target.Δ.valuation=12 ∧ 5 ∈ oggValues (target.baseChange Q₂) :=
  target_tate 
example : IsTateForm control .typeII ∧ control.Δ.valuation=6 :=
  control_tate 
example : (7/8:ℚ)-5/6=1/24 ∧ (7/8:ℚ)-6/12=3/8 ∧
    (5/4:ℚ)-12/12=1/4 ∧ (3/8:ℚ)≠1/4 :=
  excesses 
end Wave17.M94.Models
end
end

section
noncomputable section
namespace Wave17.M94.Models
open WeierstrassCurve SzpiroConjectureSharp.Corollaries.ConductorCount
open Wave16.M93.Stratum (short short_invariants short_normal_form)
example : conductorExponent (target.baseChange Q₂)=5 ∧ conductorExponent (target.baseChange Q₂)-2=3 :=
  target_conductor 
example : conductorExponent (star.baseChange Q₂)=6 ∧ conductorExponent (star.baseChange Q₂)-2=4 :=
  star_conductor 
example (B C:Z₂) (model:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) :
    let A:VariableChange Z₂:=⟨1,1,0,0⟩
    IsTateForm (A • short B C) .typeII :=
  control_symbol (B := B) (C := C) (model := model)
example (B C:Z₂) (model:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) :
    (short B C).Δ.valuation=6 ∧ conductorExponent ((short B C).baseChange Q₂)=6 ∧ conductorExponent ((short B C).baseChange Q₂)-2=4 :=
  control_conductor (B := B) (C := C) (model := model)
example :
    (∀ W:WeierstrassCurve Z₂,IsModelOf W (star.baseChange Q₂) → 6≤W.Δ.valuation) ∧
    (∀ W:WeierstrassCurve Z₂,IsModelOf W (target.baseChange Q₂) → 12≤W.Δ.valuation) :=
  minimal_models 
end Wave17.M94.Models
end
end

section
noncomputable section
open scoped LaurentSeries IntermediateField Polynomial
namespace Wave17.M94.Isogeny
open Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic Polynomial
example {F L : Type*} [Field F] [Field L] [CharZero L] [Algebra F L]
    (δ : Derivation F L L) (x y : L) (xn : x≠0) (eq : y^2=x^3-x)
    (dx : δ x=2*y) (dy : δ y=3*x^2-1) :
    (Ycoord x y)^2=(Xcoord x)^3+4*(Xcoord x) ∧
    δ (Xcoord x)=2*Ycoord x y ∧ δ (Ycoord x y)=3*(Xcoord x)^2+4 :=
  pullback (F := F) (L := L) (δ := δ) (x := x) (y := y) (xn := xn) (eq := eq) (dx := dx) (dy := dy)
example (m k : ℕ) :
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Series)^k*differential x y^m) (NormedField.toAbsoluteValue Q₂) ↔ 7*m≤8*k) ∧
    (logTest x y m (2^k) (NormedField.toAbsoluteValue Q₂) ↔ 7*m≤8*k) :=
  source_threshold (m := m) (k := k)
example : ¬ field x y ≤ targetField :=
  proper_image 
example :
    let S := targetField
    let E := (S⟮x⟯).toSubfield
    E=(field x y).toSubfield ∧ Module.finrank S S⟮x⟯=2 :=
  degree_two 
end Wave17.M94.Isogeny
end
end

section
noncomputable section
namespace Wave17.M94.Surface
open LangSilvermanConjecture.Arithmetic.AbelianHeights KaehlerDifferential
open scoped TensorProduct
variable {k K : Type} [Field k] [Field K] [Algebra k K]
example (A B : Derivation k K K) (ω₁ ω₂ : Ω[K⁄k])
    (frame : ∀ f, D k K f = A f • ω₁ + B f • ω₂) (u : Fin 2 → Kˣ) :
    exteriorPower.ιMulti K 2 (fun i => ((u i:K)⁻¹) • D k K (u i)) =
      coeff A B u • exteriorPower.ιMulti K 2 ![ω₁,ω₂] :=
  wedge (A := A) (B := B) (ω₁ := ω₁) (ω₂ := ω₂) (frame := frame) (u := u)
example (O : ValuationSubring K) (A B : Derivation k K K) (ω₁ ω₂ : Ω[K⁄k])
    (frame : ∀ f, D k K f = A f • ω₁ + B f • ω₂)
    (nonzero : exteriorPower.ιMulti K 2 ![ω₁,ω₂]≠0) (a : K) :
    InLogLattice O 1 (a • exteriorPower.ιMulti K 2 ![ω₁,ω₂]) ↔
      ∃ u : Fin 2 → Kˣ, O.valuation a ≤ O.valuation (coeff A B u) :=
  lattice_iff (O := O) (A := A) (B := B) (ω₁ := ω₁) (ω₂ := ω₂) (frame := frame) (nonzero := nonzero) (a := a)
example (m k : ℕ) : order m≤k ↔ 5*m≤4*k :=
  order_le (m := m) (k := k)
example :
    (Ideal.span {(2:ℤ_[2])^order 1} : Ideal ℤ_[2])^2 = Ideal.span {16} ∧
    (Ideal.span {(2:ℤ_[2])^order 2} : Ideal ℤ_[2]) = Ideal.span {8} ∧
    (Ideal.span {(16:ℤ_[2])} : Ideal ℤ_[2]) < Ideal.span {8} :=
  tensor_jump 
example : (5/4:ℚ)<7/8+7/8 ∧ (7/8:ℚ)+7/8=7/4 :=
  strict_cost 
end Wave17.M94.Surface
end
end

section
noncomputable section
namespace Wave17.M94.Surface
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
example {A a b c y j h v : G} (pos : 0<A) (H : CurveOrders A a b c y j h v) :
    let R := min (j-b) (h-c)
    8 • R ≤ 7 • A ∧ (2 • a≠A → 4 • R≤A) ∧
    (2 • a=A → 2 • y=A ∧ A≤c ∧ (c≤2 • A → 4 • R≤2 • c-A) ∧
      (2 • A<c → 4 • b=5 • A ∧ 2 • A<j)) :=
  factor_bounds (A := A) (a := a) (b := b) (c := c) (y := y) (j := j) (h := h) (v := v) (pos := pos) (H := H)
end Wave17.M94.Surface
end
end

section
noncomputable section
namespace Wave17.M94.Surface
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
example {A a₁ b₁ c₁ y₁ j₁ h₁ v₁ a₂ b₂ c₂ y₂ j₂ h₂ v₂ r s J : G}
    (pos : 0<A) (H₁ : CurveOrders A a₁ b₁ c₁ y₁ j₁ h₁ v₁)
    (H₂ : CurveOrders A a₂ b₂ c₂ y₂ j₂ h₂ v₂)
    (diff : Order.Tied [c₂,c₁,A+a₁+r,3 • A+r,2 • r])
    (quad : Order.Tied [2 • s,A+y₁+s,A+r+s,j₁+r,a₁+2 • r,2 • A+2 • r,3 • r])
    (jac : Order.Tied [J,A+y₁+2 • r,2 • A+y₁+a₁+r,4 • A+y₁+r,
      2 • A+y₁+s,A+r+j₁,A+s+j₁]) :
    let R₁ := min (j₁-b₁) (h₁-c₁)
    let R₂ := min (j₂-b₂) (h₂-c₂)
    4 • (R₁+R₂)≤5 • A ∨ 4 • (R₁+A+y₂-r)≤5 • A ∨ 4 • (R₂+A+y₁-r)≤5 • A ∨
      4 • (J-r-s)≤5 • A :=
  mixed_bound (A := A) (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) (y₁ := y₁) (j₁ := j₁) (h₁ := h₁) (v₁ := v₁) (a₂ := a₂) (b₂ := b₂) (c₂ := c₂) (y₂ := y₂) (j₂ := j₂) (h₂ := h₂) (v₂ := v₂) (r := r) (s := s) (J := J) (pos := pos) (H₁ := H₁) (H₂ := H₂) (diff := diff) (quad := quad) (jac := jac)
end Wave17.M94.Surface
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (x y:L) (tx : Transcendental F x) (eq : y^2=x^3-x) :
    d x≠0 ∧ z x y≠0 ∧ h x≠0 ∧ y≠0 ∧ j x y≠0 ∧ l x≠0 :=
  facts (x := x) (y := y) (tx := tx) (eq := eq)
example (w : Valuation L Γ) (small : w 2<1) (x y:L)
    (tx : Transcendental F x) (eq : y^2=x^3-x) :
    CurveOrders (Order.ord w 2) (Order.ord w (d x)) (Order.ord w (z x y))
      (Order.ord w (h x)) (Order.ord w y) (Order.ord w (j x y))
      (Order.ord w (4*l x*y)) (Order.ord w (l x)) :=
  curve_orders (w := w) (small := small) (x := x) (y := y) (tx := tx) (eq := eq)
omit [CharZero F] [CharZero L] in
example (D : Derivation F L L) (x y:L) (dx : D x=2*y) (dy : D y=3*x^2-1) :
    D (d x)=2*y ∧ D (z x y)=j x y ∧ D (h x)=4*l x*y :=
  differentials (D := D) (x := x) (y := y) (dx := dx) (dy := dy)
end Wave17.M94.Surface
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w : Valuation L Γ) (small : w 2<1) (D₁ D₂ : Derivation F L L)
    (x₁ y₁ x₂ y₂:L) (t₁:Transcendental F x₁) (t₂:Transcendental F x₂)
    (indep : Transcendental (IntermediateField.adjoin F {x₁,y₁}) x₂)
    (C₁ : y₁^2=x₁^3-x₁) (C₂ : y₂^2=x₂^3-x₂)
    (dx₁ : D₁ x₁=2*y₁) (dy₁ : D₁ y₁=3*x₁^2-1) (dx₂ : D₂ x₂=2*y₂) (dy₂ : D₂ y₂=3*x₂^2-1)
    (cx₁ : D₂ x₁=0) (cy₁ : D₂ y₁=0) (cx₂ : D₁ x₂=0) (cy₂ : D₁ y₂=0) :
    let r := d x₂-d x₁
    let s := z x₂ y₂-z x₁ y₁
    ∃ f g:L, f∈({z x₁ y₁,h x₁,z x₂ y₂,h x₂,r}:Set L) ∧
      g∈({z x₂ y₂,h x₂,r,s}:Set L) ∧ f≠0 ∧ g≠0 ∧
      w 2^5 ≤ w (jac D₁ D₂ f g/(f*g))^4 :=
  upper (w := w) (small := small) (D₁ := D₁) (D₂ := D₂) (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) (t₁ := t₁) (t₂ := t₂) (indep := indep) (C₁ := C₁) (C₂ := C₂) (dx₁ := dx₁) (dy₁ := dy₁) (dx₂ := dx₂) (dy₂ := dy₂) (cx₁ := cx₁) (cy₁ := cy₁) (cx₂ := cx₂) (cy₂ := cy₂)
end Wave17.M94.Surface
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField NNReal nonZeroDivisors
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (u : L) (tu : Transcendental F u) :
    ∃ a : AbsoluteValue F⟮u⟯ ℝ, IsNonarchimedean a ∧
      ∀ p:F[X], a (aeval (IntermediateField.AdjoinSimple.gen F u) p)=p.gaussNorm v 1 :=
  real_gauss (v := v) (na := na) (u := u) (tu := tu)
example (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) (u t:L)
    (tu : Transcendental F u) (tt : Transcendental F⟮u⟯ t) (v2 : v 2<1) (n2 : (2:F)≠0) :
    ∃ (O : ValuationSubring (AlgebraicClosure L)) (g : O.ValueGroup) (a : AbsoluteValue F⟮u⟯ ℝ),
      let w := O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ gaussAt w v u ∧ gaussAt w a t ∧ IsNonarchimedean a :=
  two_gauss (v := v) (na := na) (u := u) (t := t) (tu := tu) (tt := tt) (v2 := v2) (n2 := n2)
example {k : Type} [Field k] [Algebra k L] (w : Valuation L Γ)
    (D : Derivation k L L) (s : Γ) (v : AbsoluteValue F ℝ) (x:L) (H : gaussAt w v x)
    (base : ∀ a:F, bounded w D s (algebraMap F L a)) (dx : bounded w D s x) :
    ∀ f∈(F⟮x⟯).toSubfield, bounded w D s f :=
  gauss_bounds (k := k) (w := w) (D := D) (s := s) (v := v) (x := x) (H := H) (base := base) (dx := dx)
example (w : Valuation L Γ) (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v)
    (t:L) (H : gaussAt w v t) (two : w 2<1) (b:L) (hb:b∈(F⟮t⟯).toSubfield)
    (unit : w b=1) : ¬w ((t+1)*b^2-1)<1 :=
  nonsquare (w := w) (v := v) (na := na) (t := t) (H := H) (two := two) (b := b) (hb := hb) (unit := unit)
end Wave17.M94.Surface
end
end

section
noncomputable section
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]
example (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (v2:w 2=g^4)
    (x y X Y:L) (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (T U:L) (defT:h x=4*T) (defU:d X-d x=2*U) (uT:w T=1) (uP:w (T+1)=1) (uU:w U=1) :
    let r:=d X-d x
    let s:=z X Y-z x y
    w (d x)=g^2 ∧ w (z x y)=g^5 ∧ w y=g^2 ∧ w Y=g^2 ∧ w r=g^4 ∧ w s=g^5 ∧
    w (j x y)=g^8 ∧ w (j X Y)≤g^8 ∧ w (l x)=g^2 ∧
    Residue.Near w ((s/z x y)^2*(T+1)) (U^2) :=
  critical_weights (w := w) (g := g) (gp := gp) (gl := gl) (v2 := v2) (x := x) (y := y) (X := X) (Y := Y) (C₁ := C₁) (C₂ := C₂) (T := T) (U := U) (defT := defT) (defU := defU) (uT := uT) (uP := uP) (uU := uU)
end Wave17.M94.Surface
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
omit [CharZero F] in
example (w:Valuation L Γ) (g:Γ) (gp:0<g) (gl:g<1) (v2:w 2=g^4)
    (x y X Y T U:L) (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (defT:h x=4*T) (defU:d X-d x=2*U)
    (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v)
    (vU:AbsoluteValue F⟮U⟯ ℝ) (naU:IsNonarchimedean vU)
    (HU:gaussAt w v U) (HT:gaussAt w vU T)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n)
    (uP:w (T+1)=1)
    (δ:Derivation F L L) (rate:Γ)
    (bU:bounded w δ rate U) (bT:bounded w δ rate T) (bd:bounded w δ rate (d x))
    (bz:bounded w δ rate (z x y)) (bs:bounded w δ rate (z X Y-z x y)) :
    ∀ f∈productField F x y X Y, bounded w δ rate f ∧ (f≠0 → ∃ n:ℤ,w f=g^n) :=
  tower_bound (w := w) (g := g) (gp := gp) (gl := gl) (v2 := v2) (x := x) (y := y) (X := X) (Y := Y) (T := T) (U := U) (C₁ := C₁) (C₂ := C₂) (defT := defT) (defU := defU) (v := v) (na := na) (vU := vU) (naU := naU) (HU := HU) (HT := HT) (grid := grid) (uP := uP) (δ := δ) (rate := rate) (bU := bU) (bT := bT) (bd := bd) (bz := bz) (bs := bs)
end Wave17.M94.Surface
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93.ValuedChart
variable {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L]
example (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (small:v 2<1)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D₁ D₂:Derivation F L L)
    (x y X Y:L) (tx:Transcendental F x) (tX:Transcendental F X)
    (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (dx:D₁ x=2*y) (dy:D₁ y=3*x^2-1) (dX:D₂ X=2*Y) (dY:D₂ Y=3*X^2-1)
    (cx:D₂ x=0) (cy:D₂ y=0) (cX:D₁ X=0) (cY:D₁ Y=0) :
    let r:=d X-d x
    let s:=z X Y-z x y
    let T:=h x/4
    let U:=r/2
    ∃ (O:ValuationSubring (AlgebraicClosure L)) (g:O.ValueGroup),
      let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ w (h x)=g^8 ∧ w r=g^4 ∧
      Residue.Near w ((s/z x y)^2*(T+1)) (U^2) ∧
      (∀ a:F,w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈productField F x y X Y, f≠0 → ∃ n:ℤ, w f=g^n) ∧
      (∀ f∈productField F x y X Y, ∀ b∈productField F x y X Y, w (jac D₁ D₂ f b/(f*b))≤g^5) ∧
      (∃ a:AbsoluteValue F⟮U⟯ ℝ,gaussAt w v U ∧ gaussAt w a T ∧ IsNonarchimedean a) ∧
      w U=1 ∧ w T=1 ∧ w (T+1)=1 ∧ w (z x y)=g^5 ∧ w s=g^5 ∧ w (z x y/r)=g :=
  divisor_data (v := v) (na := na) (small := small) (grid := grid) (D₁ := D₁) (D₂ := D₂) (x := x) (y := y) (X := X) (Y := Y) (tx := tx) (tX := tX) (C₁ := C₁) (C₂ := C₂) (dx := dx) (dy := dy) (dX := dX) (dY := dY) (cx := cx) (cy := cy) (cX := cX) (cY := cY)
example (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (small:v 2<1)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D₁ D₂:Derivation F L L)
    (x y X Y:L) (tx:Transcendental F x) (tX:Transcendental F X)
    (C₁:y^2=x^3-x) (C₂:Y^2=X^3-X)
    (dx:D₁ x=2*y) (dy:D₁ y=3*x^2-1) (dX:D₂ X=2*Y) (dY:D₂ Y=3*X^2-1)
    (cx:D₂ x=0) (cy:D₂ y=0) (cX:D₁ X=0) (cY:D₁ Y=0) :
    let r:=d X-d x
    let s:=z X Y-z x y
    let T:=h x/4
    let U:=r/2
    ∃ (O:ValuationSubring (AlgebraicClosure L)) (g:O.ValueGroup),
      let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^4 ∧ w (h x)=g^8 ∧ w r=g^4 ∧
      Residue.Near w ((s/z x y)^2*(T+1)) (U^2) ∧
      (∀ a:F,w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      (∀ f∈productField F x y X Y, f≠0 → ∃ n:ℤ, w f=g^n) ∧
      (∀ f∈productField F x y X Y, ∀ b∈productField F x y X Y, w (jac D₁ D₂ f b/(f*b))≤g^5) :=
  divisor (v := v) (na := na) (small := small) (grid := grid) (D₁ := D₁) (D₂ := D₂) (x := x) (y := y) (X := X) (Y := Y) (tx := tx) (tX := tX) (C₁ := C₁) (C₂ := C₂) (dx := dx) (dy := dy) (dX := dX) (dY := dY) (cx := cx) (cy := cy) (cX := cX) (cY := cY)
end Wave17.M94.Surface
end
end

section
noncomputable section
open scoped IntermediateField TensorProduct
namespace Wave17.M94.Surface
open LangSilvermanConjecture.Arithmetic.AbelianHeights KaehlerDifferential
variable {K : Type} [Field K] [CharZero K] [Algebra Q₂ K]
example (P:Square K) (m:ℕ) (a:Q₂) :
    scalarTest P m a ↔ ‖a‖^4≤‖(2:Q₂)‖^(5*m) :=
  exact (P := P) (m := m) (a := a)
omit [CharZero K] in
example (P:Square K) (O:ValuationSubring K) (m:ℕ) (a:K) :
    a∈Submodule.span O (Set.range fun u:Fin m → (Fin 2 → Kˣ) => ∏ i,coeff P.D₁ P.D₂ (u i)) ↔
      ∃ u:Fin 2 → Kˣ, O.valuation a≤O.valuation (coeff P.D₁ P.D₂ u)^m :=
  finite_span (P := P) (O := O) (m := m) (a := a)
example (P:Square K) (m k:ℕ) : scalarTest P m (2^k) ↔ order m≤k :=
  dyadic_powers (P := P) (m := m) (k := k)
example (P:Square K) (ω₁ ω₂:Ω[K⁄Q₂])
    (frame:∀ f,D Q₂ K f=P.D₁ f • ω₁+P.D₂ f • ω₂)
    (nz:exteriorPower.ιMulti K 2 ![ω₁,ω₂]≠0) (a:Q₂) :
    (∀ O:ValuationSubring K,(∀ b:Q₂, algebraMap Q₂ K b∈O ↔ ‖b‖≤1) →
      InLogLattice O 1 (algebraMap Q₂ K a • exteriorPower.ιMulti K 2 ![ω₁,ω₂])) ↔ ‖a‖^4≤‖(2:Q₂)‖^5 :=
  native_degree_one (P := P) (ω₁ := ω₁) (ω₂ := ω₂) (frame := frame) (nz := nz) (a := a)
end Wave17.M94.Surface
end
end

section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Surface
open Wave16.M93 Wave16.M93.Native
variable {F L : Type} [Field F] [Field L] [Algebra F L]
example : Nonempty (Square FunctionField) :=
  square_exists 
end Wave17.M94.Surface
end
end

section
noncomputable section
open scoped IntermediateField TensorProduct
namespace Wave17.M94.Surface
open KaehlerDifferential LangSilvermanConjecture.Arithmetic.AbelianHeights
variable {K:Type} [Field K] [CharZero K] [Algebra Q₂ K]
example (P:Square K) (f:K) :
    D Q₂ K f=P.D₁ f • factorForm P.x₁ P.y₁+P.D₂ f • factorForm P.x₂ P.y₂ :=
  frame (P := P) (f := f)
example (P:Square K) : exteriorPower.ιMulti K 2 ![factorForm P.x₁ P.y₁,factorForm P.x₂ P.y₂]≠0 :=
  frame_nonzero (P := P)
example (P:Square K) (a:Q₂) :
    (∀ O:ValuationSubring K,(∀ b:Q₂,algebraMap Q₂ K b∈O ↔ ‖b‖≤1) → InLogLattice O 1
      (algebraMap Q₂ K a • exteriorPower.ιMulti K 2 ![factorForm P.x₁ P.y₁,factorForm P.x₂ P.y₂])) ↔ ‖a‖^4≤‖(2:Q₂)‖^5 :=
  native_square (P := P) (a := a)
example (P:Square K) (m:ℕ) (a:Q₂) : scalarTest P m a ↔ ∃ b:ℤ_[2], a=2^order m*(b:Q₂) :=
  scalar_lattice (P := P) (m := m) (a := a)
end Wave17.M94.Surface
end
end

section
noncomputable section
namespace Wave17.M94.Surface
open LangSilvermanConjecture.Arithmetic.AbelianHeights
example (m:ℕ) (a:Q₂) :
    (scalarTest square m a ↔ ∃ b:ℤ_[2],a=2^order m*(b:Q₂)) ∧
    (nativeScalar square a ↔ ‖a‖^4≤‖(2:Q₂)‖^5) :=
  product_threshold (m := m) (a := a)
example {F L Γ:Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
    (w:Valuation L Γ) (A B:Derivation F L L) (f g:L) (fn:f≠0) (gn:g≠0) (jn:jac A B f g≠0) :
    Order.ord w (jac A B f g/(f*g))=Order.ord w (jac A B f g)-Order.ord w f-Order.ord w g :=
  wedge_cost (F := F) (L := L) (Γ := Γ) (w := w) (A := A) (B := B) (f := f) (g := g) (fn := fn) (gn := gn) (jn := jn)
end Wave17.M94.Surface
end
end

section
noncomputable section
open scoped TensorProduct
namespace Wave17.M94.Surface
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
variable {K:Type} [Field K] [CharZero K] [Algebra Q₂ K]
example (P:Square K) (m:ℕ) : tensorFrame P m≠0 :=
  tensorFrame_ne (P := P) (m := m)
example (P:Square K) (m:ℕ) (u:Fin m→Fin 2→Kˣ) :
    tensorLogs m u=(∏ i, coeff P.D₁ P.D₂ (u i)) • tensorFrame P m :=
  tensorLogs_coeff (P := P) (m := m) (u := u)
example (P:Square K) (O:ValuationSubring K) (m:ℕ) (a:K) :
    tensorMember O m (a • tensorFrame P m) ↔ ∃ u:Fin 2 → Kˣ,O.valuation a≤O.valuation (coeff P.D₁ P.D₂ u)^m :=
  tensorMember_iff (P := P) (O := O) (m := m) (a := a)
example (P:Square K) (m:ℕ) (a:Q₂) :
    (∀ O:ValuationSubring K, (∀ b:Q₂,algebraMap Q₂ K b∈O ↔ ‖b‖≤1) →
      tensorMember O m (algebraMap Q₂ K a • tensorFrame P m)) ↔ ∃ b:ℤ_[2],a=2^order m*(b:Q₂) :=
  graded_tensor_lattice (P := P) (m := m) (a := a)
end Wave17.M94.Surface
end
end

section
noncomputable section
open Polynomial
open scoped Polynomial IntermediateField
namespace Wave17.M94.Control
open Wave16.M93 Wave16.M93.ValuedChart
variable {F L Γ : Type} [Field F] [CharZero F] [Field L] [CharZero L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]
example (w:Valuation L Γ) (small:w 2<1) (D:Derivation F L L) (p u y:L)
    (coef:p=0 ∨ p=4) (tu:Transcendental F u) (yn:y≠0)
    (eq:y^2=u^3+3*u^2+p*u+2) (du:D u=2*y) (dy:D y=3*u^2+6*u+p) :
    ∃ b∈({u,y}:Set L), w (2:L)^5≤w (D b/b)^6 :=
  cover (w := w) (small := small) (D := D) (p := p) (u := u) (y := y) (coef := coef) (tu := tu) (yn := yn) (eq := eq) (du := du) (dy := dy)
example (v:AbsoluteValue F ℝ) (v2:v 2=(2:ℝ)⁻¹) (na:IsNonarchimedean v)
    (grid:∀ a:F,a≠0 → ∃ n:ℤ,v a=(v 2)^n) (D:Derivation F L L) (p u y:L)
    (coef:p=0 ∨ p=4) (tu:Transcendental F u) (eq:y^2=u^3+3*u^2+p*u+2)
    (du:D u=2*y) (dy:D y=3*u^2+6*u+p) :
    ∃ (O:ValuationSubring (AlgebraicClosure L)) (g:O.ValueGroup),
      let w:=O.valuation.comap (algebraMap L (AlgebraicClosure L))
      0<g ∧ g<1 ∧ w 2=g^6 ∧ (∀ a:F,w (algebraMap F L a)≤1 ↔ v a≤1) ∧
      ∀ f∈IntermediateField.adjoin F {u+1,y}, w (D f/f)≤g^5 :=
  divisor (v := v) (v2 := v2) (na := na) (grid := grid) (D := D) (p := p) (u := u) (y := y) (coef := coef) (tu := tu) (eq := eq) (du := du) (dy := dy)
end Wave17.M94.Control
end
end

section
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Control
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
example (B C:Q₂) (model:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) (m k : ℕ) :
    let x := Wave16.M93.Stratum.chartX Q₂
    let y := Wave16.M93.Stratum.chartY B C
    let v := NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) ((2:Q₂⸨X⸩)^k*differential x y^m) v ↔ 5*m≤6*k) ∧
    (logTest x y m (2^k) v ↔ 5*m≤6*k) :=
  threshold (B := B) (C := C) (model := model) (m := m) (k := k)
end Wave17.M94.Control
end
end

section
noncomputable section
namespace Wave17.M94.Isogeny
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {K:Type*} [Field K] [CharZero K]
variable [DecidableEq K]
example (a:K) (an:a≠0) (P Q:(model a).toAffine.Point) :
    pointMap a an (P+Q)=pointMap a an P+pointMap a an Q :=
  pointMap_add (a := a) (an := an) (P := P) (Q := Q)
example (a:K) (an:a≠0) (P:(model a).toAffine.Point) :
    quotientHom a an P=0 ↔ P=0 ∨ P=zeroPoint a an :=
  quotient_kernel (a := a) (an := an) (P := P)
example (a:K) (an:a≠0) : (2:ℕ) • zeroPoint a an=0 :=
  torsion_point_double (a := a) (an := an)
example [IsAlgClosed K] (a:K) (an:a≠0) : Function.Surjective (quotientHom a an) :=
  geometric_surjectivity (a := a) (an := an)
example (a:K) (an:a≠0) (σ:K ≃+* K) (h:σ a=a) (P:(model a).toAffine.Point) :
    quotientHom a an (transportPoint a an σ h P)=
      transportPoint (-4*a) (mul_ne_zero (by norm_num) an) σ (by rw [map_mul,map_neg,map_ofNat,h]) (quotientHom a an P) :=
  quotient_equivariant (a := a) (an := an) (σ := σ) (h := h) (P := P)
example (a:K) (an:a≠0) (σ:K ≃+* K) (f:σ a=a) (P Q:(model a).toAffine.Point) :
    transportPoint a an σ f (P+Q)=transportPoint a an σ f P+transportPoint a an σ f Q :=
  transport_add (a := a) (an := an) (σ := σ) (f := f) (P := P) (Q := Q)
end Wave17.M94.Isogeny
end
end

section
noncomputable section
namespace Wave17.M94.Isogeny
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H]
example (ℓ:ℕ) (odd:Odd ℓ) (f:G →+ H) (sur:Function.Surjective f)
    (ker:∀ s,f s=0 → (2:ℕ) • s=0) : Function.Bijective (onTate ℓ f) :=
  odd_tower_bijective (ℓ := ℓ) (odd := odd) (f := f) (sur := sur) (ker := ker)
variable {K:Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
example (a:K) (an:a≠0) (ℓ:ℕ) (odd:Odd ℓ) (σ:K ≃+* K) (fixed:σ a=a)
    (v:tateModule (model a).toAffine.Point ℓ) :
    oddTateEquiv a an ℓ odd (onTate ℓ (actionHom a an σ fixed) v)=
      onTate ℓ (actionHom (-4*a) (mul_ne_zero (by norm_num) an) σ (by rw [map_mul,map_neg,map_ofNat,fixed])) (oddTateEquiv a an ℓ odd v) :=
  oddTate_equivariant (a := a) (an := an) (ℓ := ℓ) (odd := odd) (σ := σ) (fixed := fixed) (v := v)
example (a:K) (an:a≠0) (ℓ:ℕ) (odd:Odd ℓ) (i n:ℕ)
    (p q:tateModule (model a).toAffine.Point ℓ) :
    ((oddTateEquiv a an ℓ odd p).val i=n • (oddTateEquiv a an ℓ odd q).val i) ↔ p.val i=n • q.val i :=
  oddTate_levels (a := a) (an := an) (ℓ := ℓ) (odd := odd) (i := i) (n := n) (p := p) (q := q)
end Wave17.M94.Isogeny
end
end

section
noncomputable section
namespace Wave17.M94
namespace Comparison
open Wave16.M93.Native Wave16.M93.Stratum
open SzpiroConjectureSharp.Corollaries.ConductorCount
open SharpMordellConjecture.Arithmetic
open WeierstrassCurve
example (B C:Models.Z₂) (control:(B=1 ∧ C=0) ∨ (B= -3 ∧ C=4)) :
    let U:VariableChange Models.Z₂:=⟨1,1,0,0⟩
    let E:=short B C
    let x:=chartX Models.Q₂
    let y:=chartY (B:Models.Q₂) (C:Models.Q₂)
    let z:=chartY (2:Models.Q₂) 2
    let v:=NormedField.toAbsoluteValue Models.Q₂
    IsTateForm Models.star .typeII ∧ IsTateForm (U • E) .typeII ∧
      Models.star.Δ.valuation=6 ∧ E.Δ.valuation=6 ∧
      conductorExponent (Models.star.baseChange Models.Q₂)=6 ∧ conductorExponent (E.baseChange Models.Q₂)=6 ∧
      ¬logTest x z 6 (2^5) v ∧ logTest x y 6 (2^5) v :=
  typeII_nonuniform (B := B) (C := C) (control := control)
open Isogeny
example {F L:Type} [Field F] [Field L] [CharZero L] [Algebra F L]
    (x y:L) (yn:y≠0) (nonzero:1+1/x^2≠0) :
    (2*Ycoord x y)⁻¹ • KaehlerDifferential.D F L (Xcoord x)=(2*y)⁻¹ • KaehlerDifferential.D F L x :=
  invariant_differential (F := F) (L := L) (x := x) (y := y) (yn := yn) (nonzero := nonzero)
local instance : DecidableEq GeometricField := Classical.decEq _
example (ℓ:ℕ) (odd:Odd ℓ) :
    ∃ e:tateModule (model (-1:GeometricField)).toAffine.Point ℓ ≃+ tateModule (model (4:GeometricField)).toAffine.Point ℓ,
      ∀ (σ:GeometricField ≃ₐ[ℚ_[2]] GeometricField) (p:tateModule (model (-1:GeometricField)).toAffine.Point ℓ),
      e (onTate ℓ (actionHom (-1:GeometricField) (by norm_num) σ.toRingEquiv (by simp)) p)=
      onTate ℓ (actionHom (4:GeometricField) (by norm_num) σ.toRingEquiv (by exact map_ofNat _ 4)) (e p) :=
  dyadic_tate (ℓ := ℓ) (odd := odd)
end Comparison
end Wave17.M94
end
end

section
noncomputable section
open scoped LaurentSeries IntermediateField
namespace Wave17.M94.Native
open Wave16.M93.Native SharpMordellConjecture.Arithmetic
variable {F:Type} [Field F] [CharZero F]
example (π:F) (v:AbsoluteValue F ℝ) (na:IsNonarchimedean v) (tiny:0<v π ∧ v π<1)
    (grid:∀ a:F,a≠0 → ∃ j:ℤ,v a=(v π)^j) (N d:ℕ) (npos:0<N) (dpos:0<d)
    (B C:F) (x y:F⸨X⸩) (eq:y^2=x^3+algebraMap F F⸨X⸩ B*x+algebraMap F F⸨X⸩ C)
    (yn:y≠0) (dx:seriesD F x≠0)
    (powers:∀ m k:ℕ,MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ (π^k)*differential x y^m) v ↔ N*m≤d*k)
    (a:F) (m:ℕ) :
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap F F⸨X⸩ a*differential x y^m) v ↔ (v a)^d≤(v π)^(N*m)) ∧
    (SmoothCurve.IsLogarithmic (algebraMap F (field x y) a • SmoothCurve.power F m (omega x y)) v ↔ (v a)^d≤(v π)^(N*m)) :=
  all_scalars (π := π) (v := v) (na := na) (tiny := tiny) (grid := grid) (N := N) (d := d) (npos := npos) (dpos := dpos) (B := B) (C := C) (x := x) (y := y) (eq := eq) (yn := yn) (dx := dx) (powers := powers) (a := a) (m := m)
end Wave17.M94.Native
end
end

section
noncomputable section
open scoped LaurentSeries
namespace Wave17.M94
namespace Quartic
open Wave16.M93.Quartic Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic
example (a:LocalField₄) (m:ℕ) :
    let x:=chartX LocalField₄
    let y:=chartY (-2:LocalField₄) 0
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap _ _ a*differential x y^m) localPlace ↔
      (localPlace a)^8≤(localPlace 2)^(7*m)) ∧
    (SmoothCurve.IsLogarithmic (algebraMap LocalField₄ (field x y) a • SmoothCurve.power LocalField₄ m (omega x y)) localPlace ↔ (localPlace a)^8≤(localPlace 2)^(7*m)) :=
  full_lattice (a := a) (m := m)
end Quartic
namespace Comparison
open Wave16.M93.Native Wave16.M93.Stratum SharpMordellConjecture.Arithmetic
example (B C:Q₂) (N d:ℕ)
    (model:(B=2 ∧ C=2 ∧ N=7 ∧ d=8) ∨ (B=4 ∧ C=0 ∧ N=5 ∧ d=4))
    (a:Q₂) (m:ℕ) :
    let x:=chartX Q₂
    let y:=chartY B C
    let v:=NormedField.toAbsoluteValue Q₂
    (MilnorWood.IsIntegralForm m (ring x y) (algebraMap _ _ a*differential x y^m) v ↔ ‖a‖^d≤‖(2:Q₂)‖^(N*m)) ∧
    (SmoothCurve.IsLogarithmic (algebraMap Q₂ (field x y) a • SmoothCurve.power Q₂ m (omega x y)) v ↔ ‖a‖^d≤‖(2:Q₂)‖^(N*m)) :=
  dyadic_scalar_lines (B := B) (C := C) (N := N) (d := d) (model := model) (a := a) (m := m)
end Comparison
end Wave17.M94
end
end

section
noncomputable section
open Wave17.M94
open Wave16.M93.Native Wave16.M93.Stratum Wave16.M93.Quartic
open SharpMordellConjecture.Arithmetic
open scoped LaurentSeries

/-- At degree four even the immediately preceding uniformizer power fails. -/
example :
    let x:=chartX LocalField₄
    let y:=chartY (-2:LocalField₄) 0
    ¬MilnorWood.IsIntegralForm 4 (ring x y) (algebraMap _ _ (localRoot^13)*differential x y^4) localPlace :=
  mt (Wave17.M94.Quartic.local_threshold 4 13).1.1 (by decide)

example : Surface.scalarTest Surface.square 2 8 ∧ ¬Surface.scalarTest Surface.square 2 4 := by
  constructor
  · exact (Surface.scalar_lattice _ _ _).2 ⟨1,by norm_num [Surface.order]⟩
  · rw [Surface.exact]
    rw [show (4:Surface.Q₂)=2^2 by norm_num,norm_pow,show ‖(2:Surface.Q₂)‖=2⁻¹ from Padic.norm_p];norm_num

example : Surface.order 1=2 ∧ Surface.order 2=3 ∧ Surface.order 4=5 := by decide
example :
    let v:=NormedField.toAbsoluteValue Wave16.M93.Stratum.Q₂
    let x:=chartX Wave16.M93.Stratum.Q₂
    let s:=chartY (2:Wave16.M93.Stratum.Q₂) 2
    let c:=chartY (1:Wave16.M93.Stratum.Q₂) 0
    ¬logTest x s 6 (2^5) v ∧ logTest x c 6 (2^5) v :=
  ⟨mt (TypeII.threshold 6 5).2.1 (by decide),(Control.threshold 1 0 (Or.inl ⟨rfl,rfl⟩) 6 5).2.2 (by decide)⟩

example :
    let x:=chartX Wave16.M93.Stratum.Q₂
    let y:=chartY (4:Wave16.M93.Stratum.Q₂) 0
    let v:=NormedField.toAbsoluteValue Wave16.M93.Stratum.Q₂
    ¬logTest x y 1 2 v ∧ logTest x y 4 (2^5) v :=
  ⟨mt (Target.threshold 1 1).2.1 (by decide),(Target.threshold 4 5).2.2 (by decide)⟩
end
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let controls := #[`AbcInequalityRationals.statement, `BogomolovMiyaokaYau.statement,
    `BombieriLangHeights.statement, `HeightConjecture.statement, `LangSilvermanConjecture.statement,
    `SharpMordellConjecture.statement, `SzpiroConjecture.statement, `SzpiroConjectureSharp.statement]
  for n in controls do
    unless (env.getModuleIdxFor? n == env.getModuleIdx? n.getPrefix) && (← Lean.collectAxioms n).contains `sorryAx do
      throwError "archive positive control failed at {n}"
