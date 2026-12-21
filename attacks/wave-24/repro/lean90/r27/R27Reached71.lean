import R27Reached71Freeze
import Degree70Apply
import R27Rank70

noncomputable section
namespace R27Reached71
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta Blowup60
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open R27Terminal63 R27Terminal63.Components R27Terminal63.Critical
open R27Canonical64 R27Pencil59 R27Classification58 R27Fibre60
open R27Marked61 R27Smooth62 Row27 Seat54 R27Plane65 R27Real66
open R27Sector65 R27Sector66 R27Tails67
open R27Growth68 (AdjSection onMeeting)
open R27Adjoint69 R27Adjoint69Marks R27Maps70
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Seat59.IntegralPlane.op Seat59.IntegralPlane.integral Seat59.IntegralPlane.proper
attribute [local instance] Centre.field Centre.alg Centre.fin
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8500
open Polynomial
open Module (finrank)

/- Reduction modulo the parameter bounds growth from above. The scaled jet
spaces below give the lower bound for the same degree filtration. -/
section Growth
variable {f : R} {ι : Type} [Fintype ι]

/-- Remove common X factors by induction. No flatness of a special fibre
or irreducibility of f is needed. -/
theorem cancelBase (nf : f ≠ 0) (v : ι → R)
    (ind : ∀ c : ι → ℚ, f ∣ ∑ i, c i • v i → ∀ i, c i = 0)
    (n : ℕ) (p : ι → ℚ[X]) (bd : ∀ i, (p i).natDegree ≤ n)
    (h : ∑ i, atBase f (p i) * v i = 0) : ∀ i, p i = 0 := by
  have coeffZero (p : ι → ℚ[X]) (h : ∑ i, atBase f (p i) * v i = 0) : ∀ i, (p i).coeff 0 = 0 := by
    have eq (i) : atBase f (p i) * v i =
        f * (atBase f (p i).divX * v i) + (p i).coeff 0 • v i := by
      have e := congrArg (atBase f) (X_mul_divX_add (p i))
      rw [map_add,map_mul,baseX] at e
      rw [← e,add_mul,mul_assoc,MvPolynomial.smul_eq_C_mul]
      simp [atBase]
    apply ind
    rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_add_distrib,← Finset.mul_sum] at h
    rw [eq_neg_of_add_eq_zero_right h]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  induction n generalizing p with
  | zero =>
    have zero := coeffZero p h
    intro i
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (bd i)),zero,map_zero]
  | succ n ih =>
    have zero := coeffZero p h
    have de (i) : p i = X * (p i).divX := by
      simpa only [zero,map_zero,add_zero] using (X_mul_divX_add (p i)).symm
    have small (i) : (p i).divX.natDegree ≤ n := by
      by_cases e : (p i).divX = 0
      · simp [e]
      have u := bd i
      rw [de i,natDegree_X_mul e] at u
      omega
    have z : ∑ i, atBase f (p i).divX * v i = 0 := by
      apply mul_left_cancel₀ nf
      rw [mul_zero,Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
      conv => rhs; rw [de i,map_mul,baseX,mul_assoc]
    have all := ih (fun i => (p i).divX) small z
    intro i
    rw [de i,all,mul_zero]

theorem independent (tr : Transcendental ℚ f) (v : ι → R)
    (ind : ∀ c : ι → ℚ, f ∣ ∑ i, c i • v i → ∀ i, c i = 0) :
    LinearIndependent (E f) (fun i => inc (v i)) := by
  have := parameterFraction tr
  apply Fintype.linearIndependent_iff.mpr
  intro c rel
  obtain ⟨b,all⟩ := IsLocalization.exist_integer_multiples_of_finite ℚ[X]⁰ c
  choose p hp using all
  have r : ∑ i, atBase f (p i) * v i = 0 := by
    apply inc_injective
    rw [map_sum,map_zero]
    have h := congrArg (fun u : K => param f b.val • u) rel
    rw [smul_zero,Finset.smul_sum] at h
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
    rw [map_mul,smul_smul]
    have a : param f (p i) = param f b.val * c i := hp i
    rw [← a]
    rfl
  obtain ⟨n,hn⟩ := (Set.finite_range (fun i => (p i).natDegree)).bddAbove
  have nf : f ≠ 0 := fun e => tr (e.symm ▸ isAlgebraic_zero)
  have z := cancelBase nf v ind n p (fun i => hn (Set.mem_range_self i)) r
  intro i
  have a : param f (p i) = param f b.val * c i := hp i
  rw [z,map_zero] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (IsLocalization.map_units (E f) b).ne_zero

variable (V : Submodule (E f) K) [Module.Finite (E f) V]
def sliced (n : ℕ) : Submodule ℚ R where
  carrier := {p | p ∈ Bideg n ∧ inc p ∈ V}
  zero_mem' := ⟨Submodule.zero_mem _,by rw [map_zero]; exact V.zero_mem⟩
  add_mem' := fun {p q} hp hq => ⟨(Bideg n).add_mem hp.1 hq.1,by rw [map_add]; exact V.add_mem hp.2 hq.2⟩
  smul_mem' := by
    intro c p hp
    refine ⟨(Bideg n).smul_mem c hp.1,?_⟩
    rw [MvPolynomial.smul_eq_C_mul,map_mul]
    let t : E f := ⟨inc (MvPolynomial.C c),memField (v := f) ((Algebra.adjoin ℚ {f}).algebraMap_mem c)⟩
    exact V.smul_mem t hp.2

theorem restrictRank (tr : Transcendental ℚ f)
    (W : Submodule ℚ R) [Module.Finite ℚ W] (inside : ∀ p ∈ W, inc p ∈ V) :
    let q := (Ideal.Quotient.mk (Ideal.span {f})).toRatAlgHom.toLinearMap.comp W.subtype
    finrank ℚ (LinearMap.range q) ≤ finrank (E f) V := by
  intro q
  let B := Module.finBasis ℚ (LinearMap.range q)
  choose v hv using fun i => (B i).property
  have hi : LinearIndependent ℚ (fun i => q (v i)) := by
    simp_rw [hv]
    exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.range q).subtype_injective)
  have l : LinearIndependent (E f) (fun i => inc (v i).val) := by
    apply independent tr
    intro c dv
    apply Fintype.linearIndependent_iff.mp hi
    simp only [← map_smul,← map_sum]
    change Ideal.Quotient.mk (Ideal.span {f}) ((∑ i, c i • v i : W).val) = 0
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dv)
  let w := fun i => (⟨inc (v i).val,inside _ (v i).property⟩ : V)
  have a : LinearIndependent (E f) w := LinearIndependent.of_comp V.subtype l
  simpa only [Fintype.card_fin] using a.fintype_card_le_finrank

theorem upper (tr : Transcendental ℚ f) (n m : ℕ) :
    finrank ℚ (sliced V (n + m * f.totalDegree)) ≤
      finrank ℚ (Bideg n) + m * finrank (E f) V := by
  have nf : f ≠ 0 := fun e => tr (e.symm ▸ isAlgebraic_zero)
  have fin (k : ℕ) : Module.Finite ℚ (sliced V k) :=
    Submodule.finiteDimensional_of_le (show sliced V k ≤ Bideg k from fun _ h => h.1)
  induction m with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.add_zero]
    exact Submodule.finrank_mono (show sliced V n ≤ Bideg n from fun _ h => h.1)
  | succ m ih =>
    let k := n + m * f.totalDegree
    let W := sliced V (k+f.totalDegree)
    let U := sliced V k
    let q := (Ideal.Quotient.mk (Ideal.span {f})).toRatAlgHom.toLinearMap.comp W.subtype
    let times := (LinearMap.mulLeft ℚ f).comp U.subtype
    have sub : (LinearMap.ker q).map W.subtype ≤ LinearMap.range times := by
      rintro _ ⟨p,hp,rfl⟩
      have hq : (Ideal.Quotient.mk (Ideal.span {f})) p.val = 0 := LinearMap.mem_ker.mp hp
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
      refine ⟨⟨a,?_,?_⟩,ha.symm⟩
      · apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        by_cases za : a = 0
        · simp [za]
        have b : p.val.totalDegree ≤ k + f.totalDegree :=
          (MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.property.1
        rw [ha,MvPolynomial.totalDegree_mul_of_isDomain nf za] at b
        omega
      · change inc a ∈ V
        let c : E f := ⟨inc f,IntermediateField.mem_adjoin_simple_self _ _⟩
        have h : inc p.val ∈ V := p.property.2
        have r := V.smul_mem c⁻¹ h
        change (inc f)⁻¹ * inc p.val ∈ V at r
        rwa [ha,map_mul,inv_mul_cancel_left₀ (Seat59.inc_ne nf)] at r
    have ker := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le times)
    rw [Submodule.finrank_map_subtype_eq] at ker
    have qrank : finrank ℚ (LinearMap.range q) ≤ finrank (E f) V :=
      restrictRank V tr W (fun _ h => h.2)
    have rk := q.finrank_range_add_finrank_ker
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.succ_mul,← Nat.add_assoc]
    change finrank ℚ W ≤ _
    exact (rk.symm.le.trans (Nat.add_le_add qrank (ker.trans ih))).trans (add_comm _ _).le

end Growth

open EndCharts64 R27Line65 R27Step66 IsLocalRing
attribute [local instance] Seat58.Base.openPlane
section Scaled
variable {f : R} {x y : State f}

/-- At a point one denominator works for the entire rational space.
The local numerator may depend on the section. -/
def Local (a n m : ℕ) (C : Data x) (W : Submodule ℚ R) : Prop :=
  ∀ z : x.G.X, ∃ D : R, D ≠ 0 ∧ D.totalDegree ≤ n + a ∧
    ∀ p ∈ W, ∃ u : O z,
      atField x z u * (inc D * atField x z (C.δ z)^a) =
        inc p * atField x z (C.pen z)^m

theorem imposeAt (c : Centre x) {W : Submodule ℚ R} [Module.Finite ℚ W]
    {b h : K} (nb : b ≠ 0) (test : ∀ P ∈ W, ∃ u : O c.pt, atField x c.pt u * b = inc P * h)
    (n : ℕ) :
    ∃ V : Submodule ℚ R, V ≤ W ∧ 2*finrank ℚ W ≤ 2*finrank ℚ V + bill (finrank ℚ c.K) n ∧
      ∀ P ∈ V, ∃ u ∈ maximalIdeal (O c.pt) ^ n, atField x c.pt u * b = inc P * h := by
  obtain ⟨s,_⟩ := Origin62.Residue.smooth c
  let _ := s.toAlgebra
  let ρ := c.residue.symm.toRingHom.comp (residue (O c.pt))
  have ker : RingHom.ker ρ = maximalIdeal (O c.pt) := by
    rw [← ker_residue]
    ext r
    exact (map_eq_zero_iff _ c.residue.symm.injective)
  obtain ⟨_,u,v,gen,_⟩ := incident c
  obtain ⟨fin,bnd⟩ := jetBound u v ρ (c.residue.symm.surjective.comp residue_surjective)
    (ker.trans gen) n
  choose k hk using fun p : W => test p.val p.property
  let e : W →+ O c.pt :=
    { toFun := k
      map_zero' := by
        apply atField_inj x _
        apply mul_right_cancel₀ nb
        rw [hk,Submodule.coe_zero,map_zero,map_zero,zero_mul,zero_mul]
      map_add' := by
        intro p q
        apply atField_inj x _
        apply mul_right_cancel₀ nb
        rw [hk,Submodule.coe_add,map_add,map_add,add_mul,add_mul,hk,hk] }
  let φ := (Ideal.Quotient.mk (RingHom.ker ρ ^ n)).toRatAlgHom.toLinearMap.comp e.toRatLinearMap
  refine ⟨(LinearMap.ker φ).map W.subtype,?_,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · rw [Submodule.finrank_map_subtype_eq]
    have := LinearMap.finrank_range_add_finrank_ker φ
    have := (Nat.mul_le_mul_left 2 (Submodule.finrank_le (LinearMap.range φ))).trans bnd
    omega
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨k p,?_,hk p⟩
  rw [← ker]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hp)

theorem stepArithmetic (r k a b m : ℕ) (hk : 0 < k) (ha : a ≤ 1)
    (hb : b = 1 ∨ b = 2) (hm : 0 < m) :
    m*k - a*(b-1) + a*(b-1) = m*k ∧
    bill r (m*k-a*(b-1)) + m*(if a = 0 then bill r (k-1) else bill r (b+k-2)) =
      m*(m+1)*(r*k^2) := by
  have pos : 0 < m*k := Nat.mul_pos hm hk
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases hb with rfl|rfl <;> constructor
  all_goals try omega
  all_goals simp only [bill,↓reduceIte,zero_mul,mul_zero,one_mul,Nat.sub_zero,
    Nat.reduceSub,Nat.one_ne_zero]
  all_goals
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_sub (show 1 ≤ m*k by omega),
      Nat.cast_sub (show 2 ≤ 1+k by omega),Nat.cast_sub (show 2 ≤ 2+k by omega)]
    ring

theorem transfer {A : Type} [CommRing A] (i : A →+* K) (D P : K) (m k j a r : ℕ)
    (law : j + a*r = m*k) (e v w u δ g : A) (ne : i e ≠ 0) (hv : IsUnit v)
    (h : i (e^j * u) * (D * i (w * (e^r * δ))^a) = P * i (e^k * (v * g))^m) :
    ∃ s : A, i s * (D * i δ ^ a) = P * i g ^ m := by
  obtain ⟨q,hq⟩ := (hv.pow m).exists_left_inv
  refine ⟨u*w^a*q,?_⟩
  have unit : i q * i v ^ m = 1 := by rw [← map_pow,← map_mul,hq,map_one]
  apply mul_left_cancel₀ (pow_ne_zero (m*k) ne)
  calc
    _ = i q * (i (e^j*u) * (D * i (w*(e^r*δ)) ^ a)) := by
      simp only [map_mul,map_pow,mul_pow,← pow_mul]
      rw [← law,pow_add,Nat.mul_comm a r]
      ring
    _ = _ := by
      rw [h]
      simp only [map_mul,map_pow,mul_pow,← pow_mul]
      rw [Nat.mul_comm k m]
      linear_combination (i e ^ (m*k) * P * i g ^ m) * unit

theorem advance {a n m b : ℕ} (ha : a ≤ 1) (hm : 0 < m)
    {c : Centre x} (g : Modification c y) (hb : Incident c b)
    (C : Data x) (D : Data y) (W : Submodule ℚ R) [Module.Finite ℚ W] (H : Local a n m C W) :
    ∃ V : Submodule ℚ R, V ≤ W ∧
      2*finrank ℚ W ≤ 2*finrank ℚ V + bill (finrank ℚ c.K) (m*c.k-a*(b-1)) ∧ Local a n m D V := by
  let j := m*c.k-a*(b-1)
  obtain ⟨q,nq,dq,test⟩ := H c.pt
  have nz : atField x c.pt (C.δ c.pt) ≠ 0 :=
    (map_ne_zero_iff _ (atField_inj x _)).mpr (nonZeroDivisors.ne_zero (C.wallSpec _).2)
  obtain ⟨V,sub,lost,van⟩ := imposeAt c (mul_ne_zero (Seat59.inc_ne nq) (pow_ne_zero a nz)) test j
  refine ⟨V,sub,lost,?_⟩
  let I := vanishing ({c.pt} : Set x.G.X)
  have atX (w : x.G.X) :
      ∃ Q : R, Q ≠ 0 ∧ Q.totalDegree ≤ n+a ∧
        ∀ p ∈ V, ∃ u ∈ idealAt I w ^ j,
          atField x w u * (inc Q * atField x w (C.δ w)^a) =
            inc p * atField x w (C.pen w)^m := by
    by_cases e : w = c.pt
    · subst w
      rw [show idealAt I c.pt = _ from Origin62.Division.atClosed c.pt (x.closed _ c.mem)]
      exact ⟨q,nq,dq,van⟩
    obtain ⟨Q,hQ,dQ,k⟩ := H w
    refine ⟨Q,hQ,dQ,fun p hp => ?_⟩
    obtain ⟨u,r⟩ := k p (sub hp)
    refine ⟨u,?_,r⟩
    rw [Origin62.offSupport I w (by
      change w ∉ (I.support : Set x.G.X)
      rw [Origin62.Successor.centreSupport c]
      exact e),Ideal.top_pow]
    trivial
  intro z
  obtain ⟨Q,hQ,dQ,k⟩ := atX (g.g z)
  refine ⟨Q,hQ,dQ,?_⟩
  obtain ⟨e,re,he⟩ := Origin62.Division.generator _ g.generic.cartier z
  have hE : idealAt ((exceptional g).comap y.G.j) z = Ideal.span {e} := by rw [sameExceptional]; exact he
  obtain ⟨v,hv,ev⟩ := orderedUnit g z e re hE (C.l _) (D.l _)
  have ep : (g.g.stalkMap z).hom (C.pen (g.g z)) = e^c.k * (v * D.pen z) := ev 1
  have hw := wallTransform g hb z e re hE
  rw [(C.wallSpec _).1,(D.wallSpec _).1,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton] at hw
  obtain ⟨w,_,ew⟩ := Origin62.Division.generators (mul_mem (pow_mem re (b-1)) (D.wallSpec z).2) hw.symm
  have be : b = 1 ∨ b = 2 := by obtain ⟨_,_,_,h⟩ := hb; exact h.imp And.left And.left
  have law := (stepArithmetic 1 c.k a b m c.pos ha be hm).1
  intro p hp
  obtain ⟨u,hu,eu⟩ := k p hp
  have mem := Ideal.mem_map_of_mem (g.g.stalkMap z).hom hu
  rw [Ideal.map_pow,← Successor63.pull_eq,he,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mem
  obtain ⟨r,hr⟩ := mem
  rw [← readPull g,← readPull g z (C.δ _),← readPull g z (C.pen _),hr,ep,ew] at eu
  apply transfer (atField y z) (inc Q) (inc p) m c.k j a (b-1) law e v w r _ _
    ((map_ne_zero_iff _ (atField_inj y _)).mpr (nonZeroDivisors.ne_zero re)) hv
  rw [mul_comm w]
  exact eu

end Scaled

section Beginning
open Origin62 R27Initial66 TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra Origin62.integralPlane
variable {f : R} (hd : 0 < f.totalDegree)
theorem denominator (i : Fin 3) :
    ∃ p : R, p.totalDegree ≤ 1 ∧ rho (originState hd) (scaleAt i) * inc p = 1 := by
  have e := congrArg (atO (V ⊓ patchOf i) R27Adjoint69.η ⟨genericChart 2,genericChart i⟩) (ratioOn i i)
  let h : R27Adjoint69.η ∈ V ⊓ patchOf i := ⟨genericChart 2,genericChart i⟩
  rw [map_mul] at e
  erw [EndCharts64.at_res (inf_le_right : V ⊓ patchOf i ≤ patchOf i) R27Adjoint69.η h (den i),
    EndCharts64.at_res (inf_le_left : V ⊓ patchOf i ≤ V) R27Adjoint69.η h (coordOf 2 i),
    EndCharts64.at_res (inf_le_right : V ⊓ patchOf i ≤ patchOf i) R27Adjoint69.η h (coordOf i i)] at e
  have h : coordOf i i = 1 := by
    unfold coordOf
    rw [show (std (R := ℚ) i).d (MvPolynomial.X i) = 1 from (std i).unit,map_one]
  erw [h,map_one] at e

  let p := (std (R := ℚ) 2).d (MvPolynomial.X i)
  refine ⟨p,?_,?_⟩
  · unfold p
    fin_cases i
    · erw [show (std (R := ℚ) 2).d (MvPolynomial.X 0) = MvPolynomial.X 0 from (std 2).var 0,
        MvPolynomial.totalDegree_X]
    · erw [show (std (R := ℚ) 2).d (MvPolynomial.X 1) = MvPolynomial.X 1 from (std 2).var 1,
        MvPolynomial.totalDegree_X]
    erw [show (std (R := ℚ) 2).d (MvPolynomial.X 2) = 1 from (std 2).unit]
    simp
  erw [← initialRead hd p,← map_mul]
  exact (congrArg (rho (originState hd)) e).trans (map_one _)

theorem beginCalc {A : Type} [CommRing A] (i : A →+* K) (p P c : K)
    (d a n m : ℕ) (r b v δ g : A) (ep : c * p = 1)
    (h : i r = P * c^(n+m*d)) (wall : c = i δ * i b)
    (pen : i g = i v * c^d) :
    ∃ u : A, i u * (p^(n+a) * i δ ^ a) = P * i g ^ m := by
  refine ⟨r*v^m*b^a,?_⟩
  rw [map_mul,map_mul,map_pow,map_pow,h,pen]
  calc
    _ = P * (i v * c^d)^m * (c*p)^(n+a) := by
      rw [wall]
      rw [Nat.mul_comm m d]
      simp only [mul_pow,pow_add,pow_mul]
      ring
    _ = _ := by rw [ep,one_pow,mul_one]

set_option maxHeartbeats 900000 in
theorem start (a n m : ℕ) (C : Data (originState hd)) :
    Local a n m C (Bideg (n+m*f.totalDegree)) := by
  intro x
  let y := originState hd
  change R27Initial66.Q at x
  obtain ⟨i,w,hw⟩ := (coordCover ℚ).exists_eq x
  change Fin 3 at i
  have hx : x ∈ patchOf i := ⟨w,trivial,hw⟩
  obtain ⟨p,bp,ep⟩ := denominator hd i
  have np : p ≠ 0 := fun e => by rw [e,map_zero,mul_zero] at ep; exact zero_ne_one ep
  refine ⟨p^(n+a),pow_ne_zero _ np,?_,?_⟩
  · exact (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
  have wall : Ideal.span {C.δ x} = Ideal.span {atO _ x hx (den i)} :=
    (C.wallSpec x).1.symm.trans (R27Initial66.reduced i x hx)
  obtain ⟨b,_,eb⟩ := Division.generators (C.wallSpec x).2 wall
  have norm : atField y x (atO _ x hx (den i)) = rho y (scaleAt i) :=
    atRead y x (patchOf i) hx (den i)
  have denEq : rho y (scaleAt i) = atField y x (C.δ x) * atField y x b :=
    norm.symm.trans ((congrArg (atField y x) eb).trans (map_mul _ _ _))
  obtain ⟨v,_,ev⟩ := Division.frames (Twist.readAt f.totalDegree (std i) x (inChart i hx)) (C.l x)
  have pen : C.pen x = v * atO _ x hx (den i) ^ f.totalDegree := by
    unfold Data.pen
    erw [ev,orderedSecond f i x hx,map_pow]
  intro P hP
  obtain ⟨r,hr⟩ := homogeneousRead P ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP) i
  have h : atField y x (atO (patchOf i) x hx r) = inc P * rho y (scaleAt i) ^ (n+m*f.totalDegree) := by
    refine (atRead y x (patchOf i) hx r).trans ?_
    refine (congrArg (rho y) hr).trans ?_
    erw [map_mul,map_pow,initialRead hd]
  rw [map_pow]
  apply beginCalc (atField y x) (inc p) (inc P) (rho y (scaleAt i)) f.totalDegree a n m
    (atO _ x hx r) b v (C.δ x) (C.pen x) ep h denEq
  exact (congrArg (atField y x) pen).trans ((map_mul _ _ _).trans
    (congrArg (atField y x v * ·) ((map_pow _ _ _).trans (congrArg (· ^ f.totalDegree) norm))))
end Beginning

section Path
variable {f : R} (hd : 0 < f.totalDegree)
def priceOf (a j l : ℕ) := if a = 0 then j else l

theorem lower {a m : ℕ} (ha : a ≤ 1) (hm : 0 < m) (n : ℕ)
    (q : State f × ℕ × ℕ)
    (path : Relation.ReflTransGen stepCosts (originState hd,0,0) q) :
    ∀ C : Data q.1, ∃ W : Submodule ℚ R, W ≤ Bideg (n + m*f.totalDegree) ∧
      Local a n m C W ∧
      (n + m*f.totalDegree + 1)*(n + m*f.totalDegree + 2) +
        m*priceOf a q.2.1 q.2.2 + m*(m+1)*mass q.1 ≤
      2*finrank ℚ W + m*(m+1)*f.totalDegree^2 := by
  induction path with
  | refl =>
    intro C
    refine ⟨_,le_rfl,start hd a n m C,?_⟩
    have h : mass (originState hd) = f.totalDegree^2 := startMass (Origin62.projective61 f hd).2
    simp only [priceOf,ite_self,mul_zero,add_zero,h]
    exact Nat.add_le_add_right (windowSize _) _
  | @tail w q _ last ih =>
    obtain ⟨c,g,⟨pr⟩,b,hb,hj,hl⟩ := last
    obtain ⟨C⟩ := dataExists w.1
    obtain ⟨W,sub,loc,bnd⟩ := ih C
    have fin := Submodule.finiteDimensional_of_le sub
    intro D
    obtain ⟨V,hV,lost,H⟩ := advance ha hm g hb C D W loc
    refine ⟨V,hV.trans sub,H,?_⟩
    have be : b = 1 ∨ b = 2 := by obtain ⟨_,_,_,h⟩ := hb; exact h.imp And.left And.left
    have eq := (stepArithmetic (finrank ℚ c.K) c.k a b m c.pos ha be hm).2
    have drop := geometricDrop pr
    have pay : priceOf a q.2.1 q.2.2 = priceOf a w.2.1 w.2.2 +
        (if a = 0 then bill (finrank ℚ c.K) (c.k-1) else bill (finrank ℚ c.K) (b+c.k-2)) := by
      unfold priceOf
      split <;> assumption
    rw [pay,mul_add m]
    rw [← drop,mul_add (m*(m+1))] at bnd
    omega

end Path

open R27Log68 (Mark weight poleSize)
open R27Degree70 (space ceilingAt Stable)
section Terminal
variable {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y)
  (B : R27Marks69.Atlas z) (tr : Transcendental ℚ f)
local notation "P₀" => pencil target z
local notation "D₀" => R27Marks69.marks z t B (pencil target z) tr

theorem finiteAbove (x : (P₀).curve) : (P₀).q x ∈ finiteDomain z.y z.free := by
  have h : (P₀).q ≫ (P₀).g = (P₀).p ≫ (P₀).η :=
    CategoryTheory.Limits.pullback.condition
  exact ⟨spMap (param f) ((P₀).p x),
    (congrArg (fun g : (P₀).curve ⟶ (P₀).T => g x) h).symm⟩

theorem penUnit (C : Data z.y) (x : (P₀).curve) : IsUnit (C.pen ((P₀).q x)) := by
  let w : z.y.G.X := (P₀).q x
  have H : w ∈ finiteDomain z.y z.free := finiteAbove z x
  change IsUnit (C.pen w)
  obtain ⟨V,hV⟩ := Set.mem_iUnion.mp ((coverFinite z.y z.free).choose_spec H)
  obtain ⟨_,hx⟩ := Set.mem_iUnion.mp hV
  obtain ⟨e,u,_⟩ := onFinite z.y z.free V 0 _ hx
  obtain ⟨v,hv,ev⟩ := Origin62.Division.frames e (C.l w)
  unfold Data.pen
  rw [ev]
  exact hv.mul u

include tr in
theorem wallNonunit (C : Data z.y) (x : Mark P₀) : ¬ IsUnit (C.δ ((P₀).q x.val)) := by
  let w : z.y.G.X := (P₀).q x.val
  have eq : idealAt (wall z.y) w = maximalIdeal (O w) := by
    unfold w
    rw [R27Marks69.centerEq z (P₀) tr x]
    exact genericIdeal z.y _
  change C.δ w ∈ maximalIdeal (O w)
  rw [← eq,(C.wallSpec _).1]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem planeIn (p : R) (n : ℕ) (h : p.totalDegree ≤ n) :
    inc p ∈ R27Composed67.genericWindow f n := by
  have le : (extend (E f) p).totalDegree ≤ n := by
    unfold R27Pencil59.extend MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective p (algebraMap ℚ (E f)).injective]
    exact h
  refine ⟨⟨extend (E f) p,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le⟩,?_⟩
  change toField f (R27Fibre60.evaluate f (extend (E f) p)) = _
  rw [evaluate_extend,toField_j]

theorem readOrder {A : Type} [CommRing A] (v : Seat59.Place) (e : A →+* K)
    (inj : Function.Injective e) (he : v.R = e.range) (δ g u : A)
    (nδ : δ ≠ 0) (nd : ¬IsUnit δ) (hg : IsUnit g)
    (a m : ℕ) (b : ℤ) (p q : K) (np : p ≠ 0) (nq : q ≠ 0)
    (bound : -b ≤ v.v q) (eq : e u * (q * e δ ^ a) = p * e g ^ m) :
    -(b - (a:ℤ)) ≤ v.v p := by
  have nz := (map_ne_zero_iff _ inj).mpr nδ
  have ng := (hg.map e).ne_zero
  have nu : e u ≠ 0 := fun h => by
    rw [h,zero_mul] at eq
    exact mul_ne_zero np (pow_ne_zero m ng) eq.symm
  have pos := (posIff v e inj he _ nz).mpr nd
  have aux (r : A) (hr : e r ≠ 0) : 0 ≤ v.v (e r) :=
    ((v.regular _).mp (he.symm ▸ (show e r ∈ e.range from ⟨r,rfl⟩))).resolve_left hr
  have zero := (aux g ng).antisymm' (le_of_not_gt (fun h => (posIff v e inj he g ng).mp h hg))
  have sum := congrArg v.v eq
  rw [v.product nu (mul_ne_zero nq (pow_ne_zero a nz)),v.product nq (pow_ne_zero a nz),
    v.product np (pow_ne_zero m ng),v.power nz,v.power ng,zero,mul_zero] at sum
  have l := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ v.v (e δ) from pos) (Int.natCast_nonneg a)
  have := aux u nu
  omega

def cuts (n a : ℕ) (x : Mark P₀) : ℤ := ceilingAt z t B (P₀) tr (n+a) x - a

theorem terminal {a n m : ℕ} (C : Data z.y) (W : Submodule ℚ R)
    (L : Local a n m C W) (p : R) (hp : p ∈ W) :
    inc p ∈ space D₀ (cuts z t B tr n a) := by
  rw [R27Degree70.mem]
  refine ⟨⟨j f p,toField_j _ _⟩,?_⟩
  intro x
  by_cases zero : inc p = 0
  · exact .inl zero
  obtain ⟨q,nq,dq,test⟩ := L ((P₀).q x.val)
  obtain ⟨u,h⟩ := test p hp
  have b := ((R27Degree70.mem D₀ _ _).mp
    (R27Degree70.planeWindow z t B (P₀) tr (n+a) (planeIn q _ dq))).2 x
  have nz (w : z.y.G.X) : C.δ w ≠ 0 := nonZeroDivisors.ne_zero (C.wallSpec w).2
  exact .inr (readOrder _ _ (atField_inj z.y _) (R27Marks69.ringEq z t (P₀) tr x)
    _ _ u (nz _) (wallNonunit z tr C x) (penUnit z C x.val)
    a m _ _ _ zero (Seat59.inc_ne nq) (b.resolve_left (Seat59.inc_ne nq)) h)
end Terminal

section Prices
/-- Choose a finite multiple that detects the integral slope; the constant
term need not be optimal. -/
theorem slope (n d a fee s γ w v M : ℕ)
    (rk : (v:ℤ) = 1 + ((n:ℤ)+a)*d - (a:ℤ)*s - γ)
    (low : (n+(2*M+1)*d+1)*(n+(2*M+1)*d+2) + (2*M+1)*fee ≤
       2*w + (2*M+1)*(2*M+1+1)*d^2)
    (up : w ≤ M+(2*M+1)*v) :
    (fee:ℤ)+2*γ+2*a*s ≤ (d:ℤ)^2-3*d+2+2*a*d := by
  have L : ((n:ℤ)+(2*M+1)*d+1)*(n+(2*M+1)*d+2) + (2*M+1)*fee ≤
       2*w + (2*M+1)*(2*M+1+1)*d^2 := by exact_mod_cast low
  have U : (w:ℤ) ≤ M+(2*M+1)*v := by exact_mod_cast up
  have claim : (2*(M:ℤ)+1)*((fee:ℤ)+2*γ+2*a*s-((d:ℤ)^2-3*d+2+2*a*d)) +
      ((n:ℤ)+1)*(n+2) ≤ 2*M := by
    linear_combination L + 2*U + 2*(2*(M:ℤ)+1)*rk
  by_contra! bad
  have H := mul_le_mul_of_nonneg_left
    (show (1:ℤ) ≤ (fee:ℤ)+2*γ+2*a*s-((d:ℤ)^2-3*d+2+2*a*d) by omega)
    (show (0:ℤ) ≤ 2*(M:ℤ)+1 by positivity)
  have : 0 ≤ ((n:ℤ)+1)*(n+2) := by positivity
  omega

variable {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y)
  (B : R27Marks69.Atlas z) (tr : Transcendental ℚ f)
local notation "P₀" => pencil target z
local notation "D₀" => R27Marks69.marks z t B (pencil target z) tr
variable [Fintype (Mark (pencil target z))] (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f)

include hd reg in
theorem largeCut {γ : ℕ} (st : Stable z t B P₀ tr γ) (a : ℕ) :
    ∃ n : ℕ, (finrank (E f) (space D₀ (cuts z t B tr n a)):ℤ) =
      1 + ((n:ℤ)+a)*f.totalDegree - (a:ℤ)*(∑ x, weight P₀ x : ℕ) - γ := by
  obtain ⟨k,large⟩ := st.2
  obtain ⟨b,hb⟩ := (Set.finite_range k).bddAbove
  let n := b.toNat
  have le : k ≤ cuts z t B tr n a := by
    intro x
    have nonneg := hb (Set.mem_range_self x)
    have pos := R27Marks69.polePos z t B P₀ tr x
    have h := Nat.mul_le_mul_left (n+a) (show 1 ≤ poleSize ((D₀).v x) from pos)
    unfold cuts ceilingAt
    rw [← Int.natCast_mul]
    rw [Nat.mul_one] at h
    apply le_sub_iff_add_le.mpr
    have h₁ : k x ≤ (n:ℤ) := le_trans nonneg (show b ≤ (n:ℤ) by unfold n; omega)
    exact (add_le_add_left h₁ _).trans (by exact_mod_cast h)
  refine ⟨n,?_⟩
  have h := large _ le
  have deg : R27Degree70.deg (cuts z t B tr n a) =
      ((n:ℤ)+a)*f.totalDegree - (a:ℤ)*(∑ x, weight P₀ x : ℕ) := by
    unfold R27Degree70.deg cuts ceilingAt
    rw [← R27Marks69.poleDegree z t B P₀ tr hd reg]
    push_cast
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [R27Degree70.defect,deg] at h
  omega

include hd reg in
theorem pathPrice {γ : ℕ} (st : Stable z t B P₀ tr γ)
    {j l : ℕ} (p : CostPath hd z.y j l) (a : ℕ) (ha : a ≤ 1) :
    (priceOf a j l:ℤ)+2*γ+2*a*(∑ x, weight P₀ x : ℕ) ≤
      (f.totalDegree:ℤ)^2-3*f.totalDegree+2+2*a*f.totalDegree := by
  obtain ⟨n,rk⟩ := largeCut z t B tr hd reg st a
  let V := space D₀ (cuts z t B tr n a)
  have fin := R27Degree70.finiteSpace z t B P₀ tr reg (cuts z t B tr n a)
  let M := finrank ℚ (Bideg n)
  let m := 2*M+1
  obtain ⟨C⟩ := dataExists z.y
  obtain ⟨W,sub,loc,bnd⟩ := lower hd ha (show 0 < m by unfold m; omega) n (z.y,j,l) p C
  have inside : W ≤ sliced V (n+m*f.totalDegree) :=
    fun q h => ⟨sub h,terminal z t B tr C W loc q h⟩
  have fs := Submodule.finiteDimensional_of_le
    (show sliced V (n+m*f.totalDegree) ≤ Bideg (n+m*f.totalDegree) from fun _ h => h.1)
  exact slope n _ a _ _ γ (finrank ℚ W) (finrank (E f) V) M rk
    ((Nat.le_add_right _ _).trans bnd) ((Submodule.finrank_mono inside).trans (upper V tr n m))

include hd reg in
/-- Two simultaneous one-sided deficits for every *actual* path, with the
same stabilized index and the residue degrees of the marked closed points. -/
theorem deficits {γ : ℕ} (st : Stable z t B P₀ tr γ)
    {j l : ℕ} (p : CostPath hd z.y j l) :
    j + 2*γ ≤ ordSize f.totalDegree ∧
    l + 2*γ + 2*(∑ x, weight P₀ x) ≤ logSize f.totalDegree + 2 := by
  have ord := pathPrice z t B tr hd reg st p 0 (by decide)
  have log := pathPrice z t B tr hd reg st p 1 (by decide)
  simp only [priceOf,↓reduceIte,Nat.one_ne_zero,Int.natCast_zero,Int.natCast_one,
    mul_zero,zero_mul,add_zero] at ord log
  have o : (ordSize f.totalDegree:ℤ) = (f.totalDegree:ℤ)^2-3*f.totalDegree+2 := by
    by_cases e : f.totalDegree = 1
    · rw [e]; decide
    unfold ordSize
    push_cast [Nat.cast_sub (show 1 ≤ f.totalDegree by omega),
      Nat.cast_sub (show 2 ≤ f.totalDegree by omega)]
    ring
  have l' : (logSize f.totalDegree:ℤ)+2 =
      (f.totalDegree:ℤ)^2-3*f.totalDegree+2+2*1*f.totalDegree := by
    unfold logSize
    push_cast [Nat.cast_sub (show 1 ≤ f.totalDegree by omega)]
    ring
  rw [← o] at ord
  rw [← l',mul_one] at log
  exact ⟨by exact_mod_cast ord,by exact_mod_cast log⟩

local instance ratAlg71 (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

theorem solveOne (r : R27Classification58.Regular f) (a : R27Composed67.OneMark f) :
    Solve f := by
  obtain ⟨e⟩ := R27Growth68.oneMark f r a
  obtain ⟨w,co⟩ := lineCoordinate (nonconstant r.1) e
  obtain ⟨D,hw⟩ := R27Intersection68.Chart.overConstants co
  apply solveFromPlane (toLaurent.comp D.φ) _ (R27Pencil59.extend L w)
  · intro c h
    change toLaurent (D.φ (R27Pencil59.extend L w)) = LaurentPolynomial.C c at h
    rw [hw,← toLaurent_C] at h
    have d := congrArg natDegree (toLaurent_injective h)
    rw [natDegree_X,natDegree_C] at d
    contradiction
  intro p
  rw [RingHom.comp_apply,D.base,toLaurent_C]

theorem solveTwo (a : R27Marks69.Two.Chart f) : Solve f := by
  obtain ⟨D⟩ := chartOfGeneric (R27Composed67.splitLaurent (R27Marks69.Two.forcedSplit a))
  obtain ⟨w,q,nq,h⟩ := D.clear (mon 1)
  apply solveFromPlane D.φ D.base w
  intro c hc
  rw [D.base,hc] at h
  have e : toLaurent (C c) = toLaurent (X^1*C (ci70 q)) := by
    rw [map_mul,toLaurent_C,toLaurent_X_pow,toLaurent_C]
    exact h
  have d := congrArg natDegree (toLaurent_injective e)
  rw [natDegree_C,mul_comm,natDegree_C_mul (RatFunc.algebraMap_ne_zero nq),natDegree_X_pow] at d
  contradiction

include hd reg in
theorem sharpSolve {γ : ℕ} (st : Stable z t B P₀ tr γ)
    {j l : ℕ} (p : CostPath hd z.y j l) (ord : ordSize f.totalDegree ≤ j)
    (log : logSize f.totalDegree ≤ l+2) :
    γ = 0 ∧ ((∑ x, weight P₀ x) = 1 ∨ (∑ x, weight P₀ x) = 2) ∧ Solve f := by
  obtain ⟨o,b⟩ := deficits z t B tr hd reg st p
  obtain ⟨w,hw⟩ := (P₀).punctured tr
  let x : Mark P₀ := ⟨w,hw⟩
  have pos := ((R27Log68.counted P₀ tr x).2.1).trans_le (Finset.single_le_sum
    (f := weight P₀) (fun i _ => Nat.zero_le _) (Finset.mem_univ x))
  have zero : γ = 0 := by omega
  subst γ
  have dich : (∑ i, weight P₀ i) = 1 ∨ (∑ i, weight P₀ i) = 2 := by omega
  refine ⟨rfl,dich,?_⟩
  rcases dich with one|two
  · obtain ⟨rat,only⟩ := R27Log68.singlePoint P₀ tr one x
    obtain ⟨u,nu,o⟩ := R27Degree70.simplePoleZero z t B P₀ tr reg st x
    exact solveOne reg (R27Marks69.simple z t B P₀ tr reg x rat only u nu o)
  exact solveTwo (Degree70Apply.weightTwo z t B P₀ tr hd reg st two)
end Prices

/-- The cost guards alone suffice. Neither composition nor existence
of a global adjoint section is needed for the implication. -/
theorem composedSolve {f : R} (hd : 0 < f.totalDegree)
    (z : Reached (assemble further (endGoal R27Tails67.tails67) f hd)) (t : Trace z.y)
    (reg : R27Classification58.Regular f)
    (ord : ∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j)
    (log : ∀ j l, CostPath hd z.y j l → logSize f.totalDegree ≤ l + 2) : Solve f := by
  obtain ⟨B⟩ := R27Marks69.anchored z
  let P := pencil target z
  have tr := nonconstant reg.1
  let _ := (P.finite tr).fintype
  obtain ⟨γ,st,_⟩ := R27Degree70.stable z t B P tr hd reg
  obtain ⟨j,l,p⟩ := paths hd z.y z.valid
  exact (sharpSolve z t B tr hd reg st p (ord j l p) (log j l p)).2.2

set_option maxHeartbeats 850000

open R27Log68 (Mark weight)
section Transport
variable {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t)
  (P : Extension z.fixed) (tr : Transcendental ℚ f)
local notation "P₁" => onMeeting z t m P

/- Reindex the fixed ambient datum only. The omitted sets agree because
the plane images agree, even though the selected levels differ. -/
include tr in
theorem sameData :
    z.fixed.r < (Meeting.A z t m).r ∧
    (P₁).T = P.T ∧ (P₁).π = P.π ∧ (P₁).chart = P.chart ∧ (P₁).g = P.g ∧
    (P₁).η = P.η ∧ (P₁).curve = P.curve ∧ (P₁).q = P.q ∧ (P₁).p = P.p ∧
    ((P₁).marks.support : Set (P₁).curve) = (P.marks.support : Set P.curve) := by
  refine ⟨m.later,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  refine ((P₁).support tr).trans (Eq.trans ?_ (P.support tr).symm)
  exact congrArg (fun U : Set P.curve => Uᶜ) (((P₁).image tr).trans (P.image tr).symm)

include tr in
theorem supports : ((P₁).marks.support : Set (P₁).curve) = (P.marks.support : Set P.curve) :=
  (sameData z t m P tr).2.2.2.2.2.2.2.2.2

abbrev reindex : Mark P₁ ≃ Mark P where
  toFun x := ⟨x.val,(supports z t m P tr).le x.property⟩
  invFun x := ⟨x.val,(supports z t m P tr).ge x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation "e₁" => reindex z t m P tr

variable (B : R27Marks69.Atlas z)
local notation "d₀" => R27Marks69.marks z t B P tr

def measured (K' : Type) [Field K'] (ι : E f →+* K') : ℕ :=
  letI := ι.toAlgebra
  finrank (E f) K'

theorem readWeight {Y : Seat59.Fixed f} (Q : Extension Y) (x : Q.curve)
    (h : x ∈ (Q.marks.support : Set Q.curve)) :
    weight Q ⟨x,h⟩ = measured (Q.curve.residueField x) (Q.residueMap x) := rfl

theorem alignedAction (x : P.curve) :
    (P₁).residueMap x = P.residueMap x ∧ action P₁ x = action P x := ⟨rfl,rfl⟩

include tr in
theorem alignedWeight (x : P.curve) (hx : x ∈ (P.marks.support : Set P.curve)) :
    weight P₁ ⟨x,(supports z t m P tr).ge hx⟩ = weight P ⟨x,hx⟩ :=
  (readWeight P₁ x _).trans ((congrArg (measured (P.curve.residueField x))
    (alignedAction z t m P x).1).trans (readWeight P x hx).symm)

theorem marked (x : P.curve) (hx : x ∈ (P.marks.support : Set P.curve)) :
    let y : Mark P := ⟨x,hx⟩
    (P₁).q x = P.q x ∧
    (P₁).q x = R27Terminal63.Components.eta z.y (R27Marks69.idx z P tr y) ∧
    ((d₀).v y).R = (atField z.y ((P₁).q x)).range ∧
    ∀ r : O x, ((d₀).v y).v ((R27Marks69.Poles.St d₀ y).iso r).val =
      ((d₀).v y).v (atField z.y ((P₁).q x) (((P₁).localIso tr x).symm r)) := by
  intro y
  exact ⟨rfl,R27Marks69.centerEq z P tr y,R27Marks69.ringEq z t P tr y,fun _ => rfl⟩
/-- The signed window test for the new index set reads precisely the
old normalized valuation at the corresponding point. -/
theorem sameWindow (k : Mark P → ℤ) (u : K) :
    u ∈ R27Degree70.space d₀ k ↔ u ∈ Set.range (toField f) ∧
      ∀ x : Mark P₁, u = 0 ∨ -k (e₁ x) ≤ ((d₀).v (e₁ x)).v u := by
  rw [R27Degree70.mem]
  exact and_congr_right' ((e₁).surjective.forall)
theorem reindexDegree {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (w : ι → ℕ) (v : κ → ℕ) (h : ∀ i, w i = v (e i)) (k : κ → ℤ) :
    (∑ i, k (e i) * (w i : ℤ)) = ∑ j, k j * (v j : ℤ) := by
  simp_rw [h]
  exact Equiv.sum_comp e (fun j => k j * (v j : ℤ))

theorem sumReindexed {Y Y' : Seat59.Fixed f} (Q : Extension Y) (Q' : Extension Y')
    [Fintype (Mark Q)] [Fintype (Mark Q')] (e : Mark Q' ≃ Mark Q)
    (h : ∀ x, weight Q' x = weight Q (e x)) (k : Mark Q → ℤ) :
    R27Degree70.deg (P := Q') (k ∘ e) = R27Degree70.deg k :=
  reindexDegree e (weight Q') (weight Q) h k

theorem weightAt (x : Mark P₁) : weight P₁ x = weight P (e₁ x) := by
  rcases x with ⟨x,hx⟩
  exact alignedWeight z t m P tr x ((supports z t m P tr).le hx)

theorem sameDegree [Fintype (Mark P)] [Fintype (Mark (onMeeting z t m P))]
    (k : Mark P → ℤ) :
    R27Degree70.deg (P := P₁) (k ∘ e₁) = R27Degree70.deg k :=
  sumReindexed P (P₁) (e₁) (weightAt z t m P tr) k
end Transport

/-- Distinct input guards. The towers themselves are identified via
their common construction, with no need for the other prefix. -/
theorem planeSelection :
    ∀ cap f hf ns ng np nb nm,
      select (planeT further (endGoal R27Tails67.tails67) cap f hf ns ng np nb nm) =
        select (assemble further (endGoal R27Tails67.tails67) f (Origin62.positive f ns)) :=
  fun _ _ _ _ _ _ _ _ => rfl

theorem sectorSelection :
    ∀ s t f hs hd hi hu ns arc,
      select (sectorT further (endGoal R27Tails67.tails67) s t f hs hd hi hu ns arc) =
        select (assemble further (endGoal R27Tails67.tails67) f (lt_trans (by decide) hd)) :=
  fun _ _ _ _ _ _ _ _ _ => rfl

theorem disjointGuards {f : R} (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (hu : ¬BddBelow (Set.range (integerEvaluation f))) : False :=
  hu ⟨0,by rintro _ ⟨x,rfl⟩; exact hf x⟩

set_option maxHeartbeats 1500000

open R27Transverse67 (Pair PrincipalPair localRead)
open R27Intersection68 (Numerical realized members)
section PlanePair
variable {f : R} {Y : Seat59.Fixed f}
open R27Intersection68.Ratio

theorem localComp {S : Scheme.{0}} {L : Type} [CommRing L] [IsLocalRing L]
    (g : sp R ⟶ S) {U : S.Opens} (hg : ∀ x, g x ∈ U)
    (q : R →+* L) (h : supp (spMap q ≫ g) ∈ U) (a : Γ(S,U)) :
    (Scheme.stalkClosedPointTo (spMap q ≫ g)).hom (atO U _ h a) = q (evalRing g hg a) := by
  let m := spMap q
  have htop : m.appLE ⊤ ⊤ le_rfl = m.appTop := Scheme.Hom.appLE_eq_app m
  have eq : S.presheaf.germ U _ h ≫ Scheme.stalkClosedPointTo (m ≫ g) =
      (g.appLE U ⊤ (fun _ _ => hg _) ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom q := by
    rw [valueTop,Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
    refine (congrArg (· ≫ (Scheme.ΓSpecIso (.of L)).hom)
      (Scheme.Hom.appLE_comp_appLE m g U ⊤ ⊤ (fun _ _ => hg _) le_rfl).symm).trans ?_
    rw [htop]
  exact ConcreteCategory.congr_hom eq a

theorem localPair (p : R27Transverse67.Pair Y) (B : R27Transverse67.Frame p)
    (free : ∀ x, PrincipalPair p B x) (J : Ideal R) [J.IsPrime] :
    let q := algebraMap R (Localization.AtPrime J)
    q (read Y p.m p.u) ∣ q p.V ∨ q p.V ∣ q (read Y p.m p.u) := by
  intro q
  let y := spMap q ≫ Y.G.base.ι
  let z := supp y
  let k := (Scheme.stalkClosedPointTo y).hom
  have hy : z ∈ region Y := inside Y _
  let c := k (B.β z (germ _ (W p) z hy))
  have nc : c ≠ 0 := ((trivializes p B _ hy).map k).ne_zero
  have eq (u : Sec Y p.m) : k (localRead p B u z) = q (read Y p.m u) * c := by
    obtain ⟨t,h,ht⟩ := coefficient p B u
    erw [h _ hy,map_mul,← ht]
    exact congrArg (· * c) (localComp Y.G.base.ι (inside Y) q hy t)
  rcases free z with h|h
  · have he := map_dvd k h
    rw [eq,eq,mul_dvd_mul_iff_right nc] at he
    exact .inl he
  have he := map_dvd k h
  rw [eq,eq,mul_dvd_mul_iff_right nc] at he
  exact .inr he

theorem residualUnit (p : R27Transverse67.Pair Y) (B : R27Transverse67.Frame p)
    (free : ∀ x, PrincipalPair p B x) :
    R27Intersection68.residual (read Y p.m p.u) p.V = ⊤ := by
  by_contra h
  obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal _ h
  exact R27Intersection68.avoidsPrime J _ _ (localPair p B free J) le

/-- Clear the common factor after testing every prime of the original
plane. Relative primality alone would not ensure a unit ideal. -/
theorem reducePair (p : R27Transverse67.Pair Y) (B : R27Transverse67.Frame p)
    (free : ∀ x, PrincipalPair p B x) :
    ∃ a b : R, IsCoprime a b ∧ b ≠ 0 ∧ inc a = p.q * inc b := by
  obtain ⟨a,b,g,rel,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors
    (read Y p.m p.u) p.un p.V
  have e := residualUnit p B free
  have ng : g ≠ 0 := fun h => p.vn (by change p.V = 0; rw [← hb,h,zero_mul])
  have nb : b ≠ 0 := fun h => p.vn (by change p.V = 0; rw [← hb,h,mul_zero])
  rw [← ha,← hb,R27Intersection68.cancel ng,R27Intersection68.residualEq rel] at e
  refine ⟨a,b,?_,nb,?_⟩
  · exact Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp e)
  apply mul_left_cancel₀ (Seat59.inc_ne ng)
  have q : p.q * inc p.V = inc (read Y p.m p.u) := div_mul_cancel₀ _ p.denomNe
  rw [← ha,← hb,map_mul,map_mul] at q
  exact q.symm.trans (mul_left_comm _ _ _)
end PlanePair

section Descent
open IntermediateField
local instance ratFunc71 (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

theorem mappedDegree {F : Type} [Field F] [Algebra ℚ F] (φ : R →ₐ[ℚ] F[X]) (v : R)
    (p : ℚ[X]) : (φ (atBase v p)).natDegree = p.natDegree * (φ v).natDegree := by
  change (φ (aeval v p)).natDegree = _
  rw [← aeval_algHom_apply,← aeval_map_algebraMap F]
  change ((p.map (algebraMap ℚ F)).comp (φ v)).natDegree = _
  rw [natDegree_comp,natDegree_map]

/-- Minimality on one varying line excludes composition. -/
theorem primitive {F : Type} [Field F] [Algebra ℚ F] (φ : R →ₐ[ℚ] F[X])
    (a : R) (nc : ∀ c : ℚ, a ≠ MvPolynomial.C c) (scalar : (φ a).natDegree = 0) :
    ∃ v : R, R27Classification58.Regular v ∧ (φ v).natDegree = 0 := by
  obtain ⟨l,hl⟩ := lineTest nc
  let D (n : ℕ) := ∃ v : R, (φ v).natDegree = 0 ∧ 0 < n ∧ (l v).natDegree = n
  have ex : ∃ n, D n := ⟨_,a,scalar,hl,rfl⟩
  obtain ⟨v,hv,pos,ev⟩ := Nat.find_spec ex
  refine ⟨v,⟨?_,?_⟩,hv⟩
  · intro c e
    have z : l v = C c := by rw [e]; exact l.commutes c
    rw [z,natDegree_C] at ev
    omega
  intro u p hp e
  rw [e,mappedDegree] at hv ev
  have hu : (φ u).natDegree = 0 := (mul_eq_zero.mp hv).resolve_left (by omega)
  have pu : 0 < (l u).natDegree := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at ev
    omega
  have min := Nat.find_min' ex (show D (l u).natDegree from ⟨u,hu,pu,rfl⟩)
  nlinarith

theorem generates {v : R} {t : K} (reg : R27Classification58.Regular v)
    (hv : inc v ∈ ℚ⟮t⟯) : ℚ⟮inc v⟯ = ℚ⟮t⟯ := by
  apply le_antisymm (adjoin_simple_le_iff.mpr hv)
  apply adjoin_simple_le_iff.mpr
  by_contra bad
  have hi := R27Pencil59.transverse reg bad
  have ht := hi.transcendental_adjoin (i := 0) (s := {(1 : Fin 2)}) (by decide)
  rw [Set.image_singleton] at ht
  change Transcendental (Algebra.adjoin ℚ {t}) (inc v) at ht
  exact ht (IntermediateField.isAlgebraic_adjoin_iff.mp
    (show IsAlgebraic ℚ⟮t⟯ (inc v) from isAlgebraic_algebraMap (x := (⟨inc v,hv⟩ : ℚ⟮t⟯))))

/-- A polynomial parametrization over the specified field. The equation
on fractions fixes the base, with no surjectivity condition. -/
def Cover (F : IntermediateField ℚ K) : Prop :=
  ∃ φ : R →ₐ[ℚ] Polynomial F, ∀ (a b : R) (c : F),
    φ a = C c * φ b ↔ inc a = c.val * inc b

theorem affineOfCover {v : R} (cov : Cover ℚ⟮inc v⟯) : AffineMap v := by
  obtain ⟨φ,rule⟩ := cov
  have one (a : R) (c : E v) : φ a = C c ↔ inc a = c.val := by
    simpa only [map_one,mul_one] using rule a 1 c
  have inj : Function.Injective φ := by
    intro a b h
    apply inc_injective
    simpa using (rule a b 1).mp (by simpa using h)
  have unit (s : S v) : IsUnit (φ.toRingHom s.val) := by
    obtain ⟨hs,ns⟩ := memS.mp s.property
    let c : E v := ⟨inc s.val,memField hs⟩
    have nc : c ≠ 0 := fun h => Seat59.inc_ne ns (congrArg Subtype.val h)
    exact Polynomial.isUnit_iff.mpr ⟨c,isUnit_iff_ne_zero.mpr nc,((one s.val c).mpr rfl).symm⟩
  let g : FibreRing v →+* Polynomial (E v) := IsLocalization.lift unit
  have onR (a : R) : g (j v a) = φ a := IsLocalization.lift_eq unit _
  have ig : Function.Injective g := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := S v)
    intro a h
    change g (j v a) = 0 at h
    rw [onR] at h
    rw [inj (h.trans (map_zero φ).symm),map_zero]
  refine ⟨{g with commutes' := ?_},ig⟩
  intro c
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (S v) (algebraMap (E v) (FibreRing v) c)
  change algebraMap (E v) (FibreRing v) c * j v b.val = j v a at e
  have eq := congrArg (toField v) e
  rw [map_mul,AlgHom.commutes,toField_j,toField_j] at eq
  change g _ = C c
  apply (unit b).mul_right_cancel
  have he := congrArg g e
  rw [map_mul,onR,onR] at he
  exact he.trans ((rule _ _ _).mpr eq.symm)

theorem constantPolynomial {F : Type} [Field F] [Algebra ℚ F] (φ : R →ₐ[ℚ] F[X])
    {q : K} (tr : Transcendental ℚ q) {a b : R} (cop : IsCoprime a b) (nb : b ≠ 0)
    (eq : inc a = q * inc b) (u : F) (e : φ a = C u * φ b) :
    ∃ w : R, (∀ i : ℚ, w ≠ MvPolynomial.C i) ∧ (φ w).natDegree = 0 := by
  have un : IsUnit (φ b) := by
    obtain ⟨l,r,h⟩ := cop
    have k := congrArg φ h
    rw [map_add,map_mul,map_mul,e,map_one] at k
    apply isUnit_iff_dvd_one.mpr
    refine ⟨φ l * C u + φ r,?_⟩
    exact k.symm.trans (by ring)
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp un
  have z : ∃ w : R, (∀ i : ℚ, w ≠ MvPolynomial.C i) ∧ (φ w).natDegree = 0 := by
    by_cases h : ∀ i : ℚ, b ≠ MvPolynomial.C i
    · exact ⟨b,h,by rw [← hc,natDegree_C]⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨a,?_,by rw [e,← hc,← map_mul,natDegree_C]⟩
    intro j hj
    apply tr
    have r : q = inc a / inc b := (eq_div_iff (Seat59.inc_ne nb)).mpr eq.symm
    rw [r,hi,hj]
    rw [show inc (MvPolynomial.C j) = algebraMap ℚ K j by rw [IsScalarTower.algebraMap_apply ℚ R K]; rfl,
      show inc (MvPolynomial.C i) = algebraMap ℚ K i by rw [IsScalarTower.algebraMap_apply ℚ R K]; rfl]
    rw [← map_div₀]
    exact isAlgebraic_algebraMap _
  exact z

theorem lineOfAffine {v : R} (reg : R27Classification58.Regular v)
    (A : AffineMap v) : LineSolve v := by
  obtain ⟨l⟩ := R27Growth68.oneMark v reg (oneParam A)
  obtain ⟨_,co⟩ := lineCoordinate (nonconstant reg.1) l
  exact solveLine co

/-- Descend a cover using the freely presented raw ratio. It need not
generate the connected base field by itself. -/
theorem recoverGenerator {t : K} (cov : Cover ℚ⟮t⟯) {q : K}
    (hq : q ∈ ℚ⟮t⟯) (tr : Transcendental ℚ q)
    {a b : R} (cop : IsCoprime a b) (nb : b ≠ 0) (eq : inc a = q * inc b) :
    ∃ v : R, ℚ⟮inc v⟯ = ℚ⟮t⟯ ∧ LineSolve v := by
  let F : IntermediateField ℚ K := ℚ⟮t⟯
  obtain ⟨φ,hφ⟩ := cov
  let u : F := ⟨q,hq⟩
  have e : φ a = C u * φ b := (hφ a b u).mpr eq
  have z := constantPolynomial φ tr cop nb eq u e
  obtain ⟨w,nc,dw⟩ := z
  obtain ⟨v,reg,dv⟩ := primitive φ w nc dw
  have h : inc v ∈ F := by
    have h := (hφ v 1 ((φ v).coeff 0)).mp
      (by rw [map_one,mul_one]; exact eq_C_of_natDegree_eq_zero dv)
    rw [map_one,mul_one] at h
    rw [h]
    exact ((φ v).coeff 0).property
  have gen := generates (t := t) reg h
  have A : AffineMap v := by
    apply affineOfCover
    rw [gen]
    exact ⟨φ,hφ⟩
  exact ⟨v,gen,lineOfAffine reg A⟩
end Descent

set_option maxHeartbeats 1500000

section Raw
open Polynomial.Bivariate IntermediateField
variable {F : Type} [Field F] [Algebra ℚ F]
local instance ratAlgRaw (k : Type) [Field k] : Algebra k (RatFunc k) :=
  RatFunc.instAlgebraOfPolynomial k k

theorem rawIndependent (u : F) (tr : Transcendental ℚ u) (v : F[X]) (pos : 0 < v.natDegree) :
    AlgebraicIndependent ℚ ![RatFunc.C u,algebraMap F[X] (RatFunc F) v] := by
  let g := algebraMap F[X] (RatFunc F)
  let x := ![RatFunc.C u,g v]
  let l := MvPolynomial.aeval (R := ℚ) x
  let k := aeval (R := ℚ) u
  let j := l.toRingHom.comp (equivMvPolynomial ℚ).toRingEquiv.toRingHom
  let h := (aeval (R := F) (g v)).toRingHom.comp (mapRingHom k.toRingHom)
  have e : j = h := by
    apply Polynomial.ringHom_ext
    · apply funext_iff.mp
      change (fun p => (j.comp C) p) = (fun p => (h.comp C) p)
      suffices j.comp C = h.comp C by rw [this]
      apply Polynomial.ringHom_ext
      · intro c
        simp [j,l,k,h,IsScalarTower.algebraMap_apply ℚ F (RatFunc F)]
      simp [j,l,h,k,x]
    simp [j,l,h,k,x]
  have ij : Function.Injective j := by
    rw [e]
    have p : 0 < (g v).intDegree := by
      rw [show (g v).intDegree = _ from RatFunc.intDegree_polynomial]
      exact_mod_cast pos
    exact (poleInj (g v) p).comp (Polynomial.map_injective _ (transcendental_iff_injective.mp tr))
  intro p q he
  obtain ⟨p,rfl⟩ := (equivMvPolynomial ℚ).surjective p
  obtain ⟨q,rfl⟩ := (equivMvPolynomial ℚ).surjective q
  exact congrArg (equivMvPolynomial ℚ) (ij (a₁ := p) (a₂ := q) he)

/-- Work on the principal open of the denominator. Independence of
the two images contradicts a kernel in transcendence degree at most two. -/
theorem fractionInj {L' : Type} [Field L'] [Algebra ℚ L'] (ψ : R →+* L')
    (a b c : R) (nb : ψ b ≠ 0) (u : L') (eq : ψ a = u * ψ b)
    (ind : AlgebraicIndependent ℚ ![u,ψ c]) : Function.Injective ψ := by
  let A := Localization.Away b
  let i := algebraMap R A
  have n : b ≠ 0 := fun h => nb (by rw [h,map_zero])
  have ok := isUnit_iff_ne_zero.mpr (Seat59.inc_ne n)
  let k : A →+* K := IsLocalization.Away.lift b ok
  have ki : Function.Injective k := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers b)
    intro r hr
    have h : inc r = 0 := (IsLocalization.Away.lift_eq (S := A) b ok r).symm.trans hr
    rw [inc_injective (h.trans (map_zero inc).symm),map_zero]
  let _ : IsDomain A := Function.Injective.isDomain k ki
  let _ : Algebra ℚ A := inferInstanceAs (Algebra ℚ (Localization.Away b))
  have dim := (trdeg_le_of_injective k.toRatAlgHom ki).trans Origin62.Integral.trdeg
  let l := (IsLocalization.Away.lift (S := A) b (isUnit_iff_ne_zero.mpr nb)).toRatAlgHom
  have onR (r : R) : l (i r) = ψ r := IsLocalization.Away.lift_eq (S := A) b (isUnit_iff_ne_zero.mpr nb) r
  let w := i a * IsLocalization.Away.invSelf (S := A) b
  have el : l w = u := by
    have inv := congrArg l (IsLocalization.Away.mul_invSelf (S := A) b)
    rw [map_mul,map_one,onR] at inv
    unfold w
    rw [map_mul,onR,eq,mul_assoc,inv,mul_one]
  have er : l ∘ ![w,i c] = ![u,ψ c] := by
    funext j
    fin_cases j
    · exact el
    exact onR c
  apply (injective_iff_map_eq_zero (G := R) (H := L') ψ).mpr
  intro r hr
  by_contra nr
  have ni : i r ≠ 0 := fun h => Seat59.inc_ne nr
    ((IsLocalization.Away.lift_eq (S := A) b ok r).symm.trans
      ((congrArg k h).trans (map_zero _)))
  exact R27Trace70.drop l (i r) ni ((onR r).trans hr) dim ![w,i c] (er.symm ▸ ind)

abbrev chosen (t : K) : ℚ⟮t⟯ := ⟨t,mem_adjoin_simple_self _ _⟩

/-- A single cleared equation in two polynomials over the same constant
field. The denominator must survive and some coordinate must move. -/
def Raw (t : K) : Prop :=
  ∃ a b : R, inc a = t * inc b ∧
    ∃ x : Fin 2 → Polynomial ℚ⟮t⟯,
      let φ := MvPolynomial.aeval (R := ℚ) x
      φ b ≠ 0 ∧ φ a = C (chosen t) * φ b ∧ ∃ i, 0 < (x i).natDegree

theorem rawCover {t : K} (tr : Transcendental ℚ t) (h : Raw t) : Cover ℚ⟮t⟯ := by
  obtain ⟨a,b,eq,x,nb,rel,i,pos⟩ := h
  let F := ℚ⟮t⟯
  let φ := MvPolynomial.aeval (R := ℚ) x
  let g := algebraMap (Polynomial F) (RatFunc F)
  let ψ := g.comp φ.toRingHom
  have read (r : R) : ψ r = g (φ r) := rfl
  have nt : Transcendental ℚ (chosen t) := fun bad => tr (bad.algHom F.val)
  have eb : ψ b ≠ 0 := RatFunc.algebraMap_ne_zero nb
  have ea : ψ a = RatFunc.C (chosen t) * ψ b := by
    change φ a = C (chosen t) * φ b at rel
    rw [read,read,rel,map_mul,RatFunc.algebraMap_C]
  have hi : Function.Injective ψ := by
    let _ : Algebra ℚ (RatFunc F) := RatFunc.instAlgebraOfPolynomial F ℚ
    apply fractionInj ψ a b (MvPolynomial.X i) eb _ ea
    rw [read,MvPolynomial.aeval_X]
    exact rawIndependent _ nt _ pos
  let l : K →+* RatFunc F := IsFractionRing.lift hi
  have el (r : R) : l (inc r) = ψ r := IsFractionRing.lift_algebraMap hi r
  have onT : l t = RatFunc.C (chosen t) := by
    apply mul_right_cancel₀ eb
    exact (congrArg (l t * ·) (el b).symm).trans ((map_mul _ _ _).symm.trans
      ((congrArg l eq.symm).trans ((el a).trans ea)))
  have all : l.toRatAlgHom.comp F.val = RatFunc.C.toRatAlgHom := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ rfl
    exact onT
  refine ⟨φ,fun u v c => ?_⟩
  have fix : l c.val = RatFunc.C c := DFunLike.congr_fun all c
  rw [← (RatFunc.algebraMap_injective (↥F)).eq_iff,map_mul,RatFunc.algebraMap_C,
    ← l.injective.eq_iff (a := inc u),map_mul,fix,el,el]
  rfl
end Raw

section Rigid
open R27Intersection68 (Numerical realized members Estimate)

open R27Balance69.Connected (hits infinity)
open R27Transverse67 (PrincipalPair Stein)
open CategoryTheory.Limits
variable {f : R} {Y : Seat59.Fixed f}

/-- A sufficient numerical input on this fixed datum only. No sector
prefix. Proper trace is already inherited. -/
def Ray (Y : Seat59.Fixed f) : Prop :=
  ∃ e : R27Intersection68.Divisor Y → ℤ, R27Trace70.Balanced e ∧
    ∀ p : R27Transverse67.Pair Y, Estimate (members p).first e

theorem fromProjection (h : ∀ e : R27Intersection68.Divisor Y → ℤ,
    R27Trace70.Balanced e → R27Rank70.Projection e) : Ray Y := by
  obtain ⟨e,he,_,_⟩ := R27Trace70.allPairs Y
  obtain ⟨b,F,_⟩ := R27Trace70.surfaceOfEnvelope he (R27Rank70.projected he (h e he))
  refine ⟨e,he,fun p => ?_⟩
  have k := R27Balance69.estimate F (members p).first
  rw [R27Trace70.selfIndex] at k
  exact k

theorem numerical (h : Ray Y) (p : R27Transverse67.Pair Y) : Numerical p := by
  obtain ⟨e,he,u,a⟩ := R27Trace70.allPairs Y
  obtain ⟨d,hd,est⟩ := h
  refine ⟨(a p).1,e,?_⟩
  rw [(a p).2,← u d hd]
  exact est p

/-- No polynomial generator, fibre isomorphism or presentation has
to be furnished. The polynomial cover need only exist on the one-hit leaf. -/
def Leaf (P : Extension Y) : Prop :=
  ∀ p : R27Transverse67.Pair Y, (∀ x, PrincipalPair p (members p).basis x) →
    ∃ d : R27Balance69.Connected.Data p P,
      Nonempty (R27Balance69.Connected.MarksData d) ∧
      (hits d = 1 → infinity d = 1 → Raw d.t)

theorem rigidFactor {T : Tower f} (z : Reached T) (t : Trace z.y) (m : Meeting z t)
    (hd : 0 < f.totalDegree) (reg : R27Classification58.Regular f)
    (order : ∃ i, FixedOrder (Meeting.A z t m) i) (rigid : RigidPole (Meeting.A z t m))
    (ray : Ray (Meeting.A z t m)) (leaf : Leaf (onMeeting z t m (pencil target z))) :
    Factor (onMeeting z t m (pencil target z)) := by
  let A := Meeting.A z t m
  let P := onMeeting z t m (pencil target z)
  have : IrreducibleSpace P.T := R27Balance69.Base.irreducible
  have low : Small A := fun j _ => ceiling A ((fixedIffSmall A hd).mp order) j
  intro p
  let h := numerical ray p
  let I := realized p h
  have free := I.free low
  obtain ⟨d,⟨a⟩,cov⟩ := leaf p free
  let S := R27Balance69.Connected.stein d a I low
  obtain ⟨g,gl⟩ := R27Intersection68.Ratio.glue p I.frame target free
  have hg : R27Intersection68.Ratio.Presents p P g := ⟨R27Smooth62.ratUnique _ _,
    fun _ _ w nz => R27Intersection68.Ratio.onPlane p I.frame target free gl w nz⟩
  have eq := R27Balance69.Connected.every d g hg
  have sq := R27Balance69.Base.generic P d.B d.σ d.fin d.comm
  have hit := S.hit hd rigid (R27Intersection68.Marks.comparison S g hg ⟨d.B,d.σ,eq,sq⟩)
  obtain ⟨one,last⟩ := (S.numbers reg low).2.2.2.resolve_right fun no => hit.ne' no.1
  obtain ⟨b,c,cop,nc,readEq⟩ := reducePair p I.frame free
  obtain ⟨v,ev,sol⟩ := recoverGenerator (rawCover d.tr (cov one last)) (R27Balance69.Connected.factor d)
    p.trans cop nc readEq
  refine ⟨h,S,⟨v,ev,sol⟩,d.B,d.σ,?_,sq⟩
  change Matches p P (d.map ≫ d.B)
  rw [eq]
  exact hg.2 _ inc p.denomNe
end Rigid

section Scope
open R27Log68 (Mark weight)
open R27Degree70 (Stable)
variable {f : R} {T : Tower f} (z : Reached T) (t : Trace z.y)
  (B : R27Marks69.Atlas z) (tr : Transcendental ℚ f)
local notation "P₀" => pencil target z
variable [Fintype (Mark (pencil target z))]

theorem excluded (op : OpenPencil f) (np : ¬ParityLevels f) : ¬Solve f := by
  intro sol
  rcases (criterion op.primitive).mp sol with a|b
  · exact R27Tails67.noRuling op (.inl (R27Growth68.oneMark f op.primitive (oneParam a)))
  exact R27Growth68.noMultiplicative op np (R27Composed67.splitLaurent (twoParam b))

/-- The actual plane guard cuts down the open case in both branches.
No hypothesis about the sector arc is used. -/
theorem planeGap (hd : 0 < f.totalDegree) (op : OpenPencil f) (np : ¬ParityLevels f)
    {γ : ℕ} (st : Stable z t B P₀ tr γ) {j l : ℕ} (p : CostPath hd z.y j l)
    (ord : ordSize f.totalDegree ≤ j) :
    j = ordSize f.totalDegree ∧ γ = 0 ∧ 3 ≤ ∑ x, weight P₀ x ∧
      l + 4 ≤ logSize f.totalDegree := by
  have reg := op.primitive
  obtain ⟨o,b⟩ := deficits z t B tr hd reg st p
  have gz : γ = 0 := by omega
  subst γ
  have many : 3 ≤ ∑ x, weight P₀ x := by
    obtain ⟨w,hw⟩ := (P₀).punctured tr
    let x : Mark P₀ := ⟨w,hw⟩
    have pos := ((R27Log68.counted P₀ tr x).2.1).trans_le (Finset.single_le_sum
      (f := weight P₀) (fun i _ => Nat.zero_le _) (Finset.mem_univ x))
    by_contra! small
    apply excluded op np
    rcases (show (∑ i, weight P₀ i) = 1 ∨ (∑ i, weight P₀ i) = 2 by omega) with one|two
    · obtain ⟨rat,only⟩ := R27Log68.singlePoint P₀ tr one x
      obtain ⟨u,nu,o⟩ := R27Degree70.simplePoleZero z t B P₀ tr reg st x
      exact solveOne reg (R27Marks69.simple z t B P₀ tr reg x rat only u nu o)
    exact solveTwo (Degree70Apply.weightTwo z t B P₀ tr hd reg st two)
  exact ⟨by omega,rfl,many,by omega⟩
end Scope

/-- Only the rigid implication. The existential is outside all three
post-meeting guards and both pair hypotheses. -/
def Only (F : ∀ {f : R} {Y : Seat59.Fixed f}, Extension Y → Prop) : Prop :=
  ∀ cap f hf ns ng np nb nm,
    let z := select (planeT further (endGoal R27Tails67.tails67) cap f hf ns ng np nb nm)
    let Y := z.fixed
    let P := pencil target z
    Germs60.ClosedPencil f → GeometricallyIntegral (spMap (scalar f)) →
    Compared P (nonconstant (domainRegular f _ ns).1) → Smooth P.p →
    let hd := Origin62.positive f ns
    let t := Classical.choice (Trace.history hd z.valid)
    ¬Y.big → Low Y →
    ∃ m : Meeting z t, (∃ i, FixedOrder (Meeting.A z t m) i) →
      ¬AdjSection z.y →
      (∀ j l, CostPath hd z.y j l → ordSize f.totalDegree ≤ j) →
      (let A := Meeting.A z t m
       GenericPair A → RigidPole A → F (onMeeting z t m P))

def RigidOnly := Only (@Factor)

def Geometric := Only (fun {_ Y} P => Ray Y ∧ Leaf P)

theorem discharge (r : RigidOnly) : R27Reached71Freeze.Target := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,go⟩ := r cap f hf ns ng np nb nm cl gi cmp sm neg low
  refine ⟨m,fun order sec ord => ⟨fun _ log => ?_,go order sec ord⟩⟩
  exact composedSolve hd z t (domainRegular f _ ns) ord log

theorem exactRemainder : R27Reached71Freeze.Target ↔ RigidOnly := by
  refine ⟨?_,discharge⟩
  intro w cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,go⟩ := w cap f hf ns ng np nb nm cl gi cmp sm neg low
  exact ⟨m,fun order sec ord => (go order sec ord).2⟩

theorem viaGeometry (g : Geometric) : RigidOnly := by
  intro cap f hf ns ng np nb nm z Y P cl gi cmp sm hd t neg low
  obtain ⟨m,go⟩ := g cap f hf ns ng np nb nm cl gi cmp sm neg low
  refine ⟨m,fun order sec ord pair rigid => ?_⟩
  obtain ⟨ray,leaf⟩ := go order sec ord pair rigid
  exact rigidFactor z t m hd (domainRegular f _ ns) order rigid ray leaf

end R27Reached71
end
