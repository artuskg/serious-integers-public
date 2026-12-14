import row31_phasetests.TraceRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Row31.Hermite
open Polynomial Module
open scoped ComplexConjugate

/- A pair of nonreal roots carries one real and one imaginary coordinate.
At a nonzero value of g we change coordinates by a complex square root.
The change is used solely to prove inertia, never in the decision procedure. -/
namespace Split

def twist (a : ℂ) : ℂ :=
  if a = 0 then 1 else Classical.choose (IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide))

lemma twist_sq {a : ℂ} (ha : a ≠ 0) : twist a ^ 2 = a := by
  simp only [twist,ha,↓reduceIte]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide))

lemma twist_ne (a : ℂ) : twist a ≠ 0 := by
  by_cases h : a = 0
  · simp [twist,h]
  intro hz
  apply h
  rw [← twist_sq h,hz]
  norm_num

def coord (y : ℝ) (a u : ℂ) : ℝ :=
  if 0 < y then (twist a * u).re
  else if y < 0 then (twist (conj a) * conj u).im else u.re

def weight (y : ℝ) (a : ℂ) : ℝ :=
  if 0 < y then (if a = 0 then 0 else 2)
  else if y < 0 then (if a = 0 then 0 else -2) else a.re

lemma coord_zero_pos {y : ℝ} {a u : ℂ} (hy : 0 < y)
    (h : coord y a u = 0) (h' : coord (-y) (conj a) (conj u) = 0) : u = 0 := by
  apply (mul_eq_zero.mp (show twist a * u = 0 from ?_)).resolve_left (twist_ne _)
  apply Complex.ext
  · simpa [coord,hy] using h
  · simpa [coord,hy,hy.not_gt] using h'

lemma coord_zero {y : ℝ} {a u : ℂ} (hu : y = 0 → conj u = u)
    (h : coord y a u = 0) (h' : coord (-y) (conj a) (conj u) = 0) : u = 0 := by
  rcases lt_trichotomy 0 y with hy|hy|hy
  · exact coord_zero_pos hy h h'
  · have he := congrArg Complex.im (hu hy.symm)
    simp only [Complex.conj_im] at he
    apply Complex.ext
    · simpa [coord,← hy] using h
    · simp only [Complex.zero_im]; linarith
  · have hx := coord_zero_pos (neg_pos.mpr hy) h' (by simpa using h)
    simpa using congrArg (starRingEnd ℂ) hx

def contribution (y : ℝ) (a u : ℂ) := weight y a * (coord y a u)^2

lemma pair_pos {y : ℝ} (hy : 0 < y) (a u : ℂ) :
    contribution y a u + contribution (-y) (conj a) (conj u) = 2 * (a * u^2).re := by
  by_cases ha : a = 0
  · simp [contribution,weight,hy,hy.not_gt,ha]
  have he : a * u^2 = (twist a * u)^2 := by rw [mul_pow,twist_sq ha]
  rw [he]
  simp [contribution,weight,coord,hy,hy.not_gt,ha,sq,Complex.mul_re]
  ring

lemma pair_sum (y : ℝ) (a u : ℂ) (hu : y = 0 → conj u = u) :
    contribution y a u + contribution (-y) (conj a) (conj u) = 2 * (a * u^2).re := by
  rcases lt_trichotomy 0 y with hy|hy|hy
  · exact pair_pos hy a u
  · have he := congrArg Complex.im (hu hy.symm)
    simp only [Complex.conj_im] at he
    have him : u.im = 0 := by linarith
    simp [contribution,weight,coord,← hy,him,sq,Complex.mul_re,Complex.mul_im]
    ring
  · simpa [add_comm,← map_pow,← map_mul] using pair_pos (neg_pos.mpr hy) (conj a) (conj u)

variable {T : ℝ[X]}

def bar (ht : T.Monic) (z : T.rootSet ℂ) : T.rootSet ℂ :=
  ⟨conj (z : ℂ), (mem_rootSet_of_ne ht.ne_zero).mpr (by
    rw [aeval_conj,(mem_rootSet_of_ne ht.ne_zero).mp z.property,map_zero])⟩

def invol (ht : T.Monic) : T.rootSet ℂ ≃ T.rootSet ℂ :=
  Function.Involutive.toPerm (bar ht) (fun _ => Subtype.ext (starRingEnd_self_apply _))

lemma real_at {x : ℂ} (p : ℝ[X]) (h : x.im = 0) : conj (aeval x p) = aeval x p := by
  rw [← aeval_conj, show conj x = x by apply Complex.ext <;> simp [h]]

def coords (ht : T.Monic) (g : ℝ[X]) : AdjoinRoot T →ₗ[ℝ] (T.rootSet ℂ → ℝ) where
  toFun u z := coord z.val.im (aeval z.val g) (aeval z.val (AdjoinRoot.modByMonicHom ht u))
  map_add' := by
    intro u v
    funext z
    simp only [map_add,Pi.add_apply,coord,mul_add,Complex.add_re,Complex.add_im]
    split_ifs <;> rfl
  map_smul' := by
    intro c u
    funext z
    simp only [map_smul,Pi.smul_apply, RingHom.id_apply,coord]
    split_ifs <;> simp [Complex.real_smul,mul_left_comm]

lemma separates (ht : T.Monic) (hs : T.Separable) {u : AdjoinRoot T}
    (h : ∀ z : T.rootSet ℂ, aeval z.val (AdjoinRoot.modByMonicHom ht u) = 0) : u = 0 := by
  let p := AdjoinRoot.modByMonicHom ht u
  have hp : p = 0 := by
    by_contra hn
    have he : T.rootSet ℂ ⊆ p.rootSet ℂ :=
      fun z hz => (mem_rootSet_of_ne hn).mpr (h ⟨z,hz⟩)
    have hle := (Set.ncard_le_ncard he).trans (ncard_rootSet_le p ℂ)
    rw [← Set.fintypeCard_eq_ncard,card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)] at hle
    have hdeg : p.degree < T.degree := by
      unfold p
      obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective u
      rw [AdjoinRoot.modByMonicHom_mk]
      exact degree_modByMonic_lt _ ht
    rw [degree_eq_natDegree hn,degree_eq_natDegree ht.ne_zero] at hdeg
    exact hdeg.not_ge (by exact_mod_cast hle)
  calc
    u = AdjoinRoot.mk T p := (AdjoinRoot.mk_leftInverse ht u).symm
    _ = 0 := by rw [hp,map_zero]

theorem coordinates_injective (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    Function.Injective (coords ht g) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  apply separates ht hs
  intro z
  apply coord_zero (a := aeval z.val g) (real_at _)
  · exact congrFun hu z
  · have he := congrFun hu (bar ht z)
    simpa only [coords,LinearMap.coe_mk,AddHom.coe_mk,bar,aeval_conj,Complex.conj_im,
      Pi.zero_apply] using he

def weights (T g : ℝ[X]) (z : T.rootSet ℂ) : ℝ := weight z.val.im (aeval z.val g)

def quadratic (T g : ℝ[X]) : QuadraticForm ℝ (AdjoinRoot T) :=
  LinearMap.BilinMap.toQuadraticMap ((Algebra.traceForm ℝ (AdjoinRoot T)).comp
    (LinearMap.mulLeft ℝ (AdjoinRoot.mk T g)) LinearMap.id)

lemma quadratic_apply (g : ℝ[X]) (u : AdjoinRoot T) :
    quadratic T g u = tracePair T g u u := rfl

lemma paired_trace (ht : T.Monic) (hs : T.Separable) (g p : ℝ[X]) :
    (∑ z : T.rootSet ℂ, contribution z.val.im (aeval z.val g) (aeval z.val p)) =
      tracePair T g (AdjoinRoot.mk T p) (AdjoinRoot.mk T p) := by
  let f := fun z : T.rootSet ℂ => contribution z.val.im (aeval z.val g) (aeval z.val p)
  have ht' := congrArg Complex.re (trace_quadratic ht hs g p)
  rw [Complex.ofReal_re,Complex.re_sum] at ht'
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [ht',two_mul,Finset.mul_sum]
  change (∑ z, f z) + (∑ z, f z) = _
  conv_lhs => rhs; rw [← (invol ht).sum_comp f]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  change f z + f (bar ht z) = _
  simp only [f,bar,aeval_conj,Complex.conj_im]
  exact pair_sum _ _ _ (real_at p)

theorem diagonalize (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    QuadraticMap.Equivalent (quadratic T g)
      (QuadraticMap.weightedSumSquares ℝ (weights T g)) := by
  have he : finrank ℝ (AdjoinRoot T) = finrank ℝ (T.rootSet ℂ → ℝ) := by
    rw [finrank_eq_card_basis (AdjoinRoot.powerBasisAux' ht), Fintype.card_fin,finrank_pi,
      card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]
  refine ⟨⟨LinearEquiv.ofInjectiveOfFinrankEq _ (coordinates_injective ht hs g) he, ?_⟩⟩
  intro u
  change QuadraticMap.weightedSumSquares ℝ (weights T g) (coords ht g u) = _
  rw [QuadraticMap.weightedSumSquares_apply,quadratic_apply]
  simp only [smul_eq_mul,← sq]
  have h := paired_trace ht hs g (AdjoinRoot.modByMonicHom ht u)
  rw [AdjoinRoot.mk_leftInverse ht u] at h
  exact h

lemma weight_signs {ι : Type} [Fintype ι] (w : ι → ℝ) :
    ({i | 0 < w i}.ncard : ℤ) - ({i | w i < 0}.ncard : ℤ) = ∑ i, node (signOf (w i)) := by
  classical
  have card (p : ι → Prop) [DecidablePred p] :
      ({i | p i}.ncard : ℤ) = ∑ i, if p i then (1 : ℤ) else 0 := by
    rw [Set.ncard_eq_toFinset_card, show {i | p i}.toFinite.toFinset =
      Finset.univ.filter p by ext i; simp,Finset.card_filter]
    simp
  rw [card,card,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (w i) 0 with h|h|h
  · simp [node,signOf,h,h.not_gt]
  · simp [node,signOf,h]
  · simp [node,signOf,h,h.not_gt,h.ne']

lemma sign_conj (y : ℝ) (a : ℂ) :
    node (signOf (weight y a)) + node (signOf (weight (-y) (conj a))) =
    2 * (if y = 0 then node (signOf a.re) else 0) := by
  rcases lt_trichotomy y 0 with h|h|h
  · by_cases ha : a = 0 <;> norm_num [weight,h,h.ne,h.not_gt,ha,node,signOf]
  · simp [weight,h,two_mul]
  · by_cases ha : a = 0 <;> norm_num [weight,h,h.ne',h.not_gt,ha,node,signOf]

lemma eval_real (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) :=
  aeval_ofReal (K := ℂ) p x

lemma cancel_pairs (ht : T.Monic) (g : ℝ[X]) :
    (∑ z : T.rootSet ℂ, node (signOf (weights T g z))) =
      ∑ x ∈ T.roots.toFinset, node (signOf (g.eval x)) := by
  classical
  let f := fun z : T.rootSet ℂ => node (signOf (weights T g z))
  suffices (∑ z, f z) = ∑ z : T.rootSet ℂ, if z.val.im = 0 then
      node (signOf (aeval z.val g).re) else 0 by
    rw [show (∑ z, node (signOf (weights T g z))) = ∑ z, f z from rfl,this,← Finset.sum_filter]
    have re (z : T.rootSet ℂ) (h : z.val.im = 0) : (z.val.re : ℂ) = z.val := by
      apply Complex.ext <;> simp [h]
    refine Finset.sum_bij (fun z _ => z.val.re) ?_ ?_ ?_ ?_
    · intro z hz
      have he := (mem_rootSet_of_ne ht.ne_zero).mp z.property
      have h := re z (Finset.mem_filter.mp hz).2
      rw [← h,eval_real] at he
      simpa [mem_roots ht.ne_zero,IsRoot] using he
    · intro z hz y hy he
      exact Subtype.ext ((re z (Finset.mem_filter.mp hz).2).symm.trans
        ((congrArg Complex.ofReal he).trans (re y (Finset.mem_filter.mp hy).2)))
    · intro x hx
      have h : T.eval x = 0 := (mem_roots ht.ne_zero).mp (Multiset.mem_toFinset.mp hx)
      have h' : (x : ℂ) ∈ T.rootSet ℂ := (mem_rootSet_of_ne ht.ne_zero).mpr
        (by rw [eval_real,h]; simp)
      exact ⟨⟨_,h'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Complex.ofReal_im _⟩,rfl⟩
    · intro z hz
      have he := congrArg (fun t : ℂ => aeval t g) (re z (Finset.mem_filter.mp hz).2)
      simp only [eval_real] at he
      rw [← he,Complex.ofReal_re]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  rw [two_mul,Finset.mul_sum]
  conv_lhs => rhs; rw [← (invol ht).sum_comp f]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  change f z + f (bar ht z) = _
  simp only [f,weights,bar,aeval_conj,Complex.conj_im,sign_conj]

end Split

open Split

/-- Hermite–Sylvester for the full monic squarefree quotient, including
zero weights. Both null directions at a zero complex weight are retained. -/
theorem trace_signature {T : ℝ[X]} (ht : T.Monic) (hs : T.Separable) (g : ℝ[X]) :
    (sigPos (quadratic T g) : ℤ) - (sigNeg (quadratic T g) : ℤ) =
      ∑ x ∈ T.roots.toFinset, node (signOf (g.eval x)) := by
  have e := diagonalize ht hs g
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares e,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares e,weight_signs,cancel_pairs ht]

end Row31.Hermite
end
