import R31Expand56

set_option synthInstance.maxSize 1500
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Vojta R31Effective
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
namespace R31Graph57
variable {K F : Type} [Field K] [Field F] {S : Scheme.{0}} {π : S ⟶ Sp K}
  {U : S.Opens} {n : ℕ}

/-- Raw regularity in the interface really gives a section. -/
theorem glue (s : S.Raw) (hs : S.RegOn U s) :
    ∃ t : Γ(S, U), ∀ y (hy : y ∈ U), s y = S.germOs U y hy t := by
  classical
  have loc (x : U) : ∃ V : S.Opens, x.val ∈ V ∧ V ≤ U ∧ ∃ t : Γ(S, V),
      ∀ y (hy : y ∈ V), s y = S.germOs V y hy t := by
    obtain ⟨V,hx,t,ht⟩ := hs x x.property
    refine ⟨V ⊓ U,⟨hx,x.property⟩,inf_le_right,
      S.presheaf.map (V.infLELeft U).op t,fun y hy => ?_⟩
    exact (ht y hy.1).trans (S.presheaf.germ_res_apply (V.infLELeft U) y hy t).symm
  choose V hx sub t ht using loc
  have cover : U ≤ iSup V := fun x h => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  have compat : S.presheaf.IsCompatible V t := by
    intro i j
    apply TopCat.Presheaf.section_ext S.sheaf (V i ⊓ V j)
    intro y hy
    exact (S.presheaf.germ_res_apply _ y hy (t i)).trans
      (((ht i y hy.1).symm.trans (ht j y hy.2)).trans
        (S.presheaf.germ_res_apply _ y hy (t j)).symm)
  obtain ⟨a,ha,_⟩ := S.sheaf.existsUnique_gluing' V U (fun i => homOfLE (sub i)) cover t compat
  refine ⟨a,fun y hy => ?_⟩
  let i : U := ⟨y,hy⟩
  have h := ht i y (hx i)
  rw [← ha i] at h
  exact h.trans (S.presheaf.germ_res_apply (homOfLE (sub i)) y (hx i) a)

def scalars (π : S ⟶ Sp K) (u : IsAffineOpen U) : K →+* Γ(S,U) :=
  (Spec.preimage (u.fromSpec ≫ π)).hom

theorem scalarGerm (u : IsAffineOpen U) (x : S) (hx : x ∈ U) (c : K) :
    S.germOs U x hx (scalars π u c) = π.spCoord c x := by
  have h : Spec.preimage (u.fromSpec ≫ π) ≫ S.presheaf.germ U x hx =
      Spec.preimage ((Sp K).fromSpecStalk (π x)) ≫ π.stalkMap x := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_comp,Spec.map_preimage,
      Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc]
    exact congrArg (fun l => l ≫ π) (u.fromSpecStalk_eq_fromSpecStalk hx)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) c

def extend (t : Γ(S,U)) : S.Raw := by
  classical
  exact fun x => if hx : x ∈ U then S.germOs U x hx t else 0

theorem atU (t : Γ(S,U)) (x : S) (hx : x ∈ U) : extend t x = S.germOs U x hx t := by
  simp [extend,hx]

def sectionEv (x : S.pt F) (hx : x.support ∈ U) : Γ(S,U) →+* F :=
  x.evalOs.comp (S.germOs U x.support hx)

theorem sectionMap (u : IsAffineOpen U) (x : S.pt F) (hx : x.support ∈ U) :
    Spec.map (CommRingCat.ofHom (sectionEv x hx)) ≫ u.fromSpec = x.hom := by
  change Spec.map (S.presheaf.germ U (x.hom (IsLocalRing.closedPoint F)) hx ≫ Scheme.stalkClosedPointTo x.hom) ≫ _ = _
  rw [Spec.map_comp,Category.assoc]
  change _ ≫ u.fromSpecStalk hx = _
  rw [u.fromSpecStalk_eq_fromSpecStalk]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk x.hom

theorem sectionScalar (u : IsAffineOpen U) (x : S.pt F) (hx : x.support ∈ U) :
    (sectionEv x hx).comp (scalars π u) = (π.pt x).toRingHom := by
  have h := congrArg Spec.preimage (congrArg (fun l => l ≫ π) (sectionMap u x hx))
  rw [Category.assoc,Spec.preimage_comp,Spec.preimage_map] at h
  exact congrArg CommRingCat.Hom.hom h

def rel (K : Type) [Field K] (n : ℕ) : MvPolynomial (Fin (n+1)) K :=
  (∏ i, X i) - 1

/-- The coordinate-ring presentation, with the actual map of scalars. -/
structure Torus (π : S ⟶ Sp K) (U : S.Opens) (n : ℕ) where
  aff : IsAffineOpen U
  ρ : MvPolynomial (Fin (n+1)) K →+* Γ(S,U)
  base : ∀ a, ρ (C a) = scalars π aff a
  onto : Function.Surjective ρ
  kernel : RingHom.ker ρ = Ideal.span {rel K n}

namespace Torus
variable (T : Torus π U n)

theorem polynomialGerm (x : S) (hx : x ∈ U) (p : MvPolynomial (Fin (n+1)) K) :
    eval₂ π.spCoord (fun i => extend (T.ρ (X i))) p x = S.germOs U x hx (T.ρ p) := by
  have h : (Pi.evalRingHom S.Os x).comp
      (eval₂Hom π.spCoord (fun i => extend (T.ρ (X i)))) = (S.germOs U x hx).comp T.ρ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,eval₂Hom_C,RingHom.comp_apply,T.base,scalarGerm]
      rfl
    · intro i
      rw [RingHom.comp_apply,eval₂Hom_X']
      exact atU _ x hx
  exact DFunLike.congr_fun h p

def patch : Patch π where
  U := U
  aff := T.aff
  n := n+1
  z i := extend (T.ρ (X i))
  reg i x hx := ⟨U,hx,T.ρ (X i),atU _⟩
  gen := by
    intro s hs
    obtain ⟨t,ht⟩ := glue s hs
    obtain ⟨p,rfl⟩ := T.onto t
    exact ⟨p,fun x hx => (T.polynomialGerm x hx p).trans (ht x hx).symm⟩

theorem coords (x : S.pt F) (hx : x.support ∈ U) :
    T.patch.coord x = List.ofFn (fun i => sectionEv x hx (T.ρ (X i))) := by
  unfold Patch.coord
  apply congrArg List.ofFn
  funext i
  change x.evalOs (extend (T.ρ (X i)) x.support) = _
  rw [atU _ _ hx]
  rfl

theorem point [Algebra K F] (z : Fin (n+1) → F) (hz : ∏ i, z i = 1) :
    ∃ x : S.pt F, π.pt x = Sp.pt (algebraMap K F) ∧ x.support ∈ U ∧
      T.patch.coord x = List.ofFn z := by
  let φ := eval₂Hom (algebraMap K F) z
  have sub : RingHom.ker T.ρ ≤ RingHom.ker φ := by
    rw [T.kernel,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    simp only [φ,rel,map_sub,map_prod,eval₂Hom_X',map_one,hz,sub_self]
  let ψ := T.ρ.liftOfSurjective T.onto ⟨φ,sub⟩
  have comp (p) : ψ (T.ρ p) = φ p := RingHom.liftOfSurjective_comp_apply _ _ ⟨φ,sub⟩ p
  let x : S.pt F := ⟨Spec.map (CommRingCat.ofHom ψ) ≫ T.aff.fromSpec⟩
  have hx : x.support ∈ U := by
    change Spec.map (CommRingCat.ofHom ψ) (IsLocalRing.closedPoint F) ∈ T.aff.fromSpec ⁻¹ᵁ U
    rw [T.aff.fromSpec_preimage_self]
    trivial
  have he : sectionEv x hx = ψ := by
    have hh : Spec.map (CommRingCat.ofHom (sectionEv x hx)) = Spec.map (CommRingCat.ofHom ψ) :=
      (cancel_mono T.aff.fromSpec).mp (sectionMap T.aff x hx)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  refine ⟨x,?_,hx,?_⟩
  · have hh : (π.pt x).toRingHom = algebraMap K F := by
      rw [← sectionScalar T.aff x hx,he]
      apply RingHom.ext
      intro a
      rw [RingHom.comp_apply,← T.base,comp]
      exact eval₂Hom_C _ _ _
    have hm := congrArg (fun f : K →+* F => Spec.map (CommRingCat.ofHom f)) hh
    change Spec.map (Spec.preimage (π.pt x).hom) = _ at hm
    rw [Spec.map_preimage] at hm
    exact congrArg Scheme.pt.mk hm
  · rw [T.coords x hx,he]
    simp only [comp,φ,eval₂Hom_X']

theorem encoded (α : K) : (Code.equation n).Encodes α T.patch := by
  refine ⟨rfl,?_⟩
  intro L _ _ xs
  rw [Code.equation_spec]
  constructor
  · rintro ⟨hl,hp⟩
    obtain ⟨z,rfl⟩ : ∃ z : Fin (n+1) → L, List.ofFn z = xs := by
      generalize n+1 = m at *
      subst m
      exact ⟨xs.get,List.ofFn_get xs⟩
    exact T.point z (by rwa [List.prod_ofFn] at hp)
  · rintro ⟨x,_,hx,rfl⟩
    change x.support ∈ U at hx
    rw [T.coords x hx,List.length_ofFn,List.prod_ofFn]
    refine ⟨rfl,?_⟩
    have h : T.ρ (rel K n) = 0 := RingHom.mem_ker.mp (by
      rw [T.kernel]
      exact Ideal.subset_span (Set.mem_singleton _))
    have he : sectionEv x hx (T.ρ (rel K n)) = 0 := by rw [h,map_zero]
    simpa only [rel,map_sub,map_prod,map_one,map_zero,sub_eq_zero] using he

end Torus


theorem coeffMap (r : K →+* F) (α : K) (l : Coeff) :
    r (l.eval α) = l.eval (r α) := by
  induction l with
  | nil => exact map_zero r
  | cons a l ih =>
    simp only [Coeff.eval,List.foldr_cons,map_add,map_div₀,map_intCast,map_natCast,map_mul] at *
    rw [ih]

theorem polyEval (p : Poly) (α : K) (r : K →+* F) (z : Fin n → F) :
    eval₂Hom r z (p.val α n) = p.eval (r α) (List.ofFn z) := by
  unfold Poly.val OAI.NumberTheory.Transcendence.Effective.decodePoly Poly.eval
  rw [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,map_mul,eval₂Hom_C,coeffMap,map_list_prod,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  by_cases hi : i < n <;> simp [hi]

theorem outside (T : Torus π U n) (α : K) (p : Poly) (x : S.pt F)
    (hx : x.support ∈ U) :
    x.support ∈ T.patch.outside α p ↔ p.eval ((π.pt x).toRingHom α) (T.patch.coord x) ≠ 0 := by
  let v := p.val α (n+1)
  let t := T.ρ v
  have eq (y : S) (hy : y ∈ U) : T.patch.eval v y = S.germOs U y hy t :=
    T.polynomialGerm y hy v
  have ev : sectionEv x hx t = p.eval ((π.pt x).toRingHom α) (T.patch.coord x) := by
    have h : (sectionEv x hx).comp T.ρ = eval₂Hom (π.pt x).toRingHom
        (fun i => sectionEv x hx (T.ρ (X i))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply,T.base,eval₂Hom_C]
        exact DFunLike.congr_fun (sectionScalar T.aff x hx) a
      · intro i
        rw [eval₂Hom_X']
        rfl
    rw [T.coords x hx,← polyEval]
    exact DFunLike.congr_fun h v
  rw [← ev,← isUnit_iff_ne_zero]
  constructor
  · intro ho
    have hu : IsUnit (T.patch.eval v x.support) := @interior_subset S _ {y | IsUnit (T.patch.eval v y)} x.support ho.2
    rw [eq x.support hx] at hu
    exact hu.map x.evalOs
  · intro hu
    have hunit : IsUnit (S.germOs U x.support hx t) :=
      isUnit_of_map_unit (Scheme.stalkClosedPointTo x.hom).hom _ hu
    refine ⟨hx,mem_interior.mpr ⟨(S.basicOpen t : Set S),?_,(S.basicOpen t).isOpen,
      (S.mem_basicOpen t _ hx).mpr hunit⟩⟩
    intro y hy
    have hyU : y ∈ U := S.basicOpen_le t hy
    change IsUnit (T.patch.eval v y)
    rw [eq y hyU]
    exact (S.mem_basicOpen t _ hyU).mp hy

theorem witness (T : Torus π U n) (α : K) (p : Poly)
    (hp : (T.patch.outside α p : Set S).Nonempty) :
    ∃ (L : Type) (_ : Field L) (r : K →+* L) (ys : List L), ys.length = n+1 ∧
      ys.prod = 1 ∧ p.eval (r α) ys ≠ 0 := by
  obtain ⟨y,hy⟩ := hp
  let L : Type := S.residueField y
  let : Field L := inferInstanceAs (Field (S.residueField y))
  let x : S.pt L := ⟨S.fromSpecResidueField y⟩
  have he : x.support = y := Scheme.fromSpecResidueField_apply _ _
  have hU : x.support ∈ U := he.symm ▸ (show y ∈ U from hy.1)
  let r := (π.pt x).toRingHom
  let : Algebra K L := r.toAlgebra
  have hh : π.pt x = Sp.pt (algebraMap K L) :=
    congrArg Scheme.pt.mk (Spec.map_preimage (π.pt x).hom).symm
  have ht := (T.encoded α).2 (T.patch.coord x) |>.mpr ⟨x,hh,hU,rfl⟩
  rw [Code.equation_spec] at ht
  exact ⟨L,inferInstance,r,T.patch.coord x,ht.1,ht.2,(outside T α p x hU).mp (he.symm ▸ hy)⟩

namespace Clear
open R31Expand56.Cut
abbrev B (K : Type) [Field K] (l : ℕ) := MvPolynomial (Fin l) K
def vars (K : Type) [Field K] (l : ℕ) : List (Polynomial (B K l)) :=
  (List.ofFn fun i : Fin l => Polynomial.C (X i)) ++ [Polynomial.X]

def H (α : K) (l : ℕ) (p : Poly) : Polynomial (B K l) :=
  let zs := vars K l
  liftPoly p α (Polynomial.C.comp C) zs.prod (zs.map (· * zs.prod) ++ [1])

theorem clearAt (α : K) (r : K →+* F) (p : Poly) {A : Type} [CommRing A]
    (ι : K →+* A) (σ : A →+* F) (hi : ∀ a, σ (ι a) = r a) (zs : List A)
    (hD : σ zs.prod ≠ 0) :
    σ (liftPoly p α ι zs.prod (zs.map (· * zs.prod) ++ [1])) =
      p.eval (r α) (zs.map σ ++ [(σ zs.prod)⁻¹]) * σ zs.prod ^ slots p := by
  have sm (l : List F) (y : F) : l.sum * y = (l.map (fun x => x*y)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.sum_cons,List.map_cons,add_mul,ih]
  rw [liftPoly,Poly.eval,map_list_sum,sm,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply,map_mul,map_pow,hi,coeffMap,
    scaleWord σ _ _ _ (coords σ _ zs hD)]
  rw [← mul_assoc _ _ (_ ^ z.1.length),mul_assoc _ (_ ^ z.1.length),← pow_add,
    Nat.add_sub_of_le (enough p z hz)]

theorem evaluate (α : K) (r : K →+* F) (p : Poly) (z : Fin n → F) (t : F)
    (h : (List.ofFn z ++ [t]).prod ≠ 0) :
    ((H α n p).map (eval₂Hom r z)).eval t =
      p.eval (r α) ((List.ofFn z ++ [t]) ++ [((List.ofFn z ++ [t]).prod)⁻¹]) *
        (List.ofFn z ++ [t]).prod ^ slots p := by
  let σ := Polynomial.eval₂RingHom (eval₂Hom r z) t
  have hv : (vars K n).map σ = List.ofFn z ++ [t] := by
    simp [vars,σ,List.map_ofFn,Function.comp_def,
      Polynomial.eval₂_C,Polynomial.eval₂_X]
  have hd : σ (vars K n).prod = (List.ofFn z ++ [t]).prod := by rw [map_list_prod,hv]
  have hi (a) : σ ((Polynomial.C.comp C) a) = r a := by
    simp [σ,Polynomial.eval₂_C]
  rw [← Polynomial.eval₂_eq_eval_map]
  change σ (H α n p) = _
  unfold H
  rw [clearAt α r p _ σ hi _ (hd.symm ▸ h),hd,hv]

omit [Field F] in
theorem split (xs : List F) (hl : xs.length = n+1) :
    ∃ (z : Fin n → F) (t : F), xs = List.ofFn z ++ [t] := by
  have he : xs ≠ [] := by intro h; simp [h] at hl
  have h := xs.dropLast_append_getLast he
  have hh : xs.dropLast.length = n := by simp [hl]
  obtain ⟨z,hz⟩ : ∃ z : Fin n → F, List.ofFn z = xs.dropLast := by
    subst n
    exact ⟨_,List.ofFn_get _⟩
  exact ⟨z,xs.getLast he,by rw [hz,h]⟩

theorem nonzero (T : Torus π U (n+1)) (α : K) (p : Poly)
    (hp : (T.patch.outside α p : Set S).Nonempty) : H α n p ≠ 0 := by
  obtain ⟨L,inst,r,xs,hl,hu,hv⟩ := witness T α p hp
  obtain ⟨y,w,rfl⟩ := split xs hl
  obtain ⟨z,t,hz⟩ := split (n := n) (List.ofFn y) (by simp)
  rw [hz] at hu hv
  rw [List.prod_append,List.prod_singleton] at hu
  have hd := left_ne_zero_of_mul_eq_one hu
  have hw := inv_eq_of_mul_eq_one_right hu
  intro h
  have he := evaluate α r p z t hd
  rw [h,Polynomial.map_zero,Polynomial.eval_zero,hw] at he
  exact mul_ne_zero hv (pow_ne_zero _ hd) he.symm
end Clear


/-- No scheme or chart hypotheses for the affine model itself. -/
theorem torusSpec (K : Type) [Field K] (n : ℕ) :
    ∃ (S : Scheme.{0}) (π : S ⟶ Sp K) (T : Torus π ⊤ n),
      (∀ α : K, (Code.equation n).Encodes α T.patch) ∧
      ∃ x : S.pt K, x.support ∈ T.patch.U := by
  let I := Ideal.span ({rel K n} : Set (MvPolynomial (Fin (n+1)) K))
  let R := MvPolynomial (Fin (n+1)) K ⧸ I
  let q : MvPolynomial (Fin (n+1)) K →+* R := Ideal.Quotient.mk I
  let π : Sp R ⟶ Sp K := Sp.map (q.comp C)
  let ρ := (Sp.global (R := R)).toRingHom.comp q
  have base (a : K) : ρ (C a) = scalars π (isAffineOpen_top (Sp R)) a := by
    unfold scalars π Sp.map
    rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv,Spec.preimage_comp,
      Spec.preimage_map,Spec.preimage_map]
    rfl
  have ker : RingHom.ker ρ = I := by
    ext p
    rw [RingHom.mem_ker]
    change Sp.global (q p) = 0 ↔ _
    rw [map_eq_zero_iff _ (Sp.global (R := R)).injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  have onto : Function.Surjective ρ :=
    (Sp.global (R := R)).surjective.comp Ideal.Quotient.mk_surjective
  let T : Torus π ⊤ n := ⟨isAffineOpen_top _,ρ,base,onto,ker⟩
  obtain ⟨x,_,hx,_⟩ := T.point (fun _ => (1 : K)) (by simp)
  exact ⟨Sp R,π,T,T.encoded,x,hx⟩

def basePoint (x : Pt π K) (L : Type) [Field L] [Algebra K L] : Pt π L :=
  ⟨spMap (algebraMap K L) ≫ x.val, by
    rw [Category.assoc,x.property]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    rfl⟩

theorem sameSupport (x : Pt π K) (L : Type) [Field L] [Algebra K L] :
    supp (basePoint x L).val = supp x.val :=
  congrArg (fun z => x.val z) (Subsingleton.elim
    ((spMap (algebraMap K L)) (IsLocalRing.closedPoint L)) (IsLocalRing.closedPoint K))

variable [NumberField K]

def bottom (x : Pt π K) : FieldOfDefinition (basePoint x (AlgebraicClosure K)) where
  F := ⊥
  num := NumberField.of_module_finite K _
  finite := inferInstance
  desc := basePoint x _
  extends_eq := by
    change Spec.map _ ≫ Spec.map _ ≫ x.val = Spec.map _ ≫ x.val
    rw [← Category.assoc,← Spec.map_comp]
    rfl
  minimal _ _ _ := bot_le

theorem degreeOne (x : Pt π K) : Module.finrank K (bottom x).F = 1 :=
  IntermediateField.finrank_bot

attribute [local instance] FieldOfDefinition.num

theorem discrBound (x : Pt π K) :
    normalizedLogDiscriminant (bottom x).F ≤ ((NumberField.discr K).natAbs : ℝ) := by
  have he : NumberField.discr (bottom x).F = NumberField.discr K :=
    NumberField.discr_eq_discr_of_ringEquiv _ (IntermediateField.botEquiv K (AlgebraicClosure K)).toRingEquiv
  unfold normalizedLogDiscriminant
  rw [he]
  have hn : (1 : ℝ) ≤ Module.finrank ℚ (bottom x).F := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := (bottom x).F))
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < Module.finrank ℚ (bottom x).F)]
  rw [Nat.cast_natAbs,Int.cast_abs]
  exact (Real.log_le_self (abs_nonneg _)).trans (le_mul_of_one_le_right (abs_nonneg _) hn)


/-- Apply Correct with the actual bottom field and the unique lift. -/
theorem applyCorrect {P : Problem} {Z : Set P.X} {c : ℤ}
    (hc : P.Correct Z c) (x : Pt P.π P.K) (hz : supp x.val ∉ Z) (hd : supp x.val ∉ P.D.support) :
    let x' := basePoint x (AlgebraicClosure P.K)
    let d := bottom x
    (∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x'.val) ∧
      ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x'.val →
        P.hKD.height y ≤ P.contact.count ⟨d.desc.val⟩ + ((NumberField.discr P.K).natAbs : ℝ) +
          (P.ε : ℝ) * P.hA.height y + c := by
  obtain ⟨hl,h⟩ := hc (basePoint x (AlgebraicClosure P.K)) (by rwa [sameSupport])
    (by rwa [sameSupport]) (bottom x) (by rw [degreeOne]; exact P.degree_pos)
  exact ⟨hl,fun y hy => (h y hy).trans (add_le_add_left
    (add_le_add_left (add_le_add_right (discrBound x) _) _) _)⟩

def eligible (P : Problem) (c : ℤ) (x : Pt P.π P.K) : Prop :=
  let x' := basePoint x (AlgebraicClosure P.K)
  let d := bottom x
  (∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x'.val) ∧
    ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x'.val →
      P.hKD.height y ≤ P.contact.count ⟨d.desc.val⟩ + ((NumberField.discr P.K).natAbs : ℝ) +
        (P.ε : ℝ) * P.hA.height y + c

/-- A proper answer on the named open. The boundary law is only required at
rational points in this open. There is no assumption about the cut. -/
theorem answer {P : Problem} {V : P.X.Opens} (T : Torus P.π V (n+1))
    (one : P.patches = [T.patch]) (α : P.K) (e : Cut) (c : ℤ)
    (hs : P.Solved α e c) (G : (Fin n → P.K) → P.K)
    (boundary : ∀ (x : Pt P.π P.K) (z : Fin n → P.K) (t : P.K),
      supp x.val ∈ V → T.patch.coord ⟨x.val⟩ =
        (List.ofFn z ++ [t]) ++ [((List.ofFn z ++ [t]).prod)⁻¹] →
      G z + t ≠ 0 → supp x.val ∉ P.D.support) :
    let H := Clear.H α n e.2
    e.1 = 0 ∧ H ≠ 0 ∧ ∀ (z : Fin n → P.K) (t : P.K),
      (List.ofFn z ++ [t]).prod ≠ 0 → (H.map (eval z)).eval t ≠ 0 → G z + t ≠ 0 →
      ∃ x : Pt P.π P.K, supp x.val ∈ V ∧
        T.patch.coord ⟨x.val⟩ = (List.ofFn z ++ [t]) ++ [((List.ofFn z ++ [t]).prod)⁻¹] ∧
        supp x.val ∉ P.exception α T.patch e.2 ∧ supp x.val ∉ P.D.support ∧ eligible P c x := by
  obtain ⟨p,hidx,_,hprop,hcorr⟩ := hs
  rw [one] at hidx
  have hzero : e.1 = 0 := by
    cases h : e.1 with
    | zero => rfl
    | succ i => simp [h] at hidx
  rw [hzero,List.getElem?_cons_zero,Option.some.injEq] at hidx
  subst p
  have hp : (T.patch.outside α e.2 : Set P.X).Nonempty := by
    by_contra h
    apply hprop
    rw [Problem.exception,Set.not_nonempty_iff_eq_empty.mp h,Set.compl_empty]
  refine ⟨hzero,Clear.nonzero T α e.2 hp,?_⟩
  intro z t hd hcut hg
  let l := (List.ofFn z ++ [t]) ++ [((List.ofFn z ++ [t]).prod)⁻¹]
  have hev : e.2.eval α l ≠ 0 := by
    intro h
    have hh := Clear.evaluate α (RingHom.id P.K) e.2 z t hd
    apply hcut
    exact hh.trans (by change e.2.eval α l * _ = _; rw [h,zero_mul])
  have holds : (Code.equation (n+1)).Holds (algebraMap P.K P.K α) l := by
    rw [Code.equation_spec]
    refine ⟨by simp [l],?_⟩
    unfold l
    rw [List.prod_append,List.prod_singleton,mul_inv_cancel₀ hd]
  obtain ⟨x,hπ,hx,hcoord⟩ := ((T.encoded α).2 l).mp holds
  let x₀ : Pt P.π P.K := ⟨x.hom,congrArg Scheme.pt.hom hπ⟩
  have hz : supp x₀.val ∉ P.exception α T.patch e.2 := by
    apply not_not.mpr
    change x.support ∈ T.patch.outside α e.2
    rw [outside T α e.2 x hx,hπ,hcoord]
    have he : (Sp.pt (algebraMap P.K P.K)).toRingHom = RingHom.id P.K :=
      congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom (algebraMap P.K P.K)))
    rw [he]
    exact hev
  have hD := boundary x₀ z t hx hcoord hg
  exact ⟨x₀,hx,hcoord,hz,hD,applyCorrect hcorr x₀ hz hD⟩

/-- Avoidance uses the formal degree even if the specialized degree drops. -/
theorem escape (H : Polynomial (Clear.B K n)) (z : Fin n → K) (f c : K)
    (hc : c ≠ 0) (hz : (List.ofFn z).prod ≠ 0) (hh : H.map (eval z) ≠ 0) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ H.natDegree + 2 ∧
      (List.ofFn z ++ [c * i]).prod ≠ 0 ∧
      (H.map (eval z)).eval (c * i) ≠ 0 ∧ f + c * i ≠ 0 := by
  obtain ⟨i,hi,hi',he,hg⟩ := grid _ hh f c hc
  refine ⟨i,hi,hi'.trans (Nat.add_le_add_right Polynomial.natDegree_map_le _),?_,he,hg⟩
  rw [List.prod_append,List.prod_singleton]
  exact mul_ne_zero hz (mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega)))


namespace Column
open OAI.NumberTheory.Transcendence.Arith HomogContact
variable {b d : ℕ}
abbrev Form (n : ℕ) := List (List (Fin n) × Coeff)

def code (l : Form n) (j : Fin n → Fin b) : Poly :=
  l.map fun a => (a.1.map (fun i => (j i).val), a.2)

def value (l : Form n) (β : F) (z : Fin n → F) : F :=
  (l.map fun a => a.2.eval β * (a.1.map z).prod).sum

omit [NumberField K] in
theorem decode (l : Form n) (j : Fin n → Fin b) (α : K) :
    (code l j).val α b = (l.map fun a =>
      C (a.2.eval α) * (a.1.map fun i => (X (j i) : MvPolynomial (Fin b) K)).prod).sum := by
  simp [code,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,Function.comp_def]

omit [NumberField K] in
theorem homogeneous (l : Form n) (j : Fin n → Fin b) (α : K)
    (hl : ∀ a ∈ l, a.1.length = d) : ((code l j).val α b).IsHomogeneous d := by
  have word (w : List (Fin n)) :
      (w.map fun i => (X (j i) : MvPolynomial (Fin b) K)).prod.IsHomogeneous w.length := by
    induction w with
    | nil => exact isHomogeneous_one _ _
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,add_comm]
      exact (isHomogeneous_X _ _).mul ih
  rw [decode]
  induction l with
  | nil => exact isHomogeneous_zero _ _ _
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    apply IsHomogeneous.add _ (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)))
    have hw := (isHomogeneous_C (Fin b) (a.2.eval α)).mul (word a.1)
    rwa [zero_add,hl a List.mem_cons_self] at hw

omit [NumberField K] in
theorem columnValue (l : Form n) (j : Fin n → Fin b) (α : K)
    (hl : ∀ a ∈ l, a.1.length = d) (r : K →+* F) (u : Fin b → F) (z : Fin n → F)
    (s : F) (hs : ∀ i, u (j i) = s * z i) :
    eval₂ r u ((code l j).val α b) = s^d * value l (r α) z := by
  have word (w : List (Fin n)) :
      eval₂Hom r u (w.map fun i => (X (j i) : MvPolynomial (Fin b) K)).prod =
        s^w.length * (w.map z).prod := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons,map_mul,eval₂Hom_X',hs,ih,List.map_cons,List.prod_cons,
        List.length_cons,pow_succ]
      ring
  change eval₂Hom r u _ = _
  rw [decode]
  unfold value
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,map_add,map_mul,eval₂Hom_C,coeffMap,word,hl a List.mem_cons_self,
      ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)),List.map_cons,List.sum_cons]
    ring

omit [NumberField K] in
/-- A hit at an integral equation need only supply a primitive scale.
No unit coefficient in the original equation is needed. -/
theorem scaleBound {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (r : K →+* F) (p : MvPolynomial (Fin b) K)
    (hi : ∀ m, v (r (p.coeff m)) ≤ 1) (a : F) (ha : PrimitiveScale v r p a) :
    1 ≤ v a := by
  obtain ⟨m,hm⟩ := ha.2
  change v (a * r (p.coeff m)) = 1 at hm
  rw [v.map_mul] at hm
  exact hm.ge.trans (mul_le_of_le_one_right zero_le (hi m))

variable [NumberField F]

omit [NumberField K] in
/-- One primitive coordinate chooses a whole Segre column.  The equations
only use the projection and need no integral trivialization of the other factor. -/
theorem hit {D : Set S} (c : Homogeneous π D) (x : S.pt F) (w : FinPlace F)
    (hh : c.hit x w) (l : Form n) (α : K) (hl : ∀ a ∈ l, a.1.length = d)
    {ι : Type} (j : ι → Fin n → Fin c.embedding.n)
    (cover : ∀ k, ∃ b i, j b i = k)
    (eqs : ∀ b, (code l (j b)).val α c.embedding.n ∈ c.equations)
    (integral : ∀ b m, w.valuation F ((π.pt x).toRingHom
      (((code l (j b)).val α c.embedding.n).coeff m)) ≤ 1)
    (z : Fin n → F) (units : ∀ i, w.valuation F (z i) = 1)
    (shape : ∀ u, c.embedding.HasCoordinates x u →
      ∀ b, ∃ s : F, ∀ i, u (j b i) = s * z i)
    (η g : F) (hη : w.valuation F η = 1)
    (hv : value l ((π.pt x).toRingHom α) z = η * g) :
    w.valuation F g < 1 := by
  obtain ⟨_,u,hu,⟨_,k,hk⟩,he⟩ := hh
  obtain ⟨b,i,rfl⟩ := cover k
  obtain ⟨s,hs⟩ := shape u hu b
  rw [hs,Valuation.map_mul,units,mul_one] at hk
  let p := (code l (j b)).val α c.embedding.n
  let r := (π.pt x).toRingHom
  have hval : w.valuation F (eval₂ r u p) = w.valuation F g := by
    unfold p r
    rw [columnValue l _ α hl _ _ z s hs,hv,Valuation.map_mul,Valuation.map_pow,hk,
      one_pow,one_mul,Valuation.map_mul,hη,one_mul]
  by_contra! h
  have hp : p ≠ 0 := by
    intro h0
    rw [h0,eval₂_zero,Valuation.map_zero] at hval
    exact zero_lt_one.not_ge (h.trans hval.ge)
  obtain ⟨a,ha,heq⟩ := he p (eqs b) hp
  rw [Valuation.map_mul] at heq
  exact heq.not_ge (one_le_mul_of_one_le_of_one_le
    (scaleBound _ r p (integral b) a ha) (h.trans hval.ge))
end Column


namespace Bill
open OAI.NumberTheory.Transcendence.Arith IsDedekindDomain NumberField
variable [NumberField F]

def mass (w : FinPlace F) := Real.log (w.asIdeal.absNorm : ℝ)

/-- Norm of a product of distinct prime ideals dividing an integer. -/
theorem radical (B : Finset (FinPlace F)) (m : ℕ) (hm : 0 < m)
    (h : ∀ w ∈ B, w.valuation F (m : F) ≠ 1) :
    (∑ w ∈ B, mass w) / Module.finrank ℚ F ≤ Real.log m := by
  have hd : (∏ w ∈ B, w.asIdeal) ∣ Ideal.span {(m : 𝓞 F)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hvw
      exact Ideal.isCoprime_of_isMaximal (fun h' => hvw (HeightOneSpectrum.ext h'))
    · intro v hv
      rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
      by_contra hn
      have he := (v.valuation_eq_one_iff_notMem (K := F)).mpr hn
      exact h v hv (by simpa using he)
  have hd' := map_dvd (Ideal.absNorm (S := 𝓞 F)) hd
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hd'
  have hle : (∏ w ∈ B, (w.asIdeal.absNorm : ℝ)) ≤ (m : ℝ) ^ Module.finrank ℚ F := by
    exact_mod_cast Nat.le_of_dvd (pow_pos hm _) hd'
  have hpos (w : FinPlace F) (_ : w ∈ B) : 0 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
  have hlog := Real.log_le_log (Finset.prod_pos hpos) hle
  rw [Real.log_prod (fun w hw => (hpos w hw).ne'),Real.log_pow,mul_comm] at hlog
  exact (div_le_iff₀ (by exact_mod_cast
    (Module.finrank_pos (R := ℚ) (M := F)) : (0 : ℝ) < Module.finrank ℚ F)).mpr hlog

/-- A is forced by the surviving hits, with all excluded places removed. -/
theorem count {D : Set S} (c : Homogeneous π D) (x : S.pt F)
    (m i N : ℕ) (hm : 0 < m) (hi : 0 < i) (hiN : i ≤ N) :
    ∃ B : Finset (FinPlace F),
      (∀ w ∈ B, c.hit x w ∧ w.comap (π.pt x).toRingHom ∉ c.S ∧
        w.valuation F (m : F) = 1 ∧ w.valuation F (i : F) = 1) ∧
      Contact.count (Sum.inr c) x ≤
        (∑ w ∈ B, mass w) / Module.finrank ℚ F + Real.log m + Real.log N := by
  classical
  let f := fun w : FinPlace F => if c.hit x w then mass w else 0
  change ∃ B : Finset (FinPlace F), _ ∧
    (∑ᶠ w, f w) / Module.finrank ℚ F ≤
      (∑ w ∈ B, mass w) / Module.finrank ℚ F + Real.log m + Real.log N
  by_cases hf : Function.HasFiniteSupport f
  · let E := hf.toFinset
    have hh (w : FinPlace F) (hw : w ∈ E) : c.hit x w := by
      have hn : f w ≠ 0 := hf.mem_toFinset.mp hw
      exact of_not_not (fun ha => hn (ite_eq_right ha))
    let ok := fun w : FinPlace F => w.valuation F (m : F) = 1 ∧ w.valuation F (i : F) = 1
    have hbad := radical (E.filter (fun w => ¬ ok w)) (m*i) (Nat.mul_pos hm hi) (by
      intro w hw h
      apply (Finset.mem_filter.mp hw).2
      rw [Nat.cast_mul,Valuation.map_mul] at h
      have hu (a : ℕ) : w.valuation F (a : F) ≤ 1 := by
        simpa using w.valuation_le_one (K := F) (a : 𝓞 F)
      exact ⟨le_antisymm (hu m) (h.ge.trans (mul_le_of_le_one_right zero_le (hu i))),
        le_antisymm (hu i) (h.ge.trans (mul_le_of_le_one_left zero_le (hu m)))⟩)
    refine ⟨E.filter ok,fun w hw => ?_,?_⟩
    · obtain ⟨hE,hu⟩ := Finset.mem_filter.mp hw
      exact ⟨hh w hE,(hh w hE).1,hu⟩
    · have he : (∑ᶠ w, f w) = ∑ w ∈ E, mass w := by
        rw [finsum_eq_sum_of_support_subset f (s := E) (fun _ hw => hf.mem_toFinset.mpr hw)]
        exact Finset.sum_congr rfl (fun w hw => ite_eq_left (hh w hw))
      rw [he,← Finset.sum_filter_add_sum_filter_not E ok,add_div,add_assoc]
      apply add_le_add_right
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hbad
      exact hbad.trans (add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast hiN)) _)
  · refine ⟨∅,by simp,?_⟩
    rw [finsum_of_not_hasFiniteSupport hf,Finset.sum_empty,zero_div,zero_add]
    exact add_nonneg (Real.log_nonneg (by exact_mod_cast hm))
      (Real.log_nonneg (by exact_mod_cast (hi.trans_le hiN)))

end Bill


namespace Request
open R31Expand56 OAI.NumberTheory.Transcendence.Arith
def denom (D k cap : ℕ) := 4 * (D * (slow k + 2)) * cap
def unitCode : Poly := [([],[(1,1)])]
def proj (n : ℕ) : List Poly :=
  unitCode :: (List.range n).map (fun i => [([i],[(1,1)])])

def data (q : Coeff) (n : ℕ) (pos neg h b : List Poly) (guard D k cap : ℕ) : Code.Data :=
  (q,n,(pos,neg),(proj n,[unitCode]),[[(guard,1)]],h,b,denom D k cap - 1)

omit [NumberField K] in
theorem projection (α : K) (xs : List K) (w : K) (hx : xs.length = n) :
    (Code.recipe (proj n)).eval α (xs ++ [w]) = {1 :: xs} := by
  rw [Code.recipe_spec]
  have hl : (List.range n).map (fun i => (xs ++ [w])[i]?.getD 0) = xs := by
    apply List.ext_getElem
    · simp [hx]
    intro i _ h
    simp [List.getElem?_append,h]
  simp [proj,unitCode,Poly.eval,Coeff.eval,Function.comp_def,hl]

theorem eps (q : Coeff) (pos neg h b : List Poly) (guard D k cap : ℕ)
    (hD : 0 < D) (hu : 0 < cap) :
    (Code.packet (data q n pos neg h b guard D k cap)).2.2.val =
      1 / (denom D k cap : ℚ) := by
  have hd : 0 < denom D k cap := by unfold denom; positivity
  simp [Code.packet,data,RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat,
    Nat.sub_add_cancel hd]

theorem errorTerm {D k cap N m : ℕ} {err : ℝ} (hD : 0 < D) (hu : 0 < cap) (hn : 1 ≤ N)
    (he : err ≤ cap * (m : ℝ) + Real.log N) :
    ((1 / (denom D k cap : ℚ) : ℚ) : ℝ) * err ≤
      (m : ℝ) / (4 * (D*(slow k+2 : ℝ))) + Real.log N := by
  have hd : (1 : ℝ) ≤ denom D k cap := by
    exact_mod_cast (show 0 < denom D k cap by unfold denom; positivity)
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1 / (denom D k cap : ℝ)))
  rw [mul_add]
  apply add_le_add
  · unfold denom
    push_cast
    apply le_of_eq
    field_simp
  · exact mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hn))
      ((div_le_one (by positivity)).mpr hd)

omit [NumberField K] in
theorem realizes {Y : Scheme.{0}} (G : Generator Y) (f : Y ⟶ S) (p : Patch π) (α : K)
    (l : List Poly)
    (hl : ∀ {L : Type} [Field L] [Algebra K L] (y : Y.pt L),
      π.pt (f.pt y) = Sp.pt (algebraMap K L) → (f.pt y).support ∈ p.U →
        l.map (fun a => a.eval (algebraMap K L α) (p.coord (f.pt y))) ∈ G.valueLists y) :
    G.Realizes f p α (Code.recipe l) := by
  intro L _ _ y hπ hp
  rw [Code.recipe_spec]
  exact ⟨Set.singleton_nonempty _,Set.singleton_subset_iff.mpr (hl y hπ hp)⟩

/-- Assemble only from a specified geometric model and actual fibre lists. -/
theorem encoded {P : Problem} {V : P.X.Opens} (T : Torus P.π V n)
    (one : P.patches = [T.patch]) (α : P.K) (q : Coeff) (hq : q.Represents α)
    (pos neg h b : List Poly) (guard k cap : ℕ) (hg : 0 < guard) (hu : 0 < cap)
    (hb : P.b = 1) (he : P.ε = 1 / (denom (Module.finrank ℚ P.K) k cap : ℚ))
    (hkd : P.hKD.Realizes P.f T.patch α (Code.recipe pos, Code.recipe neg))
    (ha : P.hA.Realizes P.f T.patch α (Code.recipe (proj n), Code.recipe [unitCode]))
    (c : Homogeneous P.π P.D.support) (hc : P.contact = Sum.inr c)
    (hs : ∀ v ∈ c.S, v.valuation P.K (guard : P.K) ≠ 1)
    (hh : c.embedding.HasCode α T.patch (Code.recipe h))
    (heq : b.map (fun p => p.val α c.embedding.n) = c.equations) :
    P.Encoded α (Code.packet (data q n pos neg h b guard (Module.finrank ℚ P.K) k cap)) := by
  refine ⟨hq,hb.symm,(eps _ _ _ _ _ _ _ _ _ Module.finrank_pos hu).trans he.symm,?_⟩
  rw [one]
  refine List.Forall₂.cons ⟨T.encoded α,hkd,ha,?_⟩ List.Forall₂.nil
  rw [hc]
  refine ⟨?_,rfl,Code.recipe h,b,rfl,hh,heq⟩
  intro v hv
  refine ⟨[(guard,1)],List.mem_cons_self,?_,?_⟩
  · simp [Coeff.eval, hg.ne']
  · simpa [Coeff.eval] using hs v hv

end Request


namespace Payment
open NumberField OAI.NumberTheory.Transcendence.Arith Height

theorem discrete (w : FinPlace K) (a : K) (ha : 1 < w.valuation K a) :
    (w.asIdeal.absNorm : ℝ) ≤ FinitePlace.mk w a := by
  have ne := ne_of_gt (zero_lt_one.trans ha)
  have he : WithZero.exp (1 : ℤ) ≤ w.valuation K a := by
    have hs : 1 < WithZero.exp (w.valuation K a).log := by rwa [WithZero.exp_log ne]
    have h := WithZero.one_lt_exp_iff.mp hs
    exact (WithZero.exp_le_exp.mpr (Int.add_one_le_of_lt h)).trans_eq (WithZero.exp_log ne)
  have hm := (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone he
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at hm
  change (_ ^ (1 : ℤ)) ≤ _ at hm
  rw [zpow_one] at hm
  rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',← NNReal.coe_natCast]
  exact NNReal.coe_le_coe.mpr hm

theorem price (w : FinPlace K) {t g : K} (ht : w.valuation K t = 1)
    (hg : w.valuation K g < 1) (hne : g ≠ 0) :
    (w.asIdeal.absNorm : ℝ) ≤ FinitePlace.mk w (t/g) := by
  apply discrete
  have h : 0 < w.valuation K g := lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero _).mpr hne))
  rw [map_div₀,ht,lt_div_iff₀ h,one_mul]
  exact hg

abbrev triple (u v : K) : Fin 3 → K := ![1,u,v]

omit [NumberField K] in
def peak (x : Fin 3 → K) (w : AbsoluteValue K ℝ) := ⨆ i, w (x i)

omit [NumberField K] in
theorem one (u v : K) (w : AbsoluteValue K ℝ) : 1 ≤ peak (triple u v) w := by
  have h := Finite.le_ciSup (fun i => w (triple u v i)) 0
  exact (map_one w).ge.trans h

theorem finitePeak (u v : K) (s : Finset (FinitePlace K)) :
    (∏ w ∈ s, peak (triple u v) w.val) ≤ ∏ᶠ w : FinitePlace K, peak (triple u v) w.val := by
  classical
  let x := triple u v
  let f := fun w : FinitePlace K => peak x w.val
  have hs : Function.HasFiniteMulSupport f := by
    let M (i : Fin 3) := Function.mulSupport fun w : FinitePlace K => w (x i)
    have hh := (Set.toFinite {i | x i ≠ 0}).biUnion
      (t := M) (fun i hi => FinitePlace.hasFiniteMulSupport hi)
    apply hh.subset
    intro w hw
    by_contra hn
    apply hw
    apply le_antisymm _ (one u v w.val)
    apply ciSup_le
    intro i
    change w.val (x i) ≤ 1
    by_cases hi : x i = 0
    · rw [hi,map_zero]
      norm_num
    · exact le_of_eq (of_not_not (fun h => hn
        (Set.mem_iUnion₂.mpr ⟨i,hi,(show w ∈ M i from h)⟩)))
  rw [finprod_eq_prod_of_mulSupport_subset f (s := s ∪ hs.toFinset)
    (fun w hw => Finset.mem_union_right _ (hs.mem_toFinset.mpr hw))]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
    (fun w _ => zero_le_one.trans (one u v w.val)) (fun w _ _ => one u v w.val)

open scoped Classical in
/-- The target gains an independent factor even for a finite target.
The case gain = 0 is intentional since Real.log 0 = 0. -/
theorem shared (u v : K) (B : Finset (FinPlace K))
    (hb : ∀ w ∈ B, (w.asIdeal.absNorm : ℝ) ≤ FinitePlace.mk w u)
    (gain : ℝ) (hgain : 0 ≤ gain)
    (target : (∃ w ∈ multisetInfinitePlace K, gain ≤ max 1 (w v)) ∨
      ∃ w : FinPlace K, w ∉ B ∧ gain ≤ max 1 (FinitePlace.mk w v)) :
    (∑ w ∈ B, Bill.mass w) + Real.log gain ≤ logHeight (triple u v) := by
  let x := triple u v
  let M := B.image FinitePlace.mk
  let f (w : FinitePlace K) := peak x w.val
  let arc := ((multisetInfinitePlace K).map (peak x)).prod
  let rad := ∏ w ∈ B, (w.asIdeal.absNorm : ℝ)
  let g := max 1 gain
  have hN (w : FinPlace K) (_ : w ∈ B) : 0 < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
  have hr : 0 < rad := Finset.prod_pos hN
  have hg : 1 ≤ g := le_max_left _ _
  have ha (L : Multiset (AbsoluteValue K ℝ)) : 1 ≤ (L.map (peak x)).prod := by
    apply Multiset.one_le_prod
    intro a h
    obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp h
    exact one u v w
  have hm : rad ≤ ∏ w ∈ M, f w := by
    unfold M
    rw [Finset.prod_image (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)]
    exact Finset.prod_le_prod₀ (fun w hw => (hN w hw).le)
      (fun w hw => (hb w hw).trans (Finite.le_ciSup (fun i => (FinitePlace.mk w).val (x i)) 1))
  have hx : triple u v ≠ 0 := fun h => one_ne_zero (α := K) (congrFun h 0)
  have hmul : rad * g ≤ mulHeight x := by
    unfold x
    rw [Height.mulHeight_eq hx]
    change rad * g ≤ arc * ∏ᶠ w : FinitePlace K, f w
    rw [mul_comm rad]
    rcases target with ⟨w,hw,h⟩ | ⟨w,hw,h⟩
    · have hga : g ≤ arc := by
        obtain ⟨L,hL⟩ := Multiset.exists_cons_of_mem hw
        unfold arc
        rw [hL,Multiset.map_cons,Multiset.prod_cons]
        have hp : 1 ≤ peak x w := one u v w
        exact (max_le hp (h.trans (max_le hp (Finite.le_ciSup (fun i => w (x i)) 2)))).trans
          (le_mul_of_one_le_right (zero_le_one.trans hp) (ha L))
      exact mul_le_mul hga (hm.trans (finitePeak u v M)) hr.le (zero_le_one.trans (ha _))
    · have hn : FinitePlace.mk w ∉ M := by
        intro he
        obtain ⟨t,ht,het⟩ := Finset.mem_image.mp he
        exact hw (FinitePlace.mk_eq_iff.mp het ▸ ht)
      have hp : 1 ≤ f (FinitePlace.mk w) := one u v _
      have hgf : g ≤ f (FinitePlace.mk w) := max_le hp (h.trans
        (max_le hp (Finite.le_ciSup (fun i => (FinitePlace.mk w).val (x i)) 2)))
      have hfin := finitePeak u v (insert (FinitePlace.mk w) M)
      rw [Finset.prod_insert hn] at hfin
      exact (mul_le_mul hgf hm hr.le (zero_le_one.trans hp)).trans
        (hfin.trans (le_mul_of_one_le_left
          (le_trans (mul_nonneg (zero_le_one.trans hp) (hr.le.trans hm)) hfin) (ha _)))
  have hgp := zero_lt_one.trans_le hg
  have hlog := Real.log_le_log (mul_pos hr hgp) hmul
  rw [Real.log_mul hr.ne' hgp.ne'] at hlog
  have he : Real.log rad = ∑ w ∈ B, Bill.mass w :=
    Real.log_prod (fun w hw => (hN w hw).ne')
  rw [he] at hlog
  have hglog : Real.log gain ≤ Real.log g := by
    rcases hgain.eq_or_lt with h|h
    · rw [← h,Real.log_zero]
      exact Real.log_nonneg hg
    · exact Real.log_le_log h (le_max_right _ _)
  exact (add_le_add_right hglog _).trans hlog

theorem products {ι κ : Type} [Finite ι] [Finite κ] (g t J : K) (hg : g ≠ 0)
    (neg : ι → K) (hn : neg ≠ 0) (pos : κ → K)
    (j : Fin 3 × ι → κ) (hj : ∀ a, pos (j a) = ![g,t,J] a.1 * neg a.2) :
    logHeight (triple (t/g) (J/g)) ≤ logHeight pos - logHeight neg := by
  have he : g • triple (t/g) (J/g) = ![g,t,J] := by
    funext i
    fin_cases i <;> simp [triple,hg,mul_div_cancel₀]
  have hx : ![g,t,J] ≠ 0 := fun h => hg (congrFun h 0)
  have h := logHeight_comp_le j pos
  rw [show pos ∘ j = _ from funext hj,logHeight_fun_mul_eq hx hn,← he,
    logHeight_smul_eq_logHeight _ hg] at h
  exact le_sub_iff_add_le.mpr h
end Payment


namespace Error
open Height NumberField

theorem nat (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 1 ≤ m) :
    logHeight₁ (m : K) = Module.finrank ℚ K * Real.log m := by
  have hf (w : FinitePlace K) : Real.posLog (w (m : K)) = 0 := by
    obtain ⟨v,rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective w
    rw [Real.posLog_eq_zero_iff,FinitePlace.equivHeightOneSpectrum_symm_apply,
      abs_of_nonneg (norm_nonneg _)]
    simpa using FinitePlace.norm_le_one K v (m : 𝓞 K)
  rw [NumberField.logHeight₁_eq]
  simp only [hf,finsum_zero,add_zero,InfinitePlace.map_natCast,
    Real.posLog_eq_log (show 1 ≤ |(m : ℝ)| by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm),
    ← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]

def row {ι : Type} (a : ι → K) : Option ι → K
  | none => 1
  | some i => a i

theorem bound {ι : Type} [Fintype ι] (a : ι → K) :
    logHeight (row a) ≤ ∑ i, logHeight₁ (a i) := by
  classical
  let b := fun i => ![a i,(1:K)]
  have hb (i) : b i ≠ 0 := fun h => one_ne_zero (α := K) (congrFun h 1)
  let j := fun (i : Option ι) (k : ι) => if i = some k then (0 : Fin 2) else 1
  have he : (fun I : ι → Fin 2 => ∏ k, b k (I k)) ∘ j = row a := by
    funext i
    cases i with
    | none => simp [j,b,row]
    | some i =>
      simp only [Function.comp_apply]
      rw [Finset.prod_eq_single i]
      · simp [j,b,row]
      · intro k _ hki
        simp [j,b,hki.symm]
      · simp
  have h := logHeight_comp_le j (fun I : ι → Fin 2 => ∏ k, b k (I k))
  rw [he,logHeight_fun_prod_eq (ι := fun _ => Fin 2) hb] at h
  simpa only [logHeight₁_eq_logHeight] using h

def family (a : Fin n → K) (m : ℕ) (t : K) : Option (Option (Fin n)) → K
  | none => m
  | some none => t
  | some (some j) => a j ^ m

theorem upper (a : Fin n → K) (m i N p cap : ℕ) (c : K)
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hiN : i ≤ N) (hp : 1 ≤ p)
    (hc : c = ((p : K)^(2*m))⁻¹ ∨ c = (p : K)^(2*m))
    (hcap : (1+2*Real.log p) * Module.finrank ℚ K + ∑ j, logHeight₁ (a j) ≤
      (cap : ℝ) * Module.finrank ℚ K) :
    logHeight (row (family a m (c*i))) / Module.finrank ℚ K ≤ cap * (m : ℝ) + Real.log N := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have h := bound (family a m (c*i))
  rw [Fintype.sum_option,Fintype.sum_option] at h
  simp only [family,logHeight₁_pow,← Finset.mul_sum,nat K m hm] at h
  have ht := logHeight₁_mul_le c (i : K)
  have hch : logHeight₁ c = ((2*m : ℕ) : ℝ) * (Module.finrank ℚ K * Real.log p) := by
    rcases hc with rfl | rfl <;> simp only [logHeight₁_inv,logHeight₁_pow,nat K p hp]
  rw [hch,nat K i hi] at ht
  push_cast at ht
  have hm' : Real.log m ≤ (m : ℝ) := Real.log_le_self (by positivity)
  have hi' : Real.log i ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast hiN)
  rw [div_le_iff₀ hd]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hm' hd.le,mul_le_mul_of_nonneg_left hi' hd.le,ht]
end Error


namespace Transfer
open Height NumberField OAI.NumberTheory.Transcendence.Arith R31Expand56

/-- Identifications for the actual height presentations in the bottom field.
The hypotheses are equalities, with the generating products exhibited. -/
structure Lists {P : Problem} (x : Pt P.π P.K) (y : P.Y.pt (AlgebraicClosure P.K))
    (a : Fin n → (bottom x).F) (m : ℕ) (t g J : (bottom x).F) where
  r : ℕ
  s : ℕ
  pos : Fin r → (bottom x).F
  neg : Fin s → (bottom x).F
  nz : neg ≠ 0
  j : Fin 3 × Fin s → Fin r
  products : ∀ b, pos (j b) = ![g,t,J] b.1 * neg b.2
  kd : P.hKD.height y =
    (logHeight pos - logHeight neg) / Module.finrank ℚ (bottom x).F
  err : P.hA.height y =
    logHeight (Error.row (Error.family a m t)) / Module.finrank ℚ (bottom x).F

variable [NumberField F]
/-- Input for the local computation. No contact inequality is a field. -/
structure Columns {D : Set S} (c : Homogeneous π D) (x : S.pt F) (m i : ℕ) (t g : F) where
  r : ℕ
  s : ℕ
  d : ℕ
  l : Column.Form r
  α : K
  degree : ∀ a ∈ l, a.1.length = d
  j : Fin s → Fin r → Fin c.embedding.n
  cover : ∀ k, ∃ b i, j b i = k
  eqs : ∀ b, (Column.code l (j b)).val α c.embedding.n ∈ c.equations
  z : Fin r → F
  shape : ∀ u, c.embedding.HasCoordinates x u → ∀ b, ∃ a : F, ∀ k, u (j b k) = a * z k
  η : F
  expression : Column.value l ((π.pt x).toRingHom α) z = η * g
  good : ∀ w : FinPlace F, w.comap (π.pt x).toRingHom ∉ c.S →
    w.valuation F (m : F) = 1 → w.valuation F (i : F) = 1 →
    w.valuation F t = 1 ∧ w.valuation F η = 1 ∧ (∀ k, w.valuation F (z k) = 1) ∧
      ∀ b e, w.valuation F ((π.pt x).toRingHom
        (((Column.code l (j b)).val α c.embedding.n).coeff e)) ≤ 1

theorem joint {D : Set S} (c : Homogeneous π D) (x : S.pt F)
    (m i N : ℕ) (hm : 0 < m) (hi : 0 < i) (hiN : i ≤ N)
    (t g J : F) (hg : g ≠ 0) (L : Columns c x m i t g)
    (gain : ℝ) (hgain : 0 ≤ gain)
    (target : (∃ w ∈ multisetInfinitePlace F, gain ≤ max 1 (w (J/g))) ∨
      ∃ w : FinPlace F, w.comap (π.pt x).toRingHom ∈ c.S ∧
        gain ≤ max 1 (FinitePlace.mk w (J/g))) :
    ∃ A : ℝ,
      A + Real.log gain / Module.finrank ℚ F ≤
        logHeight (Payment.triple (t/g) (J/g)) / Module.finrank ℚ F ∧
      Contact.count (Sum.inr c) x ≤ A + Real.log m + Real.log N := by
  obtain ⟨B,hb,hc⟩ := Bill.count c x m i N hm hi hiN
  have hp (w) (hw : w ∈ B) : (w.asIdeal.absNorm : ℝ) ≤ FinitePlace.mk w (t/g) := by
    obtain ⟨hit,hn,hu,hv⟩ := hb w hw
    obtain ⟨ht,hη,hz,he⟩ := L.good w hn hu hv
    exact Payment.price w ht
      (Column.hit c x w hit L.l L.α L.degree L.j L.cover L.eqs he L.z hz L.shape L.η g hη
        L.expression) hg
  refine ⟨_,?_,hc⟩
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Payment.shared _ _ B hp gain hgain
  rcases target with h|⟨w,hw,hg'⟩
  · exact Or.inl h
  · exact Or.inr ⟨w,fun h => (hb w h).2.1 hw,hg'⟩

theorem degree {P : Problem} (x : Pt P.π P.K) :
    Module.finrank ℚ (bottom x).F = Module.finrank ℚ P.K :=
  (IntermediateField.botEquiv P.K (AlgebraicClosure P.K)).toRingEquiv.toRatAlgEquiv.toLinearEquiv.finrank_eq

/-- The remaining inputs are geometric identifications, finite coefficient
integrality and target normalization. Neither A nor a height inequality on
the logarithmic sections is supplied. -/
theorem localBill {P : Problem} (x : Pt P.π P.K) (C₀ : ℤ) (hc : 0 < C₀)
    (ok : eligible P C₀ x) (c : Homogeneous P.π P.D.support) (contact : P.contact = Sum.inr c)
    (k m i N p cap : ℕ) (hm : 0 < m) (hi : 0 < i) (hiN : i ≤ N) (hp : 0 < p) (hu : 0 < cap)
    (eps : P.ε = 1 / (Request.denom (Module.finrank ℚ P.K) k cap : ℚ))
    (a : Fin n → (bottom x).F) (s g J : (bottom x).F) (hg : g ≠ 0)
    (hs : s = ((p : (bottom x).F)^(2*m))⁻¹ ∨ s = (p : (bottom x).F)^(2*m))
    (hcap : (1+2*Real.log p) * Module.finrank ℚ (bottom x).F + ∑ j, logHeight₁ (a j) ≤
      (cap : ℝ) * Module.finrank ℚ (bottom x).F)
    (hl : ∀ y : P.Y.pt (AlgebraicClosure P.K),
      y.hom ≫ P.f = (basePoint x (AlgebraicClosure P.K)).val →
      Nonempty (Lists x y a m (s*i) g J))
    (col : Columns c ⟨(bottom x).desc.val⟩ m i (s*i) g)
    (gain : ℝ) (hgain : 0 ≤ gain)
    (target : (∃ w ∈ multisetInfinitePlace (bottom x).F, gain ≤ max 1 (w (J/g))) ∨
      ∃ w : FinPlace (bottom x).F, w.comap (P.π.pt ⟨(bottom x).desc.val⟩).toRingHom ∈ c.S ∧
        gain ≤ max 1 (FinitePlace.mk w (J/g))) :
    LocalBill (Module.finrank ℚ P.K) (slow k) N (NumberField.discr P.K).natAbs C₀.toNat m
      (Real.log gain) := by
  obtain ⟨⟨y,hy,_⟩,corr⟩ := ok
  obtain ⟨L⟩ := hl y hy
  obtain ⟨A,hA,hc'⟩ := joint c _ m i N hm hi hiN (s*i) g J hg col gain hgain target
  have hkd := Payment.products g (s*i) J hg L.neg L.nz L.pos L.j L.products
  have he := Error.upper a m i N p cap s hm hi hiN hp hs hcap
  refine ⟨A,P.hKD.height y,P.contact.count ⟨(bottom x).desc.val⟩,P.hA.height y,P.ε,?_,?_,?_,?_⟩
  · rw [L.kd,← degree x]
    exact hA.trans (div_le_div_of_nonneg_right hkd (Nat.cast_nonneg _))
  · rw [contact]
    exact hc'
  · rw [eps,L.err]
    exact Request.errorTerm Module.finrank_pos hu (hi.trans_le hiN) he
  · rw [← Int.cast_natCast C₀.toNat,Int.toNat_of_nonneg hc.le]
    exact corr y hy
end Transfer
namespace Shift
omit [NumberField K] in
theorem atInfinity (v : AbsoluteValue K ℝ) (h : v 2 = 2) (m : ℕ) :
    ((2 : K)^(2*m))⁻¹ ≠ 0 ∧ v (((2 : K)^(2*m))⁻¹) * 4^m ≤ 1 := by
  have hn : (2 : K) ≠ 0 := fun e => by rw [e,map_zero] at h; norm_num at h
  refine ⟨inv_ne_zero (pow_ne_zero _ hn),?_⟩
  rw [map_inv₀,map_pow,h,pow_mul,show (2:ℝ)^2 = 4 by norm_num,inv_mul_cancel₀ (by positivity)]

theorem finite (v : AbsoluteValue K ℝ) (m p : ℕ) (hp : 2 ≤ p)
    (h : v (p : K) = (p : ℝ)⁻¹) :
    (p : K)^(2*m) ≠ 0 ∧ v ((p : K)^(2*m)) * 4^m ≤ 1 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)),?_⟩
  rw [map_pow,h,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by nlinarith) m
end Shift
end R31Graph57
