import R31Incidence71

/-! A concrete finite projection over a polynomial threefold, then the
application at the exact original guard and the strongest terminal type. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Incidence71.Apply
open R31Atlas59 MvPolynomial R31Seven70
open R31Incidence71.Controls (patch normal flat patchCases liftAt)
open OAI.NumberTheory.EffectiveVojta.Solvers
open R31Plane68 (Outside SurfaceInput)
open R31Rows69 (Need)

abbrev Three := Small ℚ 3
def coords : Fin 7 → Three := ![1,X 0,X 1,X 0 ^ 2,X 0 * X 1,X 1 ^ 2,X 2]
def squares (j : ℕ) : Three := if h : j < 3 then X (⟨j,h⟩ : Fin 3) ^ 2 else 1
def row (U : List (Fin 7 → ℚ)) (j : ℕ) : Three :=
  (1 :: U.map (lin (algebraMap ℚ Three) coords))[j]?.getD 0

variable {k : Type} [Field k] {J : Ideal (Small ℚ 7)}

theorem inJet (c : ℚ →+* k) (x y a b d : k) :
    Jet [patch] c ![0,a,b,2*x*a,y*a+x*b,2*y*b,d] := by
  let p : Small ℚ 2 →+* k := eval₂Hom c ![x,y]
  refine ⟨patch,by simp,p,fun u => eval₂Hom_C _ _ _,0,![a,b,d],?_⟩
  intro i
  have d₀ : patch.d 0 = (![0,1,0,2 * X 0,X 1,0,0] : Fin 7 → Small ℚ 2) := rfl
  have d₁ : patch.d 1 = (![0,0,1,0,X 0,2 * X 1,0] : Fin 7 → Small ℚ 2) := rfl
  have d₂ : patch.d 2 = (![0,0,0,0,0,0,1] : Fin 7 → Small ℚ 2) := rfl
  have px : p (X 0) = x := eval₂Hom_X' _ _ _
  have py : p (X 1) = y := eval₂Hom_X' _ _ _
  rw [zero_mul,zero_add,Fin.sum_univ_three,d₀,d₁,d₂]
  fin_cases i <;> simp [px,py,map_ofNat] <;> ring

/-- The difference of the values of a quadratic is its differential at
the midpoint on the difference vector. The third coordinate is independent. -/
theorem secants (cov : Covered [patch] J) : Secants J coords 4 squares := by
  intro k fld s t ne co _
  let c := s.comp (algebraMap ℚ Three)
  have two : (2 : k) ≠ 0 := by
    simpa using (map_ne_zero_iff c c.injective).mpr (show (2:ℚ) ≠ 0 by norm_num)
  have nz : (fun i => s (coords i) - t (coords i)) ≠ 0 := by
    intro h
    have same (i) : s (coords i) = t (coords i) := sub_eq_zero.mp (congrFun h i)
    apply ne
    apply MvPolynomial.ringHom_ext
    · exact co
    intro j
    fin_cases j
    · exact same 1
    · exact same 2
    exact same 6
  refine cov _ _ _ nz (Or.inr (Or.inr ?_))
  let x := s (X 0)
  let y := s (X 1)
  let z := s (X 2)
  let u := t (X 0)
  let v := t (X 1)
  let w := t (X 2)
  have e : (fun i => s (coords i) - t (coords i)) =
      ![0,x-u,y-v,2*((x+u)/2)*(x-u),((y+v)/2)*(x-u)+((x+u)/2)*(y-v),
        2*((y+v)/2)*(y-v),z-w] := by
    ext i
    fin_cases i <;> simp [coords,x,y,z,u,v,w] <;> field_simp <;> ring
  rw [e]
  exact inJet c _ _ _ _ _

theorem tangents (cov : Covered [patch] J) : Tangents J coords 4 squares := by
  intro k fld s δ ne add mul co _
  have nz : (fun i => δ (coords i)) ≠ 0 := by
    intro h
    have vanish (j : Fin 3) : δ (X j) = 0 := by
      fin_cases j
      · exact congrFun h 1
      · exact congrFun h 2
      exact congrFun h 6
    obtain ⟨p,hp⟩ := ne
    apply hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact co a
    | add p q i j => rw [add,i,j,add_zero]
    | mul_X p i ih => rw [mul,vanish,ih,mul_zero,mul_zero,add_zero]
  refine cov _ _ _ nz (Or.inr (Or.inr ?_))
  have one : δ 1 = 0 := by simpa using co 1
  have eq : (fun i => δ (coords i)) =
      ![0,δ (X 0),δ (X 1),2*s (X 0)*δ (X 0),s (X 1)*δ (X 0)+s (X 0)*δ (X 1),
        2*s (X 1)*δ (X 1),δ (X 2)] := by
    ext i
    fin_cases i <;> simp [coords,one,pow_two,mul] <;> ring
  rw [eq]
  exact inJet _ _ _ _ _ _

theorem finiteSquares (r : ℕ) (R : ℕ → Three) :
    (pairMap ℚ r 4 R squares).toRingHom.Finite := by
  let F := FractionRing Three
  let ι := algebraMap Three F
  let S := MvPolynomial (Fin r ⊕ Fin 4) ℚ
  let e := pairMap ℚ r 4 R squares
  let : Algebra S Three := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ S Three := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  apply finiteOfBounded e.toRingHom ι (IsFractionRing.injective _ _)
    (Algebra.FiniteType.of_restrictScalars_finiteType ℚ S Three)
  intro V h
  have bounded (i : Fin 3) : ι (X i) ∈ V := by
    have eq : e (X (.inr i.castSucc)) = X i ^ 2 := by simp [e,pairMap,squares]
    have sq : ι (X i) * ι (X i) ∈ V := by rw [← map_mul,← pow_two,← eq];exact h _
    rcases V.mem_or_inv_mem (ι (X i)) with a|b
    · exact a
    have nz : ι (X i) ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (X_ne_zero _)
    simpa [mul_assoc,nz] using V.toSubring.mul_mem sq b
  intro z
  induction z using MvPolynomial.induction_on with
  | C a =>
    change ι (algebraMap ℚ Three a) ∈ V
    rw [← e.commutes]
    exact h _
  | add p q i j => rw [map_add];exact V.toSubring.add_mem i j
  | mul_X p i ih => rw [map_mul];exact V.toSubring.mul_mem ih (bounded i)

/-- The same nonempty incidence detects all extension-valued secants and
tangents. In particular its avoiding tuples have to see the normal direction. -/
def Example : Prop :=
  ∃ J : Ideal (Small ℚ 7), Five J ∧ Covered [patch] J ∧
    (∃ P : Ideal (Small ℚ 7), P.IsPrime ∧ J ≤ P) ∧
    Hits J (RingHom.id ℚ) (liftAt 0 - liftAt 1) ∧ Hits J (RingHom.id ℚ) normal ∧
    ¬ Avoid J flat ∧ (∃ U, U.length = 6 ∧ Avoid J U) ∧
    ∀ U, Avoid J U →
      finiteProjection J U Three (U.length+1) 4 (row U) squares ∧
      generated ℚ Three (U.length+1) 4 (row U) squares

theorem exampleProjection : Example := by
  obtain ⟨J,dim,cov⟩ := family [patch]
  obtain ⟨a,b,ne,t,nz,_,zero,_⟩ := patchCases
  have sec := cov ℚ (RingHom.id ℚ) _ ne (Or.inr (Or.inl ⟨_,_,a,b,rfl⟩))
  have tan := cov ℚ (RingHom.id ℚ) normal nz (Or.inr (Or.inr t))
  obtain ⟨P,hp,le,_⟩ := tan
  refine ⟨J,dim,cov,⟨P,hp,le⟩,sec,cov ℚ _ normal nz (Or.inr (Or.inr t)),?_,six J dim,?_⟩
  · intro av
    obtain ⟨u,hu,miss⟩ := detected av (cov ℚ _ normal nz (Or.inr (Or.inr t)))
    exact miss (zero u hu)
  intro U av
  have proj : finiteProjection J U Three (U.length+1) 4 (row U) squares := by
    refine ⟨finiteSquares _ _,coords,?_,secants cov,tangents cov⟩
    intro u hu
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
    refine ⟨i.val+1,Nat.succ_lt_succ i.isLt,?_⟩
    simp [row,← hi]
  exact ⟨proj,immersion av _ _ _ _ proj⟩

section Rival
open R31Recipes58 R31Query57 R31Centres67 R31Image68 R31Model69 R31Expand56.Ready

/-- Direct comparison at the same inputs. Retain each original coordinate
once, putting the distinguished one first. No incidence or valuation proof
is needed if the length of the original tuple is allowed. -/
theorem uncompressed {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ}
    {q : Request} {H : Rows K q} (hi : InputData σ α q) (model : Supply α q H) :
    Embedded α q H := by
  obtain ⟨n,D,i₀,Y,unit,F,field,t,it,all⟩ := model
  let axis := fun (i j : Fin n) => if j = i then (1:K) else 0
  let U := ((List.finRange n).erase i₀).map axis
  refine ⟨Y i₀,U.map (lin (scalar α q) Y),unit,?_⟩
  let L := ChoiceRow α q Y i₀ U
  let B := blocks α q H L
  let f := Ideal.Quotient.mk (rel α q)
  refine ⟨F,field,t,it,?_⟩
  intro v hv hj nw
  change v.1 < B.length at hv
  change sectionAt B (slot q v) ≠ 0 at nw
  rw [slotValue B v hj] at nw
  have mem : B[v.1]?.getD 0 ∈ B := by
    rw [List.getElem?_eq_getElem hv,Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
  change f h * z = B[v.1]?.getD 0 at eq
  rw [← eq] at nw
  have h0 := left_ne_zero_of_mul (left_ne_zero_of_mul nw)
  have z0 := right_ne_zero_of_mul (left_ne_zero_of_mul nw)
  have j0 := right_ne_zero_of_mul nw
  have nh := (map_ne_zero_iff t it).mpr h0
  have nz := (map_ne_zero_iff t it).mpr z0
  have nj := (map_ne_zero_iff t it).mpr j0
  have opens : Opens H D i₀ Y t h v.2 := fun x hx x0 => all h hh x hx _ hj h0 x0 j0
  have dz : Denom Y i₀ z := by
    rcases List.mem_cons.mp hz with e|e
    · exact Or.inl e
    obtain ⟨u,_,e⟩ := List.mem_map.mp e
    exact Or.inr ⟨u,e.symm⟩
  obtain ⟨A,ring,dom,alg,Z,C',T,ι,inj,sc,ez,ec,et,loc,cross⟩ := opens z dz z0
  obtain ⟨R,row,base,forms,extra⟩ := chartRows ι inj sc Z T nh nz ez et hh hz
  have complete (i : Fin n) : ∃ j < B.length, R j = Z i := by
    by_cases e : i = i₀
    · exact e.symm ▸ base
    have present : i ∈ (List.finRange n).erase i₀ :=
      (List.mem_erase_of_ne e).mpr (by simp)
    obtain ⟨j,hj,eq⟩ := forms (axis i) (List.mem_map.mpr ⟨i,present,rfl⟩)
    exact ⟨j,hj,eq.trans (by simp [lin,axis,apply_ite (algebraMap K A),ite_mul])⟩
  have proj : generated K A B.length (dimQ q+1) R C' := by
    let e := pairMap K B.length (dimQ q+1) R C'
    have incl (x : A) (hx : ∃ i < B.length, R i = x) : x ∈ e.toRingHom.range := by
      obtain ⟨i,hi,rfl⟩ := hx
      exact ⟨X (.inl ⟨i,hi⟩),by simp [e,pairMap]⟩
    exact loc.1 e.toRingHom.range (fun a => ⟨C a,by simp [e,pairMap]⟩)
      (fun j hj => ⟨X (.inr ⟨j,hj⟩),by simp [e,pairMap]⟩)
      (fun i => incl _ (complete i)) (fun x hx => incl _ (extra x hx))
  have rows (i) (a : i < B.length) : ι (R i) * t (B[v.1]?.getD 0) = t (B[i]?.getD 0) := by
    rw [← eq]
    exact row i a
  have nb : t (B[v.1]?.getD 0) ≠ 0 := by rw [← eq,map_mul];exact mul_ne_zero nh nz
  refine ⟨A,ring,dom,alg,R,C',ι,?_,?_,proj,inj,sc,rows,ec,strictChart hi C' cross⟩
  · apply inj
    rw [map_one]
    exact mul_right_cancel₀ nb ((rows _ hv).trans (one_mul _).symm)
  apply inj
  rw [map_one]
  exact mul_right_cancel₀ nj ((ec _ hj).trans (one_mul _).symm)

theorem direct (s : Guarded @Supply) : Guarded @Embedded := by
  intro f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨prescribed,other⟩ := s f a aw st req bad hd ns nb act nz
  exact ⟨fun c e prep => uncompressed o.input (prescribed c e prep),
    fun miss => uncompressed o.input (other miss)⟩

theorem directNeed (s : Guarded @Supply) : Need := transfer (direct s)
end Rival

theorem original (s : Guarded @Supply) : Guarded @Incidence := target.2.2 s

theorem application : Guarded @Supply → R31Incidence71.Result := consumeTarget target

theorem viaExact (s : Guarded @Supply) : R31Incidence71.Result := consume (original s)

theorem outside (s : Guarded @Supply) : Bounded ∧ Need ∧ SurfaceInput ∧ Outside :=
  let a := application s
  ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩

theorem terminal (s : Guarded @Supply) : Freeze.Terminal :=
  (application s).2.2.2.2.1

theorem fullUse (s : Guarded @Supply)
    (roots : R31Image68.OnRoots @R31Model69.AtModification)
    (children : R31Image68.OnChildren @R31Model69.AtModification)
    (tail : R31Tail69.Supply) (hs : solveSpec) :
    Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  let a := application s
  ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.2 roots children tail hs⟩

#check ((fun s : Guarded @Supply => R31Seven70.Apply.fullUse (original s)) : Guarded @Supply →
  R31Image68.OnRoots @R31Model69.AtModification →
  R31Image68.OnChildren @R31Model69.AtModification → R31Tail69.Supply → solveSpec →
  Bounded ∧ Need ∧ SurfaceInput ∧ Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full)
end R31Incidence71.Apply
end
