import R31CentresTypes67
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Centres67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData ResidualRoots ResidualChildren Criterion)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : Request}
  {s : Spec} {v : Pivot} {f : Solver} {a : State}

/- Pullbacks on the charts for (t,u). No division by a vanishing
   exceptional parameter occurs in the overlaps or exceptional fibre. -/
theorem substitution : Substitution := by
  intro ι R _ _ B e w
  have h : value B (base (scaleDir e w)) = e * remnant B e w := by
    simp only [value,remnant,base,scaleDir,Finset.mul_sum,mul_assoc]
  refine ⟨h,?_,?_,?_⟩
  · rw [h,strict,mul_add]; rfl
  · intro k hk
    change e * base w k = e
    rw [hk,mul_one]
  · intro hw
    change e * fibre w = e ∧ _
    rw [strict,hw,mul_one]
    exact ⟨rfl,rfl⟩

theorem overlap : Overlap := by
  intro ι R _ _ B e w c k hk w'
  have inv : scaleDir (↑c : R) w' = w := by
    funext j
    simp [w',scaleDir,← mul_assoc]
  have back : scaleDir (e*c) w' = scaleDir e w := by
    funext j
    exact (mul_assoc _ _ _).trans (congrArg (e * ·) (congrFun inv j))
  have rem : remnant B (e*c) w' = ↑c⁻¹ * remnant B e w := by
    rw [remnant,remnant,back,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_assoc _ _ _
  refine ⟨?_,back,inv,rem,?_⟩
  · simp [w',scaleDir,hk]
  rw [strict,strict,rem,mul_add]
  rfl

theorem torusInverse : TorusInverse := by
  intro ι R _ z hz
  obtain ⟨u,hu⟩ := hz
  let w := scaleDir (↑u⁻¹ : R) z
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · change (↑u⁻¹ : R) * fibre z = 1
    rw [← hu,Units.inv_mul]
  · funext i
    rw [← hu]
    simp [w,scaleDir,← mul_assoc]
  intro y hy
  funext i
  have e : (u : R) * y i = z i := by rw [hu]; exact congrFun hy.2 i
  change y i = (↑u⁻¹ : R) * z i
  rw [← e,← mul_assoc,Units.inv_mul,one_mul]

/-- All charts over a unit fibre meet the fibre chart, even over rings. -/
theorem meetsFibre {ι R : Type} [CommRing R] (e : R) (w : Option ι → R)
    (h : IsUnit (fibre (scaleDir e w))) : IsUnit e ∧ IsUnit (fibre w) :=
  IsUnit.mul_iff.mp h

theorem transverse : Transverse := by
  intro ι L _ _ _ B w hw hit
  have zero (z : Option ι → L) : base (scaleDir 0 z) = fun _ => 0 := by
    funext j; simp [base,scaleDir]
  rw [strict,remnant,zero,hw] at hit
  have nz : ∃ i, base w i * B i (fun _ => 0) ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero (fun i _ => h i),add_zero] at hit
    exact one_ne_zero hit
  obtain ⟨i,hi⟩ := nz
  refine ⟨i,left_ne_zero_of_mul hi,right_ne_zero_of_mul hi,?_⟩
  intro δ
  rw [strict,remnant,zero]
  simp only [base,fibre] at hw hit ⊢
  simp only [reduceCtorEq,↓reduceIte,add_zero,hw,Option.some.injEq,add_mul,
    ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,← add_assoc,hit,zero_add]

theorem orders : Orders := by
  intro R _ _ e g h m ne eq
  have hg : g = e^m * h := by
    apply mul_left_cancel₀ ne
    rwa [pow_succ',mul_assoc] at eq
  refine ⟨hg,?_⟩
  intro J hj
  rw [hg]
  constructor
  · intro hp
    rcases hj.mem_or_mem hp with ha|hb
    · refine Or.inr ⟨Nat.pos_of_ne_zero ?_,hj.mem_of_pow_mem _ ha⟩
      rintro rfl
      rw [pow_zero] at ha
      exact (Ideal.ne_top_iff_one J).mp hj.ne_top ha
    exact Or.inl hb
  rintro (ha|⟨hm,he⟩)
  · exact J.mul_mem_left _ ha
  cases m with
  | zero => omega
  | succ n => rw [pow_succ]; exact J.mul_mem_right _ (J.mul_mem_left _ he)

theorem localLaws : LocalLaws := ⟨substitution,overlap,torusInverse,transverse,orders⟩

/- The secondary weight distinguishes unchanged contact at a first tangency
   from the crossing on the next surface. -/
def level : Stage → ℕ
  | .plane .. | .flats .. => 3
  | .contacts .. => 2
  | .monomial .. => 1
  | .done => 0

def cost : Stage → ℕ
  | .plane b s k => (s + k + 2*b).toNat
  | .flats n | .contacts n => n
  | .monomial L => L.sum
  | .done => 0

theorem orbitDrop (b d m : ℕ) (s k : ℤ) :
    s + k + 2*(b:ℤ) - ((s - (d:ℤ)*m^2) + (k + (d:ℤ)*m) + 2*b) =
      (d:ℤ)*m*((m:ℤ)-1) := by ring

theorem decreases {a b : Stage} (h : Move a b) :
    level b < level a ∨ (level b = level a ∧ cost b < cost a) := by
  cases h with
  | singular n d m s k hd hm lower =>
    right
    refine ⟨rfl,?_⟩
    have pos : 0 < (d:ℤ)*m*((m:ℤ)-1) :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    rw [← orbitDrop n d m s k] at pos
    simp only [cost]
    omega
  | smooth | arranged | adapted | finished => left; simp [level]
  | flat => right; exact ⟨rfl,Nat.lt_succ_self _⟩
  | tangent r d m hd _ =>
    right; exact ⟨rfl,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hd) r⟩
  | crossing r d m hd _ =>
    right; exact ⟨rfl,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hd) r⟩
  | ordinary r d hd =>
    right; refine ⟨rfl,?_⟩; simp only [cost]; omega
  | strip L R m =>
    right; refine ⟨rfl,?_⟩; simp only [cost,List.sum_append,List.sum_cons]; omega

theorem descent : Descent := by
  intro M phase blow progress x
  suffices claim : ∀ n k : ℕ, ∀ u, level (phase u) = n → cost (phase u) = k →
      ∃ y, Relation.ReflTransGen blow u y ∧ phase y = Stage.done by
    exact claim _ _ x rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n outer =>
    intro k
    induction k using Nat.strong_induction_on with
    | h k inner =>
      intro u hn hk
      by_cases endNow : phase u = Stage.done
      · exact ⟨u,.refl,endNow⟩
      obtain ⟨v,uv,hv⟩ := progress u endNow
      have next : ∃ y, Relation.ReflTransGen blow v y ∧ phase y = Stage.done := by
        rcases decreases hv with lt | ⟨same,lt⟩
        · exact outer _ (lt.trans_eq hn) _ v rfl rfl
        exact inner _ (lt.trans_eq hk) v (same.trans hn) rfl
      obtain ⟨y,path,done⟩ := next
      exact ⟨y,.head uv path,done⟩

theorem cusp : Cusp := by
  constructor
  · intro R _ u w a b t
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring
  refine .head (.singular 1 1 2 9 (-9) (by decide) (by decide) (by decide)) ?_
  refine .head (.smooth 1 _ _ 5) ?_
  refine .head (.tangent 0 1 2 (by decide) (by decide)) ?_
  refine .head (.ordinary 0 1 (by decide)) ?_
  refine .head (.adapted [2,1,1]) ?_
  refine .head (.strip [] [1,1] 1) ?_
  refine .head (.strip [] [1,1] 0) ?_
  refine .head (.strip [0] [1] 0) ?_
  refine .head (.strip [0,0] [] 0) ?_
  exact .single (.finished [0,0,0] rfl)

theorem closedCentre : ClosedCentre := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x; exact ne_of_gt (by positivity)
  · intro h
    have hh := congrArg Complex.im h
    norm_num at hh
  · intro x
    rw [show x^2+1 = (x-Complex.I)*(x+Complex.I) by
          rw [mul_comm,← sq_sub_sq,Complex.I_sq]; ring,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
  exact .singular 1 2 2 36 (-18) (by decide) (by decide) (by decide)

theorem misses : Misses := by
  constructor
  · refine ⟨fun _ => 1,fun i => if i = 0 then 1 else 0,?_,rfl,rfl,by simp⟩
    intro eq
    exact one_ne_zero (show (1:ℚ) = 0 by simpa using congrFun eq 1)
  intro e t he
  simp [he]


/- Polynomial presentation on every pivot, including the fibre. In the
   direct sum of variable sets the left copy consists of old coordinates, the
   right copy of all ratios, including the redundant pivot ratio. -/
namespace PivotRing
variable {ι : Type} [DecidableEq ι]
abbrev BigRing (K : Type) [Field K] (ι : Type) := MvPolynomial (ι ⊕ ι) K

def substDir (K : Type) [Field K] (j : ι) (i : ι) : MvPolynomial ι K :=
  if i = j then 1 else X i

def pull (K : Type) [Field K] (j : ι) : MvPolynomial ι K →+* MvPolynomial ι K :=
  eval₂Hom C (fun i => X j * substDir K j i)

def chart (K : Type) [Field K] (j : ι) : BigRing K ι →+* MvPolynomial ι K :=
  eval₂Hom C (Sum.elim (fun i => X j * substDir K j i) (substDir K j))

def lift (K : Type) [Field K] (j : ι) : MvPolynomial ι K →+* BigRing K ι :=
  eval₂Hom C (fun i => if i = j then X (Sum.inl j) else X (Sum.inr i))

def equation (K : Type) [Field K] (j : ι) (i : ι ⊕ ι) : BigRing K ι :=
  X i - lift K j (chart K j (X i))

theorem equations (K : Type) [Field K] (j i : ι) :
    equation K j (.inl i) = (if i = j then 0 else X (.inl i) - X (.inl j)*X (.inr i)) ∧
    equation K j (.inr i) = (if i = j then X (.inr j) - 1 else 0) := by
  by_cases h : i = j <;> simp [h,equation,lift,chart,substDir]

theorem presentation (K : Type) [Field K] (j : ι) :
    Function.Surjective (chart K j) ∧
    RingHom.ker (chart K j) = Ideal.span (Set.range (equation K j)) := by
  have split : (chart K j).comp (lift K j) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [lift,chart]
    intro i
    by_cases h : i = j <;> simp [lift,chart,h,substDir]
  have right (p : MvPolynomial ι K) : chart K j (lift K j p) = p :=
    DFunLike.congr_fun split p
  refine ⟨fun p => ⟨_,right p⟩,le_antisymm ?_ ?_⟩
  · let I := Ideal.span (Set.range (equation K j))
    let π := Ideal.Quotient.mk I
    have back : π = (π.comp (lift K j)).comp (chart K j) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [lift,chart]
      intro i
      have h : π (equation K j i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
      rwa [equation,map_sub,sub_eq_zero] at h
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    rw [back,RingHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply RingHom.mem_ker.mpr
  rw [equation,map_sub,right,sub_self]

theorem injective (K : Type) [Field K] (j : ι) : Function.Injective (pull K j) := by
  let A := MvPolynomial ι K
  let L := FractionRing A
  let u := algebraMap A L
  have hu : Function.Injective u := IsFractionRing.injective A L
  have ne : u (X j) ≠ 0 := (map_ne_zero_iff u hu).mpr (X_ne_zero _)
  let r : MvPolynomial ι K →+* L :=
    eval₂Hom (u.comp C) (fun i => if i = j then u (X j) else u (X i) / u (X j))
  have undo : r.comp (pull K j) = u := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [pull,r]
    intro i
    by_cases h : i = j <;> simp [pull,substDir,r,h,mul_div_cancel₀ _ ne]
  intro p q eq
  apply hu
  exact (DFunLike.congr_fun undo p).symm.trans
    ((congrArg r eq).trans (DFunLike.congr_fun undo q))

end PivotRing

theorem conjugateChart [CharZero K] (x y w t : K)
    (h : y - 1 = (x^2 + 1) * w) :
    (x^2 + 1)*t + ((y-1)^2 - (x^2+1)^3) =
      (x^2 + 1)*(t+(x^2 + 1)*(w^2-(x^2 + 1))) ∧
    (x^2+1 = 0 → (2*x)*(-x/2) = 1) := by
  constructor
  · rw [h]; ring
  intro he
  linear_combination -he

/- Identify the entire normalized ideal using all torus points, including
   nongeneric specializations and arbitrary choices of the unused variables. -/
variable {H : Rows K q}

theorem spanIff : NoBase α q H ↔ spanOne α q H := by
  constructor
  · intro h
    apply unit_of_avoid
    intro J hj sub
    obtain ⟨z,hz,hn⟩ := h J hj (sub (Ideal.subset_span (Set.mem_insert _ _)))
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    exact hn (sub (Ideal.subset_span (.inr ⟨i,congrArg inc hi⟩)))
  intro h J hj tor
  by_contra! he
  apply (Ideal.ne_top_iff_one J).mp hj.ne_top
  apply (show Ideal.span (insert (readP α (torusEq q))
    (Set.range (fun j : Fin H.length => inc (H.get j)))) ≤ J from ?_) h
  apply Ideal.span_le.mpr
  rintro y (rfl|⟨i,rfl⟩)
  · exact tor
  exact he _ (List.get_mem _ _)

theorem ordered (hc : Isolates (fieldQ q) (σ α))
    (eq : s.1.1.map (readP α) = H.map inc) :
    (embedP q s).map (readP α) = segre q H := by
  unfold segre
  rw [← eq,embedP,crossP,List.map_flatMap,List.flatMap_map]
  apply congrArg (fun g : Poly → List (RingP K) => s.1.1.flatMap g)
  funext a
  simp [errorPlus,read_mul hc,read_one,read_atom,Function.comp_def]

theorem entry_eq (hc : Isolates (fieldQ q) (σ α))
    (eq : s.1.1.map (readP α) = H.map inc) (τ : RingP K →+* F) (i : ℕ) :
    τ (entry q H i) = U τ α q s i := by
  rw [entry,← ordered hc eq,U,atT,getP,List.getElem?_map]
  cases (embedP q s)[i]? <;> simp [R31Atlas59.readP]

theorem ratioIff (hc : Isolates (fieldQ q) (σ α))
    (eq : s.1.1.map (readP α) = H.map inc) (τ ρ : RingP K →+* F) :
    Ratio α q H v τ ρ ↔ τ (readP α (torusEq q)) = 0 ∧ U τ α q s (slot q v) ≠ 0 ∧
      (∀ c, ρ (C c) = τ (C c)) ∧
      ∀ i < widthQ q s, ρ (X i) * U τ α q s (slot q v) = U τ α q s i := by
  have len : s.1.1.length = H.length := by simpa using congrArg List.length eq
  simp only [Ratio,entry_eq hc eq,widthQ,len]

theorem ratioSound (hc : Isolates (fieldQ q) (σ α)) (cl : Closure α q s)
    (eq : s.1.1.map (readP α) = H.map inc) (hv : v ∈ pivots q s)
    {τ ρ : RingP K →+* F} (pt : Ratio α q H v τ ρ) :
    ideal α (baseI q s v) ≤ RingHom.ker ρ := by
  obtain ⟨tor,hu,co,norm⟩ := (ratioIff hc eq τ ρ).mp pt
  have ht : ideal α [torusEq q] ≤ RingHom.ker τ := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact RingHom.mem_ker.mpr tor
  have hk := at_slot hv
  rw [embed_len] at hk
  have one : ρ (X (slot q v)) = 1 :=
    mul_right_cancel₀ hu ((norm _ hk).trans (one_mul _).symm)
  apply (below_ideal _ _ _).mpr
  intro p hp
  rw [RingHom.mem_ker]
  rcases List.mem_cons.mp hp with rfl|he
  · rw [read_sub,read_atom,read_one,map_sub,map_one,one,sub_self]
  obtain ⟨⟨hf,hh⟩,hz⟩ := cl.1 _ he
  have h := RingHom.mem_ker.mp (ht (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  rw [homogeneous_subst hc co norm hf hh] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hu)

theorem imageIdeal [NumberField K] (hi : InputData σ α q)
    (eq : s.1.1.map (readP α) = H.map inc) (cl : Closure α q s) (hv : v ∈ pivots q s) :
    ImageIdeal α q H v (ideal α (baseI q s v)) := by
  intro p
  constructor
  · intro hp L _ τ ρ pt
    exact RingHom.mem_ker.mp (ratioSound hi.isolated cl eq hv pt hp)
  intro van
  obtain ⟨L,k,τ,ht,all⟩ := independent_base hi
  rcases all s cl v hv with full|⟨ρ,co,norm,unit,ker⟩
  · simpa using (ideal α (baseI q s v)).mul_mem_left p full
  have tor : τ (readP α (torusEq q)) = 0 := by
    rw [← RingHom.mem_ker,ht]; exact gen α List.mem_cons_self
  rw [← ker,RingHom.mem_ker]
  exact van L τ ρ ((ratioIff hi.isolated eq τ ρ).mpr ⟨tor,unit,co,norm⟩)

theorem uniqueImage {I J : Ideal (RingP K)} (a : ImageIdeal α q H v I)
    (b : ImageIdeal α q H v J) : I = J := by
  ext p
  exact (a p).trans (b p).symm

theorem simultaneous [NumberField K] (hi : InputData σ α q) (pr : ProjectRows α q) :
    Simultaneous α q := by
  obtain ⟨W,ne,free,charts⟩ := pr
  obtain ⟨L,k,τ,ht,all⟩ := independent_base hi
  refine ⟨W,ne,spanIff.mp free,L,k,τ,ht,?_⟩
  intro h e eq t cl v hv I
  have len : h.length = W.length := by simpa using congrArg List.length eq
  have iden := imageIdeal (H := W) hi eq cl hv
  refine ⟨iden,?_⟩
  intro proper
  obtain ⟨ρ,co,norm,unit,ker⟩ := (all t cl v hv).resolve_left proper
  have tor : τ (readP α (torusEq q)) = 0 := by
    rw [← RingHom.mem_ker,ht]; exact gen α List.mem_cons_self
  refine ⟨⟨ρ,(ratioIff (s := t) (H := W) hi.isolated eq τ ρ).mpr
    ⟨tor,unit,co,norm⟩,ker⟩,?_⟩
  obtain ⟨hb,hj⟩ := pivot_bound hv
  have hw : widthQ q t = W.length * (dimQ q + 1) := congrArg (· * (dimQ q + 1)) len
  rw [hw]
  exact charts v (hb.trans_eq len) hj I iden proper

theorem forgetRatios (pr : Simultaneous α q) : ProjectiveData α q := by
  obtain ⟨W,ne,span,_,_,_,_,all⟩ := pr
  refine ⟨W,ne,span,?_⟩
  intro h e eq t cl v hv proper
  exact ((all h e eq cl v hv).2 proper).2

theorem reflectRows [NumberField K] (hi : InputData σ α q) (pr : ProjectiveData α q) :
    ProjectRows α q := by
  obtain ⟨W,ne,span,all⟩ := pr
  obtain ⟨h,_,eq,e,cl⟩ := one_encoding hi W
  let t : Spec := ((h,e),[],0)
  have len : h.length = W.length := by simpa using congrArg List.length eq
  refine ⟨W,ne,spanIff.mpr span,?_⟩
  intro v hb hj I image proper
  have hv : v ∈ pivots q t := List.mem_flatMap.mpr
    ⟨v.1,List.mem_range.mpr (hb.trans_eq len.symm),List.mem_map.mpr ⟨v.2,List.mem_range.mpr hj,rfl⟩⟩
  have iden := uniqueImage image (imageIdeal (s := t) hi eq cl hv)
  have hw : widthQ q t = W.length * (dimQ q + 1) := congrArg (· * (dimQ q + 1)) len
  rw [iden] at proper ⊢
  rw [← hw]
  exact all h e eq cl v hv proper

theorem projectionLaw : ProjectionLaw := by
  intro L _ _ β ι u hi
  refine ⟨⟨fun h => forgetRatios (simultaneous hi h),reflectRows hi⟩,?_⟩
  intro pr
  have a := simultaneous hi pr
  exact ⟨a,R31Faces66.projective hi (forgetRatios a)⟩

/- A power of the full torus product has an explicit inverse modulo the
   torus equation. Retain such a coordinate through both finite sequences. -/
theorem powerFree (hc : Isolates (fieldQ q) (σ α)) (p : PowerRow q H) :
    H ≠ [] ∧ NoBase α q H := by
  obtain ⟨z,hz,n,eq⟩ := p
  refine ⟨List.ne_nil_of_mem hz,?_⟩
  intro J hj tor
  rw [torus_read hc] at tor
  refine ⟨z,hz,?_⟩
  rw [eq]
  exact fun hm => avoid_factor hj tor (hj.mem_of_pow_mem n hm)

theorem powerTensor {G : Rows K q} (a : PowerRow q H) (b : PowerRow q G) :
    PowerRow q (tensorRows q H G) := by
  obtain ⟨z,hz,n,ez⟩ := a
  obtain ⟨w,hw,m,ew⟩ := b
  refine ⟨z*w,List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,n+m,?_⟩
  rw [pow_add,← ez,← ew,inc,inc,inc,map_mul]

theorem traceRows {M : Type} (rows : M → Rows K q) {x y : M}
    (path : Relation.ReflTransGen (fun a b => Extend q (rows a) (rows b)) x y)
    (hx : PowerRow q (rows x)) :
    ∃ G : List (Rows K q), (∀ W ∈ G, PowerRow q W) ∧
      grow q (rows x) G = rows y ∧ PowerRow q (rows y) := by
  induction path with
  | refl => exact ⟨[],by simp,rfl,hx⟩
  | @tail a b _ step ih =>
    obtain ⟨G,good,eq,ha⟩ := ih
    rcases step with same|⟨W,p,hw⟩
    · exact ⟨G,good,eq.trans same.symm,same.symm ▸ ha⟩
    refine ⟨G ++ [W],?_,?_,hw.symm ▸ powerTensor ha p⟩
    · intro Z hz
      rcases List.mem_append.mp hz with h|h
      · exact good Z h
      rwa [List.mem_singleton.mp h]
    rw [grow,List.foldl_append,List.foldl_cons,List.foldl_nil,← grow,eq,hw]

theorem finishRows (h : PowerRow q H) (a : Correction α q H) :
    ∃ G : List (Rows K q), (∀ W ∈ G, PowerRow q W) ∧
      PowerRow q (grow q H G) ∧ OnImages α q (grow q H G) := by
  obtain ⟨V,Λ,val,edges,rows,x,rfl,sign,move,chart⟩ := a
  obtain ⟨y,path,zero⟩ := R31Faces66.terminate val edges
    (fun i j => Extend q (rows i) (rows j)) sign move x
  obtain ⟨G,good,eq,p⟩ := traceRows rows path h
  exact ⟨G,good,eq.symm ▸ p,eq.symm ▸ chart y zero⟩

theorem towerLaw : TowerLaw := by
  intro L _ _ β ι u hi H h model
  obtain ⟨M,phase,rows,x,rfl,move,finish⟩ := model
  obtain ⟨y,path,done⟩ := descent phase (fun i j => Extend u (rows i) (rows j)) move x
  obtain ⟨G,g,eq,p⟩ := traceRows rows path h
  obtain ⟨D,d,p',chart⟩ := finishRows p (finish y done)
  have free := powerFree hi.isolated p'
  have pr : ProjectRows β u := ⟨_,free.1,free.2,chart⟩
  refine ⟨⟨G ++ D,?_,?_⟩,pr,(projectionLaw hi).2 pr⟩
  · intro W hw
    exact (List.mem_append.mp hw).elim (g W) (d W)
  rw [show grow u (rows x) (G ++ D) = grow u (rows y) D by
        rw [grow,List.foldl_append]; exact congrArg (fun h => grow u h D) eq]
  exact ⟨p',spanIff.mp free.2,chart⟩

theorem actual [NumberField K] (hi : InputData σ α q) : Actual α q := by
  obtain ⟨_,r,_,_,_,_,_,_,hr,hd,hg,_,_,_,der,_⟩ := hi.basis
  have h : ([dimQ q - 1],[(1,1)]) ∈ graphP q :=
    List.mem_append.mpr (Or.inr List.mem_cons_self)
  refine ⟨by omega,degree_ge h,true_degree _ _,?_,?_,?_⟩
  · rw [graphP,shiftP,read_append,read_atom]
  · rwa [show dimQ q - 1 = r+1 by omega]
  rwa [show dimQ q - 2 = r by omega]

theorem projectionIff : Projection ↔ PlaneFallback ∧ SplitFallback := by
  constructor
  · intro h
    have get (g : Solver) (a : State) (aw : Away a)
        (st : ¬ ∃ j, j ∈ execute g (serve service) discriminant a)
        (req : Required g a) (bad : Bad req) (cov : Covered req) :
        @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a) := by
      let r := observed req
      let := r.fld
      let := r.nf
      exact (projectionLaw r.input).1.mp (h g a aw st req bad cov (actual r.input))
    exact ⟨fun g a aw st req b d => get g a aw st req b (.inl d),
      fun g a aw st req b _ sp => get g a aw st req b (.inr sp)⟩
  rintro ⟨p,s⟩ g a aw st req b cov r act
  let := r.fld
  let := r.nf
  apply reflectRows r.input
  by_cases hd : dimQ (ask a) = 3
  · exact p g a aw st req b hd
  have bound := act.1
  exact s g a aw st req b (by omega) (Or.resolve_left cov hd)

theorem classified (p : PlaneFallback) (s : SplitFallback)
    (g : Solver) (a : State) (aw : Away a)
    (st : ¬ ∃ j, j ∈ execute g (serve service) discriminant a)
    (req : Required g a) (bad : Bad req)
    (high : 4 ≤ dimQ (ask a) → ¬ Split req → Here req) : Here req := by
  let r := observed req
  let := r.fld
  let := r.nf
  have bound := (actual r.input).1
  by_cases hd : dimQ (ask a) = 3
  · exact R31Faces66.projective r.input (p g a aw st req bad hd)
  by_cases sp : Split req
  · exact R31Faces66.projective r.input (s g a aw st req bad (by omega) sp)
  exact high (by omega) sp

theorem roots (p : PlaneFallback) (s : SplitFallback) :
    ResidualRoots ↔ HighRoots := by
  constructor
  · exact fun h g hr hp d k hl hk aw st req b _ _ => h g hr hp d k hl hk aw st req b
  intro h g hr hp d k hl hk aw st req b
  exact classified p s g (seedState d k) aw st req b (h g hr hp d k hl hk aw st req b)

theorem children (p : PlaneFallback) (s : SplitFallback) :
    ResidualChildren ↔ HighChildren := by
  constructor
  · exact fun h g hr hp t path j job i mem a op aw st req b _ _ =>
      h g hr hp t path j job i mem a op aw st req b
  intro h g hr hp t path j job i mem a op aw st req b
  exact classified p s g a aw st req b (h g hr hp t path j job i mem a op aw st req b)

theorem application (red : Reduction) : Application := by
  intro good r c hs
  obtain ⟨ro,ch,_⟩ := R31Faces66.residual good
  exact R31Shift66.application (ro.mpr (red.1.mpr r)) (ch.mpr (red.2.mpr c)) hs

theorem conditional (h : Projection) : FullTarget := by
  obtain ⟨p,s⟩ := projectionIff.mp h
  have red : Reduction := ⟨roots p s,children p s⟩
  exact ⟨p,s,red,application red⟩

/-- The model supplier need not produce a list at the terminal phase, a
   stopping bound, or a family of normalized equation tapes. -/
theorem fromModels (models :
    ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
      ∀ req : Required g a, Bad req → Covered req →
        let r := observed req
        letI := r.fld
        Actual r.α (ask a) → ∃ H : Rows r.K (ask a), PowerRow (ask a) H ∧ Tower r.α (ask a) H) :
    FullTarget := by
  apply conditional
  intro g a aw st req b cov r act
  let := r.fld
  let := r.nf
  obtain ⟨W,h,model⟩ := models g a aw st req b cov act
  exact (towerLaw r.input W h model).2.1

theorem milestone : Milestone :=
  ⟨localLaws,descent,cusp,closedCentre,misses,projectionLaw,towerLaw,projectionIff,conditional⟩

theorem legal : Legal := by
  intro g
  obtain ⟨live,all⟩ := R31Faces66.observeOffGrid
  have h := period_pos R31Faces66.offGrid
  obtain ⟨req,aw,atReq⟩ := all g 0 h
  exact ⟨live,h,aw,req,(atReq req).2.2,(atReq req).1⟩

theorem near : Near := by
  intro g
  obtain ⟨live,all⟩ := R31Faces66.observeFixed
  have h := period_pos R31Faces66.fixed
  obtain ⟨req,aw,atReq⟩ := all g 0 h
  exact ⟨live,h,aw,req,(atReq req).2.2.2.2.1,(atReq req).1⟩

theorem consume (target : FullTarget) : Application := target.2.2.2

theorem strongest (h : Projection) : Application := consume (conditional h)

theorem endpoint (target : FullTarget) (good : R31Faces66.NewtonStep)
    (r : HighRoots) (c : HighChildren) (hs : solveSpec) : SkolemPositivity.Statement :=
  (consume target (R31Faces66.criterion good) r c hs).1.2.2.2

end R31Centres67
end
