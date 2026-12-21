import R31RefineAtlas70
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Refine70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Star gap peak dropPeak)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Repair67 (SmallInc)
open R31Image68 (trim)
open R31Centres67 (entry)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
  {q : R31Query57.Request} {H G : Rows K q} {τ : RingP K →+* F}

open scoped Classical


open R31Image68 (jet jetX rowsAt PrimeSupport SupportAt StrictChart)
abbrev Four (K : Type) [Field K] := Small K 4
def ram (K : Type) [Field K] : Four K := X 0 ^ 3 * X 1 ^ 2 * X 2
def denOpen (K : Type) [Field K] : Four K := locusUnit (X 0) (X 1) (X 2) (X 3)
def passingList (M : Ideal (Four K)) : List (Fin 4) :=
  ([0,1,2] : List (Fin 4)).filter (fun i => decide (X i ∈ M))
def localAxes (M : Ideal (Four K)) := (passingList M).map (X (R := K))

variable {M : Ideal (Four K)}
theorem passes {i : Fin 4} :
    i ∈ passingList M ↔ (i = 0 ∨ i = 1 ∨ i = 2) ∧ X i ∈ M := by
  simp [passingList]

/- The coordinate primes stay prime and pairwise nondividing when
    localized at a point through which they pass. -/
section Local
variable {B : Type} [CommRing B] (j : Four K →+* B)
  (inj : Function.Injective j)
  (units : ∀ a ∉ M, IsUnit (j a))
  (frac : ∀ x : B, ∃ a u, u ∉ M ∧ x * j u = j a)
include inj frac in
theorem descend {i : Fin 4} (hi : X i ∈ M) (a : Four K) :
    j (X i) ∣ j a ↔ X i ∣ a := by
  refine ⟨?_,fun h => map_dvd j h⟩
  rintro ⟨w,hw⟩
  obtain ⟨b,u,hu,e⟩ := frac w
  have eq : a*u = X i*b := inj (by rw [map_mul,hw,mul_assoc,e,map_mul])
  exact (X_prime.dvd_or_dvd (show X i ∣ a*u from ⟨b,eq⟩)).resolve_right
    (fun h => hu (M.mem_of_dvd h hi))

include inj units frac in
theorem axisPrime {i : Fin 4} (hi : X i ∈ M) : Prime (j (X i)) := by
  have p : Prime (X i : Four K) := X_prime
  refine ⟨(map_ne_zero_iff _ inj).mpr p.ne_zero,?_,?_⟩
  · intro u
    exact p.not_isUnit (isUnit_of_dvd_one ((descend j inj frac hi 1).mp u.dvd))
  intro x y h
  obtain ⟨a,u,hu,ea⟩ := frac x
  obtain ⟨b,v,hv,eb⟩ := frac y
  have dv : j (X i) ∣ j (a*b) := by
    rw [map_mul,← ea,← eb,mul_mul_mul_comm]
    exact h.trans (dvd_mul_right _ _)
  rcases p.dvd_or_dvd ((descend j inj frac hi _).mp dv) with d|d
  · have w := map_dvd j d
    rw [← ea] at w
    obtain ⟨c,hc⟩ := ((units u hu).dvd : j u ∣ (1:B))
    exact .inl (by simpa only [mul_assoc,← hc,mul_one] using w.trans (dvd_mul_right _ c))
  have w := map_dvd j d
  rw [← eb] at w
  obtain ⟨c,hc⟩ := ((units v hv).dvd : j v ∣ (1:B))
  exact .inr (by simpa only [mul_assoc,← hc,mul_one] using w.trans (dvd_mul_right _ c))

include inj frac in
theorem separateAxes {i l : Fin 4} (hi : X i ∈ M) (h : i ≠ l) :
    ¬ j (X i) ∣ j (X l) := by
  intro dv
  obtain ⟨w,hw⟩ := (descend j inj frac hi _).mp dv
  have e := congrArg (MvPolynomial.eval (fun k => if k = i then (0:K) else 1)) hw
  simp [h.symm] at e

include inj units frac in
theorem divideAxes (L : List (Fin 4)) (nodup : L.Nodup) (atM : ∀ i ∈ L, X i ∈ M)
    (y : B) (div : ∀ i ∈ L, j (X i) ∣ y) :
    j (L.map X).prod ∣ y := by
  induction L generalizing y with
  | nil => simp
  | cons i L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nodup
    obtain ⟨z,rfl⟩ := div i List.mem_cons_self
    rw [List.map_cons,List.prod_cons,map_mul]
    apply mul_dvd_mul_left
    apply ih nd (fun l h => atM l (List.mem_cons_of_mem _ h))
    intro l h
    have hM := atM l (List.mem_cons_of_mem _ h)
    exact ((axisPrime j inj units frac hM).dvd_or_dvd (div l (List.mem_cons_of_mem _ h))).resolve_left
      (separateAxes j inj frac hM (fun e => no (e ▸ h)))

variable [IsDomain B]
include inj units frac in
theorem primeAxes (s : Four K) (hs : s ∉ M) :
    PrimeSupport j (s * ram K) (localAxes M) := by
  have atM (i) (h : i ∈ passingList M) : X i ∈ M := (passes.mp h).2
  have nd : (passingList M).Nodup := List.Nodup.filter _ (by decide : ([0,1,2] : List (Fin 4)).Nodup)
  refine ⟨inferInstance,?_,le_antisymm ?_ ?_⟩
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact axisPrime j inj units frac (atM i hi)
  · rintro y ⟨n,h⟩
    apply Ideal.mem_span_singleton.mpr
    apply divideAxes j inj units frac _ nd atM
    intro i hi
    refine (axisPrime j inj units frac (atM i hi)).dvd_of_dvd_pow (dvd_trans ?_ (Ideal.mem_span_singleton.mp h))
    apply map_dvd
    apply dvd_mul_of_dvd_right
    rcases (passes.mp hi).1 with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
    exact dvd_mul_left _ _
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  let w := j (localAxes M).prod
  have dv (i : Fin 4) (hi : i = 0 ∨ i = 1 ∨ i = 2) : j (X i) ∣ w := by
    by_cases h : X i ∈ M
    · apply map_dvd
      exact List.dvd_prod (List.mem_map.mpr ⟨i,passes.mpr ⟨hi,h⟩,rfl⟩)
    exact (units _ h).dvd
  have raise {a b : B} (h : a ∣ b) (n : ℕ) : a^n ∣ b^n := by
    obtain ⟨c,rfl⟩ := h
    exact ⟨c^n,mul_pow a c n⟩
  refine ⟨3+2+1,Ideal.mem_span_singleton.mpr ?_⟩
  change j (s * ram K) ∣ w ^ (3+2+1)
  rw [ram,map_mul,map_mul,map_mul,map_pow,map_pow,pow_add,pow_add,pow_one]
  exact (mul_dvd_mul ((units s hs).dvd : j s ∣ (1:B)) (mul_dvd_mul
    (mul_dvd_mul (raise (dv 0 (by simp)) 3) (raise (dv 1 (by simp)) 2))
    (dv 2 (by simp)))).trans (by rw [one_mul])
end Local

variable [M.IsMaximal]

theorem reducedAxes (s : Small K 4) (hs : s ∉ M) :
    SupportAt ⊥ M (s * ram K) (localAxes M) := by
  let I : Ideal (Small K 4) := ⊥
  let π := Ideal.Quotient.mk I
  let U := M.primeCompl.map π
  let B := Localization U
  let j := (algebraMap (Small K 4 ⧸ I) B).comp π
  have pi : Function.Injective π := by
    apply (injective_iff_map_eq_zero π).mpr
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  have dom : IsDomain (Small K 4 ⧸ I) :=
    Function.Injective.isDomain (AlgEquiv.quotientBot K (Small K 4))
      (AlgEquiv.quotientBot K (Small K 4)).injective
  have sub : U ≤ nonZeroDivisors (Small K 4 ⧸ I) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Submonoid.mem_map.mp hx
    apply mem_nonZeroDivisors_of_ne_zero
    exact fun h => ha (show a ∈ M from (show a = 0 from pi (by rw [h,map_zero])) ▸ M.zero_mem)
  have bdom : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B sub
  have ji : Function.Injective j := (IsLocalization.injective B sub).comp pi
  refine primeAxes (M := M) (B := B) (j := j) (inj := ji) (units := ?_) (frac := ?_) s hs
  · intro a ha
    exact IsLocalization.map_units B (⟨π a,Submonoid.mem_map.mpr ⟨_,ha,rfl⟩⟩ : U)
  intro x
  obtain ⟨⟨z,y⟩,hy⟩ := IsLocalization.surj U x
  obtain ⟨u,hu,eq⟩ := Submonoid.mem_map.mp y.property
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p,u,hu,?_⟩
  rw [show j u = algebraMap _ B (y : Small K 4 ⧸ I) from congrArg (algebraMap _ B) eq]
  exact hy

omit [M.IsMaximal] in
theorem offAxes (L : List (Fin 4)) {i : Fin 4} (hi : i ∉ L)
    {v : Fin 4 → (Small K 4 ⧸ M)} (hv : v ∈ R31Image68.rowsAt M {x | x ∈ L.map X}) : v i = 0 := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,hp,rfl⟩ := hz
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    rw [jetX,ite_eq_right (show i ≠ l from fun h => hi (h ▸ hl))]
  | zero => rfl
  | add x y _ _ h g => rw [Pi.add_apply,h,g,zero_add]
  | smul c x _ h => rw [Pi.smul_apply,h,smul_zero]

theorem axesRank (M : Ideal (Small K 4)) [M.IsMaximal] (L : List (Fin 4)) (h : L.Nodup) :
    Module.finrank (Small K 4 ⧸ M) (R31Image68.rowsAt M {x | x ∈ L.map X}) = (L.map (X (R := K))).length := by
  let := Ideal.Quotient.field M
  induction L with
  | nil =>
    rw [List.map_nil,show R31Image68.rowsAt M {p | p ∈ ([] : List (Small K 4))} = ⊥ by simp [R31Image68.rowsAt]]
    simp
  | cons i L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    have avoid : R31Image68.jet M (X i) ∉ R31Image68.rowsAt M {x | x ∈ L.map X} := by
      intro mem
      have e := offAxes L no mem
      rw [jetX,ite_eq_left rfl] at e
      exact one_ne_zero e
    have s : R31Image68.rowsAt M {x | x ∈ (i::L).map X} = R31Image68.rowsAt M {x | x ∈ L.map X} ⊔
        Submodule.span (Small K 4 ⧸ M) {R31Image68.jet M (X i)} := by
      unfold R31Image68.rowsAt
      rw [List.map_cons,show {p | p ∈ (X i : Small K 4)::L.map X} =
        insert (X i) {p | p ∈ L.map X} by ext; simp,Set.image_insert_eq,Submodule.span_insert,sup_comm]
    rw [s,Submodule.finrank_sup_span_singleton avoid,ih nd,List.map_cons,List.length_cons]

theorem independentJet (n k : ℕ) (h : 1 + polar K n k ∈ M) :
    R31Image68.jet M (polar K n k) ∉ R31Image68.rowsAt M {x | x ∈ localAxes M} := by
  intro mem
  let π := Ideal.Quotient.mk M
  have clear (i : Fin 4) : π (X i) * π (pderiv i (polar K n k)) = 0 := by
    by_cases live : X i ∈ M
    · rw [show π (X i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr live,zero_mul]
    have z : π (pderiv i (polar K n k)) = 0 :=
      offAxes (passingList M) (fun hi => live (passes.mp hi).2) mem
    rw [z,mul_zero]
  have e := congrArg π (eulerDiff K n k)
  rw [map_sub,map_mul,map_mul,clear,clear,sub_zero] at e
  have atOne : π (1 + polar K n k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_add,map_one,← e,add_zero] at atOne
  exact one_ne_zero atOne

/-- The archived frame test on the free four-coordinate charts
    after stripping the inherited unit. -/
theorem coordinateFrame (K : Type) [Field K] (n k : ℕ) :
    FrameAt (⊥ : Ideal (Small K 4)) 4 (ram K) (polar K n k) := by
  refine ⟨Algebra.FormallySmooth.of_equiv (AlgEquiv.quotientBot K (Small K 4)).symm,?_⟩
  intro M hm _
  let := Ideal.Quotient.field M
  have zero : R31Image68.rowsAt M ((⊥ : Ideal (Small K 4)) : Set (Small K 4)) = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have e : p = 0 := hp
    rw [e]
    exact show R31Image68.jet M 0 = 0 by ext i; simp [R31Image68.jet]
  dsimp only
  rw [zero]
  refine ⟨by simp,localAxes M,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (passes.mp hi).2
  · rw [bot_sup_eq]
    simpa [localAxes] using! axesRank M (passingList M) (List.Nodup.filter _ (by decide : ([0,1,2] : List (Fin 4)).Nodup))
  · simpa only [one_mul] using reducedAxes (M := M) 1 (Ideal.ne_top_iff_one M |>.mp hm.ne_top)
  rw [bot_sup_eq]
  exact independentJet n k

theorem branchFrame (K : Type) [Field K] (n k : ℕ) :
    StrictChart (⊥ : Ideal (Small K 4)) 4 (ram K * (1 + polar K n k)) :=
  appendAxis (coordinateFrame K n k)

theorem coordinateConsumer (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (n : ℕ) (S : List (List (RingP K))) (hs : Schedule 3 (repeatP K n) S) :
    let H := before q n S
    ∃ (F : Type) (_ : Field F) (t : RingP K →+* F),
      RingHom.ker t = ideal α [torusEq q] ∧ SS t ≠ 0 ∧
      RingHom.ker (bareEval t) = Ideal.span {node K} ∧
      ∃ i, (∃ ρ, Contract α q (tensorRows q H (block q (repeatP K n).prod))
        (i*2) t ρ (bareCoords t)) ∧
      ∀ k < 2, Chart α q n H i t k ∧ RingHom.ker (joinedEval t k) = strictEqs K k ∧
        FrameAt (⊥ : Ideal (Small K 4)) 4 (ram K) (polar K n k) ∧
        StrictChart (⊥ : Ideal (Small K 4)) 4 (ram K * (1 + polar K n k)) ∧
        ∀ (M : Ideal (Small K 4)) [M.IsMaximal], denOpen K ∉ M →
          SupportAt ⊥ M (denOpen K * ram K) (localAxes M) ∧
          (1 + polar K n k ∈ M → R31Image68.jet M (polar K n k) ∉ R31Image68.rowsAt M {x | x ∈ localAxes M}) := by
  intro H
  obtain ⟨_,_,_,F,field,t,hk,su,_,i,u,v⟩ := orderedRepair hc hd n S hs
  exact ⟨F,field,t,hk,su,kernelAtNode hc hd hk,i,u,fun k h =>
    ⟨v k h,saturatedChildren hc hd hk k,coordinateFrame K n k,branchFrame K n k,
      fun _ _ live => ⟨reducedAxes _ live, independentJet n k⟩⟩⟩

section Incidence
abbrev FlatSet (K : Type) := Set (K × (ℕ → K))

theorem markedFlat {n : ℕ} {L A : List (RingP K)} (h : marked n L A) :
    locus n A ∈ flats n L := by
  obtain ⟨_,sub,non,p,hp,_,r,hr,diff⟩ := h
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A,List.mem_toFinset.mpr sub,rfl⟩,non,?_⟩
  intro full
  have eq (s) (hs : s ∈ A) : locus n [s] = locus n [] := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,by simp⟩
    intro hz
    have t : z ∈ locus n A := full.symm ▸ hz
    exact ⟨t.1,fun w hw => (List.mem_singleton.mp hw).symm ▸ t.2 s hs⟩
  exact diff ((eq p hp).trans (eq r hr).symm)

theorem chainChoice {n : ℕ} {T : Finset (FlatSet K)}
    (chain : ∀ X ∈ T, ∀ Y ∈ T, X ⊆ Y ∨ Y ⊆ X)
    (A : List (RingP K)) (ne : A ≠ []) :
    ∃ p ∈ A, ∀ l ∈ A, ∀ X ∈ T, X ⊆ locus n [p] → X ⊆ locus n [l] := by
  induction A with
  | nil => contradiction
  | cons p A ih =>
    by_cases empty : A = []
    · subst A
      exact ⟨p,List.mem_cons_self,fun l hl _ _ h => (List.mem_singleton.mp hl).symm ▸ h⟩
    obtain ⟨r,hr,least⟩ := ih empty
    by_cases small : ∀ X ∈ T, X ⊆ locus n [p] → X ⊆ locus n [r]
    · refine ⟨p,List.mem_cons_self,?_⟩
      intro l hl X hx s
      rcases List.mem_cons.mp hl with rfl|h
      · exact s
      exact least l h X hx (small X hx s)
    push Not at small
    obtain ⟨Y,hy,a,b⟩ := small
    refine ⟨r,List.mem_cons_of_mem _ hr,?_⟩
    intro l hl X hx s
    rcases List.mem_cons.mp hl with rfl|h
    · exact ((chain X hx Y hy).resolve_right (fun sub => b (sub.trans s))).trans a
    exact least l h X hx s

variable {R : Type} [CommRing R]
def traceMon (n : ℕ) (T : Finset (FlatSet K)) (z : FlatSet K → R) (p : RingP K) :=
  ∏ Z ∈ T, if Z ⊆ locus n [p] then z Z else 1

/-- On a chain, each scheduled packet has a least monomial. The same
    choice works for every ring, including all later pullbacks. -/
theorem packetPrincipal {n : ℕ} {T : Finset (FlatSet K)}
    (chain : ∀ X ∈ T, ∀ Y ∈ T, X ⊆ Y ∨ Y ⊆ X)
    {L : List (RingP K)} {S : List (List (RingP K))} (sched : Schedule n L S)
    {A : List (RingP K)} (h : A ∈ S) :
    locus n A ∈ flats n L ∧ ∃ p ∈ A,
      ∀ {D : Type} [CommRing D] (z : FlatSet K → D) (e : D),
        Ideal.span (insert (e * ∏ Z ∈ T, z Z) {x | ∃ l ∈ A, traceMon n T z l = x}) =
          Ideal.span {traceMon n T z p} := by
  have mark := sched.1 A h
  obtain ⟨u,hu,_⟩ := mark.2.2.2
  obtain ⟨p,hp,sub⟩ := chainChoice (n := n) chain A (List.ne_nil_of_mem hu)
  refine ⟨markedFlat mark,p,hp,?_⟩
  intro D _ z e
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    apply Ideal.mem_span_singleton.mpr
    rcases hx with rfl|⟨l,hl,rfl⟩
    · apply dvd_mul_of_dvd_right
      apply Finset.prod_dvd_prod_of_dvd
      intro Z _
      split <;> simp
    apply Finset.prod_dvd_prod_of_dvd
    intro Z hz
    by_cases a : Z ⊆ locus n [p]
    · rw [ite_eq_left a,ite_eq_left (sub l hl Z hz a)]
    rw [ite_eq_right a]; exact one_dvd _
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  exact Ideal.subset_span (.inr ⟨p,hp,rfl⟩)

/-- Pullback preserves any principal ideal already obtained, including
    those with a different tuple of original generators. -/
theorem carryPrincipal {U : Set R} {g : R} (h : Ideal.span U = Ideal.span {g})
    {D : Type} [CommRing D] (φ : R →+* D) :
    Ideal.span (φ '' U) = Ideal.span {φ g} := by
  rw [← Ideal.map_span,h,Ideal.map_span,Set.image_singleton]

theorem carryPower {L : List (RingP K)} (S : List (List (RingP K)))
    {B : List (Rows K q)} (p : PowerList q B) :
    let W := grow q (startRows q L) (S.map (packet q))
    PowerRow q (grow q W (plan q L B)) := by
  intro W
  apply growPower _ (planPower p)
  apply growPower (powerPacket q _)
  intro G hG
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp hG
  exact powerPacket _ _
end Incidence

end R31Refine70
end
