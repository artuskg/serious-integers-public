import R31Incidence71Freeze

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Incidence71
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
open R31Seven70
variable {K F A k : Type} [Field K] [Field F] [CommRing A] [Field k]
  {q : Request} {α : K} {n l : ℕ}

open scoped ENat TensorProduct
variable {J I : Ideal (Small K n)}

section Image
/-- This bound is stable under finite unions without choosing compatible ranks. -/
def Low (J : Ideal (Small K n)) : Prop :=
  ∀ P : Ideal (Small K n), ∀ hp : P.IsPrime, J ≤ P →
    (∃ i, X i ∉ P) ∧ Order.coheight (⟨P,hp⟩ : PrimeSpectrum (Small K n)) ≤ ((5:ℕ) : ℕ∞)

theorem Low.rank (h : Low J) : Five J := by
  classical
  let rank := fun P : Ideal (Small K n) => if hp : P.IsPrime then
    5 - (Order.coheight (⟨P,hp⟩ : PrimeSpectrum (Small K n))).toNat else 0
  refine ⟨rank,fun P hp le => ⟨(h P hp le).1,by simp [rank,hp]⟩,?_⟩
  intro P Q hp hq le lt
  let x : PrimeSpectrum (Small K n) := ⟨P,hp⟩
  let y : PrimeSpectrum (Small K n) := ⟨Q,hq⟩
  have xx := (h P hp le).2
  have yy := (h Q hq (le.trans lt.le)).2
  have strict := Order.coheight_add_one_le ((PrimeSpectrum.asIdeal_lt_asIdeal x y).mp lt)
  have a := ENat.toNat_le_toNat strict (ne_of_lt (xx.trans_lt (ENat.natCast_lt_top 5)))
  rw [ENat.toNat_add (ne_of_lt (yy.trans_lt (ENat.natCast_lt_top 5))) (by simp)] at a
  have b := ENat.toNat_le_toNat xx (ENat.natCast_lt_top 5).ne
  simp only [rank,dite_eq_left hp,dite_eq_left hq]
  simp only [x,ENat.toNat_one,ENat.toNat_natCast] at a b
  omega

theorem Low.inf (a : Low I) (b : Low J) : Low (I ⊓ J) := by
  intro P hp sub
  by_cases h : I ≤ P
  · exact a _ hp h
  apply b _ hp
  intro x hx
  by_contra out
  apply h
  intro y hy
  exact (hp.mem_or_mem (sub (show x*y ∈ I ⊓ J from
    ⟨I.mul_mem_left _ hy,J.mul_mem_right _ hx⟩))).resolve_left out

theorem underHits (sub : I ≤ J) {c : K →+* k} {v : Fin n → k} (h : Hits J c v) :
    Hits I c v := by
  obtain ⟨P,hp,s,t⟩ := h
  exact ⟨P,hp,sub.trans s,t⟩

theorem gather {ι : Type*} (L : List ι) (f : ι → Ideal (Small K n) → Prop)
    (all : ∀ a ∈ L, ∃ I, Low I ∧ f a I) :
    ∃ J, Low J ∧ ∀ a ∈ L, ∃ I, J ≤ I ∧ f a I := by
  induction L with
  | nil =>
    exact ⟨⊤,fun _ hp le => (hp.ne_top (top_unique le)).elim,by simp⟩
  | cons a L ih =>
    obtain ⟨I,hi,fi⟩ := all a List.mem_cons_self
    obtain ⟨J,hj,fj⟩ := ih (fun b h => all b (List.mem_cons_of_mem _ h))
    refine ⟨I ⊓ J,hi.inf hj,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact ⟨I,inf_le_left,fi⟩
    obtain ⟨T,le,t⟩ := fj b h
    exact ⟨T,inf_le_right.trans le,t⟩

theorem trFinite (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] : Algebra.trdeg K A < Cardinal.aleph0 := by
  obtain ⟨d,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg K A
  let R := Small K d
  let : Algebra R A := g.toRingHom.toAlgebra
  let : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun k => (g.commutes k).symm)
  have : Algebra.IsIntegral R A := ⟨hg⟩
  have : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  rw [R31Dim62.trdeg_tower K R A hi,R31Dim62.trdeg_poly]
  exact Cardinal.natCast_lt_aleph0

/-- A prime of the image closure need not lift. A prime with contraction
contained in it suffices, even for a reducible source. -/
theorem imageBound [Algebra K A] [Algebra.FiniteType K A] (f : Small K n →ₐ[K] A)
    (dim : ringKrullDim A ≤ ↑(5 : ℕ)) (P : Ideal (Small K n)) (hp : P.IsPrime)
    (le : RingHom.ker f ≤ P) :
    Order.coheight (⟨P,hp⟩ : PrimeSpectrum (Small K n)) ≤ ((5:ℕ) : ℕ∞) := by
  obtain ⟨Q,hq,_,dis⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A)
    (P.primeCompl.map f.toRingHom) (Ideal.disjoint_map_primeCompl_iff_comap_le.mpr le)
  let g := (Ideal.Quotient.mkₐ K Q).comp f
  have sub : RingHom.ker g ≤ P := by
    intro a h
    apply Ideal.disjoint_map_primeCompl_iff_comap_le.mp dis
    change f a ∈ Q
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show g a = 0 from RingHom.mem_ker.mp h)
  let t := g.range.val.comp (Ideal.quotientKerEquivRange g).toAlgHom
  have ht : Function.Injective t := fun x y h =>
    (Ideal.quotientKerEquivRange g).injective (Subtype.ext h)
  have td := (trdeg_le_of_surjective (Ideal.Quotient.factorₐ K sub)
    (Ideal.Quotient.factor_surjective sub)).trans (trdeg_le_of_injective t ht)
  have num := Cardinal.toNat_le_toNat td (trFinite K (A ⧸ Q))
  let x : PrimeSpectrum (Small K n) := ⟨P,hp⟩
  have eq : Set.Ici x = PrimeSpectrum.zeroLocus (P : Set (Small K n)) := by
    ext y
    rw [PrimeSpectrum.mem_zeroLocus,Set.mem_Ici,← PrimeSpectrum.asIdeal_le_asIdeal]
    rfl
  apply WithBot.coe_le_coe.mp
  rw [Order.coheight_eq_krullDim_Ici,eq,← ringKrullDim_quotient,R31Dim62.affine_formula K]
  have d := (ringKrullDim_le_of_surjective (Ideal.Quotient.mk Q)
    Ideal.Quotient.mk_surjective).trans dim
  rw [R31Dim62.affine_formula K] at d
  exact le_trans (WithBot.coe_le_coe.mpr (by exact_mod_cast num :
    ((Algebra.trdeg K (Small K n ⧸ P)).toNat : ℕ∞) ≤
    ((Algebra.trdeg K (A ⧸ Q)).toNat : ℕ∞))) d

def Represents [Algebra K A] (W : Fin n → A) (J : Ideal (Small K n)) : Prop :=
  ∀ (k : Type) [Field k] (p : A →+* k) (a : k) (v : Fin n → k), v ≠ 0 →
    (∀ i, v i = a * p (W i)) → Hits J (p.comp (algebraMap K A)) v

theorem slice [Algebra K A] [Algebra.FiniteType K A] (W : Fin n → A)
    (dim : ringKrullDim A ≤ ↑(5 : ℕ)) (i : Fin n) :
    ∃ J : Ideal (Small K n), Low J ∧
      ∀ (k : Type) [Field k] (p : A →+* k) (a : k) (v : Fin n → k), v i ≠ 0 →
        (∀ j, v j = a * p (W j)) → Hits J (p.comp (algebraMap K A)) v := by
  let B := Localization.Away (W i)
  let j := algebraMap A B
  let z : B := IsLocalization.Away.invSelf (W i)
  have inv : j (W i) * z = 1 := IsLocalization.Away.mul_invSelf _
  let f : Small K n →ₐ[K] B := aeval (fun l => j (W l) * z)
  have eq (l) : f (X l) = j (W l) * z := aeval_X _ _
  have lim : ringKrullDim B ≤ ringKrullDim A := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap j)
    intro P Q h
    exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      ((IsLocalization.orderEmbedding (Submonoid.powers (W i)) B).strictMono
        ((PrimeSpectrum.asIdeal_lt_asIdeal P Q).mpr h))
  have : Algebra.FiniteType K B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A B)
  refine ⟨RingHom.ker f,?_,?_⟩
  · intro P hp le
    refine ⟨⟨i,?_⟩,imageBound f (lim.trans dim) P hp le⟩
    intro xin
    have h : X i - 1 ∈ P := le (RingHom.mem_ker.mpr (by rw [map_sub,eq,inv,map_one,sub_self]))
    exact P.ne_top_iff_one.mp hp.ne_top (by simpa using P.sub_mem xin h)
  intro k fld p a v hv scale
  have nz : a * p (W i) ≠ 0 := (scale i) ▸ hv
  have unit := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul nz)
  let r : B →+* k := IsLocalization.Away.lift (W i) (g := p) unit
  have rj (x) : r (j x) = p x := IsLocalization.Away.lift_eq _ unit x
  let g := r.comp f.toRingHom
  refine ⟨RingHom.ker g,RingHom.ker_isPrime _,fun x hx => RingHom.mem_ker.mpr
    (show r (f x) = 0 by rw [RingHom.mem_ker.mp hx,map_zero]),?_⟩
  intro u hu
  have scal (x) : g (C x) = p (algebraMap K A x) := by
    change r (f (algebraMap K (Small K n) x)) = _
    rw [f.commutes,IsScalarTower.algebraMap_apply K A B]
    exact rj _
  have xeq (l) : g (X l) = p (W l) * r z := by
    change r (f (X l)) = _
    rw [eq,map_mul,rj]
  rw [RingHom.mem_ker,R31Seven70.form,lin,map_sum]
  apply mul_left_cancel₀ (left_ne_zero_of_mul nz)
  rw [mul_zero,← zero_mul (r z),← hu,lin,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul,scal,xeq,scale,RingHom.comp_apply]
  ring

theorem parametric [Algebra K A] [Algebra.FiniteType K A] (W : Fin n → A)
    (dim : ringKrullDim A ≤ ↑(5 : ℕ)) :
    ∃ J : Ideal (Small K n), Low J ∧ Represents W J := by
  let pred := fun (i : Fin n) (J : Ideal (Small K n)) =>
    ∀ (k : Type) [Field k] (p : A →+* k) (a : k) (v : Fin n → k), v i ≠ 0 →
      (∀ j, v j = a * p (W j)) → Hits J (p.comp (algebraMap K A)) v
  obtain ⟨J,low,all⟩ := gather (List.finRange n) pred (fun i _ => slice W dim i)
  refine ⟨J,low,?_⟩
  intro k fld p a v ne eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨I,le,h⟩ := all i (by simp)
  exact underHits le (h k p a v hi eq)

end Image

section Products
/-- Two independent Noether normalizations suffice. No integrality or
geometric irreducibility assumption is imposed on their tensor product. -/
theorem polyTensor (K : Type) [Field K] (m l : ℕ) :
    ringKrullDim (Small K m ⊗[K] Small K l) ≤ ↑(m+l : ℕ) := by
  let L : Small K m →ₐ[K] Small K m ⊗[K] Small K l := Algebra.TensorProduct.includeLeft
  let R : Small K l →ₐ[K] Small K m ⊗[K] Small K l := Algebra.TensorProduct.includeRight
  let e : MvPolynomial (Fin m ⊕ Fin l) K →ₐ[K] _ :=
    aeval (Sum.elim (fun i => L (X i)) (fun i => R (X i)))
  have left : e.comp (rename Sum.inl) = L := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [e]
  have right : e.comp (rename Sum.inr) = R := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [e]
  have onto : Function.Surjective e := by
    intro a
    induction a using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y,map_add e _ _⟩
    | tmul x y =>
      refine ⟨rename Sum.inl x * rename Sum.inr y,?_⟩
      rw [map_mul,← AlgHom.comp_apply,← AlgHom.comp_apply,left,right]
      simp [L,R,Algebra.TensorProduct.tmul_mul_tmul]
  refine (ringKrullDim_le_of_surjective e.toRingHom onto).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K),zero_add,Nat.card_eq_fintype_card,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

theorem finiteBase (e : Frame K n) :
    ∃ m ≤ 2, ∃ g : Small K m →ₐ[K] e.R, g.Finite := by
  obtain ⟨m,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg K e.R
  let R := Small K m
  let : Algebra R e.R := g.toRingHom.toAlgebra
  let : IsScalarTower K R e.R := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  have integral : Algebra.IsIntegral R e.R := ⟨hg⟩
  have b := e.dim
  rw [R31Dim62.integral_dimension (R := R) hi,R31Dim62.poly_dimension] at b
  refine ⟨m,by exact_mod_cast b,g,?_⟩
  exact (show Module.Finite R e.R from Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨integral,Algebra.FiniteType.of_restrictScalars_finiteType K R e.R⟩)

theorem pairDim (a b : Frame K n) :
    ringKrullDim (a.R ⊗[K] b.R) ≤ ↑(4 : ℕ) := by
  obtain ⟨m,hm,f,hf⟩ := finiteBase a
  obtain ⟨l,hl,g,hg⟩ := finiteBase b
  let S := Small K m ⊗[K] Small K l
  let T := a.R ⊗[K] b.R
  let : Algebra S T := (Algebra.TensorProduct.map f g).toRingHom.toAlgebra
  have : Module.Finite S T := RingHom.Finite.tensorProductMap hf hg
  have dim : ringKrullDim T ≤ ringKrullDim S := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap S T))
    intro P Q lt
    exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      (Ideal.IsIntegral.under_lt_under (R := S) ((PrimeSpectrum.asIdeal_lt_asIdeal P Q).mpr lt))
  exact (dim.trans (polyTensor K m l)).trans (by exact_mod_cast (show m+l ≤ 4 by omega))
end Products

section Directions
variable {m : ℕ}
/-- Normalize a nonzero coefficient first. The m remaining free coefficients
are independent of the coordinate chosen later to normalize the image. -/
def Spans [Algebra K A] (B : Fin (m+1) → Fin n → A) (J : Ideal (Small K n)) : Prop :=
  ∀ (k : Type) [Field k] (p : A →+* k) (w : Fin (m+1) → k) (v : Fin n → k),
    v ≠ 0 → (∀ i, v i = ∑ j, w j * p (B j i)) → Hits J (p.comp (algebraMap K A)) v

theorem spanCone [Algebra K A] [Algebra.FiniteType K A] (B : Fin (m+1) → Fin n → A)
    (dim : ringKrullDim A + ↑m ≤ ↑(5 : ℕ)) :
    ∃ J : Ideal (Small K n), Low J ∧ Spans B J := by
  let S := MvPolynomial (Fin m) A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : Algebra.FiniteType K S := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A S)
  have d : ringKrullDim S ≤ ↑(5 : ℕ) := by
    unfold S
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact dim
  let W := fun (j : Fin (m+1)) (i : Fin n) =>
    (C (B j i) + ∑ a : Fin m, X a * C (B (j.succAbove a) i) : S)
  obtain ⟨J,low,all⟩ := gather (List.finRange (m+1))
    (fun j I => Represents (K := K) (W j) I) (fun j _ => parametric (W j) d)
  refine ⟨J,low,?_⟩
  intro k fld p w v ne eq
  have ex : ∃ j, w j ≠ 0 := by
    by_contra! h
    apply ne
    ext i
    simp [eq,h]
  obtain ⟨j,nz⟩ := ex
  obtain ⟨I,sub,h⟩ := all j (by simp)
  let r := eval₂Hom p (fun a => w (j.succAbove a) / w j)
  have scal : p.comp (algebraMap K A) = r.comp (algebraMap K S) := by
    ext x
    rw [RingHom.comp_apply,RingHom.comp_apply,IsScalarTower.algebraMap_apply K A S]
    exact (eval₂Hom_C _ _ _).symm
  rw [scal]
  apply underHits sub
  apply h k r (w j) v ne
  intro i
  rw [eq,Fin.sum_univ_succAbove _ j]
  have rc (x : A) : r (C x) = p x := eval₂Hom_C _ _ _
  have rx (x : Fin m) : r (X x) = w (j.succAbove x) / w j := eval₂Hom_X' _ _ _
  simp only [W,map_add,map_sum,map_mul,rc,rx,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,mul_div_cancel₀ _ nz]

def jetCols (a : Frame K n) : Fin 4 → Fin n → a.R := Fin.cons a.x a.d
def lineCols (a b : Frame K n) : Fin 2 → Fin n → a.R ⊗[K] b.R :=
  ![fun i => a.x i ⊗ₜ[K] (1:b.R), fun i => (1:a.R) ⊗ₜ[K] b.x i]

theorem tangentCone (a : Frame K n) :
    ∃ J : Ideal (Small K n), Low J ∧ Spans (jetCols a) J := by
  apply spanCone
  exact (add_le_add_left a.dim _).trans (by norm_num)

theorem secantCone (a b : Frame K n) :
    ∃ J : Ideal (Small K n), Low J ∧ Spans (lineCols a b) J := by
  have : Algebra.FiniteType K (a.R ⊗[K] b.R) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K a.R)
    (inferInstance : Algebra.FiniteType a.R (a.R ⊗[K] b.R))
  apply spanCone
  exact (add_le_add_left (pairDim a b) _).trans (by norm_num)

theorem family : Family := by
  intro K fld n D
  obtain ⟨I,li,jets⟩ := gather D (fun a J => Spans (K := K) (jetCols a) J)
    (fun a _ => tangentCone a)
  obtain ⟨L,ll,lines⟩ := gather (D.product D)
    (fun ab J => Spans (K := K) (lineCols ab.1 ab.2) J) (fun ab _ => secantCone ab.1 ab.2)
  refine ⟨I ⊓ L,(li.inf ll).rank,?_⟩
  intro k field c v ne h
  have hit (jet : Jet D c v) : Hits (I ⊓ L) c v := by
    obtain ⟨a,ha,p,co,b,w,e⟩ := jet
    obtain ⟨J,sub,span⟩ := jets a ha
    have eq : c = p.comp (algebraMap K a.R) := RingHom.ext (fun x => (co x).symm)
    rw [eq]
    apply underHits (inf_le_left.trans sub)
    apply span k p (Fin.cons b w) v ne
    intro i
    rw [Fin.sum_univ_succ,e]
    simp [jetCols]
  rcases h with ray|⟨u,w,⟨a,ha,p,cp,x,hx⟩,⟨b,hb,r,cr,y,hy⟩,eq⟩|jet
  · obtain ⟨a,ha,p,co,b,e⟩ := ray
    exact hit ⟨a,ha,p,co,b,0,by simp [e]⟩
  · obtain ⟨J,sub,span⟩ := lines (a,b) (List.mem_product.mpr ⟨ha,hb⟩)
    let : Algebra K k := c.toAlgebra
    let f : a.R →ₐ[K] k := ⟨p,cp⟩
    let g : b.R →ₐ[K] k := ⟨r,cr⟩
    let t : a.R ⊗[K] b.R →ₐ[K] k := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
    have sc : c = t.toRingHom.comp (algebraMap K (a.R ⊗[K] b.R)) :=
      RingHom.ext (fun z => (t.commutes z).symm)
    rw [sc]
    apply underHits (inf_le_right.trans sub)
    apply span k t.toRingHom ![x,-y] v ne
    intro i
    simp [eq,hx,hy,Fin.sum_univ_succ,lineCols,t,Algebra.TensorProduct.lift_tmul,
      f,g,sub_eq_add_neg]
  exact hit jet
end Directions

section Local
variable [Algebra K A] {D : List (Frame K n)} {i₀ : Fin n} {Z : Fin n → A}
  {C' : ℕ → A} {T : List A} {s t : A →+* k}

theorem LocalRatio.agree {x : A} (h : LocalRatio s (s.eqLocus t) x) : s x = t x := by
  obtain ⟨b,hb,nz,eq⟩ := h
  change s b = t b at hb
  change s (x*b) = t (x*b) at eq
  rw [map_mul,map_mul,← hb] at eq
  exact mul_right_cancel₀ nz eq

theorem separate (loc : LocalData D i₀ Z C' l T) (cov : Covered D J) :
    Secants J Z l C' := by
  intro k fld s t ne co cols
  let B := s.eqLocus t
  have base : ∀ a : K, algebraMap K A a ∈ B := co
  have fixed : ∀ j < l, C' j ∈ B := cols
  obtain ⟨bs,reg,atS⟩ := loc.2 k s
  obtain ⟨bt,_,atT⟩ := loc.2 k t
  obtain ⟨torus,extra⟩ := reg B base fixed
  have nz : (fun i => s (Z i) - t (Z i)) ≠ 0 := by
    intro eq
    have all (i) : Z i ∈ B := sub_eq_zero.mp (congrFun eq i)
    have endpt := loc.1 B base fixed all (fun x hx => (extra all x hx).agree)
    exact ne (RingHom.ext endpt)
  have zs : s (Z i₀) = 0 := by
    by_contra h
    exact nz (funext fun i => sub_eq_zero.mpr (torus h i).agree)
  have zt : t (Z i₀) = 0 := by
    obtain ⟨j,hj,z⟩ := bs.mp zs
    exact bt.mpr ⟨j,hj,(cols j hj).symm.trans z⟩
  have sc : t.comp (algebraMap K A) = s.comp (algebraMap K A) :=
    RingHom.ext (fun a => (co a).symm)
  have right := (atT zt).1
  rw [sc] at right
  exact cov _ _ _ nz (Or.inr (Or.inl ⟨_,_,(atS zs).1,right,rfl⟩))

theorem differentiate (loc : LocalData D i₀ Z C' l T) (cov : Covered D J) :
    Tangents J Z l C' := by
  intro k fld s δ ne add mul co cols
  have zero : δ 0 = 0 := by simpa using co 0
  let B : Subring A := {
    carrier := {x | δ x = 0}
    one_mem' := by simpa using co 1
    zero_mem' := zero
    add_mem' := fun {x y} hx hy => (add x y).trans (by rw [show δ x = 0 from hx,
      show δ y = 0 from hy,add_zero])
    mul_mem' := fun {x y} hx hy => (mul x y).trans (by rw [show δ x = 0 from hx,
      show δ y = 0 from hy,mul_zero,mul_zero,add_zero])
    neg_mem' := by
      intro x hx
      have e := add x (-x)
      rw [add_neg_cancel,zero,show δ x = 0 from hx,zero_add] at e
      exact e.symm }
  have kill {x : A} (h : LocalRatio s B x) : δ x = 0 := by
    obtain ⟨b,hb,nb,eq⟩ := h
    change δ (x*b) = 0 at eq
    rw [mul,show δ b = 0 from hb,mul_zero,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left nb
  have base : ∀ a : K, algebraMap K A a ∈ B := co
  have fixed : ∀ j < l, C' j ∈ B := cols
  obtain ⟨_,reg,edge⟩ := loc.2 k s
  obtain ⟨torus,extra⟩ := reg B base fixed
  have nz : (fun i => δ (Z i)) ≠ 0 := by
    intro eq
    have all (i) : Z i ∈ B := congrFun eq i
    obtain ⟨x,hx⟩ := ne
    exact hx (loc.1 B base fixed all (fun x h => kill (extra all x h)) x)
  have zs : s (Z i₀) = 0 := by
    by_contra h
    exact nz (funext fun i => kill (torus h i))
  exact cov _ _ _ nz (Or.inr (Or.inr ((edge zs).2 δ add mul co)))

theorem finiteGenerators (loc : LocalData D i₀ Z C' l T) : Algebra.FiniteType K A := by
  classical
  let L := (List.finRange n).map Z ++ (List.range l).map C' ++ T
  let S := Algebra.adjoin K (↑L.toFinset : Set A)
  have mem (x) (h : x ∈ L) : x ∈ S := Algebra.subset_adjoin (List.mem_toFinset.mpr h)
  have all := loc.1 S.toSubring (fun a => S.algebraMap_mem a)
    (fun j hj => mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))))
    (fun i => mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i,by simp,rfl⟩))))
    (fun x hx => mem x (List.mem_append_right _ hx))
  exact ⟨⟨L.toFinset,top_unique (fun x _ => all x)⟩⟩
end Local

section AtInfinity
variable {D : List (Frame K n)} {i₀ : Fin n} {U : List (Fin n → K)}
  {c : K →+* F} {W : Fin n → F} {d : ℕ → F} {H : List F}

theorem linearMapValue {c : K →+* A} {r : A →+* F} {s : K →+* F}
    {Z : Fin n → A} {Y : Fin n → F} {b : F}
    (sc : ∀ a, r (c a) = s a) (ratio : ∀ i, r (Z i) * b = Y i) (u : Fin n → K) :
    r (lin c Z u) * b = lin s Y u := by
  simp only [lin,map_sum,map_mul,Finset.sum_mul,mul_assoc,sc,ratio]

theorem linearImage {c : K →+* A} (r : A →+* F) (Z : Fin n → A) (u : Fin n → K) :
    r (lin c Z u) = lin (r.comp c) (fun i => r (Z i)) u := by
  simp only [lin,map_sum,map_mul,RingHom.comp_apply]

/-- The source opens in which a particular coordinate has been divided out.
The base and prescribed ratios are unchanged. -/
def Reframe (D : List (Frame K n)) (i₀ : Fin n) (c : K →+* F) (W : Fin n → F)
    (l : ℕ) (d : ℕ → F) (H : List F) : Prop :=
  ∀ i, W i ≠ 0 →
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (Z : Fin n → A) (C' : ℕ → A) (T : List A) (ι : A →+* F),
      (∀ a, ι (algebraMap K A a) = c a) ∧ (∀ j, ι (Z j) * W i = W j) ∧
      (∀ j < l, ι (C' j) = d j) ∧ T.map ι = H ∧ LocalData D i₀ Z C' l T

theorem residueZero (V : ValuationSubring F) {u : F} (out : u ∉ V) (x : V)
    (h : V.subtype x * u ∈ V) : IsLocalRing.residue V x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal]
  intro hx
  obtain ⟨y,eq⟩ := hx.exists_right_inv
  apply out
  have one : V.subtype x * V.subtype y = 1 := by rw [← map_mul,eq,map_one]
  have e : V.subtype x * u * V.subtype y = u := by rw [mul_right_comm,one,one_mul]
  rw [← e]
  exact V.toSubring.mul_mem h y.property

/-- An escaping coordinate of maximal valuation gives a special-fibre
boundary point with one coordinate equal to one. Every bounded projected
form vanishes at that point. -/
theorem noPoles (model : Reframe D i₀ c W l d H) (cov : Covered D J)
    (av : Avoid J U) (V : ValuationSubring F) (base : ∀ a, c a ∈ V)
    (cols : ∀ j < l, d j ∈ V) (extra : ∀ x ∈ H, x ∈ V) (first : W i₀ ∈ V)
    (forms : ∀ u ∈ U, lin c W u ∈ V) : ∀ i, W i ∈ V := by
  intro a
  by_contra escape
  obtain ⟨i,_,largest⟩ := Finset.univ.exists_max_image (fun i => V.valuation (W i))
    ⟨a,Finset.mem_univ _⟩
  have out : W i ∉ V := fun h => escape ((V.valuation_le_one_iff _).mp
    ((largest a (Finset.mem_univ a)).trans ((V.valuation_le_one_iff _).mpr h)))
  have nz : W i ≠ 0 := fun h => out (h.symm ▸ V.zero_mem)
  obtain ⟨A,ring,alg,Z,C',T,ι,sc,ratio,ed,et,loc⟩ := model i nz
  have bound (j) : ι (Z j) ∈ V := by
    have pos : 0 < V.valuation (W i) :=
      zero_lt_one.trans (lt_of_not_ge (fun h => out ((V.valuation_le_one_iff _).mp h)))
    rw [← V.valuation_le_one_iff,(eq_div_iff nz).mpr (ratio j),map_div₀,
      div_le_iff₀ pos,one_mul]
    exact largest j (Finset.mem_univ j)
  have inside : ∀ x, ι x ∈ V := loc.1 (V.toSubring.comap ι)
    (fun x => show ι (algebraMap K A x) ∈ V by rw [sc];exact base x)
    (fun j hj => show ι (C' j) ∈ V by rw [ed j hj];exact cols j hj)
    bound (fun x hx => extra (ι x) (et ▸ List.mem_map.mpr ⟨x,hx,rfl⟩))
  let r : A →+* V := ι.codRestrict V.toSubring inside
  let s := (IsLocalRing.residue V).comp r
  have vanish (x) (h : ι x * W i ∈ V) : s x = 0 := residueZero V out (r x) h
  have p := (loc.2 _ s).2.2 (vanish (Z i₀) (by rw [ratio];exact first))
  have unit : r (Z i) = 1 := Subtype.ext (show ι (Z i) = 1 from
    mul_right_cancel₀ nz ((ratio i).trans (one_mul _).symm))
  have ne : (fun j => s (Z j)) ≠ 0 := by
    intro e
    have w : s (Z i) = 0 := congrFun e i
    simp [s,unit] at w
  obtain ⟨u,hu,miss⟩ := detected av (cov _ _ _ ne (Or.inl p.1))
  apply miss
  rw [← linearImage]
  exact vanish _ (by rw [linearMapValue sc ratio]; exact forms u hu)
end AtInfinity

section Integral
variable {S : Type} [CommRing S]

/-- Integrality is tested inside the same generic field. Taking integral
closure first allows arbitrary subrings and arbitrary field extensions. -/
theorem finiteOfBounded (e : S →+* A) (ι : A →+* F) (inj : Function.Injective ι)
    (ft : e.FiniteType) (test : ∀ V : ValuationSubring F,
      (∀ x, ι (e x) ∈ V) → ∀ a, ι a ∈ V) : e.Finite := by
  let : Algebra S A := e.toAlgebra
  let : Algebra A F := ι.toAlgebra
  let : Algebra S F := (ι.comp e).toAlgebra
  let : IsScalarTower S A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply RingHom.Finite.of_isIntegral_of_finiteType _ ft
  intro a
  apply IsIntegral.tower_bot (R := S) (A := A) (B := F) inj
  change IsIntegral S (ι a)
  let R := (integralClosure S F).toSubring
  have : IsIntegrallyClosedIn R F := by
    refine isIntegrallyClosedIn_iff.mpr ⟨fun _ _ h => Subtype.ext h,?_⟩
    intro x hx
    have hx' : IsIntegral (integralClosure S F) x := hx
    have h := isIntegral_trans (R := S) x hx'
    exact ⟨⟨x,(mem_integralClosure_iff _ _).mpr h⟩,rfl⟩
  rw [← mem_integralClosure_iff]
  change ι a ∈ R
  by_contra out
  obtain ⟨V,sub,miss⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn out
  exact miss (test V (fun x => sub ((integralClosure S F).algebraMap_mem x)) a)
end Integral

section Projection
variable [Algebra K A] {D : List (Frame K n)} {i₀ : Fin n}
  {Z : Fin n → A} {C' : ℕ → A} {T : List A} {U : List (Fin n → K)}
  {r : ℕ} {R : ℕ → A}

theorem projected (ι : A →+* F) (inj : Function.Injective ι)
    (loc : LocalData D i₀ Z C' l T) (cov : Covered D J) (av : Avoid J U)
    (model : Reframe D i₀ (ι.comp (algebraMap K A)) (fun i => ι (Z i)) l
      (fun j => ι (C' j)) (T.map ι))
    (baseRow : ∃ i < r, R i = Z i₀)
    (rows : ∀ u ∈ U, ∃ i < r, R i = lin (algebraMap K A) Z u)
    (extra : ∀ x ∈ T, ∃ i < r, R i = x) :
    finiteProjection J U A r l R C' := by
  refine ⟨?_,Z,rows,separate loc cov,differentiate loc cov⟩
  let S := MvPolynomial (Fin r ⊕ Fin l) K
  let e := pairMap K r l R C'
  have ft : Algebra.FiniteType K A := finiteGenerators loc
  let : Algebra S A := e.toRingHom.toAlgebra
  let : IsScalarTower K S A := IsScalarTower.of_algebraMap_eq (fun a => (e.commutes a).symm)
  apply finiteOfBounded e.toRingHom ι inj (Algebra.FiniteType.of_restrictScalars_finiteType K S A)
  intro V h
  have scal (a : K) : ι (algebraMap K A a) ∈ V := by rw [← e.commutes];exact h _
  have row (x : A) (hx : ∃ i < r, R i = x) : ι x ∈ V := by
    obtain ⟨i,hi,rfl⟩ := hx
    have eq : e (X (.inl ⟨i,hi⟩)) = R i := by simp [e,pairMap]
    rw [← eq]
    exact h _
  have cols (j) (hj : j < l) : ι (C' j) ∈ V := by
    have eq : e (X (.inr ⟨j,hj⟩)) = C' j := by simp [e,pairMap]
    rw [← eq]
    exact h _
  have rest (x) (hx : x ∈ T) := row x (extra x hx)
  refine loc.1 (V.toSubring.comap ι) scal cols ?_ rest
  apply noPoles model cov av V scal cols _ (row _ baseRow)
  · intro u hu
    rw [← linearImage]
    exact row _ (rows u hu)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact rest y hy
end Projection

section Assembly
variable {D : List (Frame K n)} {i₀ : Fin n} {Y : Fin n → Laurent α q}
  {H : Rows K q} {t : Laurent α q →+* F} {U : List (Fin n → K)}
  {h : Small K (dimQ q+1)} {j : ℕ} {z : Laurent α q}

def ChoiceRow (α : K) (q : Request) (Y : Fin n → Laurent α q) (i₀ : Fin n)
    (U : List (Fin n → K)) :=
  Y i₀ :: U.map (lin (scalar α q) Y)

def Denom (Y : Fin n → Laurent α q) (i₀ : Fin n) (z : Laurent α q) : Prop :=
  z = Y i₀ ∨ ∃ u, z = lin (scalar α q) Y u

def Opens (H : Rows K q) (D : List (Frame K n)) (i₀ : Fin n)
    (Y : Fin n → Laurent α q) (t : Laurent α q →+* F) (h : Small K (dimQ q+1)) (j : ℕ) : Prop :=
  ∀ z, Denom Y i₀ z → z ≠ 0 →
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
        (Z : Fin n → A) (C' : ℕ → A) (T : Small K (dimQ q+1) → A) (ι : A →+* F),
        Function.Injective ι ∧ (∀ a, ι (algebraMap K A a) = t (scalar α q a)) ∧
        (∀ i, ι (Z i) * t z = t (Y i)) ∧
        (∀ i < dimQ q+1, ι (C' i) * t (column α q j) = t (column α q i)) ∧
        (∀ g ∈ H, ι (T g) * t (Ideal.Quotient.mk (rel α q) h) =
          t (Ideal.Quotient.mk (rel α q) g)) ∧
        LocalData D i₀ Z C' (dimQ q+1) (H.map T) ∧
        R31Histories70.Crosses K (dimQ q) (R31Histories70.support α q (0,0) C')

theorem originalDenom (i₀ i : Fin n) (Y : Fin n → Laurent α q) : Denom Y i₀ (Y i) := by
  exact Or.inr ⟨fun a => if a = i then 1 else 0,by simp [lin,apply_ite (scalar α q),ite_mul]⟩

theorem reframe [Algebra K A] (opens : Opens H D i₀ Y t h j)
    (ι : A →+* F) (sc : ∀ a, ι (algebraMap K A a) = t (scalar α q a))
    (Z : Fin n → A) (C' : ℕ → A) (T : Small K (dimQ q+1) → A)
    (nz : t z ≠ 0) (nh : t (Ideal.Quotient.mk (rel α q) h) ≠ 0)
    (nj : t (column α q j) ≠ 0)
    (ez : ∀ i, ι (Z i) * t z = t (Y i))
    (ec : ∀ i < dimQ q+1, ι (C' i) * t (column α q j) = t (column α q i))
    (et : ∀ g ∈ H, ι (T g) * t (Ideal.Quotient.mk (rel α q) h) =
          t (Ideal.Quotient.mk (rel α q) g)) :
    Reframe D i₀ (ι.comp (algebraMap K A)) (fun i => ι (Z i)) (dimQ q+1)
      (fun j => ι (C' j)) ((H.map T).map ι) := by
  intro i ni
  have hy : Y i ≠ 0 := fun a => mul_ne_zero ni nz ((ez i).trans (by rw [a,map_zero]))
  obtain ⟨B,ring,dom,alg,W,E,L,r,_,sr,ew,ee,el,loc,_⟩ :=
    opens _ (originalDenom i₀ i Y) hy
  refine ⟨B,ring,alg,W,E,H.map L,r,fun a => (sr a).trans (sc a).symm,?_,?_,?_,loc⟩
  · intro b
    apply mul_right_cancel₀ nz
    rw [mul_assoc,ez,ew,ez]
  · intro b hb
    exact mul_right_cancel₀ nj ((ee b hb).trans (ec b hb).symm)
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun g hg => mul_right_cancel₀ nh ((el g hg).trans (et g hg).symm))

theorem chartRows [Algebra K A] (ι : A →+* F) (inj : Function.Injective ι)
    (sc : ∀ a, ι (algebraMap K A a) = t (scalar α q a))
    (Z : Fin n → A) (T : Small K (dimQ q+1) → A)
    (nh : t (Ideal.Quotient.mk (rel α q) h) ≠ 0) (nz : t z ≠ 0)
    (ez : ∀ i, ι (Z i) * t z = t (Y i))
    (et : ∀ g ∈ H, ι (T g) * t (Ideal.Quotient.mk (rel α q) h) =
          t (Ideal.Quotient.mk (rel α q) g)) (hh : h ∈ H)
    (mem : z ∈ ChoiceRow α q Y i₀ U) :
    let B := blocks α q H (ChoiceRow α q Y i₀ U)
    ∃ R : ℕ → A, (∀ i < B.length, ι (R i) * t (Ideal.Quotient.mk (rel α q) h * z) =
        t (B[i]?.getD 0)) ∧
      (∃ i < B.length, R i = Z i₀) ∧
      (∀ u ∈ U, ∃ i < B.length, R i = lin (algebraMap K A) Z u) ∧
      (∀ x ∈ H.map T, ∃ i < B.length, R i = x) := by
  intro B
  let L := ChoiceRow α q Y i₀ U
  let f := Ideal.Quotient.mk (rel α q)
  let w := t (f h * z)
  have nw : w ≠ 0 := by rw [show w = t (f h) * t z from map_mul _ _ _];exact mul_ne_zero nh nz
  have repr (x) (hx : x ∈ L) : ∃ a, ι a * t z = t x := by
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨Z i₀,ez i₀⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨lin (algebraMap K A) Z u,
      (linearMapValue sc ez u).trans (linearImage t Y u).symm⟩
  have atIndex (i : Fin B.length) : ∃ a, ι a * w = t (B.get i) := by
    obtain ⟨g,hg,hl⟩ := List.mem_flatMap.mp (show B.get i ∈ B from List.get_mem _ _)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hl
    obtain ⟨a,ha⟩ := repr x hx
    refine ⟨T g * a,?_⟩
    change f g * x = _ at eq
    rw [← eq,map_mul,map_mul]
    change ι (T g) * ι a * t (f h * z) = _
    rw [map_mul,mul_mul_mul_comm,show ι (T g) * t (f h) = t (f g) from et g hg,ha]
  choose r hr using atIndex
  let R := fun i : ℕ => if hi : i < B.length then r ⟨i,hi⟩ else 0
  have row (i) (hi : i < B.length) : ι (R i) * w = t (B[i]?.getD 0) := by
    simp only [List.getElem?_eq_getElem hi,Option.getD_some,R,dite_eq_left hi]
    exact hr ⟨i,hi⟩
  have occurs (g) (hg : g ∈ H) (x) (hx : x ∈ L) (a) (eq : ι a * w = t (f g * x)) :
      ∃ i < B.length, R i = a := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show f g*x ∈ B from
      List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
    refine ⟨i.val,i.isLt,inj (mul_right_cancel₀ nw ?_)⟩
    rw [row _ i.isLt,eq,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    exact congrArg t hi
  have atH (x) (hx : x ∈ L) (a) (e : ι a * t z = t x) : ∃ i < B.length, R i = a := by
    apply occurs h hh x hx
    change ι a * t (f h*z) = _
    rw [map_mul,map_mul,mul_left_comm,e]
  refine ⟨R,row,atH _ List.mem_cons_self _ (ez i₀),?_,?_⟩
  · intro u hu
    apply atH _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
    exact (linearMapValue sc ez u).trans (linearImage t Y u).symm
  intro a ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  apply occurs g hg z mem
  change ι (T g) * t (f h*z) = _
  rw [map_mul,map_mul,← mul_assoc,show ι (T g) * t (f h) = t (f g) from et g hg]

theorem strictChart [NumberField K] [Algebra K A] [IsDomain A] {σ : K →+* ℂ}
    (hi : InputData σ α q) (C' : ℕ → A)
    (cross : R31Histories70.Crosses K (dimQ q) (R31Histories70.support α q (0,0) C')) :
    Strict K (dimQ q) (aeval C' (readP α (boundary q (0,0)))) := by
  have v : ((0,0) : Pivot).1 < 1 := by decide
  rw [← projectionBoundary hi v (fun _ => 1) C' rfl]
  exact R31Histories70.exactBoundary hi.isolated hi.boundedGraph v rfl cross

/-- One incidence ideal and one original field work for every avoiding
list. Length six is only used downstream when a list has to be selected. -/
theorem uniform [NumberField K] {σ : K →+* ℂ} (hi : InputData σ α q)
    (model : Supply α q H) :
    ∃ (n : ℕ) (J : Ideal (Small K n)) (β : Laurent α q) (Y : Fin n → Laurent α q),
      Five J ∧ IsUnit β ∧ ∀ U : List (Fin n → K), Avoid J U →
        Charts α q (blocks α q H (β :: U.map (lin (scalar α q) Y))) (finiteProjection J U) := by
  obtain ⟨n,D,i₀,Y,unit,F,field,t,it,all⟩ := model
  obtain ⟨J,dim,cov⟩ := family D
  refine ⟨n,J,Y i₀,Y,dim,unit,?_⟩
  intro U av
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
  have full := reframe opens ι sc Z C' T nz nh nj ez ec et
  have proj := projected ι inj loc cov av full base forms extra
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

theorem construction : Construction := by
  intro K fld nf α σ q hi _ H model
  obtain ⟨n,J,β,Y,dim,unit,all⟩ := uniform hi model
  exact ⟨n,J,β,Y,dim,unit,fun U _ => all U⟩

theorem guarded (h : Guarded @Supply) : Exact := by
  intro f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨prescribed,other⟩ := h f a aw st req bad hd ns nb act nz
  exact ⟨fun c e prep => construction o.input hd _ (prescribed c e prep),
    fun miss => construction o.input hd _ (other miss)⟩

theorem target : Target := ⟨family,construction,guarded⟩
end Assembly
end R31Incidence71
end
