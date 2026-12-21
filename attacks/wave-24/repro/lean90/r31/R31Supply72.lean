import R31Supply72Freeze
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Supply72
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 hiding Frame
open R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad)
open R31Centres67 R31Plane68 R31Rows69
open R31Repair67 (Sq)
open R31Image68 (rel Laurent sectionAt Restricts ReducedChart trim)
open R31Model69 (Strict scalar column poly)
open R31Seven70
open R31Incidence71 (Frame LocalData LocalRatio Jet Ray Supply Denom)
variable {K F A k : Type} [Field K] [Field F] [CommRing A] [Field k]
open R31Histories70 (PrimeHere Parameters Crosses)
open R31Model69 (DerivAt)
open scoped Pointwise ENat
variable {B U : Type} [CommRing B] [CommRing U] {d n l : ℕ} {q : Request} {α : K}

section Frames
variable [Algebra K A]
attribute [local instance] Ideal.Quotient.field

/-- The closed point tests generate actual differentials locally, with
one multiplier for all coordinates. No algebraic closure is involved. -/
theorem cotangentCover [Algebra.FiniteType K A] (M : Ideal A) [hm : M.IsMaximal]
    {x : Fin d → A} (hx : Parameters K (Ideal.Quotient.mk M) x) :
    ∃ u ∉ M, ∀ z : A, ∃ a : Fin d → A, ∑ i, a i • KaehlerDifferential.D K A (x i) =
      u • KaehlerDifferential.D K A z := by
  let E := KaehlerDifferential K A
  let D := KaehlerDifferential.D K A
  let N : Submodule A E := Submodule.span A (Set.range (fun i => D (x i)))
  have top : N ⊔ M • (⊤ : Submodule A E) = ⊤ := by
    by_contra miss
    obtain ⟨I,hi,f,kill,y,one⟩ := R31Seven70.simpleTest _ miss
    have eq : M = I := by
      apply hm.eq_of_le hi.isPrime.ne_top
      intro r hr
      have e := kill (r • y) (show r • y ∈ N ⊔ M • (⊤ : Submodule A E) from
        Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top))
      rw [map_smul,one,Algebra.smul_def,mul_one] at e
      exact Ideal.Quotient.eq_zero_iff_mem.mp e
    subst I
    let δ := fun z => f (D z)
    have der : DerivAt (K := K) (Ideal.Quotient.mk M) δ := by
      refine ⟨fun a => by simp [δ,D],fun a b => by simp [δ],?_⟩
      intro a b
      dsimp only [δ]
      rw [D.leibniz,map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]
      rfl
    have vanish (z : A) : f (D z) = 0 :=
      hx.2 δ der (fun i => kill _ (Submodule.mem_sup_left (show D (x i) ∈ N from
        Submodule.subset_span ⟨i,rfl⟩))) z
    have all : (⊤ : Submodule A E) ≤ LinearMap.ker f := by
      rw [← KaehlerDifferential.span_range_derivation K A]
      apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact vanish z
    exact one_ne_zero (one.symm.trans (LinearMap.mem_ker.mp (all (Submodule.mem_top : y ∈ ⊤))))
  obtain ⟨u,hu,sub⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := M) (N := N) (P := ⊤) (Module.Finite.fg_top (R := A) (M := E)) le_rfl top.ge
  refine ⟨u,fun h => M.ne_top_iff_one.mp hm.isPrime.ne_top (by simpa using M.sub_mem h hu),?_⟩
  intro z
  exact (Submodule.mem_span_range_iff_exists_fun A).mp
    (sub (Submodule.smul_mem_pointwise_smul (D z) u ⊤ Submodule.mem_top))

theorem onVectors {x : Fin d → A} {u z : A} {a : Fin d → A}
    (eq : ∑ i, a i • KaehlerDifferential.D K A (x i) = u • KaehlerDifferential.D K A z)
    (s : A →+* k) {δ : A → k} (h : DerivAt (K := K) s δ) :
    ∑ i, s (a i) * δ (x i) = s u * δ z := by
  let : Algebra A k := s.toAlgebra
  let : Algebra K k := (s.comp (algebraMap K A)).toAlgebra
  let : IsScalarTower K A k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let L : A →ₗ[K] k := {
    toFun := δ
    map_add' := h.2.1
    map_smul' := fun c b => by
      rw [Algebra.smul_def,h.2.2,h.1,smul_zero,add_zero]
      rfl }
  let T := Derivation.mk' L (fun a b => h.2.2 a b)
  have e := congrArg T.liftKaehlerDifferential eq
  simp only [map_sum,map_smul,Derivation.liftKaehlerDifferential_comp_D] at e
  exact e

theorem dimensionDrop [IsDomain A] (dim : ringKrullDim A ≤ ↑(d+1 : ℕ))
    (P : Ideal A) [hp : P.IsPrime] (ne : P ≠ ⊥) : ringKrullDim (A ⧸ P) ≤ ↑d := by
  let x : PrimeSpectrum A := ⟨⊥,inferInstance⟩
  let y : PrimeSpectrum A := ⟨P,hp⟩
  have lt : x < y := (PrimeSpectrum.asIdeal_lt_asIdeal x y).mp (bot_lt_iff_ne_bot.mpr ne)
  have lim : Order.coheight x ≤ ((d+1 : ℕ) : ℕ∞) := by
    apply WithBot.coe_le_coe.mp
    rw [Order.coheight_eq_krullDim_Ici]
    exact (Order.krullDim_le_of_strictMono (fun z : Set.Ici x => z.val) (fun _ _ h => h)).trans dim
  have step := (Order.coheight_add_one_le lt).trans lim
  have finite := (le_trans (self_le_add_right _ _ : Order.coheight y ≤ Order.coheight y + 1)
    step).trans_lt (ENat.natCast_lt_top (d+1))
  have num := ENat.toNat_le_toNat step (ENat.natCast_lt_top (d+1)).ne
  rw [ENat.toNat_add finite.ne (by simp),ENat.toNat_one,ENat.toNat_natCast] at num
  have e : Set.Ici y = PrimeSpectrum.zeroLocus (P : Set A) := by
    ext z
    rw [PrimeSpectrum.mem_zeroLocus,Set.mem_Ici,← PrimeSpectrum.asIdeal_le_asIdeal]
    rfl
  rw [ringKrullDim_quotient,← e,← Order.coheight_eq_krullDim_Ici]
  apply WithBot.coe_le_coe.mpr
  rw [← ENat.natCast_toNat finite.ne]
  exact_mod_cast (by omega : (Order.coheight y).toNat ≤ d)

def Boundary (D : List (Frame K n)) (i₀ : Fin n) (Z : Fin n → A) : Prop :=
  Cone D i₀ Z ∧ ∀ (k : Type) [Field k] (s : A →+* k), s (Z i₀) = 0 →
    Ray D (s.comp (algebraMap K A)) (fun i => s (Z i))

theorem Boundary.mono {D E : List (Frame K n)} {i₀ : Fin n} {Z : Fin n → A}
    (h : Boundary D i₀ Z) (sub : D ⊆ E) : Boundary E i₀ Z := by
  constructor
  · intro k fld s z δ hd a b
    obtain ⟨e,he,p⟩ := h.1 k s z δ hd a b
    exact ⟨e,sub he,p⟩
  intro k fld s z
  obtain ⟨e,he,p⟩ := h.2 k s z
  exact ⟨e,sub he,p⟩

/-- One finite family for *all* extensions and for the threefold's ambient
directions. Restrict the coefficients of dZ to each irreducible boundary
component only after forming them on the ambient chart. -/
theorem frames [IsDomain A] [Algebra.FiniteType K A] {supp : Ideal A → Prop}
    (dim : ringKrullDim A ≤ ↑(3:ℕ)) (cr : Crosses K 3 supp)
    (Z : Fin n → A) (i₀ : Fin n) (nz : Z i₀ ≠ 0) :
    ∃ D : List (Frame K n), Boundary D i₀ Z := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let S : Set A := {u | ∃ (x : Fin 3 → A) (a : Fin n → Fin 3 → A), ∀ i,
    ∑ j, a i j • KaehlerDifferential.D K A (x j) = u • KaehlerDifferential.D K A (Z i)}
  have unit : Ideal.span S = ⊤ := by
    by_contra h
    obtain ⟨M,hm,le⟩ := (Ideal.span S).exists_le_maximal h
    obtain ⟨x,_,par,_⟩ := cr.2 _ (Ideal.Quotient.mk M) Ideal.Quotient.mk_surjective
    obtain ⟨u,nu,t⟩ := cotangentCover M par
    choose a ha using fun i => t (Z i)
    exact nu (le (Ideal.subset_span (show u ∈ S from ⟨x,a,ha⟩)))
  obtain ⟨L,sub,top⟩ := (Ideal.span_eq_top_iff_finite S).mp unit
  choose x a ha using fun u : ↥L => (show (u:A) ∈ S from sub u.property)
  let I := Ideal.span {Z i₀}
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  let J := ↥fin.toFinset
  have prime (P : J) : P.val.IsPrime := (fin.mem_toFinset.mp P.property).1.1
  have small (P : J) : ringKrullDim (A ⧸ P.val) ≤ ↑(2:ℕ) := by
    have := prime P
    apply dimensionDrop (d := 2) dim
    have mem : Z i₀ ∈ P.val := (fin.mem_toFinset.mp P.property).1.2 (Ideal.subset_span rfl)
    exact fun e => nz (Ideal.mem_bot.mp (e ▸ mem))
  let pack := fun (v : J × ↥L) =>
    let P := v.1.val
    letI : P.IsPrime := prime v.1
    let π := Ideal.Quotient.mk P
    (⟨A ⧸ P,small v.1,
       fun i => π (Z i),fun j i => π (a v.2 i j)⟩ : Frame K n)
  let D := (Finset.univ : Finset (J × ↥L)).toList.map pack
  have point (k : Type) [Field k] (s : A →+* k) (z : s (Z i₀) = 0) :
      ∃ e ∈ D, ∃ p : e.R →+* k, (∀ t, p (algebraMap K e.R t) = s (algebraMap K A t)) ∧
        (∀ i, p (e.x i) = s (Z i)) ∧ ∃ u : ↥L, s u ≠ 0 ∧ ∀ j i, p (e.d j i) = s (a u i j) := by
    have ok : ∃ u : ↥L, s u ≠ 0 := by
      by_contra! vanish
      have le : Ideal.span (↑L : Set A) ≤ RingHom.ker s :=
        Ideal.span_le.mpr (fun u hu => vanish ⟨u,hu⟩)
      exact (RingHom.ker_isPrime s).ne_top (top_unique (top ▸ le))
    obtain ⟨u,nu⟩ := ok
    have pr := RingHom.ker_isPrime s
    obtain ⟨P,hp,le⟩ := Ideal.exists_minimalPrimes_le
      (show I ≤ RingHom.ker s from (Ideal.span_singleton_le_iff_mem _).mpr z)
    let v : J × ↥L := (⟨P,fin.mem_toFinset.mpr hp⟩,u)
    exact ⟨pack v,List.mem_map.mpr ⟨v,by simp,rfl⟩,Ideal.Quotient.lift P s le,
      fun _ => rfl,fun _ => rfl,u,nu,fun _ _ => rfl⟩
  refine ⟨D,?_,?_⟩
  · intro k fld s z δ hd b c
    obtain ⟨e,he,p,sc,val,u,nu,der⟩ := point k s z
    refine ⟨e,he,p,sc,b,fun j => c / s u * δ (x u j),?_⟩
    intro i
    rw [val]
    have reln := onVectors (ha u i) s hd
    simp only [der,mul_assoc,← Finset.mul_sum]
    rw [show (∑ j, δ (x u j) * s (a u i j)) = s u * δ (Z i) from
      (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans reln,← mul_assoc,div_mul_cancel₀ _ nu]
  intro k fld s z
  obtain ⟨e,he,p,sc,val,_⟩ := point k s z
  exact ⟨e,he,p,sc,1,fun i => by rw [one_mul,val]⟩
end Frames

/-- Injective localization specified in the common ring. -/
def OpenMap [Algebra K A] [Algebra K U] (f : A →ₐ[K] U) : Prop :=
  Function.Injective f ∧ ∀ y, ∃ a u, IsUnit (f u) ∧ y * f u = f a

section Change
variable [Algebra K A] [Algebra K U] {f : A →ₐ[K] U} {ρ : U →+* k}

def den (f : A →ₐ[K] U) : Submonoid A :=
  (IsUnit.submonoid U).comap f.toMonoidHom

theorem localized (hf : OpenMap f) :
    letI := f.toRingHom.toAlgebra
    IsLocalization (den f) U := by
  let : Algebra A U := f.toRingHom.toAlgebra
  refine ⟨⟨fun u => u.property,?_,?_⟩⟩
  · intro y
    obtain ⟨p,u,hu,h⟩ := hf.2 y
    exact ⟨(p,⟨u,hu⟩),h⟩
  intro x y h
  exact ⟨1,congrArg (fun z => (1:A)*z) (hf.1 h)⟩

theorem smooth (hf : OpenMap f) (sm : Algebra.FormallySmooth K A) :
    Algebra.FormallySmooth K U := by
  let : Algebra A U := f.toRingHom.toAlgebra
  have : IsScalarTower K A U := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : IsLocalization (den f) U := localized hf
  have : Algebra.FormallySmooth A U := Algebra.FormallySmooth.of_isLocalization (den f)
  exact Algebra.FormallySmooth.comp K A U

theorem pull {δ : U → k} (f : A →ₐ[K] U) (h : DerivAt (K := K) ρ δ) :
    DerivAt (K := K) (ρ.comp f.toRingHom) (fun x => δ (f x)) :=
  ⟨fun b => by dsimp only; rw [f.commutes,h.1],fun p q => by dsimp only; rw [map_add,h.2.1],
    fun p q => by dsimp only; rw [map_mul,h.2.2]; rfl⟩

/- The dual number argument of R31Resolve71, now over arbitrary coordinate rings. -/
open TrivSqZeroExt in
theorem liftTangent (hf : OpenMap f) {D : A → k}
    (hd : DerivAt (K := K) (ρ.comp f.toRingHom) D) :
    ∃ δ : U → k, DerivAt (K := K) ρ δ ∧ ∀ p, δ (f p) = D p := by
  let : Algebra A U := f.toRingHom.toAlgebra
  have : IsLocalization (den f) U := localized hf
  let g : A →+* DualNumber k := {
    toFun := fun a => ⟨ρ (f a),D a⟩
    map_zero' := TrivSqZeroExt.ext (by simp) (by simpa using hd.1 0)
    map_one' := TrivSqZeroExt.ext (by simp) (by simpa using hd.1 1)
    map_add' := fun a b => TrivSqZeroExt.ext (by
      change ρ (f (a+b)) = ρ (f a) + ρ (f b)
      rw [map_add,map_add]) (hd.2.1 a b)
    map_mul' := fun a b => TrivSqZeroExt.ext (by
      change ρ (f (a*b)) = ρ (f a) * ρ (f b)
      rw [map_mul,map_mul]) (by
      change D (a*b) = ρ (f a)*D b+D a*ρ (f b)
      rw [mul_comm (D a)]
      exact hd.2.2 a b) }
  have units (u : den f) : IsUnit (g u.val) :=
    isUnit_iff_isUnit_fst.mpr ((show IsUnit (f u.val) from u.property).map ρ)
  let G : U →+* DualNumber k := IsLocalization.lift units
  have ge (p) : G (f p) = g p := IsLocalization.lift_eq units p
  have first (a) : (G a).fst = ρ a := by
    obtain ⟨p,u,hu,h⟩ := hf.2 a
    apply (hu.map ρ).mul_right_cancel
    have m := congrArg TrivSqZeroExt.fst (congrArg G h)
    rw [map_mul,fst_mul,ge,ge] at m
    rw [← map_mul,h]
    exact m
  refine ⟨fun a => (G a).snd,⟨?_,?_,?_⟩,fun p => by dsimp only; rw [ge]; rfl⟩
  · intro a
    dsimp only; rw [← f.commutes,ge]
    exact hd.1 a
  · intro a b; dsimp only; rw [map_add,snd_add]
  intro a b
  dsimp only; rw [map_mul,snd_mul,first,first]
  change _ + (G a).snd * ρ b = _ + ρ b * (G a).snd
  rw [mul_comm (G a).snd]

theorem transport (hf : OpenMap f) {x : Fin d → A}
    (hx : Parameters K (ρ.comp f.toRingHom) x) : Parameters K ρ (fun i => f (x i)) := by
  constructor
  · intro i
    obtain ⟨D,hd,val⟩ := hx.1 i
    obtain ⟨δ,hδ,eq⟩ := liftTangent hf hd
    exact ⟨δ,hδ,fun j => (eq (x j)).trans (val j)⟩
  intro δ hδ hz a
  have hd : DerivAt (K := K) (ρ.comp f.toRingHom) (fun p => δ (f p)) :=
    ⟨fun b => by dsimp only; rw [f.commutes,hδ.1],fun p q => by dsimp only; rw [map_add,hδ.2.1],
      fun p q => by dsimp only; rw [map_mul,hδ.2.2]; rfl⟩
  have zero := hx.2 _ hd hz
  obtain ⟨p,u,hu,h⟩ := hf.2 a
  have e := congrArg δ h
  rw [hδ.2.2,zero,zero,smul_zero,zero_add,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (hu.map ρ).ne_zero


theorem restrictSurjective [Algebra.FiniteType K U] (hf : OpenMap f)
    (onto : Function.Surjective ρ) : Function.Surjective (ρ.comp f.toRingHom) := by
  let : Algebra K k := (ρ.comp (algebraMap K U)).toAlgebra
  let π : U →ₐ[K] k := { ρ with commutes' := fun _ => rfl }
  have : Algebra.FiniteType K k := Algebra.FiniteType.of_surjective π onto
  have td := R31Dim62.affine_formula K k
  rw [ringKrullDim_eq_zero_of_isField (Field.toIsField k)] at td
  have num : (Algebra.trdeg K k).toNat = 0 := by exact_mod_cast td.symm
  have : Algebra.IsAlgebraic K k := trdeg_eq_zero_iff.mp
    ((Cardinal.toNat_eq_zero.mp num).resolve_right (R31Incidence71.trFinite K k).not_ge)
  let g := π.comp f
  intro z
  obtain ⟨y,rfl⟩ := onto z
  obtain ⟨a,u,hu,e⟩ := hf.2 y
  have ne : g.rangeRestrict u ≠ 0 := fun h => (hu.map ρ).ne_zero (congrArg Subtype.val h)
  obtain ⟨b,hb⟩ := g.range.isField_of_algebraic.mul_inv_cancel ne
  obtain ⟨v,rfl⟩ := g.rangeRestrict_surjective b
  have eq : ρ (f u) * ρ (f v) = 1 := congrArg Subtype.val hb
  refine ⟨a*v,?_⟩
  change ρ (f (a*v)) = ρ y
  rw [map_mul,← e,map_mul,map_mul,mul_assoc,eq,mul_one]

theorem upPrime (hf : OpenMap f) {x : A}
    (h : PrimeHere (ρ.comp f.toRingHom) x) : PrimeHere ρ (f x) := by
  have out (y : U) (a u : A) (hu : IsUnit (f u)) (eq : y * f u = f a)
      (r : A) (nr : ρ (f r) ≠ 0) (dv : x ∣ r*a) :
      ∃ w, ρ w ≠ 0 ∧ f x ∣ w*y := by
    obtain ⟨p,hp⟩ := dv
    refine ⟨f r*f u,by rw [map_mul]; exact mul_ne_zero nr (hu.map ρ).ne_zero,f p,?_⟩
    rw [mul_assoc,mul_comm (f u),eq,← map_mul,hp,map_mul]
  intro y z yz
  obtain ⟨a,u,hu,ea⟩ := hf.2 y
  obtain ⟨b,v,hv,eb⟩ := hf.2 z
  obtain ⟨c,hc⟩ := yz
  obtain ⟨e,w,hw,ec⟩ := hf.2 c
  have dv : x ∣ a*(b*w) := by
    refine ⟨e*(u*v),hf.1 ?_⟩
    simp only [map_mul,← ea,← eb,← ec]
    linear_combination f u * f v * f w * hc
  rcases h _ _ dv with ⟨r,hr,t⟩|⟨r,hr,t⟩
  · exact Or.inl (out y a u hu ea r hr t)
  rw [mul_comm b,← mul_assoc] at t
  exact Or.inr (out z b v hv eb (r*w) (by rw [map_mul,map_mul]; exact mul_ne_zero hr (hw.map ρ).ne_zero) t)

theorem downPrime (hf : OpenMap f) {x : A}
    (h : PrimeHere ρ (f x)) : PrimeHere (ρ.comp f.toRingHom) x := by
  have out (a : A) (m : ∃ w, ρ w ≠ 0 ∧ f x ∣ w*f a) :
      ∃ u, (ρ.comp f.toRingHom) u ≠ 0 ∧ x ∣ u*a := by
    obtain ⟨w,nw,b,e⟩ := m
    obtain ⟨c,u,hu,hc⟩ := hf.2 w
    obtain ⟨d,v,hv,hd⟩ := hf.2 b
    refine ⟨c*v,?_,d*u,hf.1 ?_⟩
    · change ρ (f (c*v)) ≠ 0
      rw [map_mul,← hc,map_mul,map_mul]
      exact mul_ne_zero (mul_ne_zero nw (hu.map ρ).ne_zero) (hv.map ρ).ne_zero
    simp only [map_mul,← hc,← hd]
    linear_combination f u * f v * e
  intro a b dv
  have t := map_dvd f dv
  rw [map_mul] at t
  exact (h _ _ t).imp (out a) (out b)

theorem primeScale {x w : U} (h : PrimeHere ρ x) (nw : ρ w ≠ 0) : PrimeHere ρ (x*w) := by
  have step (z) (l : ∃ u, ρ u ≠ 0 ∧ x ∣ u*z) : ∃ u, ρ u ≠ 0 ∧ x*w ∣ u*z := by
    obtain ⟨u,nu,a,ha⟩ := l
    exact ⟨u*w,by rw [map_mul];exact mul_ne_zero nu nw,a,by rw [mul_right_comm,ha,mul_right_comm]⟩
  intro a b t
  exact (h _ _ (dvd_trans (dvd_mul_right _ _) t)).imp (step a) (step b)

/-- For a fraction x, choose an affine representative that agrees to first order,
including when its residue is nonzero. -/
theorem liftFirst (hf : OpenMap f) (onto : Function.Surjective (ρ.comp f.toRingHom)) (x : U) :
    ∃ y : A, ∃ w : U, f y = x*w ∧ ρ w = 1 ∧
      ∀ δ : U → k, DerivAt (K := K) ρ δ → δ (f y) = δ x := by
  obtain ⟨p,u,hu,eq⟩ := hf.2 x
  obtain ⟨v,hv⟩ := onto (ρ (f u))⁻¹
  let t := f (u*v)
  have e : ρ t = 1 := by
    change ρ (f v) = _ at hv
    unfold t
    rw [map_mul,map_mul,hv,mul_inv_cancel₀ (hu.map ρ).ne_zero]
  let w := t*(1+1-t)
  have same : f (p*v*(1+1-u*v)) = x*w := by
    simp only [w,t,map_mul,map_sub,map_add,map_one,← eq]
    ring
  have atw : ρ w = 1 := by simp [w,e]
  refine ⟨_,w,same,atw,?_⟩
  intro δ d
  have zero : δ w = 0 := by
    have id : w + t*t = t+t := by unfold w; ring
    have z := congrArg δ id
    rw [d.2.1 w (t*t),d.2.2 t t,e,one_smul,d.2.1 t t] at z
    exact add_right_cancel (z.trans (zero_add _).symm)
  rw [same,d.2.2,zero,smul_zero,zero_add,atw,one_smul]

/-- Pull a prime through a localization back to the same closed neighborhood. -/
theorem primeOver (hf : OpenMap f) (P : Ideal A) [hp : P.IsPrime]
    (le : P ≤ RingHom.ker (ρ.comp f.toRingHom)) :
    ∃ Q : Ideal U, Q.IsPrime ∧ Q ≤ RingHom.ker ρ ∧ Q.comap f.toRingHom = P := by
  let : Algebra A U := f.toRingHom.toAlgebra
  have : IsLocalization (den f) U := localized hf
  let j := algebraMap (A ⧸ P) (FractionRing (A ⧸ P))
  let g := j.comp (Ideal.Quotient.mk P)
  have test (a) : g a = 0 ↔ a ∈ P := by
    rw [show g = _ from rfl,RingHom.comp_apply,map_eq_zero_iff j (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  have unit (u : den f) : IsUnit (g u.val) := isUnit_iff_ne_zero.mpr (fun h =>
    ((show IsUnit (f u.val) from u.property).map ρ).ne_zero (le ((test _).mp h)))
  let l : U →+* FractionRing (A ⧸ P) := IsLocalization.lift unit
  have eq (a) : l (f a) = g a := IsLocalization.lift_eq unit a
  refine ⟨RingHom.ker l,RingHom.ker_isPrime _,?_,?_⟩
  · intro y hy
    obtain ⟨a,u,hu,e⟩ := hf.2 y
    have hz : a ∈ P := (test _).mp (by rw [← eq,← e,map_mul,RingHom.mem_ker.mp hy,zero_mul])
    have zz : ρ (f a) = 0 := le hz
    rw [← e,map_mul] at zz
    exact (mul_eq_zero.mp zz).resolve_right (hu.map ρ).ne_zero
  ext a
  change l (f a) = 0 ↔ a ∈ P
  rw [eq,test]


def At (K : Type) [Field K] [Algebra K A] (s : A →+* k) (d : ℕ) (V : Ideal A → Prop) : Prop :=
  ∃ (x : Fin d → A) (I : Finset (Fin d)), Parameters K s x ∧
    (∀ i ∈ I, s (x i) = 0 ∧ PrimeHere s (x i)) ∧
    ∀ (P : Ideal A) [P.IsPrime], P ≤ RingHom.ker s → (V P ↔ ∃ i ∈ I, x i ∈ P)

theorem ascend (hf : OpenMap f) {V : Ideal A → Prop}
    (h : At K (ρ.comp f.toRingHom) d V) :
    At K ρ d (fun Q => V (Q.comap f.toRingHom)) := by
  obtain ⟨x,I,par,marked,law⟩ := h
  refine ⟨_,I,transport hf par,fun i hi => ⟨(marked i hi).1,upPrime hf (marked i hi).2⟩,?_⟩
  intro Q hq le
  exact law _ (fun _ h => le h)

theorem descend (hf : OpenMap f) (onto : Function.Surjective (ρ.comp f.toRingHom))
    {V : Ideal A → Prop} (h : At K ρ d (fun Q => V (Q.comap f.toRingHom))) :
    At K (ρ.comp f.toRingHom) d V := by
  obtain ⟨x,I,par,marked,law⟩ := h
  choose y w eq val diff using fun i => liftFirst hf onto (x i)
  refine ⟨y,I,⟨?_,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨δ,hd,e⟩ := par.1 i
    exact ⟨_,pull f hd,fun j => (diff j δ hd).trans (e j)⟩
  · intro δ hd kill a
    obtain ⟨D,d,l⟩ := liftTangent hf hd
    have van (i) : D (x i) = 0 := by rw [← diff i D d,l,kill]
    exact (l a).symm.trans (par.2 _ d van _)
  · intro i hi
    obtain ⟨z,p⟩ := marked i hi
    constructor
    · change ρ (f (y i)) = _
      rw [eq,map_mul,z,zero_mul]
    apply downPrime hf
    rw [eq]
    exact primeScale p (by rw [val];exact one_ne_zero)
  intro P hp le
  obtain ⟨Q,hq,sub,back⟩ := primeOver hf P le
  rw [← back]
  refine (law Q sub).trans ?_
  have mem (i) : y i ∈ Q.comap f.toRingHom ↔ x i ∈ Q := by
    change f (y i) ∈ Q ↔ _
    have nw : w i ∉ Q := fun h => one_ne_zero ((val i).symm.trans (sub h))
    rw [eq,hq.mul_mem_iff_mem_or_mem,or_iff_left nw]
  simp only [mem]
end Change

/-- The two actual polynomials used by the history consumer. -/
def supp (α : K) (q : Request) [Algebra K A] (c : ℕ → A) :=
  R31Histories70.support α q (0,0) c

theorem suppEq [Algebra K A] [Algebra K B] [Algebra K U]
    (f : A →ₐ[K] U) (g : B →ₐ[K] U) (c : ℕ → A) (b : ℕ → B)
    (eq : ∀ i < dimQ q+1, f (c i) = g (b i)) (P : Ideal U) :
    supp α q c (P.comap f.toRingHom) ↔ supp α q b (P.comap g.toRingHom) := by
  let p : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => c (i % (dimQ q+1)))
  let r : RingP K →+* B := eval₂Hom (algebraMap K B) (fun i => b (i % (dimQ q+1)))
  have e : f.toRingHom.comp p = g.toRingHom.comp r := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [p,r]
    intro i
    simpa [p,r] using eq (i%(dimQ q+1)) (Nat.mod_lt _ (Nat.succ_pos _))
  change f.toRingHom.comp p _ ∈ P ∨ f.toRingHom.comp p _ ∈ P ↔
    g.toRingHom.comp r _ ∈ P ∨ g.toRingHom.comp r _ ∈ P
  rw [e]

theorem crossesHere [Algebra K A] [Algebra K B] [Algebra K U] [Algebra.FiniteType K U]
    {f : A →ₐ[K] U} {g : B →ₐ[K] U} (hf : OpenMap f) (hg : OpenMap g)
    (c : ℕ → A) (b : ℕ → B) (eq : ∀ i < dimQ q+1, f (c i) = g (b i))
    (cr : Crosses K (dimQ q) (supp α q c)) (ρ : U →+* k)
    (onto : Function.Surjective (ρ.comp g.toRingHom)) :
    At K (ρ.comp g.toRingHom) (dimQ q) (supp α q b) := by
  have sur : Function.Surjective ρ := fun z => by
    obtain ⟨a,ha⟩ := onto z
    exact ⟨g a,ha⟩
  have original : At K (ρ.comp f.toRingHom) (dimQ q) (supp α q c) :=
    cr.2 _ _ (restrictSurjective hf sur)
  apply descend hg onto
  have same : (fun P : Ideal U => supp α q c (P.comap f.toRingHom)) =
      (fun P : Ideal U => supp α q b (P.comap g.toRingHom)) :=
    funext fun P => propext (suppEq f g c b eq P)
  rw [← same]
  exact ascend hf original


/-- Fractions formed in the ambient ring, with numerator and denominator
from a specified subring and denominator nonzero at the given point. -/
def localRing (s : U →+* k) (S : Subring U) : Subring U where
  carrier := {x | LocalRatio s S x}
  one_mem' := ⟨1,S.one_mem,by simp,by simp⟩
  zero_mem' := ⟨1,S.one_mem,by simp,by simp⟩
  neg_mem' := by
    rintro x ⟨u,hu,nu,e⟩
    exact ⟨u,hu,nu,by rw [neg_mul];exact S.neg_mem e⟩
  add_mem' := by
    rintro x y ⟨u,hu,nu,e⟩ ⟨v,hv,nv,g⟩
    refine ⟨u*v,S.mul_mem hu hv,by rw [map_mul];exact mul_ne_zero nu nv,?_⟩
    rw [add_mul,← mul_assoc,mul_comm u,← mul_assoc y]
    exact S.add_mem (S.mul_mem e hv) (S.mul_mem g hu)
  mul_mem' := by
    rintro x y ⟨u,hu,nu,e⟩ ⟨v,hv,nv,g⟩
    exact ⟨u*v,S.mul_mem hu hv,by rw [map_mul];exact mul_ne_zero nu nv,
      by rw [mul_mul_mul_comm];exact S.mul_mem e g⟩

theorem enter (s : U →+* k) (S : Subring U) {x : U} (hx : x ∈ S) : x ∈ localRing s S :=
  ⟨1,S.one_mem,by simp,by simpa using hx⟩

theorem divide {s : U →+* k} {S : Subring U} {x y : U} (hy : y ∈ localRing s S)
    (ny : s y ≠ 0) (h : x*y ∈ localRing s S) : x ∈ localRing s S := by
  obtain ⟨u,hu,nu,e⟩ := hy
  obtain ⟨v,hv,nv,g⟩ := h
  refine ⟨y*u*v,S.mul_mem e hv,by rw [map_mul,map_mul];exact mul_ne_zero (mul_ne_zero ny nu) nv,?_⟩
  rw [← mul_assoc,← mul_assoc,mul_right_comm (x*y)]
  exact S.mul_mem g hu

theorem reflect {s : U →+* k} (g : B →+* U) (inj : Function.Injective g)
    (S : Subring B) {x : B} (h : g x ∈ localRing s (S.map g)) : LocalRatio (s.comp g) S x := by
  obtain ⟨_,⟨b,hb,rfl⟩,nz,c,hc,eq⟩ := h
  rw [← map_mul] at eq
  exact ⟨b,hb,nz,inj eq ▸ hc⟩

def Gen (K : Type) [Field K] [Algebra K A]
    (Z : Fin n → A) (C' : ℕ → A) (l : ℕ) (T : List A) : Prop :=
  ∀ S : Subring A, (∀ a : K, algebraMap K A a ∈ S) → (∀ j < l, C' j ∈ S) →
    (∀ i, Z i ∈ S) → (∀ x ∈ T, x ∈ S) → ∀ a, a ∈ S

def Regular (K : Type) [Field K] [Algebra K A] (i₀ : Fin n)
    (Z : Fin n → A) (C' : ℕ → A) (l : ℕ) (T : List A) : Prop :=
  ∀ (k : Type) [Field k] (s : A →+* k),
    (s (Z i₀) = 0 ↔ ∃ j < l, s (C' j) = 0) ∧
    ∀ S : Subring A, (∀ a : K, algebraMap K A a ∈ S) → (∀ j < l, C' j ∈ S) →
      (s (Z i₀) ≠ 0 → ∀ i, LocalRatio s S (Z i)) ∧
      ((∀ i, Z i ∈ S) → ∀ x ∈ T, LocalRatio s S x)

section Ratio
variable [Algebra K A] [Algebra K B] [Algebra K U] {D : List (Frame K n)}
  {f : A →ₐ[K] U} {g : B →ₐ[K] U} {ρ : U →+* k}
  {i₀ : Fin n} {Z : Fin n → A} {c : ℕ → A} {T : List A}
  {W : Fin n → B} {b : ℕ → B} {V : List B} {r : B} {L : A}

structure Match (f : A →ₐ[K] U) (g : B →ₐ[K] U) (r : B) (L : A)
    (Z : Fin n → A) (c : ℕ → A) (T : List A) (W : Fin n → B) (b : ℕ → B)
    (V : List B) (l : ℕ) : Prop where
  left : OpenMap f
  right : OpenMap g
  inv : g r * f L = 1
  coord : ∀ i, g (W i) = g r * f (Z i)
  col : ∀ j < l, f (c j) = g (b j)
  extra : T.map f = V.map g
  form : ∀ S : Subring A, (∀ a : K, algebraMap K A a ∈ S) → (∀ i, Z i ∈ S) → L ∈ S
  pivot : ∃ i, r = W i

theorem atPoint (e : Match f g r L Z c T W b V l)
    (reg : Regular K i₀ Z c l T) (edge : Boundary D i₀ Z) (ρ : U →+* k) :
    let s := ρ.comp g.toRingHom
    (s (W i₀) = 0 ↔ ∃ j < l, s (b j) = 0) ∧
    (∀ S : Subring B, (∀ a : K, algebraMap K B a ∈ S) → (∀ j < l, b j ∈ S) →
      (s (W i₀) ≠ 0 → ∀ i, LocalRatio s S (W i)) ∧
      ((∀ i, W i ∈ S) → ∀ x ∈ V, LocalRatio s S x)) ∧
    (s (W i₀) = 0 → Ray D (s.comp (algebraMap K B)) (fun i => s (W i)) ∧
      ∀ δ : B → k, (∀ a b, δ (a+b) = δ a + δ b) →
        (∀ a b, δ (a*b) = s a * δ b + s b * δ a) →
        (∀ a : K, δ (algebraMap K B a) = 0) →
        Jet D (s.comp (algebraMap K B)) (fun i => δ (W i))) := by
  intro s
  let p := ρ.comp f.toRingHom
  obtain ⟨zero,rat⟩ := reg k p
  have prod : ρ (g r) * ρ (f L) = 1 := by rw [← map_mul,e.inv,map_one]
  have nr := left_ne_zero_of_mul (prod ▸ one_ne_zero : ρ (g r) * ρ (f L) ≠ 0)
  have nl := right_ne_zero_of_mul (prod ▸ one_ne_zero : ρ (g r) * ρ (f L) ≠ 0)
  have val (i) : s (W i) = ρ (g r) * p (Z i) := by
    change ρ (g (W i)) = _
    rw [e.coord,map_mul];rfl
  have same : s (W i₀) = 0 ↔ p (Z i₀) = 0 := by rw [val,mul_eq_zero,or_iff_right nr]
  have sc : s.comp (algebraMap K B) = p.comp (algebraMap K A) := by
    ext a
    change ρ (g (algebraMap K B a)) = ρ (f (algebraMap K A a))
    rw [g.commutes,f.commutes]
  refine ⟨?_,?_,?_⟩
  · rw [same,zero]
    exact exists_congr fun j => and_congr_right fun hj => by
      change ρ (f (c j)) = 0 ↔ ρ (g (b j)) = 0
      rw [e.col j hj]
  · intro S base cols
    let R := localRing ρ (S.map g.toRingHom)
    let Q := R.comap f.toRingHom
    have incl (x) (h : x ∈ S) : g x ∈ R := enter _ _ ⟨x,h,rfl⟩
    have KQ (a : K) : algebraMap K A a ∈ Q := by
      change f (algebraMap K A a) ∈ R
      rw [f.commutes,← g.commutes]
      exact incl _ (base a)
    have CQ (j) (h : j < l) : c j ∈ Q := by
      change f (c j) ∈ R
      rw [e.col j h]
      exact incl _ (cols j h)
    have frac {x : A} (h : LocalRatio p Q x) : f x ∈ R := by
      obtain ⟨y,hy,ny,xy⟩ := h
      exact divide (show f y ∈ R from hy) ny (by rw [← map_mul];exact xy)
    obtain ⟨torus,extra⟩ := rat Q KQ CQ
    constructor
    · intro live i
      have all (j) : Z j ∈ Q := frac (torus (mt same.mpr live) j)
      have hr : g r ∈ R := divide (show f L ∈ R from e.form Q KQ all) nl (by
        rw [e.inv];exact R.one_mem)
      apply reflect g.toRingHom e.right.1 S (s := ρ)
      change g (W i) ∈ R
      rw [e.coord]
      exact R.mul_mem hr (all i)
    intro all x hx
    obtain ⟨i,hi⟩ := e.pivot
    have hr : g r ∈ R := incl _ (hi.symm ▸ all i)
    have arr (j) : Z j ∈ Q := by
      change f (Z j) ∈ R
      exact divide hr nr (by rw [mul_comm,← e.coord];exact incl _ (all j))
    have mem : g x ∈ T.map f := by rw [e.extra];exact List.mem_map_of_mem hx
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp mem
    apply reflect g.toRingHom e.right.1 S (s := ρ)
    change g x ∈ R
    rw [← ey]
    exact frac (extra arr y hy)
  intro z
  rw [sc]
  have zp := same.mp z
  constructor
  · obtain ⟨a,ha,h,co,w,eq⟩ := edge.2 k p zp
    exact ⟨a,ha,h,co,ρ (g r)*w,fun i => (val i).trans ((congrArg (ρ (g r) * ·) (eq i)).trans (mul_assoc _ _ _).symm)⟩
  intro δ add mul co
  obtain ⟨E,hd,lift⟩ := liftTangent e.right (ρ := ρ) (D := δ) ⟨co,add,mul⟩
  have test := edge.1 k p zp _ (pull f hd) (E (g r)) (ρ (g r))
  convert test using 1
  funext i
  rw [← lift,e.coord,hd.2.2,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (ρ (f _))]
  rfl
end Ratio

section Overlap
variable [Algebra K A] [Algebra K B] [Algebra K U]

omit [Algebra K A] in
theorem inLin (c : K →+* A) (X : Fin n → A) (u : Fin n → K)
    (S : Subring A) (sc : ∀ a, c a ∈ S) (mem : ∀ i, X i ∈ S) :
    lin c X u ∈ S :=
  S.sum_mem (fun i _ => S.mul_mem (sc (u i)) (mem i))

def fractions (f : A →ₐ[K] U) : Subring U where
  carrier := {a | ∃ p u, IsUnit (f u) ∧ a * f u = f p}
  add_mem' := by
    rintro a b ⟨p,u,h,e⟩ ⟨q,v,k,g⟩
    refine ⟨p*v+q*u,u*v,by rw [map_mul]; exact h.mul k,?_⟩
    rw [map_mul,map_add,map_mul,map_mul,← e,← g]
    ring
  mul_mem' := by
    rintro a b ⟨p,u,h,e⟩ ⟨q,v,k,g⟩
    exact ⟨p*q,u*v,by rw [map_mul]; exact h.mul k,by rw [map_mul,map_mul,← e,← g];ring⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  zero_mem' := ⟨0,1,by simp,by simp⟩
  neg_mem' := by
    rintro a ⟨p,u,h,e⟩
    exact ⟨-p,u,h,by rw [neg_mul,e,map_neg]⟩

theorem factorThrough (ι : A →+* F) (j : U →+* F) (inj : Function.Injective j)
    (co : ∀ a, ι (algebraMap K A a) = j (algebraMap K U a)) (im : ∀ x, ι x ∈ j.range) :
    ∃ f : A →ₐ[K] U, ∀ x, j (f x) = ι x := by
  choose f hf using im
  exact ⟨{ toFun := f
           map_zero' := inj (by rw [hf,map_zero,map_zero])
           map_one' := inj (by rw [hf,map_one,map_one])
           map_mul' := fun a b => inj (by rw [hf,map_mul,map_mul,hf,hf])
           map_add' := fun a b => inj (by rw [hf,map_add,map_add,hf,hf])
           commutes' := fun a => inj ((hf _).trans (co a)) },hf⟩

abbrev away (K : Type) [Field K] [Algebra K B] (w : B) : B →ₐ[K] Localization.Away w :=
  IsScalarTower.toAlgHom K B _

theorem overlap {Z : Fin n → A} {c : ℕ → A} {T : List A}
    {W : Fin n → B} {b : ℕ → B} {V : List B}
    {Y : Fin n → F} {z : F} {p : Fin n} {u : Fin n → K}
    (ι : A →+* F) (j : B →+* F) (ii : Function.Injective ι) (ij : Function.Injective j)
    (sc : K →+* F) (sa : ∀ a, ι (algebraMap K A a) = sc a)
    (sb : ∀ a, j (algebraMap K B a) = sc a)
    (ez : ∀ i, ι (Z i) * Y p = Y i) (ew : ∀ i, j (W i) * z = Y i)
    (ec : ∀ i < l, ι (c i) = j (b i)) (et : T.map ι = V.map j)
    (ga : Gen K Z c l T) (gb : Gen K W b l V)
    (eq : lin sc Y u = z) (nz : z ≠ 0) (np : Y p ≠ 0) :
    ∃ f : A →ₐ[K] Localization.Away (W p), ∃ L : A,
      Match f (away K (W p)) (W p) L Z c T W b V l := by
  let r := W p
  let E := Localization.Away r
  let g : B →ₐ[K] E := away K r
  have nr : j r ≠ 0 := left_ne_zero_of_mul ((ew p).trans_ne np)
  have unit : IsUnit (g r) := IsLocalization.Away.algebraMap_isUnit r
  let t : E →+* F := IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr nr)
  have eg (x) : t (g x) = j x := IsLocalization.Away.lift_eq r _ _
  have it : Function.Injective t := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers r) t).mpr
    intro x y
    change g x = g y ↔ t (g x) = t (g y)
    rw [eg,eg]
    exact ⟨fun h => by rw [← eg,← eg,h],fun h => congrArg g (ij h)⟩
  have ig : Function.Injective g := fun a b h => ij (by rw [← eg,← eg,h])
  have co (a) : ι (algebraMap K A a) = t (algebraMap K E a) := by
    rw [← g.commutes,eg,sa,sb]
  have coord (i) : j (W i) = j r * ι (Z i) := by
    apply mul_right_cancel₀ nz
    rw [ew,mul_right_comm,show j r * z = Y p from ew p,mul_comm,ez]
  have im : ∀ x, ι x ∈ t.range := by
    apply ga (t.range.comap ι)
    · exact fun a => ⟨_,(co a).symm⟩
    · exact fun i hi => ⟨g (b i),(eg _).trans (ec i hi).symm⟩
    · intro i
      obtain ⟨a,ha⟩ := unit.exists_right_inv
      refine ⟨g (W i)*a,?_⟩
      have inv := congrArg t ha
      rw [map_mul,eg,map_one] at inv
      rw [map_mul,eg,coord,mul_right_comm,inv,one_mul]
    intro x hx
    have m : ι x ∈ V.map j := by rw [← et];exact List.mem_map_of_mem hx
    obtain ⟨y,_,e⟩ := List.mem_map.mp m
    exact ⟨g y,(eg y).trans e⟩
  obtain ⟨f,hf⟩ := factorThrough ι t it co im
  have if' : Function.Injective f := fun x y h => ii (by rw [← hf,← hf,h])
  let L := lin (algebraMap K A) Z u
  have inv : g r * f L = 1 := by
    apply it
    rw [map_mul,eg,hf,map_one]
    have line : ι L * Y p = z := (R31Incidence71.linearMapValue sa ez u).trans eq
    apply mul_right_cancel₀ np
    rw [mul_assoc,line,one_mul]
    exact ew p
  have cz (i) : g (W i) = g r * f (Z i) := it (by rw [eg,map_mul,eg,hf,coord])
  have cc (i) (hi : i < l) : f (c i) = g (b i) := it (by rw [hf,eg,ec _ hi])
  have ct : T.map f = V.map g := by
    apply List.map_injective_iff.mpr it
    rw [List.map_map,List.map_map,show (t ∘ f) = ι from funext hf,show (t ∘ g) = j from funext eg,et]
  have ul : IsUnit (f L) := IsUnit.of_mul_eq_one _ (by rw [mul_comm];exact inv)
  refine ⟨f,L,⟨if',?_⟩,⟨ig,?_⟩,inv,cz,cc,ct,fun S hs h => inLin _ _ _ S hs h,⟨p,rfl⟩⟩
  · let R := fractions f
    have enter' (x) : f x ∈ R := ⟨x,1,by simp,by simp⟩
    have base : g r ∈ R := ⟨1,L,ul,by rw [inv,map_one]⟩
    have all : ∀ y, g y ∈ R := by
      apply gb (R.comap g.toRingHom)
      · intro a
        change g (algebraMap K B a) ∈ R
        rw [g.commutes,← f.commutes]
        exact enter' _
      · intro i hi
        change g (b i) ∈ R
        rw [← cc i hi]
        exact enter' _
      · intro i
        change g (W i) ∈ R
        rw [cz]
        exact R.mul_mem base (enter' _)
      intro x hx
      have mem : g x ∈ T.map f := by rw [ct];exact List.mem_map_of_mem hx
      obtain ⟨y,_,h⟩ := List.mem_map.mp mem
      exact (show g x ∈ R from h ▸ enter' y)
    intro y
    obtain ⟨m,a,ea⟩ := IsLocalization.Away.surj r y
    change y * g r ^ m = g a at ea
    have rep : y = g a * f L ^ m := by rw [← ea,mul_assoc,← mul_pow,inv,one_pow,mul_one]
    rw [rep]
    exact R.mul_mem (all a) (R.pow_mem (enter' _) _)
  intro y
  obtain ⟨m,a,ea⟩ := IsLocalization.Away.surj r y
  exact ⟨a,r^m,by rw [map_pow];exact unit.pow m,by rw [map_pow];exact ea⟩

end Overlap

section Dimension
variable [Algebra K A]

theorem finiteGen {Z : Fin n → A} {C' : ℕ → A} {T : List A} (loc : Gen K Z C' l T) : Algebra.FiniteType K A := by
  classical
  let L := (List.finRange n).map Z ++ (List.range l).map C' ++ T
  let S := Algebra.adjoin K (↑L.toFinset : Set A)
  have mem (x) (h : x ∈ L) : x ∈ S := Algebra.subset_adjoin (List.mem_toFinset.mpr h)
  have all := loc S.toSubring (fun a => S.algebraMap_mem a)
    (fun j hj => mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))))
    (fun i => mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i,by simp,rfl⟩))))
    (fun x hx => mem x (List.mem_append_right _ hx))
  exact ⟨⟨L.toFinset,top_unique (fun x _ => all x)⟩⟩

theorem torusDim {σ : K →+* ℂ} (hc : Isolates (fieldQ q) (σ α)) [IsDomain (Laurent α q)] :
    ringKrullDim (Laurent α q) ≤ ↑(dimQ q) := by
  have hp : (rel α q).IsPrime := by
    simpa only [Ideal.mk_ker] using RingHom.ker_isPrime (Ideal.Quotient.mk (rel α q))
  apply dimensionDrop (R31Dim62.poly_dimension K (dimQ q+1)).le
  obtain ⟨p,hp⟩ := R31Histories70.inverseHead hc
  let z : Small K (dimQ q+1) := rename Fin.castSucc p * X (Fin.last (dimQ q)) - 1
  have h : z ∈ rel α q := Ideal.Quotient.eq_zero_iff_mem.mp (by
    unfold z
    rw [map_sub,map_mul,map_one,sub_eq_zero]
    exact hp)
  intro eq
  have e := congrArg (MvPolynomial.eval (0 : Fin (dimQ q+1) → K))
    (show z = 0 from Ideal.mem_bot.mp (eq ▸ h))
  simp [z] at e

/-- The chosen ambient field need not itself have small transcendence degree. -/
theorem insideDim [IsDomain A] [Algebra.FiniteType K A] {σ : K →+* ℂ}
    (hc : Isolates (fieldQ q) (σ α)) {t : Laurent α q →+* F} (it : Function.Injective t)
    (ι : A →+* F) (ii : Function.Injective ι)
    (sc : ∀ a, ι (algebraMap K A a) = t (scalar α q a))
    (bounded : ∀ S : Subring A, (∀ x, (∃ u v, t v ≠ 0 ∧ ι x * t v = t u) → x ∈ S) →
      ∀ x, x ∈ S) :
    ringKrullDim A ≤ ↑(dimQ q) := by
  let R := Laurent α q
  have : IsDomain R := Function.Injective.isDomain t it
  let E := FractionRing R
  let j : E →+* F := IsFractionRing.lift it
  let i := algebraMap R E
  have ji (x) : j (i x) = t x := IsFractionRing.lift_algebraMap it _
  have co (a : K) : ι (algebraMap K A a) = j (algebraMap K E a) := by
    rw [sc,IsScalarTower.algebraMap_apply K R E]
    exact (ji (scalar α q a)).symm
  have im : ∀ a, ι a ∈ j.range := by
    apply bounded (j.range.comap ι)
    rintro x ⟨u,v,nv,e⟩
    exact ⟨i u / i v,by rw [map_div₀,ji,ji,div_eq_iff nv];exact e.symm⟩
  obtain ⟨f,hf⟩ := factorThrough ι j j.injective co im
  have inj : Function.Injective f := fun x y h => ii (by rw [← hf,← hf,h])
  have : Algebra.IsAlgebraic R E := IsLocalization.isAlgebraic E (nonZeroDivisors R)
  have td := trdeg_le_of_injective f inj
  rw [R31Dim62.trdeg_tower K R E (IsFractionRing.injective _ _)] at td
  have num := Cardinal.toNat_le_toNat td (R31Incidence71.trFinite K R)
  have bound : ringKrullDim R ≤ ↑(dimQ q) := torusDim hc
  rw [R31Dim62.affine_formula K] at bound ⊢
  exact le_trans (WithBot.coe_le_coe.mpr (by exact_mod_cast num :
    ((Algebra.trdeg K A).toNat : ℕ∞) ≤ ((Algebra.trdeg K R).toNat : ℕ∞))) bound
end Dimension

/-- A single original-coordinate chart. With no frame list the only local
assumptions are regularity and the history crossing condition. -/
def OriginalAt (α : K) (q : Request) (i₀ : Fin n) (sc : K →+* F)
    (Y : Fin n → F) (col : ℕ → F) (row : List F) (p : Fin n)
    (family : Option (List (Frame K n))) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
    (Z : Fin n → A) (c : ℕ → A) (T : List A) (ι : A →+* F),
    Function.Injective ι ∧ (∀ a, ι (algebraMap K A a) = sc a) ∧
    (∀ i, ι (Z i) * Y p = Y i) ∧ (∀ i < dimQ q+1, ι (c i) = col i) ∧ T.map ι = row ∧
    Gen K Z c (dimQ q+1) T ∧ Regular K i₀ Z c (dimQ q+1) T ∧
    Crosses K (dimQ q) (supp α q c) ∧ ∀ D, family = some D → Boundary D i₀ Z

section ChangeChart
variable {i₀ : Fin n} {D : List (Frame K n)} {sc : K →+* F}
  {Y : Fin n → F} {col : ℕ → F} {row : List F} {p : Fin n}

theorem enlarge {E : List (Frame K n)} (sub : D ⊆ E)
    (h : OriginalAt α q i₀ sc Y col row p (some D)) :
    OriginalAt α q i₀ sc Y col row p (some E) := by
  obtain ⟨A,r,d,a,Z,c,T,i,ii,s,z,b,t,g,l,x,e⟩ := h
  exact ⟨A,r,d,a,Z,c,T,i,ii,s,z,b,t,g,l,x,fun _ eq => by
    cases eq
    exact (e _ rfl).mono sub⟩

def HasChart (α : K) (q : Request) (i₀ : Fin n) (D : List (Frame K n))
    (sc : K →+* F) (Y : Fin n → F) (col : ℕ → F) (row : List F) (p : Fin n) :=
  Y p ≠ 0 ∧ OriginalAt α q i₀ sc Y col row p (some D)

variable [Algebra K B] {W : Fin n → B} {b : ℕ → B} {V : List B}
  {z : F} {u : Fin n → K}

theorem change (j : B →+* F) (ij : Function.Injective j)
    (sb : ∀ a, j (algebraMap K B a) = sc a) (ew : ∀ i, j (W i)*z = Y i)
    (eb : ∀ i < dimQ q+1, j (b i) = col i) (ev : V.map j = row)
    (gB : Gen K W b (dimQ q+1) V) (eq : lin sc Y u = z) (nz : z ≠ 0)
    (cover : Ideal.span {w | ∃ p, w = W p ∧ HasChart α q i₀ D sc Y col row p} = ⊤) :
    LocalData D i₀ W b (dimQ q+1) V ∧ Crosses K (dimQ q) (supp α q b) := by
  have ft := finiteGen gB
  let S := {w | ∃ p, w = W p ∧ HasChart α q i₀ D sc Y col row p}
  have near (r : B) (hr : r ∈ S) :
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
        (Z : Fin n → A) (c : ℕ → A) (T : List A)
        (f : A →ₐ[K] Localization.Away r) (L : A),
        Match f (away K r) r L Z c T W b V (dimQ q+1) ∧ Regular K i₀ Z c (dimQ q+1) T ∧
          Boundary D i₀ Z ∧ Crosses K (dimQ q) (supp α q c) := by
    obtain ⟨p,rfl,np,A,r,d,a,Z,c,T,i,ii,sa,ez,ec,et,ga,reg,cr,fr⟩ := hr
    obtain ⟨f,L,e⟩ := overlap i j ii ij sc sa sb ez ew
      (fun k hk => (ec k hk).trans (eb k hk).symm) (et.trans ev.symm) ga gB eq nz np
    exact ⟨A,r,a,Z,c,T,f,L,e,reg,fr D rfl,cr⟩
  have lift (k : Type) [Field k] (s : B →+* k) :
      ∃ r ∈ S, ∃ ρ : Localization.Away r →+* k, ρ.comp (away K r).toRingHom = s := by
    have h : ∃ r ∈ S, s r ≠ 0 := by
      by_contra! h
      have sub : Ideal.span S ≤ RingHom.ker s := Ideal.span_le.mpr (fun r hr => h r hr)
      exact (RingHom.ker_isPrime s).ne_top (top_unique (cover ▸ sub))
    obtain ⟨r,hr,nr⟩ := h
    have unit := isUnit_iff_ne_zero.mpr nr
    exact ⟨r,hr,IsLocalization.Away.lift r unit,RingHom.ext (IsLocalization.Away.lift_eq r unit)⟩
  refine ⟨⟨gB,?_⟩,?_,?_⟩
  · intro k fld s
    obtain ⟨r,hr,ρ,rfl⟩ := lift k s
    obtain ⟨A,ra,aa,Z,c,T,f,L,e,reg,ed,_⟩ := near r hr
    exact atPoint e reg ed ρ
  · suffices h : Algebra.Smooth K B from h.formallySmooth
    apply RingHom.smooth_algebraMap.mp
    apply RingHom.Smooth.ofLocalizationSpanTarget _ S cover
    rintro ⟨r,hr⟩
    obtain ⟨A,ra,aa,Z,c,T,f,L,e,_,_,cr⟩ := near r hr
    have finite : Algebra.FiniteType K (Localization.Away r) :=
      Algebra.FiniteType.trans ft (inferInstance : Algebra.FiniteType B (Localization.Away r))
    have h : Algebra.Smooth K (Localization.Away r) :=
      ⟨smooth e.left cr.1,Algebra.FinitePresentation.of_finiteType.mp finite⟩
    have smoothK := RingHom.smooth_algebraMap.mpr h
    rw [IsScalarTower.algebraMap_eq K B (Localization.Away r)] at smoothK
    exact smoothK
  intro k fld s onto
  obtain ⟨r,hr,ρ,rfl⟩ := lift k s
  obtain ⟨A,ra,aa,Z,c,T,f,L,e,_,_,cr⟩ := near r hr
  have : Algebra.FiniteType K (Localization.Away r) :=
    Algebra.FiniteType.trans ft (inferInstance : Algebra.FiniteType B (Localization.Away r))
  exact crossesHere e.left e.right c b e.col cr ρ onto
end ChangeChart

section FiniteInput
variable {H : Rows K q} {t : Laurent α q →+* F}
  {Y : Fin n → Laurent α q} {i₀ p : Fin n} {h : Small K (dimQ q+1)} {j : ℕ}
  {D : List (Frame K n)}

def cols (t : Laurent α q →+* F) (j i : ℕ) :=
  t (column α q i) / t (column α q j)

def rows (t : Laurent α q →+* F) (h g : Small K (dimQ q+1)) :=
  t (Ideal.Quotient.mk (rel α q) g) / t (Ideal.Quotient.mk (rel α q) h)

def sectionData (H : Rows K q) (i₀ : Fin n) (Y : Fin n → Laurent α q)
    (t : Laurent α q →+* F) (h : Small K (dimQ q+1)) (j : ℕ) (p : Fin n)
    (L : Option (List (Frame K n))) :=
  OriginalAt α q i₀ (t.comp (scalar α q)) (fun i => t (Y i)) (cols t j)
    (H.map (rows t h)) p L

/-- It is enough to cover a pivot by one on which its ratio is polynomial
in the base columns. Taking r = p uses only the original-coordinate data. -/
def Source (H : Rows K q) (i₀ : Fin n) (Y : Fin n → Laurent α q)
    (t : Laurent α q →+* F) (h : Small K (dimQ q+1)) (j : ℕ)
    (p : Fin n) (L : Option (List (Frame K n))) : Prop :=
  Ideal.Quotient.mk (rel α q) h ≠ 0 → column α q j ≠ 0 → Y p ≠ 0 →
    ∃ r : Fin n, Y r ≠ 0 ∧ sectionData H i₀ Y t h j r L ∧
      ∀ S : Subring F, (∀ a, t (scalar α q a) ∈ S) →
        (∀ i < dimQ q+1, cols t j i ∈ S) → t (Y p) / t (Y r) ∈ S

def Original (α : K) (q : Request) (H : Rows K q) : Prop :=
  ∃ (n : ℕ) (i₀ : Fin n) (Y : Fin n → Laurent α q), IsUnit (Y i₀) ∧
    ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
    ∀ h ∈ H, ∀ j < dimQ q+1, ∀ p, Source H i₀ Y t h j p none

theorem sourceSelf (it : Function.Injective t)
    (chart : Ideal.Quotient.mk (rel α q) h ≠ 0 → column α q j ≠ 0 → Y p ≠ 0 →
      sectionData H i₀ Y t h j p none) : Source H i₀ Y t h j p none := by
  intro nh nj np
  refine ⟨p,np,chart nh nj np,fun S _ _ => ?_⟩
  rw [div_self ((map_ne_zero_iff t it).mpr np)]
  exact S.one_mem

theorem chooseFrames {σ : K →+* ℂ} (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (unit : IsUnit (Y i₀)) (it : Function.Injective t)
    (old : Source H i₀ Y t h j p none) :
    ∃ D, Source H i₀ Y t h j p (some D) := by
  classical
  have dom : IsDomain (Laurent α q) := Function.Injective.isDomain t it
  by_cases nh : Ideal.Quotient.mk (rel α q) h = 0
  · exact ⟨[],fun n => (n nh).elim⟩
  by_cases nj : column α q j = 0
  · exact ⟨[],fun _ n => (n nj).elim⟩
  by_cases np : Y p = 0
  · exact ⟨[],fun _ _ n => (n np).elim⟩
  obtain ⟨r,nr,⟨A,ring,domain,alg,Z,c,T,ι,ii,s,z,b,v,g,l,cr,_⟩,cover⟩ := old nh nj np
  have ft := finiteGen g
  have dimension : ringKrullDim A ≤ ↑(3:ℕ) := by
    rw [← hd]
    apply insideDim hc it ι ii s
    intro S inc
    apply g S
    · exact fun a => inc _ ⟨scalar α q a,1,by simp,by rw [map_one,mul_one];exact s a⟩
    · intro i hi
      have ne := (map_ne_zero_iff t it).mpr nj
      exact inc _ ⟨_,_,ne,by rw [b i hi,cols,div_mul_cancel₀ _ ne]⟩
    · exact fun i => inc _ ⟨Y i,Y r,(map_ne_zero_iff t it).mpr nr,z i⟩
    intro x hx
    have ne := (map_ne_zero_iff t it).mpr nh
    have m : ι x ∈ H.map (rows t h) := by rw [← v];exact List.mem_map_of_mem hx
    obtain ⟨a,_,e⟩ := List.mem_map.mp m
    exact inc _ ⟨Ideal.Quotient.mk (rel α q) a,_,ne,by rw [← e,rows,div_mul_cancel₀ _ ne]⟩
  have nz : Z i₀ ≠ 0 := by
    intro h0
    have e := z i₀
    rw [h0,map_zero,zero_mul] at e
    exact ((unit.map t).ne_zero e.symm)
  have cross : Crosses K 3 (supp α q c) := hd ▸ cr
  obtain ⟨D,ed⟩ := frames dimension cross Z i₀ nz
  exact ⟨D,fun _ _ _ => ⟨r,nr,⟨A,ring,domain,alg,Z,c,T,ι,ii,s,z,b,v,g,l,cr,
    fun _ eq => by cases eq; exact ed⟩,cover⟩⟩

theorem sourceMono {E : List (Frame K n)} (sub : D ⊆ E)
    (old : Source H i₀ Y t h j p (some D)) : Source H i₀ Y t h j p (some E) := by
  intro nh nj np
  obtain ⟨r,nr,chart,cov⟩ := old nh nj np
  exact ⟨r,nr,enlarge sub chart,cov⟩

theorem combineFrames {ι : Type} (I : List ι) (P : ι → List (Frame K n) → Prop)
    (mono : ∀ i D E, D ⊆ E → P i D → P i E) (choose : ∀ i ∈ I, ∃ D, P i D) :
    ∃ D, ∀ i ∈ I, P i D := by
  induction I with
  | nil => exact ⟨[],by simp⟩
  | cons i l ih =>
    obtain ⟨D,d⟩ := choose i List.mem_cons_self
    obtain ⟨E,e⟩ := ih (fun j h => choose j (List.mem_cons_of_mem _ h))
    refine ⟨D++E,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact mono _ D _ (fun _ h => List.mem_append_left _ h) d
    exact mono _ E _ (fun _ h => List.mem_append_right _ h) (e j h)

theorem simultaneous {σ : K →+* ℂ} (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (unit : IsUnit (Y i₀)) (it : Function.Injective t)
    (old : ∀ h ∈ H, ∀ j < dimQ q+1, ∀ p, Source H i₀ Y t h j p none) :
    ∃ D, ∀ h ∈ H, ∀ j < dimQ q+1, ∀ p, Source H i₀ Y t h j p (some D) := by
  apply combineFrames H _ (fun _ _ _ sub m j hj p => sourceMono sub (m j hj p))
  intro h hh
  simp only [← List.mem_range]
  apply combineFrames (List.range (dimQ q+1)) _ (fun _ _ _ sub m p => sourceMono sub (m p))
  intro j hj
  obtain ⟨D,d⟩ := combineFrames (List.finRange n)
    (fun p D => Source H i₀ Y t h j p (some D))
    (fun _ _ _ sub => sourceMono sub)
    (fun p _ => chooseFrames hc hd unit it (old h hh j (List.mem_range.mp hj) p))
  exact ⟨D,fun p => d p (by simp)⟩

theorem generatedOpen (H : Rows K q) (Y : Fin n → Laurent α q) (t : Laurent α q →+* F)
    (h : Small K (dimQ q+1)) (j : ℕ) (z : Laurent α q) (nz : t z ≠ 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra K B)
      (W : Fin n → B) (b : ℕ → B) (V : Small K (dimQ q+1) → B) (ι : B →+* F),
      Function.Injective ι ∧ (∀ a, ι (algebraMap K B a) = t (scalar α q a)) ∧
      (∀ i, ι (W i)*t z = t (Y i)) ∧ (∀ i < dimQ q+1, ι (b i) = cols t j i) ∧
      (∀ a ∈ H, ι (V a) = rows t h a) ∧ Gen K W b (dimQ q+1) (H.map V) := by
  classical
  let sc := t.comp (scalar α q)
  let L := fun i => t (Y i) / t z
  let X : Set F := {x | (∃ a, sc a = x) ∨ (∃ i < dimQ q+1, cols t j i = x) ∨
    (∃ i, L i = x) ∨ (∃ a ∈ H, rows t h a = x)}
  let B := Subring.closure X
  let g : K →+* B := sc.codRestrict B (fun a => Subring.subset_closure (Or.inl ⟨a,rfl⟩ : sc a ∈ X))
  let : Algebra K B := g.toAlgebra
  let W : Fin n → B := fun i => ⟨L i,Subring.subset_closure (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)) : L i ∈ X)⟩
  let b : ℕ → B := fun i => if hi : i < dimQ q+1 then
    ⟨cols t j i,Subring.subset_closure (Or.inr (Or.inl ⟨i,hi,rfl⟩) : cols t j i ∈ X)⟩ else 0
  let V : Small K (dimQ q+1) → B := fun a => if ha : a ∈ H then
    ⟨rows t h a,Subring.subset_closure (Or.inr (Or.inr (Or.inr ⟨a,ha,rfl⟩)) : rows t h a ∈ X)⟩ else 0
  have cb (i) (hi : i < dimQ q+1) : B.subtype (b i) = cols t j i := by simp only [b,dite_eq_left hi];rfl
  have cv (a) (ha : a ∈ H) : B.subtype (V a) = rows t h a := by simp [V,ha]
  refine ⟨B,inferInstance,inferInstance,inferInstance,W,b,V,B.subtype,Subtype.val_injective,
    fun _ => rfl,fun i => div_mul_cancel₀ _ nz,cb,cv,?_⟩
  intro S co c w v x
  have sub : B ≤ S.map B.subtype := by
    apply Subring.closure_le.mpr
    rintro a (⟨r,rfl⟩|⟨i,hi,rfl⟩|⟨i,rfl⟩|⟨k,hk,rfl⟩)
    · exact ⟨_,co r,rfl⟩
    · exact ⟨_,c i hi,cb _ hi⟩
    · exact ⟨_,w i,rfl⟩
    exact ⟨_,v _ (List.mem_map_of_mem hk),cv _ hk⟩
  obtain ⟨y,hy,he⟩ := sub x.property
  exact (Subtype.ext he : y = x) ▸ hy

theorem denominator (it : Function.Injective t)
    (old : ∀ p, Source H i₀ Y t h j p (some D))
    (nh : Ideal.Quotient.mk (rel α q) h ≠ 0) (nj : column α q j ≠ 0) :
    R31Incidence71.Opens H D i₀ Y t h j := by
  intro z hz zn
  have nz := (map_ne_zero_iff t it).mpr zn
  have nr := (map_ne_zero_iff t it).mpr nh
  have nc := (map_ne_zero_iff t it).mpr nj
  obtain ⟨B,ring,dom,alg,W,b,V,ι,ii,sc,ew,eb,ev,gen⟩ := generatedOpen H Y t h j z nz
  let c := t.comp (scalar α q)
  let X := fun i => t (Y i)
  have line : ∃ u, lin c X u = t z := by
    have form : ∃ u, z = lin (scalar α q) Y u := by
      rcases hz with e|m
      · exact ⟨fun i => if i = i₀ then 1 else 0,
          by simp [lin,e,apply_ite (scalar α q),ite_mul]⟩
      exact m
    obtain ⟨u,rfl⟩ := form
    exact ⟨u,(R31Incidence71.linearImage t Y u).symm⟩
  obtain ⟨u,line⟩ := line
  have norm : lin (algebraMap K B) W u = 1 := by
    apply ii
    rw [map_one]
    apply mul_right_cancel₀ nz
    rw [one_mul]
    exact (R31Incidence71.linearMapValue (s := c) sc ew u).trans line
  let S := {w | ∃ p, w = W p ∧ HasChart α q i₀ D c X (cols t j) (H.map (rows t h)) p}
  have cover : Ideal.span S = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← norm]
    apply Ideal.sum_mem
    intro p _
    apply Ideal.mul_mem_left
    by_cases np : Y p = 0
    · have zero : W p = 0 := ii (mul_right_cancel₀ nz (by rw [ew,np,map_zero,map_zero,zero_mul]))
      rw [zero]
      exact (Ideal.span S).zero_mem
    obtain ⟨r,yr,chart,poly⟩ := old p nh nj np
    have tr := (map_ne_zero_iff t it).mpr yr
    have mem : W r ∈ Ideal.span S := Ideal.subset_span ⟨r,rfl,tr,chart⟩
    obtain ⟨a,ha⟩ := poly ι.range (fun a => ⟨_,sc a⟩) (fun i hi => ⟨_,eb i hi⟩)
    have factor : W p = a*W r := by
      apply ii
      apply mul_right_cancel₀ nz
      rw [ew,map_mul,ha,mul_assoc,ew,div_mul_cancel₀ _ tr]
    rw [factor]
    exact Ideal.mul_mem_left _ _ mem
  have et : (H.map V).map ι = H.map (rows t h) := by
    rw [List.map_map]
    exact List.map_inj_left.mpr ev
  obtain ⟨localData,cross⟩ := change (sc := c) (D := D) ι ii sc ew eb et gen line nz cover
  exact ⟨B,ring,dom,alg,W,b,V,ι,ii,sc,ew,fun i hi => by rw [eb i hi,cols,div_mul_cancel₀ _ nc],
    fun a ha => by rw [ev a ha,rows,div_mul_cancel₀ _ nr],localData,cross⟩

/-- No new choice of field, distinguished section or original tuple. -/
theorem sameTuple {σ : K →+* ℂ} (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (unit : IsUnit (Y i₀)) (it : Function.Injective t)
    (old : ∀ h ∈ H, ∀ j < dimQ q+1, ∀ p, Source H i₀ Y t h j p none) :
    ∃ D, ∀ h ∈ H, ∀ j < dimQ q+1, Ideal.Quotient.mk (rel α q) h ≠ 0 → column α q j ≠ 0 →
      R31Incidence71.Opens H D i₀ Y t h j := by
  obtain ⟨D,m⟩ := simultaneous hc hd unit it old
  exact ⟨D,fun h hh j hj => denominator it (m h hh j hj)⟩

theorem supply {σ : K →+* ℂ} (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (old : Original α q H) : R31Incidence71.Supply α q H := by
  obtain ⟨n,i₀,Y,unit,F,fld,t,it,source⟩ := old
  obtain ⟨D,all⟩ := sameTuple hc hd unit it source
  exact ⟨n,D,i₀,Y,unit,F,fld,t,it,fun h hh z hz j hj nh nz nj => all h hh j hj nh nj z hz nz⟩

theorem forget (full : R31Incidence71.Supply α q H) : Original α q H := by
  obtain ⟨n,D,i₀,Y,unit,F,fld,t,it,all⟩ := full
  refine ⟨n,i₀,Y,unit,F,fld,t,it,?_⟩
  intro h hh j hj p
  apply sourceSelf it
  intro nh nj np
  obtain ⟨A,r,d,a,Z,c,T,i,ii,sc,ez,ec,et,loc,cr⟩ :=
    all h hh (Y p) (R31Incidence71.originalDenom i₀ p Y) j hj nh np nj
  refine ⟨A,r,d,a,Z,c,H.map T,i,ii,sc,ez,?_,?_,loc.1,?_,cr,fun _ h => by cases h⟩
  · intro m hm
    exact (eq_div_iff ((map_ne_zero_iff t it).mpr nj)).mpr (ec m hm)
  · rw [List.map_map]
    exact List.map_inj_left.mpr (fun g hg =>
      (eq_div_iff ((map_ne_zero_iff t it).mpr nh)).mpr (et g hg))
  intro k fld s
  obtain ⟨v,l,_⟩ := loc.2 k s
  exact ⟨v,l⟩

theorem guarded (old : Guarded @Original) : Guarded @R31Incidence71.Supply := by
  intro f a aw st req bad hd ns nb o act nz
  let := o.fld
  let := o.nf
  obtain ⟨first,second⟩ := old f a aw st req bad hd ns nb act nz
  exact ⟨fun c eq prep => supply o.input.isolated hd (first c eq prep),
    fun miss => supply o.input.isolated hd (second miss)⟩

theorem equivalence : Guarded @Original ↔ Guarded @R31Incidence71.Supply := by
  refine ⟨guarded,?_⟩
  intro h f a aw st req bad hd ns nb o act nz
  let := o.fld
  obtain ⟨first,second⟩ := h f a aw st req bad hd ns nb act nz
  exact ⟨fun c eq prep => forget (first c eq prep),fun miss => forget (second miss)⟩

end FiniteInput
end R31Supply72
end
