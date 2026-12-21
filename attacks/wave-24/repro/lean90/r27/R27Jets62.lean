import R27Blowup60

noncomputable section
namespace Origin62
namespace Jets
open scoped nonZeroDivisors
variable {R S : Type} [CommRing R] [CommRing S] {k L : ℕ}

abbrev cut (u : R) (D : ℕ) := Ideal.span {u^D}
abbrev trunc (u : R) (D : ℕ) := Ideal.Quotient.mk (cut u D)
abbrev undivided (u : R) (k : ℕ) (I : Ideal R) := cut u k * I
abbrev image (u : R) (D : ℕ) (I : Ideal R) := I.map (trunc u D)

variable {u : R} {v : S} {D : ℕ} {I : Ideal R} {J : Ideal S}

theorem precision (h : u ∈ R⁰) (le : k ≤ D) (r : R) :
    u^k*r ∈ undivided u k I ⊔ cut u D ↔ r ∈ I ⊔ cut u (D-k) := by
  have eq : undivided u k I ⊔ cut u D = cut u k * (I ⊔ cut u (D-k)) := by
    unfold undivided cut
    rw [Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,← pow_add,Nat.add_sub_of_le le]
  rw [eq,cut,Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨z,hz,he⟩
    rwa [← (mul_cancel_left_mem_nonZeroDivisors (pow_mem h k)).mp he]
  exact fun hr => ⟨_,hr,rfl⟩

theorem lower (h : u ∈ R⁰) (le : k ≤ L) (mem : u^L ∈ undivided u k I) :
    cut u (L-k) ≤ I := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  obtain ⟨z,hz,e⟩ := Ideal.mem_span_singleton_mul.mp mem
  have eq : u^k * u^(L-k) = u^L := by rw [← pow_add,Nat.add_sub_of_le le]
  exact ((mul_cancel_left_mem_nonZeroDivisors (pow_mem h k)).mp (e.trans eq.symm)) ▸ hz

theorem cut_le (u : R) {i j : ℕ} (h : i ≤ j) : cut u j ≤ cut u i :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow u h))

theorem detect (h : u ∈ R⁰) (le : k ≤ L) (mem : u^L ∈ undivided u k I)
    (z : R ⧸ cut u (L+1)) :
    z ∈ image u (L+1) I ↔
      (trunc u (L+1) u)^k*z ∈ image u (L+1) (undivided u k I) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  have low := lower h le mem
  have h₁ : cut u (L+1) ≤ I := (cut_le u (by omega : L-k ≤ L+1)).trans low
  have h₂ : cut u (L+1-k) ≤ I := (cut_le u (by omega : L-k ≤ L+1-k)).trans low
  change trunc u (L+1) r ∈ _ ↔ _ * trunc u (L+1) r ∈ _
  rw [← map_pow,← map_mul]
  change r ∈ Ideal.comap _ (image u (L+1) I) ↔ u^k*r ∈ Ideal.comap _ (image u (L+1) _)
  unfold image trunc
  rw [Ideal.comap_map_quotientMk,Ideal.comap_map_quotientMk,sup_eq_right.mpr h₁,sup_comm (cut u (L+1)),
    precision h (by omega : k ≤ L+1),sup_eq_left.mpr h₂]

theorem transfer (hu : u ∈ R⁰) (hv : v ∈ S⁰) (le : k ≤ L)
    (old : u^L ∈ undivided u k I) (new : v^L ∈ undivided v k J)
    (e : (R ⧸ cut u (L+1)) ≃+* (S ⧸ cut v (L+1)))
    (he : e (trunc u (L+1) u) = trunc v (L+1) v)
    (pair : image v (L+1) (undivided v k J) =
      Ideal.map e.toRingHom (image u (L+1) (undivided u k I))) :
    image v (L+1) J = Ideal.map e.toRingHom (image u (L+1) I) := by
  have maptest (T : Ideal (R ⧸ cut u (L+1))) (r : R ⧸ cut u (L+1)) :
      e r ∈ Ideal.map e.toRingHom T ↔ r ∈ T := by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨s,hs,eq⟩ => e.injective eq ▸ hs,fun h => ⟨r,h,rfl⟩⟩
  ext z
  obtain ⟨r,rfl⟩ := e.surjective z
  rw [maptest,detect hu le old,detect hv le new,← he,← map_pow,← map_mul,pair,maptest]

def compare (hu : u ∈ R⁰) (hv : v ∈ S⁰) (le : k ≤ L)
    (old : u^L ∈ undivided u k I) (new : v^L ∈ undivided v k J)
    (e : (R ⧸ cut u (L+1)) ≃+* (S ⧸ cut v (L+1)))
    (he : e (trunc u (L+1) u) = trunc v (L+1) v)
    (pair : image v (L+1) (undivided v k J) =
      Ideal.map e.toRingHom (image u (L+1) (undivided u k I))) : (R ⧸ I) ≃+* (S ⧸ J) :=
  let h := (cut_le u (by omega : L-k ≤ L+1)).trans (lower hu le old)
  let g := (cut_le v (by omega : L-k ≤ L+1)).trans (lower hv le new)
  (DoubleQuot.quotQuotEquivQuotOfLE h).symm.trans
    ((Ideal.quotientEquiv _ _ e (transfer hu hv le old new e he pair)).trans
      (DoubleQuot.quotQuotEquivQuotOfLE g))

theorem stabilize (M I : Ideal R) (fg : M.FG) (rad : M ≤ I.jacobson)
    (h : M^L ≤ I ⊔ M^(L+1)) : M^L ≤ I := by
  let π := Ideal.Quotient.mk I
  have a : M.map π ≤ (⊥ : Ideal (R ⧸ I)).jacobson := by
    have b := Ideal.map_mono (f := π) rad
    rw [Ideal.map_jacobson_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]),Ideal.map_quotient_self] at b
    exact b
  have c := Ideal.map_mono (f := π) h
  rw [Ideal.map_sup,Ideal.map_quotient_self,pow_succ',Ideal.map_mul] at c
  have t : Ideal.map π (M^L) ≤ ⊥ :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (fg.pow.map π) a c
  have e := (Ideal.map_eq_bot_iff_le_ker π).mp (bot_unique t)
  rwa [Ideal.mk_ker] at e

open Polynomial Blowup60

theorem dividedPower {u : R} {p z q w : R[X]}
    (h : C u ^ L ∈ Ideal.span {p,z}) (e : chart u p = C (u^k) * q)
    (g : chart u z = C (u^k) * w) :
    C u ^ L ∈ undivided (C u) k (Ideal.span {q,w}) := by
  let m := compRingHom (C u * X)
  have b := Ideal.mem_map_of_mem m h
  have ep : m p = C (u^k) * q := e
  have ez : m z = C (u^k) * w := g
  have ec : m (C u) = C u := C_comp
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,ep,ez,map_pow m,ec,map_pow] at b
  refine (show Ideal.span {(C u)^k * q,(C u)^k * w} ≤ undivided (C u) k (Ideal.span {q,w})
    from Ideal.span_le.mpr ?_) b
  rintro x (rfl|rfl)
  · exact Ideal.mem_span_singleton_mul.mpr ⟨q,Ideal.subset_span (by simp),rfl⟩
  · exact Ideal.mem_span_singleton_mul.mpr ⟨w,Ideal.subset_span (by simp),rfl⟩

theorem finiteQuot {p : R[X]} (hp : p.Monic) {M : Ideal R[X]} (mem : p ∈ M) :
    Module.Finite R (R[X] ⧸ M) := by
  let h : Ideal.span {p} ≤ M := (Ideal.span_singleton_le_iff_mem M).mpr mem
  have : Module.Finite R (R[X] ⧸ Ideal.span {p}) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hp).basis
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ R h).toLinearMap
    (Ideal.Quotient.factor_surjective h)

theorem modParam [IsDomain R] (hu : u ≠ 0) {p : R[X]} (hp : p.Monic)
    (deg : p.natDegree = k) (order : p ∈ centre u ^ k) : C u ∣ p-X^k := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rw [coeff_sub,coeff_X_pow]
  by_cases e : k = i
  · subst i
    simp [← deg,hp.coeff_natDegree]
  simp only [Ne.symm e,ite_false,sub_zero]
  by_cases hi : i < k
  · exact (dvd_pow_self u (by omega : k-i ≠ 0)).trans (lowerCoeff hu (divide order) hi.le)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
  exact dvd_zero _

variable {K : Type} [Field K]

theorem oldRadical {p z : (PowerSeries K)[X]} (hp : p.Monic) (deg : p.natDegree = k)
    (order : p ∈ centre PowerSeries.X ^ k) :
    centre (PowerSeries.X : PowerSeries K) ≤ (Ideal.span {p,z}).jacobson := by
  refine le_sInf ?_
  intro M hM
  obtain ⟨le,hm⟩ := hM
  have mp : p ∈ M := le (Ideal.subset_span (by simp))
  have hfin := finiteQuot hp mp
  have hi : (algebraMap (PowerSeries K) ((PowerSeries K)[X] ⧸ M)).IsIntegral :=
    fun r => Algebra.IsIntegral.isIntegral r
  let _ := Ideal.Quotient.field M
  have mm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hi ⊥
  have hu : C PowerSeries.X ∈ M := by
    have h : PowerSeries.X ∈ Ideal.comap
        (algebraMap (PowerSeries K) ((PowerSeries K)[X] ⧸ M)) ⊥ := by
      rw [IsLocalRing.eq_maximalIdeal mm,PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.subset_span (by simp)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  apply Ideal.span_le.mpr
  rintro t (rfl|rfl)
  · exact hu
  · have diff := Ideal.mem_of_dvd M (modParam PowerSeries.X_ne_zero hp deg order) hu
    exact hm.isPrime.mem_of_pow_mem k ((M.sub_mem_iff_right mp).mp diff)

theorem preparedCut {p z : (PowerSeries K)[X]} (hp : p.Monic) (deg : p.natDegree = k)
    (order : p ∈ centre PowerSeries.X ^ k)
    (jet : centre PowerSeries.X ^ L ≤ Ideal.span {p,z} ⊔ centre PowerSeries.X ^ (L+1)) :
    centre PowerSeries.X ^ L ≤ Ideal.span {p,z} :=
  stabilize _ _ (Submodule.fg_span (Set.toFinite _)) (oldRadical hp deg order) jet

def before {p z : (PowerSeries K)[X]} (hp : p.Monic) (deg : p.natDegree = k)
    (order : p ∈ centre PowerSeries.X ^ k)
    (jet : centre PowerSeries.X ^ L ≤ Ideal.span {p,z} ⊔ centre PowerSeries.X ^ (L+1))
    {M : Ideal R} (cutoff : M ^ L ≤ I)
    (e : (R ⧸ M ^ (L+1)) ≃+* ((PowerSeries K)[X] ⧸ centre PowerSeries.X ^ (L+1)))
    (pair : Ideal.map (Ideal.Quotient.mk _) (Ideal.span {p,z}) =
      Ideal.map e.toRingHom (Ideal.map (Ideal.Quotient.mk _) I)) :
    (R ⧸ I) ≃+* pairRing p z :=
  let h := (Ideal.pow_le_pow_right (show L ≤ L+1 by omega)).trans cutoff
  let g := (Ideal.pow_le_pow_right (show L ≤ L+1 by omega)).trans (preparedCut hp deg order jet)
  (DoubleQuot.quotQuotEquivQuotOfLE h).symm.trans
    ((Ideal.quotientEquiv _ _ e pair).trans (DoubleQuot.quotQuotEquivQuotOfLE g))

def after {p z q w : (PowerSeries K)[X]} (hp : p.Monic) (deg : p.natDegree = k)
    (order : p ∈ centre PowerSeries.X ^ k)
    (jet : centre PowerSeries.X ^ L ≤ Ideal.span {p,z} ⊔ centre PowerSeries.X ^ (L+1))
    (eq₁ : chart PowerSeries.X p = C (PowerSeries.X ^ k) * q)
    (eq₂ : chart PowerSeries.X z = C (PowerSeries.X ^ k) * w)
    (hr : u ∈ R⁰) (le : k ≤ L) (cutoff : u^L ∈ undivided u k I)
    (e : (R ⧸ cut u (L+1)) ≃+* ((PowerSeries K)[X] ⧸ cut (C PowerSeries.X) (L+1)))
    (he : e (trunc u (L+1) u) = trunc (C PowerSeries.X) (L+1) (C PowerSeries.X))
    (pair : image (C PowerSeries.X) (L+1) (undivided (C PowerSeries.X) k (Ideal.span {q,w})) =
      Ideal.map e.toRingHom (image u (L+1) (undivided u k I))) :
    (R ⧸ I) ≃+* pairRing q w := by
  have hu : C PowerSeries.X ^ L ∈ Ideal.span {p,z} :=
    preparedCut hp deg order jet (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
  exact compare hr (mem_nonZeroDivisors_of_ne_zero (C_ne_zero.mpr PowerSeries.X_ne_zero))
    le cutoff (dividedPower hu eq₁ eq₂) e he pair

theorem shortJet :
    let r := PowerSeries.X (R := ℚ)
    let M := centre r
    C r ^ 5 ∈ M ^ 5 ∧ C r ^ 5 ∉ Ideal.span ({X} : Set (PowerSeries ℚ)[X]) ∧
    C r ^ 5 ∉ M ^ 6 := by
  intro r M
  have nr : r ≠ 0 := PowerSeries.X_ne_zero
  refine ⟨Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _,?_,?_⟩
  · rw [Ideal.mem_span_singleton,Polynomial.X_dvd_iff]
    rw [← map_pow,coeff_C_zero]
    exact pow_ne_zero _ nr
  · intro hi
    have hv := divide hi
    rw [← map_pow,chart,C_comp] at hv
    have h := (C_dvd_iff_dvd_coeff _ _).mp hv 0
    rw [coeff_C_zero] at h
    rw [pow_succ] at h
    have unit := (mul_dvd_mul_iff_left (pow_ne_zero 5 nr)).mp
      (show r^5 * r ∣ r^5 * 1 by rwa [mul_one])
    have mem : r ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.subset_span (by simp [r])
    exact mem (isUnit_of_dvd_one unit)
end Jets
end Origin62
