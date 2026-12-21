import R31Endpoint67
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Newton67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Join65 (Roots Children Result)
open R31Faces66
open R31Disc57

variable {K F : Type} [Field K] [Field F] {d m : ℕ} {B : Fin m → Lat d}
  {g : RingP K} {w : Fin m} {q : Request} {s : Spec} {v : Pivot}
  {α : K} {σ : K →+* ℂ}

abbrev Counts (d : ℕ) := Fin d → ℕ
def up (a : Counts d) : Lat d := fun i => (a i : ℤ)
def down (a : Lat d) : Counts d := fun i => (a i).toNat
theorem up_down {a : Lat d} (ha : 0 ≤ a) : up (down a) = a :=
  funext fun i => Int.toNat_of_nonneg (ha i)
theorem up_inj : Function.Injective (up (d := d)) := by
  intro a b h
  funext i
  exact Int.ofNat_inj.mp (congrFun h i)
def axis (i : Fin d) : Lat d := Pi.single i 1

theorem basis_sum (a : Lat d) : ∑ i, a i • axis i = a := by
  ext k
  simp [Finset.sum_apply,axis,Pi.single_apply,mul_ite]

theorem transform (L : Lat d ≃ₗ[ℤ] Lat d) (a : Lat d) (j : Fin d) :
    L a j = ∑ i, a i * L (axis i) j := by
  have h := congrArg (fun z => L z j) (basis_sum a)
  simpa only [map_sum,LinearEquiv.map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using h.symm

section Products
variable {A : Type} [CommRing A] {C' : Type} [CommRing C']

def mono (x : Fin d → A) (a : Counts d) := ∏ i, x i ^ a i
theorem map_mono (r : A →+* C') (x : Fin d → A) (a : Counts d) :
    r (mono x a) = mono (fun i => r (x i)) a := by simp [mono,map_prod]
theorem mono_add (x : Fin d → A) (a b : Counts d) :
    mono x (a+b) = mono x a * mono x b := by
  simp [mono,pow_add,Finset.prod_mul_distrib]
theorem mono_scale (s : A) (x : Fin d → A) (a : Counts d) :
    mono (fun i => s * x i) a = s ^ (∑ i, a i) * mono x a := by
  simp [mono,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
theorem mono_axis (x : Fin d → A) (i : Fin d) : mono x (down (axis i)) = x i := by
  unfold mono
  rw [Fintype.prod_eq_single i]
  · simp [down,axis]
  intro k hk
  simp [down,axis,Pi.single_eq_of_ne hk]
theorem mono_zero (x : Fin d → A) : mono x (down 0) = 1 := by simp [mono,down]

def chi (x : Fin d → F) (a : Lat d) := ∏ i, x i ^ a i
theorem chi_nz {x : Fin d → F} (h : ∀ i, x i ≠ 0) (a : Lat d) : chi x a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h i)
theorem chi_up (x : Fin d → F) (a : Counts d) : chi x (up a) = mono x a := by
  simp [chi,up,mono]
theorem chi_add {x : Fin d → F} (h : ∀ i, x i ≠ 0) (a b : Lat d) :
    chi x (a + b) = chi x a * chi x b := by
  simp only [chi,Pi.add_apply,zpow_add₀ (h _),Finset.prod_mul_distrib]
theorem chi_sub {x : Fin d → F} (h : ∀ i, x i ≠ 0) (a b : Lat d) :
    chi x (a - b) = chi x a / chi x b := by
  apply (eq_div_iff (chi_nz h b)).mpr
  rw [← chi_add h,sub_add_cancel]
theorem chi_axis (x : Fin d → F) (i : Fin d) : chi x (axis i) = x i := by
  unfold chi
  rw [Fintype.prod_eq_single i]
  · simp [axis]
  intro k hk
  simp [axis,Pi.single_eq_of_ne hk]
theorem chi_smul (x : Fin d → F) (a : Lat d) (n : ℤ) :
    chi x (n • a) = chi x a ^ n := by
  unfold chi
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,zpow_mul]
theorem chi_sum {ι : Type} {x : Fin d → F} (h : ∀ i, x i ≠ 0)
    (S : Finset ι) (a : ι → Lat d) :
    chi x (∑ i ∈ S, a i) = ∏ i ∈ S, chi x (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chi]
  | @insert j S hj ih => rw [Finset.sum_insert hj,Finset.prod_insert hj,chi_add h,ih]

def pull (x : Fin d → F) (L : Lat d ≃ₗ[ℤ] Lat d) (i : Fin d) := chi x (L (axis i))
theorem pull_chi {x : Fin d → F} (h : ∀ i, x i ≠ 0) (L : Lat d ≃ₗ[ℤ] Lat d) (a : Lat d) :
    chi (pull x L) a = chi x (L a) := by
  have he : L a = ∑ i, a i • L (axis i) := by
    simpa only [map_sum,LinearEquiv.map_smul] using (congrArg L (basis_sum a)).symm
  rw [he,chi_sum h]
  simp only [chi_smul]
  rfl

def Bounded (d : ℕ) (a : R31Faces66.Power) := a.support ⊆ Finset.range d
theorem bound_word {t : Words} (h : ∀ i ∈ t, i < d) : Bounded d (expo t) := by
  intro i hi
  have hn := Finsupp.mem_support_iff.mp hi
  rw [expo_apply] at hn
  exact Finset.mem_range.mpr (h _ (by by_contra e; exact hn (List.count_eq_zero.mpr e)))

theorem eval_chi {a : R31Faces66.Power} (ha : Bounded d a) (x : ℕ → F) :
    a.prod (fun i n => x i ^ n) = chi (fun i : Fin d => x i.val) (cutExp d a) := by
  rw [Finsupp.prod_of_support_subset _ ha _ (by simp)]
  simp only [chi,cutExp,zpow_natCast]
  exact (Fin.prod_univ_eq_prod_range (fun i => x i ^ a i) d).symm

theorem support_word {p : Poly} {a : R31Faces66.Power} (ha : a ∈ (readP α p).support) :
    ∃ t ∈ p, expo t.1 = a := by
  classical
  by_contra! no
  apply mem_support_iff.mp ha
  clear ha
  induction p with
  | nil => rfl
  | cons t p ih =>
    have hn := no t List.mem_cons_self
    have hz := ih (fun z h => no z (List.mem_cons_of_mem t h))
    change (monomial (expo t.1) (t.2.eval α) + readP α p).coeff a = 0
    simp [coeff_monomial,hn,hz]
theorem graph_bound {p : Poly} (hp : Fits d p) {a : R31Faces66.Power}
    (ha : a ∈ (readP α p).support) : Bounded d a := by
  obtain ⟨t,ht,rfl⟩ := support_word ha
  exact bound_word (hp _ ht).1

theorem hom_monomial (r : RingP K →+* F) (a : R31Faces66.Power) (c : K) :
    r (monomial a c) = r (C c) * a.prod (fun i n => r (X i) ^ n) := by
  have he : r = eval₂Hom (r.comp C) (fun i => r (X i)) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  exact (DFunLike.congr_fun he (monomial a c)).trans (eval₂Hom_monomial _ _ _ _)

theorem word_chi (r : RingP K →+* F) {t : Words} (h : ∀ i ∈ t, i < d) :
    r (monW K t) = chi (fun i : Fin d => r (X i.val)) (cutExp d (expo t)) := by
  have e := hom_monomial r (expo t) 1
  rw [word_eval,map_one,one_mul,map_one,one_mul,eval_chi (bound_word h)] at e
  exact e

theorem columns_bounded {W : List Words} (hw : Legal q W) {t : Words}
    (ht : t ∈ columns q W) : ∀ i ∈ t, i < dimQ q := by
  obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp ht
  rcases List.mem_cons.mp h with rfl | h
  · exact hw.2 _ hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  intro i hi
  rcases List.mem_append.mp hi with h'|h'
  · exact hw.2 z hz _ h'
  obtain rfl := List.mem_singleton.mp h'
  exact List.mem_range.mp hj

theorem at_column {W : List Words} (hw : Legal q W)
    (eq : (embedP q s).map (readP α) = (columns q W).map (monW K))
    (r : RingP K →+* F) (j : Fin (columns q W).length) :
    U r α q s j = chi (fun i : Fin (dimQ q) => r (X i.val))
      (beta (dimQ q) (columns q W) j) := by
  have len : (embedP q s).length = (columns q W).length := by
    simpa using congrArg List.length eq
  have hj : j.val < (embedP q s).length := len.symm ▸ j.isLt
  have he : readP α (getP (embedP q s) j.val) = monW K ((columns q W).get j) := by
    have h := congrArg (fun l => l[j.val]?) eq
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem j.isLt,
      Option.map_some,Option.some.injEq] at h
    simpa [getP,List.getElem?_eq_getElem hj] using h
  rw [U,atT,he]
  exact word_chi r (columns_bounded hw (List.get_mem _ _))
end Products


/-- The image of the finite head inclusion, used only for the ambient width test. -/
def Head (K : Type) [Field K] (m : ℕ) : Subring (RingP K) :=
  (rename (Fin.val : Fin m → ℕ) (R := K)).toRingHom.range

theorem headX (i : Fin m) : (X i.val : RingP K) ∈ Head K m :=
  ⟨X i,by simp⟩
theorem headC (c : K) : (C c : RingP K) ∈ Head K m := ⟨C c,by simp⟩
theorem headMono {x : Fin d → RingP K} (h : ∀ i, x i ∈ Head K m) (a : Counts d) :
    mono x a ∈ Head K m :=
  (Head K m).prod_mem fun i _ => (Head K m).pow_mem (h i) _
theorem listProd {A : Type} [CommRing A] (J : Finset (Fin m)) (f : Fin m → A) :
    (J.toList.map f).prod = ∏ j ∈ J, f j := by
  rw [← List.prod_toFinset f J.nodup_toList,Finset.toList_toFinset]

namespace Fan
variable (t : Fan g B w)
def a (j : Fin m) := down (t.N (B j - B t.v))
def c (p : R31Faces66.Power) := down (t.N (cutExp d p - cutExp d t.b))
theorem upA (j : Fin m) : up (t.a j) = t.N (B j - B t.v) := up_down (t.slots j)
theorem upC {p : R31Faces66.Power} (hp : p ∈ g.support) :
    up (t.c p) = t.N (cutExp d p - cutExp d t.b) := up_down (t.graph p hp)
def S : RingP K := X t.v.val
def axisX (i : Fin d) : RingP K := X (t.e i).val
def invS : RingP K := t.S ^ (t.u t.v - 1) *
  ∏ j ∈ Finset.univ.erase t.v, (X j.val : RingP K) ^ t.u j
def Z (i : Fin d) := t.axisX i * t.invS

theorem S_mem : t.S ∈ Head K m := headX t.v
theorem Z_mem (i : Fin d) : t.Z i ∈ Head K m := by
  exact (Head K m).mul_mem (headX (t.e i)) ((Head K m).mul_mem
    ((Head K m).pow_mem t.S_mem _) ((Head K m).prod_mem fun j _ =>
      (Head K m).pow_mem (headX j) _))

def retained := insert t.v (Finset.univ.image t.e)
def extra : Finset (Fin m) := Finset.univ \ t.retained
def deg (j : Fin m) := ∑ i, t.a j i
def eqn (j : Fin m) : RingP K :=
  if t.deg j = 0 then X j.val - t.S
  else t.S ^ (t.deg j - 1) * X j.val - mono t.axisX (t.a j)
def rows : List (RingP K) := (X w.val - 1) :: t.extra.toList.map t.eqn
theorem count : t.rows.length + d = m := by
  have hs : t.v ∉ Finset.univ.image t.e := by
    simp only [Finset.mem_image,not_exists]
    exact fun i h => t.sep i h.2
  have he := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ t.retained)
  have hr : t.retained.card = d+1 := by
    rw [retained,Finset.card_insert_of_notMem hs,Finset.card_image_of_injective _ t.e.injective]
    simp
  rw [hr,Finset.card_univ,Fintype.card_fin] at he
  simp only [rows,extra,List.length_cons,List.length_map,Finset.length_toList]
  omega

theorem rows_mem (p : RingP K) (hp : p ∈ t.rows) : p ∈ Head K m := by
  rcases List.mem_cons.mp hp with rfl | h
  · exact (Head K m).sub_mem (headX w) (Head K m).one_mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  unfold eqn
  split
  · exact (Head K m).sub_mem (headX j) t.S_mem
  exact (Head K m).sub_mem
    ((Head K m).mul_mem ((Head K m).pow_mem t.S_mem _) (headX j))
    (headMono (fun i => headX (t.e i)) _)

variable {A : Type} [CommRing A]
theorem deg_zero {j : Fin m} (h : t.deg j = 0) (x : Fin d → A) : mono x (t.a j) = 1 := by
  have hx (i : Fin d) : t.a j i = 0 := by
    have hle : t.a j i ≤ t.deg j := Finset.single_le_sum (f := t.a j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  simp [mono,hx]

theorem equation (r : RingP K →+* A) {z : Fin d → A}
    (he : ∀ i, r (t.axisX i) = r t.S * z i) (hu : IsUnit (r t.S)) (j : Fin m) :
    r (t.eqn j) = 0 ↔ r (X j.val) = r t.S * mono z (t.a j) := by
  unfold eqn
  split
  next h => rw [map_sub,sub_eq_zero,t.deg_zero h,mul_one]
  next h =>
    rw [map_sub,sub_eq_zero,map_mul,map_pow,map_mono,funext he,mono_scale]
    change _ * _ = r t.S ^ t.deg j * _ ↔ _
    have hpow : r t.S ^ t.deg j = r t.S ^ (t.deg j - 1) * r t.S := by
      rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
    rw [hpow,mul_assoc,(hu.pow _).mul_right_inj]

theorem eliminate (r : RingP K →+* A) (hR : ∀ p ∈ t.rows, r p = 0)
    {y : A} (hy : r t.S * y = 1) (j : Fin m) :
    r (X j.val) = r t.S * mono (fun i => r (t.axisX i) * y) (t.a j) := by
  have he (i) : r (t.axisX i) = r t.S * (r (t.axisX i) * y) := by
    rw [mul_left_comm,hy,mul_one]
  by_cases hj : j ∈ t.retained
  · rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [a,sub_self,map_zero,mono_zero,mul_one]; rfl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [a,t.axes,← show axis i = Pi.single i 1 from rfl,mono_axis]
    exact he i
  have hm : j ∈ t.extra.toList := Finset.mem_toList.mpr
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩)
  exact (t.equation r he (IsUnit.of_mul_eq_one _ hy) j).mp
    (hR _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))

theorem pivot_one (r : RingP K →+* A) (hR : ∀ p ∈ t.rows, r p = 0) :
    r (X w.val) = 1 := by
  have e := hR _ List.mem_cons_self
  rwa [map_sub,map_one,sub_eq_zero] at e

def Model (r : RingP K →+* F) (x : Fin d → F) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ j : Fin m, r (X j.val) = chi x (B j - B w)
variable {r : RingP K →+* F} {x : Fin d → F}

theorem inverse (hm : Model (B := B) (w := w) r x) : r t.S * r t.invS = 1 := by
  have hsum : ∑ j, (t.u j : ℤ) • (B j - B w) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,t.balance,← Finset.sum_smul,← Nat.cast_sum,
      t.total,sub_self]
  have hp : ∏ j : Fin m, r (X j.val) ^ t.u j = 1 := by
    simp only [hm.2,← zpow_natCast,← chi_smul,← chi_sum hm.1,hsum]
    simp [chi]
  rw [← map_mul,invS,← mul_assoc,← pow_succ',Nat.sub_add_cancel t.used,
    map_mul,map_pow,map_prod]
  simp only [S,map_pow]
  exact (Finset.mul_prod_erase _ (fun j : Fin m => r (X j.val) ^ t.u j)
    (Finset.mem_univ t.v)).trans hp

theorem ratio (hm : Model (B := B) (w := w) r x) (j : Fin m) :
    r (X j.val) = r t.S * chi x (B j - B t.v) := by
  rw [S,hm.2,hm.2,← chi_add hm.1,show B t.v - B w + (B j - B t.v) = B j - B w by abel]
theorem coordinate (hm : Model (B := B) (w := w) r x) (i : Fin d) :
    r (t.Z i) = pull x t.N.symm i := by
  have e : t.N.symm (axis i) = B (t.e i) - B t.v := by
    rw [axis,← t.axes,t.N.symm_apply_apply]
  rw [Z,axisX,map_mul,t.ratio hm,pull,e,mul_right_comm,t.inverse hm,one_mul]
theorem ratioZ (hm : Model (B := B) (w := w) r x) (j : Fin m) :
    r (X j.val) = r (t.S * mono t.Z (t.a j)) := by
  rw [map_mul,map_mono,funext (t.coordinate hm),← chi_up,pull_chi hm.1,t.upA,
    t.N.symm_apply_apply,t.ratio hm j]
theorem inside (hm : Model (B := B) (w := w) r x) (p : RingP K) (hp : p ∈ t.rows) :
    r p = 0 := by
  rcases List.mem_cons.mp hp with rfl|h
  · rw [map_sub,map_one,hm.2,sub_self]
    simp [chi]
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  have he (i) : r (t.axisX i) = r t.S * r (t.Z i) := by
    rw [Z,map_mul,mul_left_comm,t.inverse hm,mul_one]
  rw [t.equation r he (IsUnit.of_mul_eq_one _ (t.inverse hm)),t.ratioZ hm j,map_mul,map_mono]
end Fan


/-- Homogeneous relations vanish universally after extracting the common slot.
    The indeterminates are generic in a fresh fraction field. -/
theorem universal {W : List Words} (hi : Isolates (fieldQ q) (σ α)) (hw : Legal q W)
    (eq : (embedP q s).map (readP α) = (columns q W).map (monW K))
    {w : Fin (columns q W).length} (t : Fan g (beta (dimQ q) (columns q W)) w)
    {p : Poly} (hp : relation α q s p)
    {A : Type} [CommRing A] (r : RingP K →+* A) (z : Fin (dimQ q) → A)
    (hx : ∀ j : Fin (columns q W).length, r (X j.val) = r t.S * mono z (t.a j)) :
    r (readP α p) = 0 := by
  let d := dimQ q
  let m := (columns q W).length
  let L := FractionRing (RingP K)
  let k := algebraMap (RingP K) L
  have inj : Function.Injective k := IsFractionRing.injective _ _
  let y : Fin d → L := fun i => k (X i.val)
  have ny : ∀ i, y i ≠ 0 := fun i => (map_ne_zero_iff k inj).mpr (X_ne_zero i.val)
  let x := pull y t.N
  have nx : ∀ i, x i ≠ 0 := fun _ => chi_nz ny _
  let xx : ℕ → L := fun i => if h : i < d then x ⟨i,h⟩ else 1
  let prod := ((List.range d).map xx).prod
  have np : prod ≠ 0 := by
    apply List.prod_ne_zero
    intro h
    obtain ⟨i,hi',e⟩ := List.mem_map.mp h
    exact nx ⟨i,List.mem_range.mp hi'⟩ (by simpa [xx,List.mem_range.mp hi'] using e)
  let τ := eval₂Hom (k.comp C) (fun i => if i = d then prod⁻¹ else xx i)
  have tx (i : Fin d) : τ (X i.val) = x i := by simp [τ,xx,i.isLt,i.isLt.ne]
  have ht : ideal α [torusEq q] ≤ RingHom.ker τ := by
    apply (below_ideal _ _ _).mpr
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    have he : τ (productX K d) = prod := by
      rw [productX,map_list_prod,List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro i hi'
      simp [τ,(List.mem_range.mp hi').ne]
    rw [RingHom.mem_ker,torus_read hi,map_sub,map_one,map_mul,he]
    change prod * τ (X d) - 1 = 0
    simp [τ]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ np)
  have hz := RingHom.mem_ker.mp (ht (Ideal.Quotient.eq_zero_iff_mem.mp hp.2))
  let Y : Fin d → RingP K := fun i => X i.val
  let a : ℕ → RingP K := fun i => if h : i < m then mono Y (t.a ⟨i,h⟩) else 0
  let u := chi x (beta d (columns q W) t.v)
  have col (j : Fin m) : U τ α q s j.val = k (a j.val) * u := by
    rw [at_column hw eq,show (fun i : Fin d => τ (X i.val)) = x from funext tx]
    have e : a j.val = mono Y (t.a j) := dite_eq_left j.isLt
    rw [e,map_mono,← chi_up,t.upA,← pull_chi ny t.N]
    change chi x _ = chi x _ * chi x _
    rw [← chi_add nx,sub_add_cancel]
  have len : widthQ q s = m := by simpa [embed_len,m] using congrArg List.length eq
  let poly : RingP K := (p.map fun b => C (b.2.eval α) * (b.1.map a).prod).sum
  have hzero : poly = 0 := by
    apply inj
    rw [map_zero]
    apply mul_right_cancel₀ (pow_ne_zero (degreeP p) (show u ≠ 0 from chi_nz nx _))
    rw [zero_mul,← hz,read_subst hi]
    unfold poly
    rw [map_list_sum,← List.sum_map_mul_right,map_list_sum,List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hc : b.1.map (U τ α q s) = b.1.map (fun i => k (a i) * u) := by
      apply List.map_congr_left
      intro i h
      exact col ⟨i,len ▸ (hp.1.1 _ hb).1 _ h⟩
    have hC (c : K) : τ (C c) = k (C c) := by simp [τ]
    simp only [Function.comp_apply,map_mul,map_list_prod,List.map_map,hC]
    change _ = _ * (b.1.map (U τ α q s)).prod
    rw [hc,List.prod_map_mul,List.map_const',List.prod_replicate,hp.1.2 _ hb,mul_assoc]
    rfl
  let ev := eval₂Hom (r.comp C) (fun i => if h : i < d then z ⟨i,h⟩ else 0)
  have ea (j : Fin m) : ev (a j.val) = mono z (t.a j) := by
    rw [show a j.val = mono Y (t.a j) from dite_eq_left j.isLt,map_mono]
    exact congrArg (fun b => mono b (t.a j)) (funext fun i => by simp [Y,ev,i.isLt])
  calc
    _ = ev poly * r t.S ^ degreeP p := by
      unfold poly R31Atlas59.readP
      rw [map_list_sum,map_list_sum,← List.sum_map_mul_right,List.map_map,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      have hc : b.1.map (fun i => r (X i)) = b.1.map (fun i => ev (a i) * r t.S) := by
        apply List.map_congr_left
        intro i h
        let j : Fin m := ⟨i,len ▸ (hp.1.1 _ hb).1 _ h⟩
        exact (hx j).trans (by rw [mul_comm];exact congrArg (· * r t.S) (ea j).symm)
      have hC (c : K) : ev (C c) = r (C c) := by simp [ev]
      simp only [Function.comp_apply,word_eval,map_mul,map_list_prod,List.map_map,
        Function.comp_def,hC]
      rw [hc,List.prod_map_mul,List.map_const',List.prod_replicate,hp.1.2 _ hb,mul_assoc]
    _ = 0 := by rw [hzero,map_zero,zero_mul]

def Generated (I : Ideal (RingP K)) (R : List (RingP K)) (D : RingP K) :=
  ∀ p ∈ I, ∃ n : ℕ, D^n * p ∈ Ideal.span {z | z ∈ R}

theorem generate {W : List Words} (hi : Isolates (fieldQ q) (σ α)) (hw : Legal q W)
    (eq : (embedP q s).map (readP α) = (columns q W).map (monW K))
    (cl : Closure α q s) {w : Fin (columns q W).length}
    (t : Fan g (beta (dimQ q) (columns q W)) w) (hwv : w.val = slot q v) :
    Generated (ideal α (baseI q s v)) t.rows t.S := by
  let J : Ideal (RingP K) := Ideal.span {z | z ∈ t.rows}
  let π := Ideal.Quotient.mk J
  let A := Localization.Away (π t.S)
  let k := algebraMap (RingP K ⧸ J) A
  let r := k.comp π
  have hr (p) (hp : p ∈ t.rows) : r p = 0 := by
    have h : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
    exact (congrArg k h).trans (map_zero k)
  have hsub : ideal α (baseI q s v) ≤ RingHom.ker r := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [read_sub,read_atom,read_one,← hwv,map_sub,map_one,t.pivot_one r hr,sub_self]
    exact universal hi hw eq t (cl.1 _ hp) r _
      (t.eliminate r hr (IsLocalization.Away.mul_invSelf (S := A) (π t.S)))
  intro p hp
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (π t.S)) A (π p)).mp (RingHom.mem_ker.mp (hsub hp))
  refine ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π _ = 0
  rw [map_mul,map_pow]
  exact hn

theorem enlarge {I : Ideal (RingP K)} {R : List (RingP K)} {s D : RingP K}
    (h : Generated I R s) (hd : s ∣ D) : Generated I R D := by
  intro p hp
  obtain ⟨n,hn⟩ := h p hp
  obtain ⟨u,hu⟩ := pow_dvd_pow_of_dvd hd n
  refine ⟨n,?_⟩
  rw [hu,mul_comm (s^n),mul_assoc]
  exact Ideal.mul_mem_left _ _ hn


namespace Fan
variable (t : Fan g B w)
def term (p : R31Faces66.Power) := C (g.coeff p) * mono t.Z (t.c p)
def G := ∑ p ∈ g.support, t.term p
def rest (p : R31Faces66.Power) (i : Fin d) :=
  C (g.coeff p) * ∏ k ∈ Finset.univ.erase i, t.Z k ^ t.c p k
def deriv (i : Fin d) := ∑ p ∈ g.support,
  t.rest p i * ((t.c p i : RingP K) * t.Z i ^ (t.c p i - 1))

theorem term_rest (p : R31Faces66.Power) (i : Fin d) :
    t.term p = t.rest p i * t.Z i ^ t.c p i := by
  rw [term,rest,mono,mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem G_mem : t.G ∈ Head K m :=
  (Head K m).sum_mem fun _ _ => (Head K m).mul_mem (headC _) (headMono t.Z_mem _)
theorem deriv_mem (i : Fin d) : t.deriv i ∈ Head K m :=
  (Head K m).sum_mem fun p _ => (Head K m).mul_mem
    ((Head K m).mul_mem (headC _) ((Head K m).prod_mem fun k _ =>
      (Head K m).pow_mem (t.Z_mem k) _))
    ((Head K m).mul_mem (show (t.c p i : RingP K) ∈ Head K m from ⟨(t.c p i : Small K m),by simp⟩) ((Head K m).pow_mem (t.Z_mem i) _))

theorem euler (i : Fin d) :
    t.deriv i * t.Z i = ∑ p ∈ g.support, t.term p * (t.c p i : RingP K) := by
  rw [deriv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [t.term_rest p i]
  cases t.c p i with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ];ring

theorem graph_eval {r u : RingP K →+* F} {x : Fin d → F}
    (hm : Model (B := B) (w := w) r x) (hc : ∀ k, r (C k) = u (C k))
    (hx : ∀ i : Fin d, u (X i.val) = x i)
    (hg : ∀ p ∈ g.support, Bounded d p) :
    u g = chi x (cutExp d t.b) * r t.G := by
  calc
    u g = u (∑ p ∈ g.support, monomial p (g.coeff p)) := congrArg u g.as_sum
    _ = _ := by
      rw [map_sum,G,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hom_monomial,eval_chi (hg p hp),funext hx,term,map_mul,hc,map_mono,
        funext (t.coordinate hm),← chi_up,pull_chi hm.1,t.upC hp,t.N.symm_apply_apply,
        mul_left_comm,← chi_add hm.1,add_sub_cancel]
end Fan

theorem intMoment {ι : Type} (S : Finset ι) (u : ι → F) (v : ι → Lat d)
    (L : Lat d ≃ₗ[ℤ] Lat d) (hv : ∀ i, ∑ p ∈ S, u p * (v p i : F) = 0)
    (j : Fin d) : ∑ p ∈ S, u p * (L (v p) j : F) = 0 := by
  simp only [transform L (v _),Int.cast_sum,Int.cast_mul,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul,hv,zero_mul]

/-- Value and all transformed logarithmic moments would expose a singular face.
    Only the coordinates that are nonzero at the prime need a derivative test. -/
theorem face_derivative (t : Fan g B w) (hg : ∀ p ∈ g.support, Bounded d p)
    (good : ¬ Singular g) (r : RingP K →+* F) (hz : r t.G = 0) :
    ∃ j, r (t.Z j) ≠ 0 ∧ r (t.deriv j) ≠ 0 := by
  classical
  by_contra! hd
  apply good
  let z : Fin d → F := fun i => r (t.Z i)
  let A := Finset.univ.filter (fun i => z i = 0)
  let y : Fin d → F := fun i => if z i = 0 then 1 else z i
  have ny (i) : y i ≠ 0 := by
    unfold y
    split
    · exact one_ne_zero
    assumption
  let x : ℕ → F := fun i => if h : i < d then pull y t.N ⟨i,h⟩ else 1
  have nx (i) : x i ≠ 0 := by
    dsimp [x]
    split
    · exact chi_nz ny _
    exact one_ne_zero
  let f : ℕ → ℤ := fun k => if h : k < d then
    ∑ i ∈ A, t.N (axis ⟨k,h⟩) i else 0
  have weight (p) (hp : p ∈ g.support) :
      wt f p = ∑ i ∈ A, t.N (cutExp d p) i := by
    rw [wt,Finsupp.sum_of_support_subset _ (hg p hp) _ (by simp),
      ← Fin.sum_univ_eq_sum_range (fun k => (p k : ℤ) * f k) d]
    simp only [f,dite_eq_left (Fin.isLt _),Finset.mul_sum,transform t.N (cutExp d p),cutExp]
    rw [Finset.sum_comm]
  let c := wt f t.b
  have diff (p) (hp : p ∈ g.support) : wt f p - c = ∑ i ∈ A, (t.c p i : ℤ) := by
    rw [show c = wt f t.b from rfl,weight p hp,weight t.b t.mem,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := congrFun (t.upC hp) i
    rw [map_sub] at h
    exact h.symm
  let T := g.support.filter (fun p => wt f p = c)
  have sub : T ⊆ g.support := Finset.filter_subset _ _
  have same (p) (hp : p ∈ T) : wt f p = c := (Finset.mem_filter.mp hp).2
  have face (p) (hp : p ∈ g.support) : wt f p = c ↔ ∀ i ∈ A, t.c p i = 0 := by
    rw [← sub_eq_zero,diff p hp,Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Int.natCast_nonneg (t.c p i))]
    simp
  refine ⟨f,c,T,⟨t.b,Finset.mem_filter.mpr ⟨t.mem,rfl⟩⟩,sub,?_,same,F,inferInstance,
    r.comp C,x,nx,?_⟩
  · intro p hp
    exact ⟨sub_nonneg.mp ((diff p hp).symm ▸
      (Finset.sum_nonneg fun i _ => Int.natCast_nonneg (t.c p i) :
        0 ≤ ∑ i ∈ A, (t.c p i : ℤ))),fun h => Finset.mem_filter.mpr ⟨hp,h⟩⟩
  let u := fun p => r (t.term p)
  have outside (p) (hp : p ∈ g.support) (ht : p ∉ T) : u p = 0 := by
    have no : ¬ ∀ i ∈ A, t.c p i = 0 :=
      fun h => ht (Finset.mem_filter.mpr ⟨hp,(face p hp).mpr h⟩)
    push Not at no
    obtain ⟨i,hi,hn⟩ := no
    have hzero : r (t.Z i) = 0 := (Finset.mem_filter.mp hi).2
    dsimp [u]
    rw [t.term_rest p i,map_mul,map_pow,hzero,zero_pow hn,mul_zero]
  have hu : ∑ p ∈ T, u p = 0 := by
    rw [Finset.sum_subset sub outside]
    simpa only [Fan.G,map_sum] using hz
  have hv (i : Fin d) : ∑ p ∈ T, u p * (up (t.c p) i : F) = 0 := by
    rw [Finset.sum_subset sub (fun p hp ht => by rw [outside p hp ht,zero_mul])]
    have h : r (t.deriv i * t.Z i) = 0 := by
      rw [map_mul]
      by_cases h : r (t.Z i) = 0
      · rw [h,mul_zero]
      rw [hd i h,zero_mul]
    rw [t.euler,map_sum] at h
    simpa only [up,Int.cast_natCast,map_mul,map_natCast] using h
  have orig (i : Fin d) : ∑ p ∈ T, u p * (p i.val : F) = 0 := by
    have h := intMoment T u (fun p => up (t.c p)) t.N.symm hv i
    have e : ∑ p ∈ T, u p * ((p i.val : F) - (t.b i.val : F)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro p hp
      rw [t.upC (sub hp),t.N.symm_apply_apply,Pi.sub_apply,cutExp,cutExp,
        Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    rwa [show (∑ p ∈ T, u p * ((p i.val : F) - (t.b i.val : F))) =
      ∑ p ∈ T, u p * (p i.val : F) by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hu,zero_mul,sub_zero]] at e
  let factor := chi y (t.N (cutExp d t.b))
  have term (p) (hp : p ∈ T) :
      r.comp C (g.coeff p) * p.prod (fun i n => x i ^ n) = factor * u p := by
    have hxy : (fun i : Fin d => x i.val) = pull y t.N := funext fun i => dite_eq_left i.isLt
    have hmono : mono z (t.c p) = mono y (t.c p) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : z i = 0
      · rw [(face p (sub hp)).mp (same p hp) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),
          pow_zero,pow_zero]
      simp [y,h]
    rw [eval_chi (hg p (sub hp)),hxy,pull_chi ny]
    change r (C _) * _ = _ * r (t.term p)
    rw [Fan.term,map_mul,map_mono,show (fun i => r (t.Z i)) = z from rfl,hmono,
      ← chi_up,t.upC (sub hp),mul_left_comm]
    unfold factor
    rw [← chi_add ny,← map_add,add_sub_cancel]
  constructor
  · rw [Finset.sum_congr rfl term,← Finset.mul_sum,hu,mul_zero]
  intro i
  calc
    _ = factor * ∑ p ∈ T, u p * (p i : F) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      exact (congrArg (· * (p i : F)) (term p hp)).trans (mul_assoc _ _ _)
    _ = 0 := by
      by_cases h : i < d
      · rw [orig ⟨i,h⟩,mul_zero]
      rw [Finset.sum_eq_zero, mul_zero]
      intro p hp
      have h0 : p i = 0 := by
        by_contra hn
        exact h (Finset.mem_range.mp (hg p (sub hp) (Finsupp.mem_support_iff.mpr hn)))
      rw [h0,Nat.cast_zero,mul_zero]


/-- Reading a column preserves word position, even at coincident exponents. -/
theorem column_word (q : Request) (W : List Words) {b j : ℕ} (hb : b < W.length)
    (hj : j < dimQ q + 1) :
    (columns q W)[slot q (b,j)]? =
      some (W[b] ++ (if j = 0 then [] else [j-1])) := by
  unfold R31Faces66.columns slot
  induction W generalizing b with
  | nil => simp at hb
  | cons u W ih =>
    rw [List.flatMap_cons]
    cases b with
    | zero =>
      simp only [Nat.zero_mul,zero_add,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa using hj)]
      cases j with
      | zero => simp
      | succ j => simp [List.getElem?_range (Nat.lt_of_succ_lt_succ hj)]
    | succ b =>
      rw [Nat.succ_mul,add_right_comm,List.getElem?_append_right (by simp)]
      simp only [List.length_cons,List.length_map,List.length_range,Nat.add_sub_cancel,
        List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hb)

theorem exp_cons {j : ℕ} (hj : j < d) (l : Words) :
    cutExp d (expo (j::l)) = axis ⟨j,hj⟩ + cutExp d (expo l) := by
  ext i
  simp [cutExp,expo,axis,Pi.single_apply,Finsupp.single_apply,Fin.ext_iff,eq_comm]

theorem exp_append (j : Fin d) (l : Words) :
    cutExp d (expo (l ++ [j.val])) = cutExp d (expo l) + axis j := by
  ext i
  simp [cutExp,expo,axis,Pi.single_apply,Finsupp.single_apply,Fin.ext_iff,eq_comm]

theorem graph_padded [NumberField K] (hi : InputData σ α q) {r u : RingP K →+* F}
    (hc : ∀ k, r (C k) = u (C k))
    (hx : ∀ i < dimQ q, r (X (slot q (v.1,i+1))) = r (X (slot q (v.1,0))) * u (X i)) :
    r (readP α (graphHom q v)) =
      r (X (slot q (v.1,0))) ^ degreeP (graphP q) * u (readP α (graphP q)) := by
  rw [graphHom,R31Atlas59.readP,R31Atlas59.readP,map_list_sum,map_list_sum,
    ← List.sum_map_mul_left,List.map_map,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have he : p.1.map (fun k => r (X (slot q (v.1,k+1)))) =
      p.1.map (fun k => r (X (slot q (v.1,0))) * u (X k)) :=
    List.map_congr_left fun k hk => hx k ((hi.boundedGraph _ hp).1 _ hk)
  simp only [Function.comp_apply,word_eval,map_mul,map_list_prod,List.map_map,
    Function.comp_def,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,hc]
  rw [he,List.prod_map_mul,List.map_const',List.prod_replicate,
    ← mul_assoc (_ ^ _),← pow_add,Nat.sub_add_cancel (degree_ge hp)]
  ring

namespace Fan
variable (t : Fan g B w)

theorem pad_nonneg (j : Fin m) (h : ∀ i, 0 ≤ up (t.a j) + t.N (axis i))
    (l : Words) (hl : ∀ i ∈ l, i < d) (D : ℕ) (hD : l.length ≤ D) :
    0 ≤ (D : ℤ) • up (t.a j) + t.N (cutExp d (expo l)) := by
  induction l generalizing D with
  | nil =>
    have he : cutExp d (expo []) = 0 := by ext i; simp [cutExp,expo]
    rw [he,map_zero,add_zero]
    intro i
    simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul,up]
    positivity
  | cons i l ih =>
    cases D with
    | zero => simp at hD
    | succ D =>
      have hi := hl i List.mem_cons_self
      have he := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) D (Nat.le_of_succ_le_succ hD)
      rw [exp_cons hi,map_add,Nat.cast_succ,add_smul,one_smul]
      convert add_nonneg he (h ⟨i,hi⟩) using 1
      abel

theorem all_axes (row : Fin (d+1) → Fin m)
    (h : ∀ i : Fin d, B (row i.succ) - B (row 0) = axis i) (k : Fin d) :
    0 < (∑ i, up (t.a (row i))) k := by
  rw [Finset.sum_apply]
  have hn (i : Fin (d+1)) : 0 ≤ up (t.a (row i)) k := Int.natCast_nonneg _
  by_contra! hzero
  have he (i : Fin (d+1)) : up (t.a (row i)) k = 0 :=
    le_antisymm ((Finset.single_le_sum (f := fun j => up (t.a (row j)) k)
      (fun j _ => hn j) (Finset.mem_univ i)).trans hzero) (hn i)
  have hN (i : Fin d) : t.N (axis i) k = 0 := by
    rw [← h i,show B (row i.succ) - B (row 0) =
      (B (row i.succ) - B t.v) - (B (row 0) - B t.v) by abel,
      map_sub,← t.upA,← t.upA,Pi.sub_apply,he,he,sub_zero]
  have bad := transform t.N (t.N.symm (axis k)) k
  rw [t.N.apply_symm_apply] at bad
  simp only [hN,mul_zero,Finset.sum_const_zero] at bad
  simp [axis] at bad

theorem eval_mono {r : RingP K →+* F} {x : Fin d → F}
    (hm : Model (B := B) (w := w) r x) {u : Lat d} (hu : 0 ≤ u) :
    r (mono t.Z (down u)) = chi x (t.N.symm u) := by
  rw [map_mono,funext (t.coordinate hm),← chi_up,up_down hu,pull_chi hm.1]

theorem row_eval {r : RingP K →+* F} {x : Fin d → F}
    (hm : Model (B := B) (w := w) r x) (row : Fin (d+1) → Fin m) :
    (∏ i, r (X (row i).val)) = r t.S ^ (d+1) *
      chi x (t.N.symm (∑ i, up (t.a (row i)))) := by
  have hs : r t.S ^ (d+1) = ∏ _i : Fin (d+1), r t.S := by simp
  rw [map_sum,chi_sum hm.1,hs,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [t.upA,t.N.symm_apply_apply,t.ratio hm (row i)]
end Fan

def Shape (t : Fan g B w) (r : RingP K →+* F) (b : RingP K) :=
  ∃ (n : ℕ) (a : Counts d), (∀ i, 0 < a i) ∧ r b = r (t.S ^ n * mono t.Z a * t.G)

theorem boundary_shape [NumberField K] (hi : InputData σ α q)
    {W : List Words} (len : widthQ q s = (columns q W).length)
    (lenW : s.1.1.length = W.length) (hv : v ∈ pivots q s)
    {w : Fin (columns q W).length}
    (t : Fan (readP α (graphP q)) (beta (dimQ q) (columns q W)) w)
    {r u : RingP K →+* F} (hc : ∀ k, r (C k) = u (C k))
    (hm : Fan.Model (B := beta (dimQ q) (columns q W)) (w := w) r
      (fun i => u (X i.val))) :
    Shape t r (readP α (boundary q v)) := by
  let d := dimQ q
  let D := degreeP (graphP q)
  let x : Fin d → F := fun i => u (X i.val)
  let cols := columns q W
  let B := beta d cols
  have hb := (pivot_bound hv).1
  have hw : v.1 < W.length := lenW ▸ hb
  let row : Fin (d+1) → Fin cols.length := fun i => ⟨slot q (v.1,i.val),by
    rw [← show widthQ q s = cols.length from len];exact slot_lt hb i.isLt⟩
  have hrow (i : Fin (d+1)) :
      cols.get (row i) = W[v.1] ++ if i.val = 0 then [] else [i.val - 1] := by
    have he : cols[(row i).val]? = some (W[v.1] ++ if i.val = 0 then [] else [i.val - 1]) :=
      column_word q W hw i.isLt
    rw [List.getElem?_eq_getElem (row i).isLt] at he
    exact Option.some.inj he
  have diff (i : Fin d) : B (row i.succ) - B (row 0) = axis i := by
    change cutExp d (expo (cols.get (row i.succ))) - cutExp d (expo (cols.get (row 0))) = _
    rw [hrow,hrow]
    simp only [Fin.val_succ,Fin.val_zero,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,
      List.append_nil,exp_append i,add_sub_cancel_left]
  let j := row 0
  let h := up (t.a j)
  have ha (i : Fin d) : 0 ≤ h + t.N (axis i) := by
    unfold h j
    rw [t.upA,← map_add,← diff i]
    convert t.slots (row i.succ) using 2
    dsimp [B,cols,d]
    abel
  let b := cutExp d t.b
  let pad := (D : ℤ) • h + t.N b
  have hp : 0 ≤ pad := by
    obtain ⟨p,hm',he⟩ := support_word t.mem
    unfold pad b
    rw [← he]
    exact t.pad_nonneg j ha p.1 (hi.boundedGraph _ hm').1 D (degree_ge hm')
  let l := ∑ i, up (t.a (row i))
  have hl : ∀ i, 0 < l i := t.all_axes row diff
  have hn : 0 ≤ l + pad := fun i => add_nonneg (hl i).le (hp i)
  refine ⟨d+1+D,down (l+pad),?_,?_⟩
  · intro i
    have hi' : 0 < (l+pad) i := add_pos_of_pos_of_nonneg (hl i) (hp i)
    unfold down
    omega
  have hy (i : ℕ) (hi' : i < dimQ q) :
      r (X (slot q (v.1,i+1))) = r (X (slot q (v.1,0))) * u (X i) := by
    let k : Fin d := ⟨i,hi'⟩
    change r (X (row k.succ).val) = r (X (row 0).val) * x k
    rw [hm.2,hm.2,← chi_axis x k,← chi_add hm.1,← diff k]
    congr 1
    change B (row k.succ) - B w = (B (row 0) - B w) + (B (row k.succ) - B (row 0))
    abel
  have div : r (readP α (divisorP q v)) = r t.S ^ (d+1) * chi x (t.N.symm l) := by
    rw [divisor_cols hi.isolated hv,← t.row_eval hm row]
    have he : ∀ l' : List ℕ, l'.Nodup →
        (l'.map (fun i => r (X (slot q (v.1,i))))).prod =
        ∏ i ∈ l'.toFinset, r (X (slot q (v.1,i))) :=
      fun _ h' => (List.prod_toFinset _ h').symm
    rw [he _ List.nodup_range,List.toFinset_range,← Fin.prod_univ_eq_prod_range
      (fun i => r (X (slot q (v.1,i)))) (dimQ q+1)]
  have base : r (X (slot q (v.1,0))) = r t.S * chi x (t.N.symm h) := by
    unfold h
    rw [t.upA,t.N.symm_apply_apply]
    exact t.ratio hm j
  have eg : u (readP α (graphP q)) = chi x b * r t.G :=
    t.graph_eval hm hc (fun _ => rfl) (fun _ ha' => graph_bound hi.boundedGraph ha')
  rw [boundary,read_mul hi.isolated,map_mul,div,graph_padded hi hc hy,base,eg,
    map_mul,map_mul,map_pow,t.eval_mono hm hn,map_add,chi_add hm.1]
  unfold pad
  rw [map_add,LinearEquiv.map_smul,t.N.symm_apply_apply,chi_add hm.1,chi_smul,zpow_natCast,
    pow_add _ (d+1) D,mul_pow]
  unfold x D
  ring


section Jets
open TrivSqZeroExt
variable {A : Type} [CommRing A] [IsDomain A]
  {π : RingP K →+* A} {r r₀ : RingP K →+* DualNumber A}

theorem jets_cancel {a b c : DualNumber A} (h : a.fst ≠ 0) (he : a*b = a*c) : b = c := by
  have hf := congrArg TrivSqZeroExt.fst he
  simp only [fst_mul] at hf
  have hb := mul_left_cancel₀ h hf
  apply TrivSqZeroExt.ext hb
  have hd := congrArg TrivSqZeroExt.snd he
  rw [DualNumber.snd_mul,DualNumber.snd_mul,hb] at hd
  exact mul_left_cancel₀ h (add_right_cancel hd)

theorem jet_step (t : Fan g B w) (f : ∀ p, (r p).fst = π p)
    (f₀ : ∀ p, (r₀ p).fst = π p) (cc : ∀ k, r (C k) = r₀ (C k))
    (j : Fin d) (hx : ∀ i, i ≠ j → r (t.Z i) = r₀ (t.Z i))
    (hg : r t.G = r₀ t.G) (hj : π (t.deriv j) ≠ 0) : r (t.Z j) = r₀ (t.Z j) := by
  have hr (p) : r (t.rest p j) = r₀ (t.rest p j) := by
    rw [Fan.rest,map_mul,map_mul,cc,map_prod,map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [map_pow,map_pow,hx i (Finset.mem_erase.mp hi).1]
  let Δ := (r (t.Z j)).snd - (r₀ (t.Z j)).snd
  have hterm (p) : (r (t.term p)).snd - (r₀ (t.term p)).snd =
      π (t.rest p j * ((t.c p j : RingP K) * t.Z j ^ (t.c p j - 1))) * Δ := by
    rw [t.term_rest p j,map_mul,map_mul,hr,map_pow,map_pow,DualNumber.snd_mul,
      DualNumber.snd_mul,snd_pow,snd_pow,fst_pow,fst_pow,f,f₀,f₀]
    simp only [map_mul,map_natCast,map_pow,smul_eq_mul,nsmul_eq_mul,Nat.pred_eq_sub_one,Δ]
    ring
  have he : π (t.deriv j) * Δ = 0 := by
    rw [Fan.deriv,map_sum,Finset.sum_mul]
    simp_rw [← hterm]
    rw [Finset.sum_sub_distrib,← snd_sum,← snd_sum,← map_sum,← map_sum]
    exact sub_eq_zero.mpr (congrArg TrivSqZeroExt.snd hg)
  exact TrivSqZeroExt.ext ((f _).trans (f₀ _).symm)
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hj))

theorem jet_unique (t : Fan g B w) {I : Ideal (RingP K)} (gen : Generated I t.rows t.S)
    (hin : t.S * t.invS - 1 ∈ I)
    (f : ∀ p, (r p).fst = π p) (hs : π t.S ≠ 0)
    (hr : ∀ p ∈ t.rows, r p = 0) (hr₀ : ∀ p ∈ t.rows, r₀ p = 0)
    (hI : ∀ p ∈ I, r₀ p = 0)
    (he : ∀ i, r (t.Z i) = r₀ (t.Z i)) (j : Fin m) : r (X j.val) = r₀ (X j.val) := by
  have hu : r t.S * r t.invS = 1 := by
    obtain ⟨l,hl⟩ := gen _ hin
    have hz : Ideal.span {p | p ∈ t.rows} ≤ RingHom.ker r :=
      Ideal.span_le.mpr fun _ h => RingHom.mem_ker.mpr (hr _ h)
    have h := RingHom.mem_ker.mp (hz hl)
    rw [map_mul,map_pow,← mul_zero (r t.S ^ l)] at h
    have hn : (r t.S ^ l).fst ≠ 0 := by rw [fst_pow,f];exact pow_ne_zero _ hs
    have h' := jets_cancel hn h
    rwa [map_sub,map_mul,map_one,sub_eq_zero] at h'
  have hu₀ := hI _ hin
  rw [map_sub,map_mul,map_one,sub_eq_zero] at hu₀
  let z := fun i => r (t.Z i)
  have e (i : Fin m) : r (X i.val) = r t.S * mono z (t.a i) := by
    simp only [z,Fan.Z,map_mul]
    exact t.eliminate r hr hu i
  have e₀ (i : Fin m) : r₀ (X i.val) = r₀ t.S * mono z (t.a i) := by
    unfold z
    rw [funext he]
    simp only [Fan.Z,map_mul]
    exact t.eliminate r₀ hr₀ hu₀ i
  have hw := (e w).symm.trans (t.pivot_one r hr)
  have hw₀ := (e₀ w).symm.trans (t.pivot_one r₀ hr₀)
  have se : r t.S = r₀ t.S :=
    (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hw)).mul_right_cancel (hw.trans hw₀.symm)
  rw [e,e₀,se]
end Jets

def Parameters (t : Fan g B w) (D : RingP K) (L T : List (RingP K)) : Prop :=
  ∀ {A : Type} [CommRing A] [IsDomain A] (π : RingP K →+* A),
    π D ≠ 0 → ∀ (r r₀ : RingP K →+* DualNumber A),
      (∀ p, (r p).fst = π p) → (∀ p, (r₀ p).fst = π p) →
      (∀ k, r (C k) = r₀ (C k)) → (∀ p ∈ L ++ T, r p = r₀ p) →
      ∀ i, r (t.Z i) = r₀ (t.Z i)

theorem test (t : Fan g B w) {I : Ideal (RingP K)} (gen : Generated I t.rows t.S)
    (hin : t.S * t.invS - 1 ∈ I) (sub : ∀ p ∈ t.rows, p ∈ I)
    {D : RingP K} {L T : List (RingP K)} (hd : t.S ∣ D) (hp : Parameters t D L T)
    (P : Ideal (RingP K)) (hP : P.IsPrime) (inc : I ≤ P) (hD : D ∉ P) :
    let A := RingP K ⧸ P
    let x : ℕ → A := fun i => Ideal.Quotient.mk P (X i)
    ∀ y : ℕ → A, (∀ p ∈ t.rows ++ (L ++ T),
      aeval (R31Model59.tangent x y) p = aeval (R31Model59.tangent x (fun _ => 0)) p) →
      ∀ i < m, y i = 0 := by
  intro A x y eq i hi
  let π := Ideal.Quotient.mk P
  let jet := fun u : ℕ → A =>
    (aeval (R31Model59.tangent x u) : RingP K →ₐ[K] DualNumber A).toRingHom
  let r := jet y
  let r₀ := jet (fun _ => 0)
  have hf (u : ℕ → A) (p : RingP K) : (jet u p).fst = π p := by
    have h : (TrivSqZeroExt.fstHom K A A).toRingHom.comp (jet u) = π := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [jet,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          aeval_C,TrivSqZeroExt.fstHom_apply]
        rfl
      intro j
      simp [jet,x,π]
    exact DFunLike.congr_fun h p
  have h₀ : r₀ = (TrivSqZeroExt.inlHom A A).comp π := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [r₀,jet,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,RingHom.comp_apply]
      rfl
    intro j
    simp [r₀,jet,x,π,R31Model59.tangent]
  have hz (p) (h : p ∈ I) : r₀ p = 0 := by
    rw [h₀,RingHom.comp_apply,show π p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (inc h),
      map_zero]
  have hn : π D ≠ 0 := fun h => hD (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hs : π t.S ≠ 0 := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,map_mul] at hn
    exact left_ne_zero_of_mul hn
  have e (p) (h : p ∈ t.rows ++ (L ++ T)) : r p = r₀ p := eq p h
  have he := hp π hn r r₀ (hf _) (hf _) (fun c => by simp [r,r₀,jet])
    (fun p h => e p (List.mem_append.mpr (.inr h)))
  have hr₀ (p) (h : p ∈ t.rows) := hz p (sub p h)
  have hr (p) (h : p ∈ t.rows) : r p = 0 :=
    (e p (List.mem_append.mpr (.inl h))).trans (hr₀ p h)
  have hh := congrArg TrivSqZeroExt.snd
    (jet_unique t gen hin (hf y) hs hr hr₀ hz he ⟨i,hi⟩)
  simpa [r,r₀,jet] using hh


theorem divisors (t : Fan g B w) {r : RingP K →+* F} {b D E : RingP K}
    (hb : Shape t r b) (h₁ : E ∣ (∏ i, t.Z i) * t.G)
    (h₂ : t.S * ((∏ i, t.Z i) * t.G) ∣ D * E) :
    (∃ (n : ℕ) (u : RingP K), D^n * b - u * E ∈ RingHom.ker r) ∧
    (∃ (n k : ℕ) (u : RingP K), D^n * E^k - u * b ∈ RingHom.ker r) := by
  obtain ⟨n,a,hpos,eq⟩ := hb
  have ha : (∏ i, t.Z i) ∣ mono t.Z a :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => dvd_pow_self _ (hpos i).ne'
  have hd : E ∣ mono t.Z a * t.G := h₁.trans (mul_dvd_mul ha (dvd_refl _))
  have hd' : E ∣ t.S^n * mono t.Z a * t.G := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hd _
  constructor
  · obtain ⟨u,hu⟩ := hd'
    refine ⟨0,u,?_⟩
    rw [RingHom.mem_ker,pow_zero,one_mul,map_sub,eq,hu,mul_comm E,sub_self]
  let k := n + (∑ i, a i) + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : ∀ i, a i ≤ k := by
    intro i
    have h := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold k
    omega
  have hmon : mono t.Z a ∣ (∏ i, t.Z i) ^ k := by
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (hk' i)
  have hv : t.S ^ n * mono t.Z a * t.G ∣ (D * E) ^ k := by
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd h₂ k)
    rw [mul_pow,mul_pow,mul_assoc (t.S ^ n)]
    exact mul_dvd_mul (pow_dvd_pow _ (by unfold k; omega))
      (mul_dvd_mul hmon (dvd_pow_self _ hk.ne'))
  obtain ⟨u,hu⟩ := hv
  refine ⟨k,k,u,?_⟩
  rw [RingHom.mem_ker,← mul_pow,hu,map_sub,map_mul,map_mul r u b,eq,mul_comm,sub_self]

/-- Sign of the parameter permutation, computed by counting inversions. -/
def inversions : List (Fin d) → ℕ
  | [] => 0
  | i :: is => (is.filter fun j => j < i).length + inversions is

def sequenceZ (t : Fan g B w) (A : Finset (Fin d)) := A.toList.map t.Z
theorem belongs (t : Fan g B w) {A : Finset (Fin d)} {i : Fin d} (hi : i ∈ A) :
    t.Z i ∈ sequenceZ t A := List.mem_map_of_mem (Finset.mem_toList.mpr hi)

theorem seq_mem (t : Fan g B w) (A : Finset (Fin d)) (p) (hp : p ∈ sequenceZ t A) :
    p ∈ Head K m := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact t.Z_mem i

theorem split_prod (t : Fan g B w) (A : Finset (Fin d)) :
    (∏ i, t.Z i) = (sequenceZ t A).prod * (sequenceZ t Aᶜ).prod := by
  rw [sequenceZ,sequenceZ,listProd,listProd,Finset.prod_mul_prod_compl]

theorem avoiding (t : Fan g B w) {J : Ideal (RingP K)} (hj : J.IsPrime)
    {A : Finset (Fin d)} (h : ∀ i ∈ A, t.Z i ∉ J) :
    (sequenceZ t A).prod ∉ J := by
  intro he
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr he
  rw [sequenceZ,listProd,map_prod] at hz
  obtain ⟨i,hi,hh⟩ := Finset.prod_eq_zero_iff.mp hz
  exact h i hi (Ideal.Quotient.eq_zero_iff_mem.mp hh)

theorem regular_open (t : Fan g B w) {J : Ideal (RingP K)} (hj : J.IsPrime)
    (hg : ∀ p ∈ g.support, Bounded d p) (good : ¬ Singular g) (hs : t.S ∉ J) :
    ∃ (D : RingP K) (L T : List (RingP K)), D ∉ J ∧ (L ++ T).length = d ∧
      D ∈ Head K m ∧ (∀ p ∈ L ++ T, p ∈ Head K m) ∧
      t.S ∣ D ∧ Parameters t D L T ∧ L.prod ∣ (∏ i, t.Z i) * t.G ∧
      t.S * ((∏ i, t.Z i) * t.G) ∣ D * L.prod := by
  classical
  let A := Finset.univ.filter (fun i => t.Z i ∈ J)
  let L := sequenceZ t A
  let Q := (sequenceZ t Aᶜ).prod
  have hn (i) (hi : i ∈ Aᶜ) : t.Z i ∉ J :=
    fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  have hq : Q ∉ J := avoiding t hj hn
  have hqm : Q ∈ Head K m := by
    unfold Q sequenceZ
    rw [listProd]
    exact (Head K m).prod_mem fun i _ => t.Z_mem i
  have hsq := (Head K m).mul_mem t.S_mem hqm
  have ht : A.card + Aᶜ.card = d := by
    simp
  have split : (∏ i, t.Z i) = L.prod * Q := split_prod t A
  by_cases hG : t.G ∈ J
  · let F := FractionRing (RingP K ⧸ J)
    let k := algebraMap (RingP K ⧸ J) F
    let r := k.comp (Ideal.Quotient.mk J)
    have hz (p) : r p = 0 ↔ p ∈ J := by
      rw [show r p = k (Ideal.Quotient.mk J p) from rfl,
        map_eq_zero_iff _ (show Function.Injective k from IsFractionRing.injective _ _),
        Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨j,hjz,hjd⟩ := face_derivative t hg good r ((hz _).mpr hG)
    have nj : j ∈ Aᶜ := Finset.mem_compl.mpr fun h => hjz
      ((hz _).mpr (Finset.mem_filter.mp h).2)
    have nd : t.deriv j ∉ J := fun h => hjd ((hz _).mpr h)
    let T := sequenceZ t (Aᶜ.erase j)
    let c := inversions (A.toList ++ j :: (Aᶜ.erase j).toList)
    let sign : RingP K := (-1) ^ c
    have hsign : sign ∉ J := by
      intro h
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [show sign = (-1 : RingP K) ^ c from rfl,map_pow,map_neg,map_one] at h0
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h0
    have signMem : sign ∈ Head K m :=
      (Head K m).pow_mem ((Head K m).neg_mem (Head K m).one_mem) c
    let D := t.S * Q * (sign * t.deriv j)
    refine ⟨D,L ++ [t.G],T,hj.mul_notMem (hj.mul_notMem hs hq) (hj.mul_notMem hsign nd),?_,
      (Head K m).mul_mem hsq ((Head K m).mul_mem signMem (t.deriv_mem j)),?_,
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_,?_⟩
    · have hcard := Finset.card_pos.mpr (show Aᶜ.Nonempty from ⟨j,nj⟩)
      simp only [L,T,sequenceZ,List.length_append,List.length_map,Finset.length_toList,
        List.length_singleton,Finset.card_erase_of_mem nj]
      omega
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · rcases List.mem_append.mp h with h|h
        · exact seq_mem t _ p h
        obtain rfl := List.mem_singleton.mp h
        exact t.G_mem
      exact seq_mem t _ p h
    · intro R _ _ π hn' u u₀ hf hf₀ cc eq i
      have hb (k) (hk : k ≠ j) : u (t.Z k) = u₀ (t.Z k) := by
        apply eq
        by_cases hk' : k ∈ A
        · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (belongs t hk'))))
        exact List.mem_append.mpr (.inr
          (belongs t (Finset.mem_erase.mpr ⟨hk,Finset.mem_compl.mpr hk'⟩)))
      by_cases he : i = j
      · subst i
        apply jet_step t hf hf₀ cc j hb
        · exact eq _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr List.mem_cons_self))))
        unfold D at hn'
        rw [map_mul,map_mul π sign] at hn'
        exact right_ne_zero_of_mul (right_ne_zero_of_mul hn')
      exact hb i he
    · rw [split,List.prod_append,List.prod_singleton]
      exact ⟨Q,by ring⟩
    rw [split,List.prod_append,List.prod_singleton]
    exact ⟨sign * t.deriv j,by unfold D;ring⟩
  let D := t.S * Q * t.G
  refine ⟨D,L,sequenceZ t Aᶜ,hj.mul_notMem (hj.mul_notMem hs hq) hG,?_,
    (Head K m).mul_mem hsq t.G_mem,?_,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_,?_⟩
  · simpa only [L,sequenceZ,List.length_append,List.length_map,Finset.length_toList] using ht
  · intro p hp
    exact (List.mem_append.mp hp).elim (seq_mem t A p) (seq_mem t Aᶜ p)
  · intro R _ _ π _ u u₀ _ _ _ eq i
    apply eq
    by_cases h : i ∈ A
    · exact List.mem_append.mpr (.inl (belongs t h))
    exact List.mem_append.mpr (.inr (belongs t (Finset.mem_compl.mpr h)))
  · rw [split,mul_assoc]
    exact dvd_mul_right _ _
  rw [split]
  exact ⟨1,by unfold D;ring⟩


theorem chart (t : Fan g B w) (hg : ∀ p ∈ g.support, Bounded d p)
    (good : ¬ Singular g) {I : Ideal (RingP K)} {b : RingP K}
    {r : RingP K →+* F} {x : Fin d → F}
    (hm : Fan.Model (B := B) (w := w) r x) (hk : RingHom.ker r = I)
    (gen : Generated I t.rows t.S) (shape : Shape t r b) : LocalData I m d b := by
  subst I
  intro J hj sub
  have hin : t.S * t.invS - 1 ∈ RingHom.ker r := by
    rw [RingHom.mem_ker,map_sub,map_one,map_mul,t.inverse hm,sub_self]
  have hs : t.S ∉ J := by
    intro h
    have hone : (1 : RingP K) ∈ J := by
      simpa using J.sub_mem (J.mul_mem_right t.invS h) (sub hin)
    exact (Ideal.ne_top_iff_one J).mp hj.ne_top hone
  obtain ⟨D,L,T,hd,hlen,hdm,hm',div,params,h₁,h₂⟩ := regular_open t hj hg good hs
  have hR : ∀ p ∈ t.rows, p ∈ RingHom.ker r := fun p h => RingHom.mem_ker.mpr (t.inside hm p h)
  exact ⟨D,t.rows,L,T,hd,t.count,hlen,fun p h => show p ∈ Head K m from by
    rcases List.mem_cons.mp h with rfl|h
    · exact hdm
    exact (List.mem_append.mp h).elim (t.rows_mem p) (hm' p),
    hR,enlarge gen div,test t gen hin hR div params,divisors t shape h₁ h₂⟩

/-- The chosen list works with every admissible encoding and every pivot. -/
theorem pivot [NumberField K] (hi : InputData σ α q)
    (good : ¬ Singular (readP α (graphP q))) {W : List Words} (hw : Legal q W)
    (tab : Table α q W) (pack : Pack α q W s) (hv : v ∈ pivots q s) :
    LocalData (ideal α (baseI q s v)) (widthQ q s) (dimQ q) (readP α (boundary q v)) := by
  obtain ⟨_,word,cl,_,_,eq,F,k,u,hu,_,norm⟩ := pack
  obtain ⟨r,hc,hr,hk⟩ := norm v hv
  have lenW : s.1.1.length = W.length := by simpa using congrArg List.length word
  have len : widthQ q s = (columns q W).length := by
    simpa [embed_len] using congrArg List.length eq
  have hslot := at_slot hv
  rw [embed_len,len] at hslot
  let w : Fin (columns q W).length := ⟨slot q v,hslot⟩
  obtain ⟨t⟩ := tab w
  let x : Fin (dimQ q) → F := fun i => u (X i.val)
  have nx : ∀ i, x i ≠ 0 := fun i => tor_nonzero hi.isolated hu _ i.isLt
  have hm : Fan.Model (B := beta (dimQ q) (columns q W)) (w := w) r x := by
    refine ⟨nx,fun j => ?_⟩
    rw [hr _ (len.symm ▸ j.isLt),show slot q v = w.val from rfl,
      at_column hw eq u j,at_column hw eq u w,chi_sub nx]
  rw [len]
  exact chart t (fun _ h => graph_bound hi.boundedGraph h) good hm hk
    (generate hi.isolated hw eq cl t rfl) (boundary_shape hi len lenW hv t hc hm)

theorem charts : ChartTarget := by
  intro L _ _ ι β u hi good W hw tab h e s pack v hv
  exact pivot hi good hw tab pack hv

theorem explicitCharts [NumberField K] (hi : InputData σ α q)
    (good : ¬ Singular (readP α (graphP q))) {W : List Words} (hw : Legal q W)
    (data : ∀ w, Nonempty (Fan (readP α (graphP q))
      (beta (dimQ q) (columns q W)) w)) : Charts α q :=
  ⟨W,hw,charts hi good W hw data⟩

/-- Expanded finite input, using only inherited predicates and ordinary integer arrays. -/
theorem byData [NumberField K] (hi : InputData σ α q)
    (good : ¬ Singular (readP α (graphP q))) (W : List Words) (hw : Legal q W)
    (data :
      let d := dimQ q
      let V := columns q W
      let g := readP α (graphP q)
      let β := fun (j : Fin V.length) (i : Fin d) => ((V.get j).count i.val : ℤ)
      let a := fun (p : R31Faces66.Power) (i : Fin d) => (p i.val : ℤ)
      ∀ w : Fin V.length, ∃ (v : Fin V.length) (e : Fin d ↪ Fin V.length)
        (N : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)) (b : R31Faces66.Power)
        (n : ℕ) (u : Fin V.length → ℕ),
        (∀ i, e i ≠ v) ∧ b ∈ g.support ∧ (∀ j, 0 ≤ N (β j - β v)) ∧
        (∀ i, N (β (e i) - β v) = Pi.single i 1) ∧
        (∀ p ∈ g.support, 0 ≤ N (a p - a b)) ∧ 0 < n ∧ ∑ j, u j = n ∧
        0 < u v ∧ ∑ j, (u j : ℤ) • β j = (n : ℤ) • β w) :
    Charts α q := by
  apply explicitCharts hi good hw
  intro w
  obtain ⟨v,e,N,b,n,u,sep,mem,slots,axes,graph,pos,total,used,bal⟩ := data w
  have he : beta (dimQ q) (columns q W) = fun j i =>
      (((columns q W).get j).count i.val : ℤ) := by
    funext j i
    simp only [beta,cutExp,expo_apply]
  rw [he]
  exact ⟨⟨v,e,sep,N,b,mem,slots,axes,graph,n,pos,u,total,used,bal⟩⟩

theorem newton (data : Supply) : NewtonStep := R31Endpoint67.ofTable charts data

theorem application (data : Supply) (rr : ResidualRoots) (rc : ResidualChildren)
    (solver : solveSpec) : SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Endpoint67.consume charts data rr rc solver

theorem fallback (data : Supply) (other : Fallback) (solver : solveSpec) :
    SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full :=
  R31Endpoint67.alternative (newton data) other solver

theorem graph_nonzero [NumberField K] (hi : InputData σ α q) :
    readP α (graphP q) ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hi.basis
  intro hz
  rw [hz,map_zero] at h
  exact zero_ne_one h
end R31Newton67
end
