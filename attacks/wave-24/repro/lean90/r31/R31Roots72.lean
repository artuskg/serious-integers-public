import R31Roots72Freeze

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Roots72
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Join65
open R31Image68 R31Model69 R31Histories70 R31Resolve71
open R31Newton67 (Lat axis mono down up up_down chi chi_nz chi_up chi_add chi_sub chi_axis
  chi_sum chi_smul map_mono pull pull_chi)
open R31Fan67 (Iso Dual)

variable {K A F k : Type} [Field K] [CommRing A] [Field F] [Field k]
  {d n r : ℕ} {q : Request} {α : K} {σ : K →+* ℂ}
  {p : Fin d} {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n}

def col : Fin (d+1) → Lat d := Fin.cases 0 axis

structure View (p : Fin d) (G : Fin r → Lat d) (B : Fin n → Lat d) (w : Fin n) where
  N : Iso d
  vertex : Fin n
  neighbor : Fin d → Fin n
  row : ∀ j, 0 ≤ N (B j - B vertex)
  step : ∀ i, N (B (neighbor i) - B vertex) = axis i
  lead : Fin r
  face : ∀ i, 0 ≤ N (G i - G lead)
  anchor : Fin (d+1)
  low : ∀ j, 0 ≤ N (col j - col anchor)
  sign : 0 ≤ N (axis p) ∨ 0 ≤ N (-axis p)
  den : ℕ
  u : Fin n → ℕ
  positive : 0 < den
  mass : ∑ j, u j = den
  hot : 0 < u vertex
  convex : (∑ j, (u j : ℤ) • B j) = (den : ℤ) • B w

/-- One ordered list for all row and column pivots. Subtract a common lattice
vector before taking powers so the translated coordinate need not be invertible. -/
theorem organize (p : Fin d) (G : Fin r → Lat d) (i₀ : Fin r) :
    ∃ (n : ℕ) (B : Fin n → Lat d), (∀ j, 0 ≤ B j) ∧ (∃ j, B j p = 0) ∧
      ∀ w, Nonempty (View p G B w) := by
  classical
  let c := Finset.univ.image (col (d := d))
  let g := Finset.univ.image G
  obtain ⟨U,H,s⟩ := R31Fan67.refine_many (R31Fan67.box_regular d)
    (insert (axis p) (R31Fan67.diffs c ∪ R31Fan67.diffs g))
  have hc := R31Fan67.common_min c (Finset.univ_nonempty.image _)
    (F := U) (fun x h => s x (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  have hg := R31Fan67.common_min g ⟨G i₀,Finset.mem_image_of_mem G (Finset.mem_univ _)⟩
    (F := U) (fun x h => s x (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
  let T := U.biUnion R31Fan67.pointSet
  let n := Fintype.card ↥T
  let e := (Fintype.equivFin ↥T).symm
  let z : Fin n → Lat d := fun i => (e i).val
  have get (x) (h : x ∈ T) : ∃ i, z i = x := ⟨e.symm ⟨x,h⟩,by simp [z]⟩
  have has (A) (h : A ∈ U) : A.v ∈ T :=
    Finset.mem_biUnion.mpr ⟨A,h,Finset.mem_insert_self _ _⟩
  obtain ⟨A₀,h₀,_⟩ := H.cover 0
  obtain ⟨a,_⟩ := get _ (has A₀ h₀)
  have mn (i : Fin d) := Finset.exists_min_image Finset.univ (fun j => z j i)
    ⟨a,Finset.mem_univ _⟩
  choose j₀ _ hj using mn
  let D := fun i => z (j₀ i) i
  let B := fun j => z j - D
  refine ⟨n,B,fun j i => sub_nonneg.mpr (hj i j (Finset.mem_univ _)),
    ⟨j₀ p,sub_self _⟩,?_⟩
  intro w
  have pick (A : R31Fan67.Cone d) : ∃ v, A ∈ U → z v = A.v := by
    by_cases ha : A ∈ U
    · obtain ⟨v,hv⟩ := get _ (has A ha)
      exact ⟨v,fun _ => hv⟩
    exact ⟨w,fun h => (ha h).elim⟩
  choose V hv using pick
  have lo (A) (ha : A ∈ U) (j) : 0 ≤ A.N (B j - B (V A)) := by
    rw [show B j - B (V A) = z j - A.v by unfold B;rw [hv A ha];abel]
    intro i
    change 0 ≤ A.row i (z j - A.v)
    rw [map_sub]
    exact sub_nonneg.mpr (R31Fan67.row_min H ha (e j).property i)
  have hz (j) : R31Fan67.Feas U B V 1 (B j) := by
    rintro ⟨A,i⟩ hp
    have h : 0 ≤ A.row i (B j - B (V A)) := lo A (Finset.mem_product.mp hp).1 j i
    rw [map_sub] at h
    unfold R31Fan67.slack
    rw [one_mul]
    exact h
  obtain ⟨A,ha,m,u,hm,hu,hot,eq⟩ := R31Fan67.weights H hz w
  have edge (i : Fin d) : ∃ j, z j = A.v + A.edge i :=
    get _ (Finset.mem_biUnion.mpr ⟨A,ha,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun l => A.v + A.edge l) (Finset.mem_univ i))⟩)
  choose a he using edge
  obtain ⟨b,hb,least⟩ := hc A ha
  obtain ⟨l,hl,minG⟩ := hg A ha
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  refine ⟨A.N,V A,a,lo A ha,?_,i,fun j => minG _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
    k,fun j => least _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
    s _ (Finset.mem_insert_self _ _) A ha,m,u,hm,hu,hot,?_⟩
  · intro j
    rw [show B (a j) - B (V A) = A.edge j by unfold B;rw [hv A ha,he];abel,
      R31Fan67.Cone.edge,LinearEquiv.apply_symm_apply]
    ext
    simp [axis,R31Fan67.unitVec,Pi.single_apply]
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq j

def rows (B : Fin n → Lat d) (x : Fin d → A) (i : ℕ) : A :=
  if h : i < n then mono x (down (B ⟨i,h⟩)) else 0

/-- Cleared power identity in the original ring, with integral exponents. -/
theorem cleared (hB : ∀ i, 0 ≤ B i) (V : View p G B w) (x : Fin d → A) :
    ∏ j : Fin n, (rows B x j.val) ^ V.u j = rows B x w.val ^ V.den := by
  simp only [rows,dite_eq_left (Fin.isLt _),Fin.eta,mono,← Finset.prod_pow,← pow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have eq := congrFun V.convex i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eq
  apply Int.natCast_inj.mp
  simp only [Nat.cast_sum,Nat.cast_mul,down,Int.toNat_of_nonneg (hB _ _)]
  simpa only [mul_comm] using eq

theorem vertexUnit (V : View p G B w) (R : Fin n → A) (eq : ∏ i, R i ^ V.u i = 1) :
    IsUnit (R V.vertex) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ V.vertex)] at eq
  have h := IsUnit.of_mul_eq_one _ eq
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero V.hot.ne'
  rw [hl,pow_succ] at h
  exact (IsUnit.mul_iff.mp h).2

open scoped Classical
def dx (p : Fin d) (b : K) (i : Fin d) : RingP K :=
  if i = p then X i.val - C b else X i.val

def form (p : Fin d) (b : K) (G : Fin r → Lat d) (a : Fin r → K) : RingP K :=
  ∑ i, C (a i) * mono (dx p b) (down (G i))

def Shifted (α : K) (q : Request) (p : Fin d) (b : K) (i : Fin d) :=
  if i = p then column α q (i.val+1) - scalar α q b else column α q (i.val+1)

theorem shiftIndependent (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (t : Laurent α q →+* F) (inj : Function.Injective t) [Algebra K F]
    (co : ∀ a, algebraMap K F a = t (scalar α q a)) (p : Fin d) (b : K) :
    Function.Injective (aeval (R := K) (fun i => t (Shifted α q p b i))) := by
  let r := aeval (R := K) (fun i : Fin d => t (column α q (i.val+1)))
  let f : Small K d →ₐ[K] Small K d := aeval fun i => if i = p then X i - C b else X i
  let g : Small K d →ₐ[K] Small K d := aeval fun i => if i = p then X i + C b else X i
  have e : g.comp f = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = p <;> simp [f,g,h]
  have eq : aeval (R := K) (fun i => t (Shifted α q p b i)) = r.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = p <;> simp [Shifted,f,r,h,co]
  rw [eq]
  intro a c h
  have u := rawIndependent hc t inj co d hd (show r (f a) = r (f c) from h)
  have z : g.comp f a = g.comp f c := congrArg g u
  simpa [e] using z

theorem allUnits (hc : Isolates (fieldQ q) (σ α)) (j : ℕ) (hj : j < dimQ q + 1) :
    IsUnit (column α q j) := by
  let π := (Ideal.Quotient.mk (rel α q)).comp (trim K (dimQ q+1))
  have z : π (readP α (torusEq q)) = 0 := by
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    change inc (trim K (dimQ q+1) (readP α (torusEq q))) ∈ ideal α [torusEq q]
    have eq : inc (trim K (dimQ q+1) (productX K (dimQ q))) = productX K (dimQ q) := by
      unfold inc productX
      rw [map_list_prod,List.map_map,map_list_prod,List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro i hi
      simp [trim,(List.mem_range.mp hi).le]
    unfold inc at eq ⊢
    rw [torus_read hc,map_sub,map_mul,map_one,map_sub,map_mul,map_one,eq]
    have h := gen α (ps := [torusEq q]) List.mem_cons_self
    rw [torus_read hc] at h
    simpa [trim] using h
  rw [torus_read hc,map_sub,map_mul,map_one,sub_eq_zero] at z
  have h := IsUnit.of_mul_eq_one _ z
  cases j with
  | zero => rw [columnZero];exact isUnit_one
  | succ j =>
    rw [productX,map_list_prod,List.map_map] at h
    change IsUnit (π (X j))
    have dvd : π (X j) ∣ ((List.range (dimQ q)).map (π ∘ X)).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_of_succ_lt_succ hj),rfl⟩)
    exact isUnit_of_dvd_unit dvd h

theorem coverRows (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (hit : ∃ j, B j p = 0) (b : K) : Cover n (rows B (Shifted α q p b)) := by
  obtain ⟨j,hj⟩ := hit
  intro M hm
  refine ⟨j.val,j.isLt,?_⟩
  have h : IsUnit (rows B (Shifted α q p b) j.val) := by
    rw [rows,dite_eq_left j.isLt,mono]
    have prod (f : Fin d → Laurent α q) (h : ∀ i, IsUnit (f i)) (s : Finset (Fin d)) :
        IsUnit (∏ i ∈ s, f i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi];exact (h i).mul ih
    apply prod
    intro i
    by_cases e : i = p
    · simp [e,down,hj]
    rw [Shifted,ite_eq_right e]
    exact (allUnits hc _ (by rw [hd];exact Nat.succ_lt_succ i.isLt)).pow _
  exact fun m => M.ne_top_iff_one.mp hm.ne_top (M.mem_of_dvd h.dvd m)

def monZ (K : Type) [Field K] (g : Lat d) : Small K d := mono X (down g)
theorem monPlusZ {a b : Lat d} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    monZ K (a+b) = monZ K a * monZ K b := by
  simp only [monZ,mono,down,Pi.add_apply,Int.toNat_add (ha _) (hb _),pow_add,
    Finset.prod_mul_distrib]
theorem evalZ (f : Small K d →+* F) {e : Lat d} (he : 0 ≤ e) :
    f (monZ K e) = chi (fun i => f (X i)) e := by
  rw [monZ,map_mono,← chi_up,up_down he]

theorem moved {x : Fin d → F} [Algebra K F]
    (inj : Function.Injective (aeval (R := K) x)) (i) : x i ≠ 0 := by
  intro h
  exact X_ne_zero i (inj (by rw [aeval_X,h,map_zero]))

theorem independent {x : Fin d → F} [Algebra K F]
    (inj : Function.Injective (aeval (R := K) x)) (V : View p G B w)
    (hB : ∀ j, 0 ≤ B j) :
    Function.Injective (aeval (R := K) (pull x V.N.symm)) := by
  let E := FractionRing (Small K d)
  let s := algebraMap (Small K d) E
  let Xs := fun j => s (X j)
  have si : Function.Injective s := IsFractionRing.injective _ _
  have sn (j) : Xs j ≠ 0 := (map_ne_zero_iff s si).mpr (X_ne_zero j)
  let Y := pull Xs V.N
  let u := eval₂Hom (s.comp C) Y
  let t := (aeval (R := K) x).toRingHom
  let z := fun j => monZ K (B (V.neighbor j))
  let v := monZ K (B V.vertex)
  have ue (l) : u (monZ K (B l)) = chi Y (B l) := by rw [evalZ _ (hB l)];simp [u]
  have te (l) : t (monZ K (B l)) = chi x (B l) := by rw [evalZ _ (hB l)];simp [t]
  have un (j) : Y j ≠ 0 := chi_nz sn _
  have nx := moved inj
  have uw : u v ≠ 0 := by rw [ue];exact chi_nz un _
  let r := (aeval (R := K) (pull x V.N.symm)).toRingHom
  refine independentChart t u inj (C (σ := Fin d)) z v uw r s si ?_ ?_ ?_ ?_
  · intro a; simp [r,t]
  · intro a; simp [u]
  · intro j
    rw [show r (X j) = pull x V.N.symm j from aeval_X _ _]
    unfold v z pull
    rw [← V.step j,LinearEquiv.symm_apply_apply,chi_sub nx,te,te,div_mul_cancel₀ _ (chi_nz nx _)]
  intro j
  change Xs j * u (monZ K (B V.vertex)) = u (monZ K (B (V.neighbor j)))
  rw [ue,ue,← chi_axis Xs j,← V.step j,← pull_chi sn,chi_sub un,div_mul_cancel₀ _ (chi_nz un _)]

theorem value (hB : ∀ i, 0 ≤ B i) {L : Type} [CommRing L] (t : L →+* F)
    (x : Fin d → L) (i : Fin n) : t (rows B x i.val) = chi (fun j => t (x j)) (B i) := by
  rw [rows,dite_eq_left i.isLt,map_mono,← chi_up,up_down (hB i)]

namespace View
variable (V : View p G B w)

def cm (K : Type) [Field K] (j : Fin (d+1)) : Small K d :=
  monZ K (V.N (col j - col V.anchor))

def coord (b : K) (j : Fin (d+1)) : Small K d :=
  if j = p.succ then V.cm K j + C b * V.cm K 0 else V.cm K j

def bin (b : K) : Small K d :=
  if 0 ≤ V.N (axis p) then monZ K (V.N (axis p)) + C b
  else 1 + C b * monZ K (V.N (-axis p))

def partExp (j : Fin (d+1)) : Lat d :=
  if j = p.succ ∧ 0 ≤ V.N (axis p) then V.N (col 0 - col V.anchor)
  else V.N (col j - col V.anchor)

theorem partPos (j) : 0 ≤ V.partExp j := by
  unfold partExp
  split <;> exact V.low _

theorem parts (b : K) (j) :
    V.coord b j = monZ K (V.partExp j) * (if j = p.succ then V.bin b else 1) := by
  by_cases e : j = p.succ
  · subst j
    by_cases h : 0 ≤ V.N (axis p)
    · have eq : V.cm K p.succ = V.cm K 0 * monZ K (V.N (axis p)) := by
        rw [cm,cm,← monPlusZ (V.low 0) h,← map_add]
        congr 2
        simp [col,sub_eq_add_neg,add_comm]
      simp only [coord,ite_true,partExp,h,and_self,bin,eq]
      unfold cm
      ring
    have hn := V.sign.resolve_left h
    have eq : V.cm K 0 = V.cm K p.succ * monZ K (V.N (-axis p)) := by
      rw [cm,cm,← monPlusZ (V.low p.succ) hn,← map_add]
      congr 2
      simp [col]; abel
    simp only [coord,ite_true,partExp,h,and_false,ite_false,bin,eq]
    unfold cm
    ring
  simp [coord,e,partExp,cm]

def strict (a : Fin r → K) : Small K d :=
  ∑ i, C (a i) * monZ K (V.N (G i - G V.lead))

def commonExp (m : ℕ) := V.N (G V.lead - (m:ℤ) • col V.anchor)

def marks (m : ℕ) : Set (Small K d) :=
  {f | ∃ i : Fin d, ((∃ j, V.partExp j i ≠ 0) ∨ V.commonExp m i ≠ 0) ∧ X i = f}

def branches (m : ℕ) (a : Fin r → K) (b : K) := insert (V.strict a) (insert (V.bin b) (V.marks m))

theorem evalMonZ [Algebra K F] {x : Fin d → F} (nx : ∀ i, x i ≠ 0)
    {u : Lat d} (hu : 0 ≤ V.N u) :
    aeval (R := K) (pull x V.N.symm) (monZ K (V.N u)) = chi x u := by
  let t := (aeval (R := K) (pull x V.N.symm)).toRingHom
  change t _ = _
  rw [evalZ t hu]
  simp only [t,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,pull_chi nx,
    LinearEquiv.symm_apply_apply]

theorem evalCoord [Algebra K F] (t : Laurent α q →+* F)
    (co : ∀ c, algebraMap K F c = t (scalar α q c)) (b : K)
    (nx : ∀ i, t (Shifted α q p b i) ≠ 0) (j : Fin (d+1)) :
    let x := fun i => t (Shifted α q p b i)
    aeval (R := K) (pull x V.N.symm) (V.coord b j) =
      t (column α q j) / chi x (col V.anchor) := by
  intro x
  let f := aeval (R := K) (pull x V.N.symm)
  have ev (l) : f (V.cm K l) = chi x (col l) / chi x (col V.anchor) := by
    rw [cm,show f _ = _ from V.evalMonZ (K := K) nx (V.low l),chi_sub nx]
  have zero : f (V.cm K 0) = 1 / chi x (col V.anchor) := by
    rw [ev,show col (0:Fin (d+1)) = 0 from rfl];simp [chi]
  have next (i : Fin d) : f (V.cm K i.succ) = x i / chi x (col V.anchor) := by
    rw [ev,show col i.succ = axis i from rfl,chi_axis]
  change f (V.coord b j) = _
  cases j using Fin.cases with
  | zero => simpa [coord,columnZero,(Fin.succ_ne_zero p).symm] using zero
  | succ i =>
    by_cases hi : i = p
    · subst i
      rw [coord,ite_eq_left rfl,map_add,map_mul,next,zero]
      simp [x,Shifted,f,co,div_eq_mul_inv,sub_mul]
    rw [coord,ite_eq_right (fun h => hi (Fin.succ_injective _ h)),next]
    simp [x,Shifted,hi]

theorem evalGraph [Algebra K F] {x : Fin d → F} (nx : ∀ i, x i ≠ 0)
    {m : ℕ} (hm : 0 ≤ V.commonExp m) (a : Fin r → K) :
    aeval (R := K) (pull x V.N.symm) (monZ K (V.commonExp m) * V.strict a) =
      (∑ i, algebraMap K F (a i) * chi x (G i)) / chi x (col V.anchor) ^ m := by
  rw [map_mul,strict,map_sum,Finset.mul_sum,Finset.sum_div,commonExp,
    V.evalMonZ nx hm,chi_sub nx,chi_smul,zpow_natCast]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,aeval_C,V.evalMonZ nx (V.face i),chi_sub nx]
  have nz := chi_nz nx (G V.lead)
  have ne := chi_nz nx (col V.anchor)
  field_simp

end View

/-- The scalar denominator is the original column pivot. The cover and all
row identities use the very same ordered tuple. -/
theorem atlas (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (hB : ∀ i, 0 ≤ B i) (V : View p G B w) (b : K)
    (t : Laurent α q →+* F) (inj : Function.Injective t) [Algebra K F]
    (co : ∀ a, algebraMap K F a = t (scalar α q a)) (j : Fin (d+1)) :
    let v : Pivot := (w,j)
    let e := pairMap t n (rows B (Shifted α q p b)) v
    let D := fun l => e.rangeRestrict (colVar K n (dimQ q+1) l)
    let x := fun i => t (Shifted α q p b i)
    ∃ f : Small K d →ₐ[K] e.range, OpenImage f ∧
      e.range.val.comp f = aeval (R := K) (pull x V.N.symm) ∧
      IsUnit (f (V.coord b j)) ∧ (∀ l : Fin (d+1), D l * f (V.coord b j) = f (V.coord b l)) := by
  intro v e D x
  let ι := e.range.val
  let R := fun i : Fin n => e.rangeRestrict (rowVar K n (dimQ q+1) i)
  let H := rows B (Shifted α q p b)
  let L := chi x (col V.anchor)
  have faithful : Function.Injective ι := fun _ _ h => Subtype.ext h
  have xi : Function.Injective (aeval (R := K) x) := shiftIndependent hc hd t inj co p b
  have nx := moved xi
  have nz (i : Fin n) : t (H i.val) ≠ 0 := by
    rw [show t (H i) = _ from value hB t _ i]
    exact chi_nz nx _
  have ec (l : Fin (d+1)) : ι (D l) = t (column α q l) / t (column α q j) := by
    have h : l.val < dimQ q + 1 := by rw [hd];exact l.isLt
    change e (colVar K n (dimQ q+1) l) = _
    simp [e,v,pairMap,colVar,h]
  have er (l : Fin n) : ι (R l) = t (H l) / t (H w) := by
    change e (rowVar K n (dimQ q+1) l) = _
    simp [e,v,pairMap,rowVar,H]
  have product : ∏ l, R l ^ V.u l = 1 := by
    apply faithful
    rw [map_prod,map_one]
    simp only [map_pow,er,div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,V.mass]
    have e' := congrArg t (cleared hB V (Shifted α q p b))
    simp only [map_prod,map_pow] at e'
    rw [show (∏ l, t (H l.val) ^ V.u l) = t (H w) ^ V.den from e',
      div_self (pow_ne_zero _ (nz w))]
  obtain ⟨inv,hInv⟩ := (vertexUnit V R product).exists_right_inv
  let f : Small K d →ₐ[K] e.range := aeval fun i => R (V.neighbor i) * inv
  have ratio (l) : ι (R l * inv) = chi x (B l) / chi x (B V.vertex) := by
    apply mul_right_cancel₀ (div_ne_zero (nz V.vertex) (nz w))
    rw [← er,← map_mul,mul_assoc,mul_comm inv,hInv,mul_one,er,er]
    unfold H
    rw [value hB,value hB,value hB]
    exact (div_mul_div_cancel₀ (chi_nz nx _)).symm
  have fe : ι.comp f = aeval (R := K) (pull x V.N.symm) := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [AlgHom.comp_apply,aeval_X,aeval_X,ratio,pull,← V.step,LinearEquiv.symm_apply_apply,chi_sub nx]
  have fi : Function.Injective f := by
    intro a c h
    apply independent xi V hB
    rw [← fe,AlgHom.comp_apply,AlgHom.comp_apply,h]
  let P := fun i => monZ K (V.N (B i - B V.vertex))
  have fp (l) : ι (f (P l)) = chi x (B l) / chi x (B V.vertex) := by
    rw [← AlgHom.comp_apply,fe,V.evalMonZ nx (V.row l),chi_sub nx]
  have fc (l : Fin (d+1)) : ι (f (V.coord b l)) = t (column α q l) / L := by
    rw [← AlgHom.comp_apply,fe]
    exact V.evalCoord t co b nx l
  have cj := ((allUnits hc j (by rw [hd];exact j.isLt)).map t).ne_zero
  have rlaw (l : Fin n) : R l * f (P w) = f (P l) := by
    apply faithful
    rw [map_mul,er,fp,fp]
    unfold H
    rw [value hB,value hB,div_mul_div_cancel₀ (chi_nz nx (B w))]
  have claw (l : Fin (d+1)) : D l * f (V.coord b j) = f (V.coord b l) := by
    apply faithful
    rw [map_mul,ec,fc,fc,div_mul_div_cancel₀ cj]
  have unitR : IsUnit (f (P w)) := by
    apply IsUnit.of_mul_eq_one (R V.vertex)
    rw [mul_comm,rlaw]
    apply faithful
    rw [fp,div_self (chi_nz nx _),map_one]
  have anchor (u : Fin (d+1)) : ∃ a, ι a = chi x (col u) / t (column α q j) := by
    cases u using Fin.cases with
    | zero =>
      refine ⟨D (0:Fin (d+1)).val,?_⟩
      rw [ec];simp [columnZero,col,chi]
    | succ i =>
      rw [show col i.succ = axis i from rfl,chi_axis]
      by_cases hi : i = p
      · subst i
        refine ⟨D p.succ - algebraMap K e.range b * D (0:Fin (d+1)).val,?_⟩
        rw [map_sub,map_mul,ec,ec,ι.commutes,co]
        simp [x,Shifted,columnZero,div_eq_mul_inv,sub_mul]
      refine ⟨D i.succ,?_⟩
      rw [ec];simp [x,Shifted,hi]
  obtain ⟨a,ha⟩ := anchor V.anchor
  have unitC : IsUnit (f (V.coord b j)) := by
    apply IsUnit.of_mul_eq_one a
    apply faithful
    rw [map_mul,fc,ha,div_mul_div_cancel₀ (chi_nz nx _),div_self cj,map_one]
  refine ⟨f,?_,fe,unitC,claw⟩
  have onto : Function.Surjective e.rangeRestrict := by rintro ⟨_,a,rfl⟩;exact ⟨a,rfl⟩
  apply byGenerators e.rangeRestrict onto fi
  rintro (l|l)
  · exact ⟨P l,P w,unitR,by simpa [R,rowVar] using rlaw l⟩
  let a : Fin (d+1) := ⟨l.val,by have := l.isLt;omega⟩
  exact ⟨V.coord b a,V.coord b j,unitC,by simpa [D,colVar,a,Nat.lt_succ_iff.mp l.isLt] using claw a⟩

theorem homValue {q : Request} (v : Pivot) {p : Poly} (hp : Fits (dimQ q) p)
    (τ ρ : RingP K →+* F) (co : ∀ c, ρ (C c) = τ (C c)) (y : F)
    (h0 : ρ (X (slot q (v.1,0))) = y)
    (hv : ∀ i < dimQ q, ρ (X (slot q (v.1,i+1))) = y * τ (X i)) :
    let g := readP α p
    ρ (homAt q v g.totalDegree g) = y ^ g.totalDegree * τ g := by
  intro g
  conv => rhs;arg 2;rw [g.as_sum]
  rw [homAt,sum_def,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have le : Finsupp.degree e ≤ g.totalDegree := le_totalDegree he
  have dir (i) (m : i ∈ e.support) : ρ (X (liftIndex q v i)) = y * τ (X i) :=
    hv i (Finset.mem_range.mp (R31Newton67.graph_bound hp he m))
  have mult : (∏ i ∈ e.support, ρ (X (liftIndex q v i)) ^ e i) =
      y ^ Finsupp.degree e * ∏ i ∈ e.support, τ (X i) ^ e i := by
    calc
      _ = ∏ i ∈ e.support, (y ^ e i * τ (X i) ^ e i) := by
        apply Finset.prod_congr rfl
        intro i m
        rw [dir i m,mul_pow]
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum];rfl
  simp only [monomial_eq,rename_C,map_mul,Finsupp.prod,map_prod,map_pow,rename_X,co,h0]
  rw [mult]
  change y^(_-Finsupp.degree e) * (_ * (y^Finsupp.degree e * _)) = y^g.totalDegree * _
  rw [mul_left_comm (y^_) (τ (C _)),← mul_assoc (y^_) (y^_),← pow_add,
    Nat.sub_add_cancel le,mul_left_comm]

theorem readForm {x : RingP K →+* F} (t : Laurent α q →+* F)
    (hv : ∀ i, x (X i) = t (column α q (i+1))) (hc : ∀ c, x (C c) = t (scalar α q c))
    (b : K) (a : Fin r → K) (hg : ∀ i, 0 ≤ G i) :
    x (form p b G a) = ∑ i, t (scalar α q (a i)) * chi (fun j => t (Shifted α q p b j)) (G i) := by
  have m (i) : x (dx p b i) = t (Shifted α q p b i) := by
    by_cases h : i = p <;> simp [dx,Shifted,h,hv,hc]
  rw [form,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,hc,map_mono,← chi_up,up_down (hg i)]
  simp only [m]

theorem clearPrime {J : Ideal A} [hp : J.IsPrime] {u y a b : A} (hu : IsUnit u)
    (hy : y ∉ J) (l m : ℕ) (eq : a * (y*u)^m = b * y^l) : a ∈ J ↔ b ∈ J := by
  have nu : u ∉ J := fun h => J.ne_top_iff_one.mp hp.ne_top (J.mem_of_dvd hu.dvd h)
  have off (x : A) (h : x ∉ J) (s : ℕ) : x^s ∉ J := fun e => h (hp.mem_of_pow_mem _ e)
  have yn := off (y*u) (fun h => (hp.mul_mem_iff_mem_or_mem.mp h).elim hy nu) m
  have yn' := off y hy l
  have z := show a * (y*u)^m ∈ J ↔ b * y^l ∈ J by rw [eq]
  simpa only [hp.mul_mem_iff_mem_or_mem,yn,yn',or_false] using z

theorem inMon (P : Ideal (Small K d)) [hp : P.IsPrime] {g : Lat d} (hg : 0 ≤ g) :
    monZ K g ∈ P ↔ ∃ i, g i ≠ 0 ∧ X i ∈ P := by
  have pow (i) : (X i : Small K d) ^ down g i ∈ P ↔ g i ≠ 0 ∧ X i ∈ P := by
    by_cases z : g i = 0
    · simp [down,z,P.ne_top_iff_one.mp hp.ne_top]
    have n : down g i ≠ 0 := by unfold down; have := hg i;change 0 ≤ g i at this;omega
    rw [and_iff_right z]
    exact ⟨hp.mem_of_pow_mem _,fun e => P.pow_mem_of_mem e _ (Nat.pos_of_ne_zero n)⟩
  have prod (T : Finset (Fin d)) : ∏ i ∈ T, (X i : Small K d) ^ down g i ∈ P ↔
      ∃ i ∈ T, g i ≠ 0 ∧ X i ∈ P := by
    induction T using Finset.induction_on with
    | empty => simp [P.ne_top_iff_one.mp hp.ne_top]
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi,hp.mul_mem_iff_mem_or_mem,pow,ih]
      simp
  simpa [monZ,mono] using prod Finset.univ

namespace View
variable (V : View p G B w)

theorem onSupport (P : Ideal (Small K d)) [hp : P.IsPrime] (a : Fin r → K) (b : K)
    {m : ℕ} (hm : 0 ≤ V.commonExp m) :
    ((∃ j, V.coord b j ∈ P) ∨ monZ K (V.commonExp m) * V.strict a ∈ P) ↔
      ∃ f ∈ V.branches m a b, f ∈ P := by
  have cols (j) : V.coord b j ∈ P ↔
      (∃ i, V.partExp j i ≠ 0 ∧ X i ∈ P) ∨ (j = p.succ ∧ V.bin b ∈ P) := by
    rw [V.parts,hp.mul_mem_iff_mem_or_mem,inMon _ (V.partPos j)]
    by_cases e : j = p.succ <;> simp [e,P.ne_top_iff_one.mp hp.ne_top]
  simp only [cols,hp.mul_mem_iff_mem_or_mem,inMon _ hm,branches,Set.mem_insert_iff,marks,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨j,⟨i,hi,h⟩|⟨_,h⟩⟩|⟨i,hi,h⟩|h)
    · exact ⟨_,.inr (.inr ⟨i,.inl ⟨j,hi⟩,rfl⟩),h⟩
    · exact ⟨_,.inr (.inl rfl),h⟩
    · exact ⟨_,.inr (.inr ⟨i,.inr hi,rfl⟩),h⟩
    exact ⟨_,.inl rfl,h⟩
  rintro ⟨_,rfl|rfl|⟨i,⟨j,hi⟩|hi,rfl⟩,h⟩
  · exact .inr (.inr h)
  · exact .inl ⟨p.succ,.inr ⟨rfl,h⟩⟩
  · exact .inl ⟨j,.inl ⟨i,hi,h⟩⟩
  exact .inr (.inl ⟨i,hi,h⟩)

/-- Integral degree budget includes all the homogenizing zeros. -/
theorem commonPos {m : ℕ} (hg : ∀ i, 0 ≤ G i) (bound : ∀ i, ∑ j, G i j ≤ (m : ℤ)) :
    0 ≤ V.commonExp m := by
  let g := G V.lead
  let L := col V.anchor
  have eq : g - (m:ℤ) • L = (∑ i, g i • (axis i - L)) + ((m : ℤ) - ∑ i, g i) • (0 - L) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,R31Newton67.basis_sum,
      smul_zero,sub_smul]
    abel
  change 0 ≤ V.N (g - (m:ℤ) • L)
  rw [eq,map_add,map_sum,map_smul]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    rw [map_smul]
    exact smul_nonneg (hg _ i) (V.low i.succ)
  exact smul_nonneg (sub_nonneg.mpr (bound _)) (V.low 0)
end View

/-- Comparison in the image, without specializing to a smaller residue field.
The polynomial degree on the left is the actual degree, independent of the
chosen upper bound on the shifted display on the right. -/
theorem transfer [Algebra K A] [Algebra K F]
    (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (fit : Fits (dimQ q) (graphP q)) (v : Pivot) (j : Fin (d+1))
    (V : View p G B w) (D : ℕ → A) (t : Laurent α q →+* F)
    (co : ∀ c, algebraMap K F c = t (scalar α q c))
    (a : Fin r → K) (b : K) (hg : ∀ i, 0 ≤ G i)
    (eq : readP α (graphP q) = form p b G a) {m : ℕ} (hm : 0 ≤ V.commonExp m)
    (nx : ∀ i, t (Shifted α q p b i) ≠ 0)
    (ι : A →ₐ[K] F) (inj : Function.Injective ι)
    (f : Small K d →ₐ[K] A) (fe : ι.comp f =
      aeval (R := K) (pull (fun i => t (Shifted α q p b i)) V.N.symm))
    (unit : IsUnit (f (V.coord b j)))
    (claw : ∀ l : Fin (d+1), D l * f (V.coord b j) = f (V.coord b l))
    (P : Ideal A) [hp : P.IsPrime] :
    support α q v D P ↔ ∃ z ∈ V.branches m a b, f z ∈ P := by
  let π : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => D (i % (dimQ q+1)))
  let τ : RingP K →+* F := eval₂Hom (t.comp (scalar α q)) (fun i => t (column α q (i+1)))
  let ρ := ι.toRingHom.comp π
  let x := fun i => t (Shifted α q p b i)
  let L := chi x (col V.anchor)
  let u := f (V.coord b j)
  have hu : ι u ≠ 0 := (unit.map ι).ne_zero
  have val (l) (hl : l < dimQ q+1) : π (X (slot q (v.1,l))) = D l := by
    simp [π,slot,Nat.mod_eq_of_lt hl]
  have ev (l : Fin (d+1)) : ι (D l) * ι u = t (column α q l) / L := by
    rw [← map_mul,show D l * u = _ from claw l,← AlgHom.comp_apply,fe]
    exact V.evalCoord t co b nx l
  have e0 : ι (D 0) * ι u = 1 / L := by simpa [columnZero] using ev 0
  have h0 : ρ (X (slot q (v.1,0))) = ι (D 0) := by simp [ρ,val]
  have hn (i) (hi : i < dimQ q) : ρ (X (slot q (v.1,i+1))) = ι (D 0) * τ (X i) := by
    apply mul_right_cancel₀ hu
    let l : Fin d := ⟨i,hd ▸ hi⟩
    have vc := val (i+1) (Nat.succ_lt_succ hi)
    change ι (π _) * ι u = _
    rw [vc,show i+1 = l.succ.val from rfl,ev,mul_right_comm,e0]
    change _ = 1 / L * τ (X i)
    simp [τ,l,div_eq_mul_inv,mul_comm]
  have co' (c) : ρ (C c) = τ (C c) := by simp [ρ,π,τ,co]
  let g := readP α (graphP q)
  have graph : π (actualHom α q v) * (D 0 * u)^m =
      f (monZ K (V.commonExp m) * V.strict a) * D 0 ^ g.totalDegree := by
    apply inj
    rw [map_mul,map_pow,map_mul,e0,map_mul,map_pow,← AlgHom.comp_apply,fe,
      V.evalGraph nx hm]
    have hom := homValue (α := α) v fit τ ρ co' _ h0 hn
    change ρ (homAt q v g.totalDegree g) * _ = _
    rw [hom,show τ g = _ from congrArg τ eq,
      readForm (x := τ) t (fun _ => by simp [τ]) (fun _ => by simp [τ]) b a hg]
    simp only [co,div_eq_mul_inv,x,L,g]
    ring
  have columnHit : π (readP α (divisorP q v)) ∈ P ↔ ∃ l, f (V.coord b l) ∈ P := by
    rw [rowProduct hc,primeProduct]
    constructor
    · rintro ⟨_,mem,h⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
      let a : Fin (d+1) := ⟨l,by rw [← hd];exact List.mem_range.mp hl⟩
      refine ⟨a,?_⟩
      rw [← claw]
      rw [val _ (List.mem_range.mp hl)] at h
      exact P.mul_mem_right _ h
    rintro ⟨l,h⟩
    have hl : l.val < dimQ q+1 := by rw [hd];exact l.isLt
    refine ⟨_,List.mem_map.mpr ⟨l.val,List.mem_range.mpr hl,rfl⟩,?_⟩
    rw [val _ hl]
    rw [← claw] at h
    exact (hp.mul_mem_iff_mem_or_mem.mp h).resolve_right
      (fun hit => P.ne_top_iff_one.mp hp.ne_top (P.mem_of_dvd unit.dvd hit))
  change π (readP α (divisorP q v)) ∈ P ∨ π (actualHom α q v) ∈ P ↔ _
  rw [columnHit]
  refine Iff.trans (b := (∃ l, f (V.coord b l) ∈ P) ∨
    f (monZ K (V.commonExp m) * V.strict a) ∈ P) ?_ (V.onSupport (P.comap f.toRingHom) a b hm)
  by_cases h : D 0 ∈ P
  · have yes : ∃ l, f (V.coord b l) ∈ P :=
      ⟨0,by rw [← claw];exact P.mul_mem_right _ h⟩
    simp only [yes,true_or]
  rw [clearPrime unit h _ _ graph]

def logN (K : Type) [Field K] (N : Iso d) (i : Fin d) :
    Derivation K (Small K d) (Small K d) :=
  mkDerivation K (fun j => (N.symm (axis j) i : Small K d) * X j)

theorem logLaw (N : Iso d) (i : Fin d) {g : Lat d} (hg : 0 ≤ N g) :
    logN K N i (monZ K (N g)) = (g i : Small K d) * monZ K (N g) := by
  let D := logN K N i
  let a := N g
  let f := fun j => (X j : Small K d) ^ down a j
  let u := fun j => a j * N.symm (axis j) i
  have pow (j : Fin d) (n : ℕ) : D (X j ^ n) =
      (n : Small K d) * (N.symm (axis j) i : Small K d) * X j ^ n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow,show D (X j) = _ from mkDerivation_X K _ j]
      simp only [Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,pow_succ]
      ring
  have one (j) : D (f j) = (u j : Small K d) * f j := by
    have cast : (down a j : Small K d) = (a j : Small K d) := by
      rw [← Int.cast_natCast,show (down a j : ℤ) = a j from Int.toNat_of_nonneg (hg j)]
    unfold f u
    rw [pow,cast,Int.cast_mul]
  have prod (T : Finset (Fin d)) : D (∏ j ∈ T, f j) =
      ((∑ j ∈ T, u j : ℤ) : Small K d) * ∏ j ∈ T, f j := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,Derivation.leibniz,one,ih,Int.cast_add]
      simp only [smul_eq_mul]
      ring
  have eq : (∑ j, u j) = g i := by
    rw [← R31Newton67.transform N.symm a i,show a = N g from rfl,LinearEquiv.symm_apply_apply]
  rw [← eq]
  exact prod _

namespace View
variable (V : View p G B w)
def terms (a : Fin r → K) (ρ : Small K d →+* k) (i : Fin r) :=
  ρ (C (a i) * monZ K (V.N (G i - G V.lead)))

def Test (a : Fin r → K) (b : K) : Prop :=
  ∀ (k : Type) [Field k] (ρ : Small K d →+* k), (∑ i, V.terms a ρ i) = 0 →
    ∃ l, (l = p → ρ (V.bin b) ≠ 0) ∧ (∑ i, (G i l : k) * V.terms a ρ i) ≠ 0

theorem leadTerm (a : Fin r → K) (ha : ∀ i, a i ≠ 0) (ρ : Small K d →+* k) :
    V.terms a ρ V.lead ≠ 0 := by
  simpa [terms,monZ,mono,down] using
    (map_ne_zero (ρ.comp C)).mpr (ha V.lead)

theorem derivative (a : Fin r → K) (ρ : Small K d →+* k) (l : Fin d)
    (h : (∑ i, V.terms a ρ i) = 0) :
    ρ (logN K V.N l (V.strict a)) = ∑ i, (G i l : k) * V.terms a ρ i := by
  have term (i) : ρ (logN K V.N l (C (a i) * monZ K (V.N (G i - G V.lead)))) =
      (G i l : k) * V.terms a ρ i - (G V.lead l : k) * V.terms a ρ i := by
    rw [Derivation.leibniz,logLaw _ _ (V.face i)]
    simp [terms]
    ring
  rw [strict,map_sum,map_sum]
  simp only [term,Finset.sum_sub_distrib,← Finset.mul_sum,h,mul_zero,sub_zero]

theorem binDerivative (b : K) (hb : b ≠ 0) (ρ : Small K d →+* k)
    (z : ρ (V.bin b) = 0) (i : Fin d) :
    (i ≠ p → ρ (logN K V.N i (V.bin b)) = 0) ∧
    (i = p → ρ (logN K V.N i (V.bin b)) ≠ 0) := by
  by_cases h : 0 ≤ V.N (axis p)
  · rw [bin,ite_eq_left h] at z ⊢
    rw [map_add] at z
    rw [map_add,logLaw _ _ h]
    constructor
    · intro hi; simp [axis,hi]
    rintro rfl
    simp only [axis,Pi.single_eq_same,Int.cast_one,one_mul] at *
    have nz := (map_ne_zero (ρ.comp C)).mpr hb
    simp only [RingHom.comp_apply] at nz
    simp
    intro e
    rw [e,zero_add] at z
    exact nz z
  have hn := V.sign.resolve_left h
  rw [bin,ite_eq_right h] at z ⊢
  rw [map_add,map_one,map_mul] at z
  rw [map_add,Derivation.leibniz,logLaw _ _ hn]
  constructor
  · intro hi; simp [axis,hi]
  rintro rfl
  simp [axis]
  refine ⟨(map_ne_zero (ρ.comp C)).mpr hb,?_⟩
  intro e
  simp only [axis,map_neg] at z
  rw [e,mul_zero,add_zero] at z
  exact one_ne_zero z

theorem frames (m : ℕ) (a : Fin r → K) (b : K) (hb : b ≠ 0)
    (test : V.Test a b) (k : Type) [Field k] (ρ : Small K d →+* k) :
    Adapted K d ρ (V.branches m a b) := by
  let D := fun i z => ρ (logN K V.N i z)
  have der (i : Fin d) : DerivAt (K := K) ρ (D i) := by
    exact ⟨fun a => by simp [D],fun a b => by simp [D],
      fun a b => by simp [D,Derivation.leibniz]⟩
  have base : Adapted K d ρ (V.marks m) := by
    let I := Finset.univ.filter fun i => ((∃ j, V.partExp j i ≠ 0) ∨ V.commonExp m i ≠ 0) ∧
      ρ (X i) = 0
    refine ⟨X,I,affineParameters (AlgEquiv.refl (R := K) (A₁ := Small K d)) ρ,?_⟩
    intro f
    constructor
    · rintro ⟨⟨i,e,rfl⟩,z⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,z⟩,rfl⟩
    rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,(Finset.mem_filter.mp h).2.1,rfl⟩,(Finset.mem_filter.mp h).2.2⟩
  have kill (i) : ∀ z ∈ V.marks m, ρ z = 0 → D i z = 0 := by
    rintro _ ⟨j,_,rfl⟩ h
    simp [D,logN,h]
  have plus := addBranch base _ (der p) (kill p) (b := V.bin b)
    (fun z => (V.binDerivative b hb ρ z p).2 rfl)
  by_cases z : ρ (V.strict a) = 0
  · have hz : (∑ i, V.terms a ρ i) = 0 := by simpa only [strict,map_sum,terms] using z
    obtain ⟨i,hi,nz⟩ := test k ρ hz
    apply addBranch plus _ (der i)
    · rintro f (rfl|hf) e
      · exact (V.binDerivative b hb ρ e i).1 (fun h => hi h e)
      exact kill i f hf e
    intro _
    unfold D
    rw [V.derivative a ρ i hz]
    exact nz
  obtain ⟨x,I,hx,h⟩ := plus
  refine ⟨x,I,hx,fun f => ?_⟩
  rw [← h]
  constructor
  · rintro ⟨rfl|hf,e⟩
    · exact (z e).elim
    exact ⟨hf,e⟩
  exact fun h => ⟨.inr h.1,h.2⟩
end View

def Transverse (p : Fin d) (G : Fin r → Lat d) (a : Fin r → K) (b : K) : Prop :=
  ∀ {n : ℕ} {B : Fin n → Lat d} {w : Fin n} (V : View p G B w), V.Test a b

/-- An integral test in the leading monomials suffices in every residue field.
No fraction-field choice or open chart is part of the hypothesis. -/
theorem system (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (fit : Fits (dimQ q) (graphP q)) (p : Fin d) (b : K) (hb : b ≠ 0)
    (G : Fin r → Lat d) (a : Fin r → K) (i₀ : Fin r)
    (hg : ∀ i, 0 ≤ G i) (m : ℕ) (bd : ∀ i, ∑ j, G i j ≤ (m : ℤ))
    (eq : readP α (graphP q) = form p b G a) (test : Transverse p G a b) :
    ∃ (n : ℕ) (B : Fin n → Lat d), (∀ i, 0 ≤ B i) ∧ (∃ i, B i p = 0) ∧
      Cover n (rows B (Shifted α q p b)) ∧
      ∀ (F : Type) [Field F] (t : Laurent α q →+* F), Function.Injective t →
        (∀ i : Fin n, t (rows B (Shifted α q p b) i.val) ≠ 0) ∧
        ∀ v : Pivot, v.1 < n → v.2 < dimQ q+1 →
          ChartTest t n (rows B (Shifted α q p b)) v := by
  obtain ⟨n,B,hB,hit,views⟩ := organize p G i₀
  refine ⟨n,B,hB,hit,coverRows hc hd hit b,?_⟩
  intro F fld t inj
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  have nx := moved (shiftIndependent hc hd t inj (fun _ => rfl) p b)
  constructor
  · intro i
    rw [value hB]
    exact chi_nz nx _
  rintro ⟨l,j⟩ hl hj
  let w : Fin n := ⟨l,hl⟩
  let c : Fin (d+1) := ⟨j,by rw [← hd];exact hj⟩
  obtain ⟨V⟩ := views w
  let v : Pivot := (w,c)
  let e := pairMap t n (rows B (Shifted α q p b)) v
  let D := fun i => e.rangeRestrict (colVar K n (dimQ q+1) i)
  obtain ⟨f,hf,fe,unit,law⟩ := atlas hc hd hB V b t inj (fun _ => rfl) c
  change Crosses K (dimQ q) (support α q v D)
  refine cast (congrArg (fun l => Crosses K l (support α q v D)) hd.symm) ?_
  exact openCrosses hf (V.branches m a b) (support α q v D)
    (transfer hc hd fit v c V D t (fun _ => rfl) a b hg eq (V.commonPos hg bd) nx
      e.range.val (fun _ _ h => Subtype.ext h) f fe unit law)
    (V.frames m a b hb (test V))

theorem resolveForm (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (fit : Fits (dimQ q) (graphP q)) (p : Fin d) (b : K) (hb : b ≠ 0)
    (G : Fin r → Lat d) (a : Fin r → K) (i₀ : Fin r)
    (hg : ∀ i, 0 ≤ G i) (m : ℕ) (bd : ∀ i, ∑ j, G i j ≤ (m : ℤ))
    (eq : readP α (graphP q) = form p b G a) (test : Transverse p G a b) :
    Resolved α q := by
  obtain ⟨n,B,_,_,cover,all⟩ := system hc hd fit p b hb G a i₀ hg m bd eq test
  refine ⟨n,_,cover,?_⟩
  intro dom v hw hj _
  exact (all _ _ (IsFractionRing.injective _ _)).2 v hw hj

def powerExp (p : Fin d) (m : ℕ) (i : Fin d) : Lat d :=
  if i = p then (m:ℤ) • axis p else axis i

def powerGraph (p : Fin d) (m : ℕ) (a : Fin d → K) (b : K) : RingP K :=
  ∑ i, C (a i) * (if i = p then (X i.val - C b)^m else X i.val)

theorem axisNN (i : Fin d) : 0 ≤ axis i := by
  intro j
  simp [axis,Pi.single_apply]
  split <;> norm_num

theorem monAxisPower (i : Fin d) (m : ℕ) (x : Fin d → A) :
    mono x (down ((m:ℤ) • axis i)) = x i ^ m := by
  unfold mono
  rw [Fintype.prod_eq_single i]
  · simp [down,axis]
  intro k hk
  simp [down,axis,Pi.single_eq_of_ne hk]

theorem powerForm (p : Fin d) (m : ℕ) (a : Fin d → K) (b : K) :
    powerGraph p m a b = form p b (powerExp p m) a := by
  unfold powerGraph form
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i = p
  · subst i
    rw [powerExp,ite_eq_left rfl,ite_eq_left rfl,monAxisPower,dx,ite_eq_left rfl]
  rw [powerExp,ite_eq_right e,ite_eq_right e,R31Newton67.mono_axis,dx,ite_eq_right e]

theorem powerTest (p : Fin d) (m : ℕ) (a : Fin d → K) (ha : ∀ i, a i ≠ 0)
    (b : K) : Transverse p (powerExp p m) a b := by
  intro n B w V k fld ρ zero
  let z := V.terms a ρ
  have lead : z V.lead ≠ 0 := V.leadTerm a ha ρ
  have someTerm : ∃ i, i ≠ p ∧ z i ≠ 0 := by
    by_contra! h
    have only : ∑ i, z i = z p := Fintype.sum_eq_single p h
    change ∑ i, z i = 0 at zero
    rw [only] at zero
    by_cases e : V.lead = p
    · exact lead (by rw [e];exact zero)
    exact lead (h _ e)
  obtain ⟨i,ne,nz⟩ := someTerm
  refine ⟨i,fun h => (ne h).elim,?_⟩
  rw [Fintype.sum_eq_single i]
  · simpa [powerExp,ne,axis,z] using nz
  intro j hj
  by_cases h : j = p
  · simp [powerExp,h,axis,ne]
  simp [powerExp,h,axis,Ne.symm hj]

theorem degreeAxis (i : Fin d) : ∑ j, axis i j = 1 := by
  simp [axis,Pi.single_apply]

/-- Arbitrary number of variables, translation, nonzero coefficients and
positive power. Only semantic equality and the inherited code bounds matter. -/
theorem powers (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (fit : Fits (dimQ q) (graphP q)) (p : Fin d) (m : ℕ) (hm : 0 < m)
    (a : Fin d → K) (ha : ∀ i, a i ≠ 0) (b : K) (hb : b ≠ 0)
    (eq : readP α (graphP q) = powerGraph p m a b) :
    Resolved α q ∧ Modification α q := by
  have hg (i) : 0 ≤ powerExp p m i := by
    unfold powerExp
    split
    · exact smul_nonneg (Int.natCast_nonneg m) (axisNN p)
    exact axisNN _
  have bd (i) : ∑ j, powerExp p m i j ≤ (m : ℤ) := by
    by_cases hi : i = p
    · simp only [powerExp,ite_eq_left hi,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
        degreeAxis,mul_one,le_refl]
    simp only [powerExp,ite_eq_right hi,degreeAxis]
    omega
  have res := resolveForm hc hd fit p b hb _ a p hg m bd (eq.trans (powerForm p m a b))
    (powerTest p m a ha b)
  exact ⟨res,R31Histories70.construct hc fit res⟩

theorem cubic :
    ∃ c : FieldCode, let q := Freeze.cubeQ c
      Isolates (fieldQ q) 0 ∧ R31Centres67.Actual (0:ℚ) q ∧
      R31Faces66.Singular (readP (0:ℚ) (graphP q)) ∧ ¬ R31Centres67.Arrangement (0:ℚ) q ∧
      ¬ Shape (0:ℚ) q ∧ Resolved (0:ℚ) q ∧ Modification (0:ℚ) q := by
  obtain ⟨c,iso,_,_,ac,eq,sing,ns,ne,_⟩ := Freeze.legal
  let q := Freeze.cubeQ c
  have h : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact iso
  have fit : Fits (dimQ q) (graphP q) :=
    R31Atlas59.graph_fits (r := 2) rfl (show R31Query57.Good 2 Freeze.cubeWord from ac.2.2.2.2.2)
  have eq' : readP (0:ℚ) (graphP q) = powerGraph (0 : Fin 4) 3 (fun _ => 1) 1 := by
    rw [eq]
    simp [powerGraph,Fin.sum_univ_four,Freeze.base]
  exact ⟨c,iso,ac,sing,ns,ne,powers h rfl fit (0 : Fin 4) 3 (by decide)
    (fun _ => 1) (fun _ => one_ne_zero) 1 one_ne_zero eq'⟩

/- A symmetric display. Its two translated terms are reflected in the
quadrilateral of exponents 0, y, z, y+z. -/
def rectExp (m : ℕ) : Fin 5 → Lat 4 :=
  ![(m:ℤ) • axis 0, (m:ℤ) • axis 0 + axis 1 + axis 2, axis 1, axis 2, axis 3]

def rectangle (m : ℕ) (a : Fin 5 → K) (b : K) : RingP K :=
  C (a 0) * (X 0 - C b)^m + C (a 1) * ((X 0 - C b)^m * X 1 * X 2) +
    C (a 2) * X 1 + C (a 3) * X 2 + C (a 4) * X 3

theorem monZScale {e : Lat d} (he : 0 ≤ e) (m : ℕ) :
    monZ K ((m:ℤ) • e) = monZ K e ^ m := by
  induction m with
  | zero => simp [monZ,R31Newton67.mono_zero]
  | succ m ih =>
    rw [Nat.cast_succ,add_smul,one_smul,monPlusZ (smul_nonneg (Int.natCast_nonneg m) he)
      he,ih,pow_succ]

theorem rectForm (m : ℕ) (a : Fin 5 → K) (b : K) :
    rectangle m a b = form 0 b (rectExp m) a := by
  have plus {u v : Lat 4} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      mono (dx 0 b) (down (u+v)) = mono (dx 0 b) (down u) * mono (dx 0 b) (down v) := by
    simp only [mono,down,Pi.add_apply,Int.toNat_add (hu _) (hv _),pow_add,Finset.prod_mul_distrib]
  have pos : 0 ≤ (m:ℤ) • axis (0:Fin 4) := smul_nonneg (Int.natCast_nonneg m) (axisNN _)
  rw [form,Fin.sum_univ_succ,Fin.sum_univ_four]
  change _ = C (a 0) * mono (dx (0:Fin 4) b) (down ((m:ℤ) • axis 0)) +
    (C (a 1) * mono (dx (0:Fin 4) b) (down ((m:ℤ) • axis 0 + axis 1 + axis 2)) +
    C (a 2) * mono (dx (0:Fin 4) b) (down (axis 1)) +
    C (a 3) * mono (dx (0:Fin 4) b) (down (axis 2)) +
    C (a 4) * mono (dx (0:Fin 4) b) (down (axis 3)))
  rw [plus (add_nonneg pos (axisNN _)) (axisNN _),plus pos (axisNN _)]
  rw [monAxisPower]
  simp [R31Newton67.mono_axis,dx,rectangle,add_assoc]

theorem rectRelation {m : ℕ} {B : Fin n → Lat 4} (V : View 0 (rectExp m) B w) (b : K)
    (ρ : Small K 4 →+* k) (hb : ρ (V.bin b) = 0) :
    let M := fun i => ρ (monZ K (V.N (rectExp m i - rectExp m V.lead)))
    M 0 * M 1 = M 2 * M 3 * (-ρ (C b))^(2*m) := by
  intro M
  let E := fun i => V.N (rectExp m i - rectExp m V.lead)
  have rel : E 0 + E 1 = (E 2 + E 3) + ((↑(2*m):ℤ) • V.N (axis 0)) := by
    unfold E
    rw [← map_smul,← map_add,← map_add,← map_add]
    congr 1
    change (m:ℤ) • axis 0 - _ + ((m:ℤ) • axis 0 + axis 1 + axis 2 - _) =
      (axis 1 - _ + (axis 2 - _)) + _
    rw [two_mul,Nat.cast_add,add_smul]
    abel
  have pair (i j) : M i * M j = ρ (monZ K (E i + E j)) := by
    rw [monPlusZ (V.face i) (V.face j),map_mul]
  rw [pair,pair]
  by_cases h : 0 ≤ V.N (axis 0)
  · rw [View.bin,ite_eq_left h,map_add] at hb
    rw [rel,monPlusZ (add_nonneg (V.face 2) (V.face 3))
      (smul_nonneg (Int.natCast_nonneg _) h),monZScale h,map_mul,map_pow,eq_neg_of_add_eq_zero_left hb]
  have hn := V.sign.resolve_left h
  rw [View.bin,ite_eq_right h,map_add,map_one,map_mul] at hb
  have inv : ρ (monZ K (V.N (-axis 0))) * -ρ (C b) = 1 := by
    rw [mul_neg,mul_comm,← eq_neg_of_add_eq_zero_left hb]
  have rev : E 2 + E 3 = E 0 + E 1 + ((↑(2*m):ℤ) • V.N (-axis 0)) := by
    rw [rel,map_neg,smul_neg];abel
  rw [rev,monPlusZ (add_nonneg (V.face 0) (V.face 1))
    (smul_nonneg (Int.natCast_nonneg _) hn),monZScale hn,map_mul,map_pow,
    mul_assoc,← mul_pow,inv,one_pow,mul_one]

theorem rectTest [CharZero K] (m : ℕ) (hm : 0 < m) (a : Fin 5 → K)
    (ha : ∀ i, a i ≠ 0) (b : K) (det : a 0 * a 1 * (-b)^(2*m) ≠ a 2 * a 3) :
    Transverse 0 (rectExp m) a b := by
  intro n B w V k fld ρ hz
  let z := V.terms a ρ
  let L := fun j => (∑ i, (rectExp m i j : k) * z i)
  have h0 : L 0 = (m:k)*z 0 + (m:k)*z 1 := by
    simp [L,Fin.sum_univ_succ,rectExp,axis,Pi.single_apply]
  have h1 : L 1 = z 1 + z 2 := by simp [L,Fin.sum_univ_succ,rectExp,axis,Pi.single_apply]
  have h2 : L 2 = z 1 + z 3 := by simp [L,Fin.sum_univ_succ,rectExp,axis,Pi.single_apply]
  have h3 : L 3 = z 4 := by simp [L,Fin.sum_univ_succ,rectExp,axis,Pi.single_apply]
  change ∑ i, z i = 0 at hz
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hz
  change z 0 + (z 1 + (z 2 + (z 3 + z 4))) = 0 at hz
  by_contra! no
  have y := no 1 (by simp)
  have t := no 2 (by simp)
  have u := no 3 (by simp)
  change L 1 = 0 at y
  change L 2 = 0 at t
  change L 3 = 0 at u
  rw [h1] at y
  rw [h2] at t
  rw [h3] at u
  have y' : z 2 = -z 1 := eq_neg_of_add_eq_zero_right y
  have t' : z 3 = -z 1 := eq_neg_of_add_eq_zero_right t
  have e : z 0 = z 1 := by linear_combination hz - y - t - u
  have nz : z 1 ≠ 0 := by
    intro zero
    have ne : z V.lead ≠ 0 := V.leadTerm a ha ρ
    apply ne
    generalize V.lead = i
    fin_cases i <;> simp [e,y',t',u,zero]
  let φ : K →+* k := ρ.comp C
  have edge : ρ (V.bin b) = 0 := by
    by_contra miss
    have van : L 0 = 0 := no 0 (fun _ => miss)
    have pos : (↑(2*m) : k) ≠ 0 := by
      simpa only [map_natCast] using (map_ne_zero φ).mpr (show (↑(2*m) : K) ≠ 0 by exact_mod_cast (by omega : 2*m ≠ 0))
    apply mul_ne_zero pos nz
    rw [two_mul,Nat.cast_add,add_mul]
    rw [h0,e] at van
    exact van
  let M := fun i => ρ (monZ K (V.N (rectExp m i - rectExp m V.lead)))
  have pair : M 0 * M 1 = M 2 * M 3 * (-ρ (C b))^(2*m) := rectRelation V b ρ edge
  have express (i) : z i = φ (a i) * M i := map_mul ρ _ _
  have eq : z 0 * z 1 = z 2 * z 3 := by rw [e,y',t',neg_mul_neg]
  have non : M 2 * M 3 ≠ 0 := by
    intro h
    have bad : z 2 * z 3 = 0 := by rw [express,express,mul_mul_mul_comm,h,mul_zero]
    rw [← eq,e] at bad
    exact mul_ne_zero nz nz bad
  apply det
  apply φ.injective
  apply mul_right_cancel₀ non
  rw [map_mul,map_mul,map_mul,map_pow,map_neg]
  rw [express,express,express,express,mul_mul_mul_comm (φ (a 0)),pair,
    mul_mul_mul_comm (φ (a 2))] at eq
  change φ (a 0) * φ (a 1) * (M 2 * M 3 * (-φ b)^(2*m)) = _ at eq
  rw [mul_comm (M 2 * M 3),← mul_assoc] at eq
  exact eq

theorem rectangles [CharZero K] (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (fit : Fits (dimQ q) (graphP q)) (m : ℕ) (hm : 0 < m)
    (a : Fin 5 → K) (ha : ∀ i, a i ≠ 0) (b : K) (hb : b ≠ 0)
    (det : a 0 * a 1 * (-b)^(2*m) ≠ a 2 * a 3)
    (eq : readP α (graphP q) = rectangle m a b) :
    Resolved α q ∧ Modification α q := by
  have p : 0 ≤ (m:ℤ) • axis (0:Fin 4) := smul_nonneg (Int.natCast_nonneg m) (axisNN _)
  have hg (i) : 0 ≤ rectExp m i := by
    fin_cases i
    · exact p
    · exact add_nonneg (add_nonneg p (axisNN _) ) (axisNN _)
    all_goals exact axisNN _
  have bd (i) : ∑ j, rectExp m i j ≤ (↑(m+2) : ℤ) := by
    fin_cases i <;> simp [rectExp,Finset.sum_add_distrib,← Finset.mul_sum,degreeAxis] <;> omega
  have res := resolveForm hc hd fit 0 b hb _ a 0 hg (m+2) bd (eq.trans (rectForm m a b))
    (rectTest m hm a ha b det)
  exact ⟨res,R31Histories70.construct hc fit res⟩

namespace Seed
open R31Faces66 (Power)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace

theorem pairedGraph {d : Datum} {k : ℕ} {f : Solver} (hl : live d = true)
    (req : Required f (seedState d k)) (hi : 4 ≤ dimQ (ask (seedState d k))) :
    let o := observed req
    letI := o.fld
    Paired (MvPolynomial.map o.σ (readP o.α (graphP (ask (seedState d k))))) := by
  let o := observed req
  let := o.fld
  let := o.nf
  let q := ask (seedState d k)
  obtain ⟨D,ne,law⟩ := born hl k req.2.1 o.input
  change 4 ≤ dimQ q at hi
  change Paired (MvPolynomial.map o.σ (readP o.α (graphP q)))
  rw [graphP,shiftP,read_append,read_atom,map_add,map_X]
  refine ⟨D,ne,?_⟩
  intro n l a
  have fixed (i) : slice i (X (dimQ q - 1)) = X (dimQ q - 1) := by
    simp [slice,show dimQ q - 1 ≠ 0 by omega]
  rw [map_add,map_add,fixed,fixed,add_sub_add_right_eq_sub]
  exact law n l a

theorem excludesPowers (p : Fin d) (m : ℕ) (hm : 0 < m) (a : Fin d → K)
    (ha : ∀ i, a i ≠ 0) (b : K) (σ : K →+* ℂ) :
    ¬ Paired (MvPolynomial.map σ (powerGraph p m a b)) := by
  let z : Fin d := ⟨0,by have := p.isLt;omega⟩
  let term (i : Fin d) : RingP ℂ := MvPolynomial.map σ
    (C (a i) * (if i = p then (X i.val - C b)^m else X i.val))
  let q := ∑ i ∈ Finset.univ.erase z, term i
  have eq : MvPolynomial.map σ (powerGraph p m a b) = term z + q := by
    rw [powerGraph,map_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have fixed (n) : slice n q = q := by
    unfold q
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h : i.val ≠ 0 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
    unfold term
    split <;> simp [slice,h]
  have nz := (map_ne_zero σ).mpr (ha z)
  rw [eq]
  by_cases h : z = p
  · have t : term z = C (σ (a z)) * (X 0 - C (σ b))^m := by
      unfold term
      rw [ite_eq_left h,map_mul,map_pow,map_sub,map_X,map_C,map_C]
    rw [t]
    exact noPower nz hm q fixed
  have t : term z = C (σ (a z)) * (X 0 - C 0)^1 := by
    unfold term
    rw [ite_eq_right h,map_mul,map_X,map_C,map_zero,sub_zero,pow_one]
  rw [t]
  exact noPower nz (by decide : 0 < 1) q fixed

/-- The reflected display survives the slice obstruction for every shift,
power and all five nonzero coefficients. -/
theorem rectanglePaired (m : ℕ) (a : Fin 5 → ℂ) (ha : ∀ i, a i ≠ 0) (b : ℂ) :
    Paired (rectangle m a b) := by
  let E : Power := Finsupp.single 1 1 + Finsupp.single 2 1
  have ne : E ≠ 0 := by
    intro h
    have e := congrArg (fun z : Power => z 1) h
    norm_num [E,Finsupp.single_apply] at e
  refine ⟨E,ne,?_⟩
  intro n l v
  let Δ := ((n:ℂ)-b)^m - ((l:ℂ)-b)^m
  have eq : slice n (rectangle m a b) - slice l (rectangle m a b) =
      monomial 0 (a 0 * Δ) + monomial E (a 1 * Δ) := by
    have prod : (X 1 * X 2 : RingP ℂ) = monomial E 1 := by
      simp [X,E,monomial_mul_monomial]
    have m1 (c : ℂ) : monomial E c = C c * (X 1 * X 2) := by
      rw [prod,C_apply,monomial_mul_monomial,zero_add,mul_one]
    rw [m1,← C_apply]
    simp [rectangle,slice,Δ]
    ring
  rw [eq]
  simp only [mem_support_iff,R31Faces66.cadd,MvPolynomial.coeff_monomial]
  intro hit
  have h : Δ ≠ 0 := by intro e; simp [e] at hit
  by_cases z : v = 0
  · subst v
    exact ⟨E,by simp [ne.symm,ha 1,h],zero_add _⟩
  have e : E = v := by
    by_contra hh
    simp [hh,Ne.symm z] at hit
  subst v
  exact ⟨0,by simp [ne,ha 0,h],add_zero _⟩
end Seed

open R31Faces66 (Bad)
open R31Repair67 (Sq)
open R31Centres67 (Split)
open R31Expand56.Ready
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace

variable {f : Solver} {s : State}

def PowerCase (req : Required f s) : Prop :=
  let o := observed req
  letI := o.fld
  let q := ask s
  ∃ (p : Fin (dimQ q)) (m : ℕ) (a : Fin (dimQ q) → o.K) (b : o.K),
    0 < m ∧ (∀ i, a i ≠ 0) ∧ readP o.α (graphP q) = powerGraph p m a b

def RectCase (req : Required f s) : Prop :=
  let o := observed req
  letI := o.fld
  let q := ask s
  dimQ q = 4 ∧ ∃ (m : ℕ) (a : Fin 5 → o.K) (b : o.K),
    0 < m ∧ (∀ i, a i ≠ 0) ∧ b ≠ 0 ∧ a 0 * a 1 * (-b)^(2*m) ≠ a 2 * a 3 ∧
      readP o.α (graphP q) = rectangle m a b

/-- No assumption concerning execution is used to recognize these roots. -/
theorem exclude {d : Datum} {k : ℕ} (hl : live d = true)
    (req : Required f (seedState d k)) (hi : 4 ≤ dimQ (ask (seedState d k))) :
    ¬ Matches req ∧ ¬ PowerCase req := by
  refine ⟨Seed.excluded hl k req,?_⟩
  let o := observed req
  let := o.fld
  rintro ⟨p,m,a,b,hm,ha,e⟩
  apply Seed.excludesPowers p m hm a ha b o.σ
  rw [← e]
  exact Seed.pairedGraph hl req hi

theorem atRect (req : Required f s) (sel : RectCase req) : AtResolution req := by
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨hd,m,a,b,hm,ha,hb,det,e⟩ := sel
  exact (rectangles o.input.isolated hd o.input.boundedGraph m hm a ha b hb det e).1

def Display (req : Required f s) : Prop :=
  let o := observed req
  letI := o.fld
  let q := ask s
  ∃ (r : ℕ) (_ : Fin r) (p : Fin (dimQ q)) (b : o.K)
      (G : Fin r → Lat (dimQ q)) (a : Fin r → o.K) (m : ℕ),
    b ≠ 0 ∧ (∀ i, 0 ≤ G i) ∧ (∀ i, ∑ j, G i j ≤ (m:ℤ)) ∧
    readP o.α (graphP q) = form p b G a ∧ Transverse p G a b

theorem atDisplay (req : Required f s) (sel : Display req) : AtResolution req := by
  let o := observed req
  let := o.fld
  let := o.nf
  obtain ⟨r,i,p,b,G,a,m,hb,hg,bd,e,test⟩ := sel
  exact resolveForm o.input.isolated rfl o.input.boundedGraph p b hb G a i hg m bd e test

def Reflected (req : Required f s) : Prop :=
  let o := observed req
  letI := o.fld
  Seed.Paired (MvPolynomial.map o.σ (readP o.α (graphP (ask s))))

def Remainder (req : Required f s) : Prop :=
  ¬ Matches req → Reflected req → ¬ PowerCase req → ¬ RectCase req → ¬ Display req →
    AtResolution req

theorem reduce (left : OnRoots @Remainder) : OnRoots @Elsewhere := by
  intro f hr hp d k live phase away stuck req bad sq high ns ne
  by_cases r : RectCase req
  · exact atRect req r
  by_cases t : Display req
  · exact atDisplay req t
  exact left f hr hp d k live phase away stuck req bad sq high ns ne
    (Seed.pairedGraph live req high) (exclude live req high).2 r t

theorem residual : Freeze.Target ↔ OnRoots @Remainder := by
  refine ⟨?_,reduce⟩
  intro h f hr hp d k live phase away stuck req bad sq high ns ne _ _ _ _
  exact h f hr hp d k live phase away stuck req bad sq high ns ne

namespace ReflectedExample
open R31Image68.Control (x xx y z t)
open R31Faces66 (Power wt Dep Singular)

def word : Poly := [([0,0],[(1,1)]),([0],[(-2,1)]),([],[(1,1)]),
  ([0,0,1,2],[(1,1)]),([0,1,2],[(-2,1)]),([1,2],[(1,1)]),([1],[(1,1)]),([2],[(2,1)])]
def request (c : FieldCode) : Request := ((Checks.cornerQ c).1,[],4,(word,atom 1),0)
def g : RingP ℚ := testBase + X 2 + (X 0 - 1)^2 * X 1 * X 2
def a (K : Type) [Field K] : Fin 5 → K := ![1,1,1,2,1]

theorem read : readP (0:ℚ) word = g := by
  simp [word,g,testBase,R31Atlas59.readP,word_eval,Coeff.eval]
  rw [map_ofNat]
  ring

theorem linear (u : ℕ → RingP ℚ) (hu : ∀ i, (u i).totalDegree ≤ 1) (p : RingP ℚ)
    (h : p.totalDegree ≤ 1) : (aeval u p).totalDegree ≤ 1 := by
  rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  have small (S : Finset ℕ) : (∏ i ∈ S, u i ^ e i).totalDegree ≤ ∑ i ∈ S, e i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      apply (totalDegree_mul _ _).trans
      exact Nat.add_le_add ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e i) (hu i))) ih
  rw [aeval_monomial,algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (small e.support).trans ((le_totalDegree he).trans h)

theorem noLines : ¬ ∃ L : List (RingP ℚ), g = L.prod ∧ ∀ f ∈ L, f.totalDegree ≤ 1 := by
  let u : ℕ → RingP ℚ := fun i => if i = 1 then X 1 + X 2 else if i = 2 then 0 else X i
  have lin (i) : (u i).totalDegree ≤ 1 := by
    unfold u
    split
    · exact (totalDegree_add _ _).trans (by simp)
    split <;> simp
  have map : aeval u g = testBase := by simp [g,testBase,u,add_assoc]
  rintro ⟨L,e,h⟩
  refine Control.noLines ⟨L.map (aeval u),by rw [← map,e,map_list_prod],?_⟩
  intro f hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  exact linear u lin p (h p hp)

theorem singular : Singular (g + X 3) := by
  let f := g + X 3
  let S : Finset Power := {0,x,xx}
  let w : ℕ → ℤ := fun i => if i = 0 then 0 else 1
  obtain ⟨hx,hh,hxy,hy,hz,ht,hyx,hyh,hzx,hzh,htx,hth⟩ := Control.separated
  have plus (i j : Power) : wt w (i+j) = wt w i + wt w j := by
    unfold wt
    exact Finsupp.sum_add_index' (by simp) (by intros;simp [add_mul])
  let v := y+z
  let b := x+y+z
  let c := xx+y+z
  have pos : wt w v = 2 ∧ wt w b = 2 ∧ wt w c = 2 := by
    simp only [v,b,c,plus]
    simp [wt,w,y,z,x,xx]
  have cf (e : Power) : f.coeff e = testBase.coeff e + (if z = e then 1 else 0) +
      ((if c = e then 1 else 0) - (if b = e then 1 else 0) - (if b = e then 1 else 0) +
        (if v = e then 1 else 0)) + (if t = e then 1 else 0) := by
    have eq : f = testBase + X 2 +
        (X 0 * X 0 * X 1 * X 2 - X 0 * X 1 * X 2 - X 0 * X 1 * X 2 + X 1 * X 2) + X 3 := by
      unfold f g;ring
    rw [eq]
    simp only [R31Faces66.cadd,MvPolynomial.coeff_sub,b,v,c,X,monomial_mul_monomial,
      MvPolynomial.coeff_monomial,one_mul,← Control.multi,x,y,z,t]
    rfl
  have sw (e) (he : e ∈ S) : wt w e = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp [wt,w,x,xx]
  have same (e) (he : e ∈ S) : f.coeff e = testBase.coeff e := by
    have ne (a) (ha : wt w a ≠ 0) : a ≠ e := fun h => ha (by rw [h,sw e he])
    rw [cf]
    simp [ne v (by rw [pos.1];decide),ne b (by rw [pos.2.1];decide),
      ne c (by rw [pos.2.2];decide),ne z (by simp [wt,z,w]),ne t (by simp [wt,t,w])]
  have c0 : f.coeff 0 = 1 := by rw [same _ (by simp [S]),Control.coeffTest];simp [hx,hh,hy,hz]
  have c1 : f.coeff x = -2 := by
    rw [same _ (by simp [S]),Control.coeffTest];norm_num [hxy.symm,hx.symm,hyx,hzx]
  have c2 : f.coeff xx = 1 := by
    rw [same _ (by simp [S]),Control.coeffTest];simp [hxy,hh.symm,hyh,hzh]
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,sw,ℚ,inferInstance,RingHom.id ℚ,fun _ => 1,
    fun _ => one_ne_zero,?_⟩
  · intro e he
    apply mem_support_iff.mpr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> norm_num [show g + X 3 = f from rfl,c0,c1,c2]
  · intro i hi
    by_cases h : i ∈ S
    · exact ⟨(sw i h).ge,fun _ => h⟩
    have positive : 0 < wt w i := by
      by_contra! le
      have ne (a) (ha : 0 < wt w a) : a ≠ i := fun e => ha.not_ge (e.symm ▸ le)
      have n : f.coeff i ≠ 0 := mem_support_iff.mp hi
      apply n
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      rw [cf,Control.coeffTest]
      simp [Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2,
        ne y (by simp [wt,w,y]),ne z (by simp [wt,w,z]),ne t (by simp [wt,w,t]),
        ne v (by rw [pos.1];decide),ne b (by rw [pos.2.1];decide),ne c (by rw [pos.2.2];decide)]
    exact ⟨positive.le,fun e => (positive.ne' e).elim⟩
  let u := fun e : Power => (RingHom.id ℚ) (f.coeff e) * e.prod (fun _ n => (1:ℚ) ^ n)
  have sum (v : Power → ℚ) : ∑ e ∈ S, v e = v 0 + (v x + v xx) := by
    simp [S,hx.symm,hh.symm,hxy]
  have val (e : Power) : u e = f.coeff e := by simp [u]
  change Dep S u
  constructor
  · rw [sum,val,val,val,c0,c1,c2];norm_num
  intro i
  rw [sum,val,val,val,c0,c1,c2,← Control.multi,Finsupp.add_apply,Finsupp.zero_apply,
    Nat.cast_zero,Nat.cast_add]
  ring

theorem exampleResolved :
    ∃ c : FieldCode, let q := request c
      Isolates (fieldQ q) 0 ∧ R31Centres67.Actual (0:ℚ) q ∧
      Singular (readP (0:ℚ) (graphP q)) ∧ ¬ R31Centres67.Arrangement (0:ℚ) q ∧
      ¬ Shape (0:ℚ) q ∧ Seed.Paired (MvPolynomial.map (algebraMap ℚ ℂ)
        (readP (0:ℚ) (graphP q))) ∧ Resolved (0:ℚ) q ∧ Modification (0:ℚ) q := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q := request c
  have h : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero];exact hc
  have good : R31Query57.Good 2 word := by simp [R31Query57.Good,word]
  have ac : R31Centres67.Actual (0:ℚ) q :=
    ⟨by change 3 ≤ 4; decide,by change 1 ≤ 4; decide,R31Resolve60.true_degree _ _,
      by rw [graphP,shiftP,read_append,read_atom],R31Atlas59.transverse _ _ good,good⟩
  have fit : Fits (dimQ q) (graphP q) := R31Atlas59.graph_fits (r := 2) rfl good
  have eq : readP (0:ℚ) (graphP q) = g + X 3 := by
    change readP _ (word ++ atom 3) = _
    rw [read_append,read,read_atom]
  have form : readP (0:ℚ) (graphP q) = rectangle 2 (a ℚ) 1 := by
    rw [eq]
    norm_num [rectangle,a,g,testBase]
    rw [map_ofNat];ring
  refine ⟨c,hc,ac,eq.symm ▸ singular,?_,?_,?_,rectangles h rfl fit 2 (by decide)
    (a ℚ) (by intro i;fin_cases i <;> norm_num [a]) 1 one_ne_zero (by norm_num [a]) form⟩
  · rintro ⟨L,hL,lo⟩
    exact noLines ⟨L,read.symm.trans hL,fun p hp => (lo p hp).1⟩
  · intro s
    have bad := congrArg (MvPolynomial.eval (fun _ : ℕ => (1:ℚ))) (eq.symm.trans s.2)
    norm_num [g,testBase] at bad
  rw [form,show MvPolynomial.map (algebraMap ℚ ℂ) (rectangle 2 (a ℚ) 1) =
      rectangle 2 (a ℂ) 1 by simp [rectangle,a,map_ofNat]]
  exact Seed.rectanglePaired 2 (a ℂ) (by intro i;fin_cases i <;> norm_num [a]) 1
end ReflectedExample

end R31Roots72
end
