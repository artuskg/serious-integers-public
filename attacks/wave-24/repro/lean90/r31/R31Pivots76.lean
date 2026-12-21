import R31Pivots76Freeze

/-! A scalar face obstruction, a family with arbitrary translated powers,
and descent of principalized point rows to the exact product ranges. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Pivots76
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Join65
open R31Image68 (rel Laurent)
open R31Model69 (column scalar)
open R31Seven70 (blocks)
open R31Supply72.Apply (Pivots)
open R31Histories70 (ChartTest pairMap rowVar colVar Crosses)
open R31Roots72
open R31Newton67 (Lat axis mono down chi chi_nz chi_add chi_sub chi_axis chi_smul
  map_mono pull pull_chi)
open R31Plane68 (pointRows cuspPoly)
open R31Rows69 (Prepared)
open scoped Classical
variable {K F k A : Type} [Field K] [Field F] [Field k] [CommRing A]
  {d n r : ℕ} {q : Request} {α : K} {σ : K →+* ℂ}
  {p : Fin d} {G : Fin r → Lat d} {B : Fin n → Lat d} {w : Fin n}
  {a : Fin r → K} {b : K}

/-- No fan, local ring, chart or blowup occurs in this obstruction. The
translated direction may be unavailable only at the original coordinate zero. -/
def Collision (p : Fin d) (G : Fin r → Lat d) (a : Fin r → K) (b : K) : Prop :=
  ∃ (k : Type) (_ : Field k) (φ : K →+* k) (x : Fin d → k)
    (W : Lat d →ₗ[ℤ] ℤ) (l : Fin r), (∀ j, x j ≠ 0) ∧ (∀ i, W (G l) ≤ W (G i)) ∧
    let z := fun i => if W (G i) = W (G l) then φ (a i) * chi x (G i) else 0
    z l ≠ 0 ∧ (∑ i, z i) = 0 ∧ ∀ j, (j = p → W (axis p) ≠ 0 ∨ x p ≠ -φ b) →
      ∑ i, (G i j : k) * z i = 0

/-- Restrict a character to the surviving face, filling each vanished
coordinate by 1. The weight is the sum of just the lost coordinates. -/
theorem specialize (ρ : Small K d →+* k) :
    ∃ (y : Fin d → k) (w : Lat d →ₗ[ℤ] ℤ), (∀ i, y i ≠ 0) ∧
      ∀ e, 0 ≤ e → 0 ≤ w e ∧ ρ (monZ K e) = if w e = 0 then chi y e else 0 := by
  let S := Finset.univ.filter fun i => ρ (X i) = 0
  let y := fun i => if ρ (X i) = 0 then 1 else ρ (X i)
  let w : Lat d →ₗ[ℤ] ℤ := ∑ i ∈ S, LinearMap.proj i
  have h (e : Lat d) : w e = ∑ i ∈ S, e i := by simp [w,LinearMap.sum_apply]
  refine ⟨y,w,fun i => by unfold y; split <;> first | exact one_ne_zero | assumption,?_⟩
  intro e he
  have eq : w e = 0 ↔ ∀ i ∈ S, e i = 0 := by
    rw [h,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => he i)]
  refine ⟨by rw [h];exact Finset.sum_nonneg fun i _ => he i,?_⟩
  split
  next hz =>
    rw [evalZ ρ he]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : ρ (X i) = 0
    · rw [eq.mp hz i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),zpow_zero,zpow_zero]
    simp [y,hi]
  next hn =>
    apply RingHom.mem_ker.mp
    have prime := RingHom.ker_isPrime ρ
    apply (inMon (RingHom.ker ρ) he).mpr
    have no := mt eq.mpr hn
    push Not at no
    obtain ⟨i,hi,ne⟩ := no
    exact ⟨i,ne,(Finset.mem_filter.mp hi).2⟩

theorem scalarFailure (hb : b ≠ 0) (V : View p G B w) (fail : R31Roots72.Apply.Failure V a b) :
    Collision p G a b := by
  obtain ⟨k,fld,ρ,live,zero,flat⟩ := fail
  obtain ⟨y,s,ny,ev⟩ := specialize ρ
  let W := s.comp V.N.toLinearMap
  let x := pull y V.N
  let φ := ρ.comp C
  let u := chi y (V.N (G V.lead))
  let z := fun i => if W (G i) = W (G V.lead) then φ (a i) * chi x (G i) else 0
  have nu : u ≠ 0 := chi_nz ny _
  have dif (i) : s (V.N (G i - G V.lead)) = W (G i) - W (G V.lead) := by
    rw [map_sub,map_sub];rfl
  have terms (i) : z i = u * V.terms a ρ i := by
    rw [View.terms,map_mul,(ev _ (V.face i)).2,dif]
    simp only [sub_eq_zero]
    unfold z
    split
    · rw [map_sub,chi_sub ny,show chi x (G i) = _ from pull_chi ny V.N (G i)]
      change φ _ * _ = u * (φ _ * (_ / u))
      field_simp
    simp
  refine ⟨k,fld,φ,x,W,V.lead,fun _ => chi_nz ny _,fun i => sub_nonneg.mp
    ((dif i) ▸ (ev _ (V.face i)).1),?_,?_,?_⟩
  · change z V.lead ≠ 0
    rw [terms V.lead]
    exact mul_ne_zero nu live
  · change ∑ i, z i = 0
    simp only [terms,← Finset.mul_sum,zero,mul_zero]
  intro j hj
  have usable : j = p → ρ (V.bin b) ≠ 0 := by
    intro h z0
    have both : W (axis p) = 0 ∧ x p = -φ b := by
      by_cases pos : 0 ≤ V.N (axis p)
      · rw [View.bin,ite_eq_left pos,map_add,(ev _ pos).2] at z0
        split at z0
        next he => exact ⟨he,eq_neg_of_add_eq_zero_left z0⟩
        rw [zero_add] at z0
        exact ((map_ne_zero φ).mpr hb z0).elim
      have neg := V.sign.resolve_left pos
      rw [View.bin,ite_eq_right pos,map_add,map_one,map_mul,(ev _ neg).2] at z0
      split at z0
      next he =>
        rw [map_neg,map_neg,neg_eq_zero] at he
        refine ⟨he,?_⟩
        rw [show V.N (-axis p) = 0 - V.N (axis p) by simp,chi_sub ny] at z0
        have non : x p ≠ 0 := chi_nz ny _
        rw [show chi y (0 : Lat d) = 1 by simp [chi]] at z0
        change 1 + φ b * (1 / x p) = 0 at z0
        apply eq_neg_of_add_eq_zero_left
        simpa only [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ non,mul_one,zero_mul]
          using congrArg (· * x p) z0
      simp at z0
    exact (hj h).elim (fun ne => ne both.1) (fun ne => ne both.2)
  change ∑ i, (G i j : k) * z i = 0
  rw [show (∑ i, (G i j : k) * z i) = u * (∑ i, (G i j : k) * V.terms a ρ i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [terms,mul_left_comm],flat j usable,mul_zero]

/-- The chosen vertex with zero translated exponent is itself a Laurent
unit. Maximal-ideal coverage alone would not imply this assertion. -/
theorem unitRow (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (hit : ∃ i, B i p = 0) (b : K) :
    ∃ i : Fin n, IsUnit (rows B (Shifted α q p b) i.val) := by
  obtain ⟨i,hi⟩ := hit
  refine ⟨i,?_⟩
  rw [R31Roots72.rows,dite_eq_left i.isLt,mono]
  have unitProd (f : Fin d → Laurent α q) (h : ∀ j, IsUnit (f j)) (s : Finset (Fin d)) :
      IsUnit (∏ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj];exact (h j).mul ih
  apply unitProd
  intro j
  by_cases eq : j = p
  · simp [eq,R31Newton67.down,hi]
  rw [Shifted,ite_eq_right eq]
  exact (allUnits hc _ (by rw [hd];exact Nat.succ_lt_succ j.isLt)).pow _

def entries (L : List (Laurent α q)) (i : ℕ) := L[i]?.getD 0

theorem packSingle (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (hit : ∃ i, B i p = 0) (b : K)
    (tests : ∀ (F : Type) [Field F] (t : Laurent α q →+* F), Function.Injective t →
      ∀ v : Pivot, v.1 < n → v.2 < dimQ q+1 →
        ChartTest t n (rows B (Shifted α q p b)) v) :
    Pivots α q [1] := by
  have dom := R31Histories70.domain hc
  let L := List.ofFn (fun i : Fin n => rows B (Shifted α q p b) i.val)
  obtain ⟨i,hi⟩ := unitRow hc hd hit b
  let t := algebraMap (Laurent α q) (FractionRing (Laurent α q))
  have inj : Function.Injective t := IsFractionRing.injective _ _
  refine ⟨L,⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩,_,inferInstance,t,inj,?_⟩
  have bl : blocks α q [1] L = L := by simp [blocks]
  have len : L.length = n := List.length_ofFn
  have h : (fun k : ℕ => L[k]?.getD 0) = rows B (Shifted α q p b) := by
    funext k
    by_cases hk : k < n
    · rw [List.getElem?_eq_getElem (show k < L.length by omega),Option.getD_some]
      exact List.getElem_ofFn _
    rw [List.getElem?_eq_none (by omega),R31Roots72.rows,dite_eq_right hk]
    rfl
  rw [bl]
  dsimp only
  rw [h,len]
  intro l j hj _ _
  exact tests _ t inj _ l.isLt hj

theorem single (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = d)
    (fit : Fits (dimQ q) (graphP q)) (hb : b ≠ 0) (i₀ : Fin r)
    (hg : ∀ i, 0 ≤ G i) (m : ℕ) (bd : ∀ i, ∑ j, G i j ≤ (m : ℤ))
    (eq : readP α (graphP q) = form p b G a) (test : Transverse p G a b) :
    Pivots α q [1] := by
  obtain ⟨n,B,_,hit,_,all⟩ := system hc hd fit p b hb G a i₀ hg m bd eq test
  exact packSingle hc hd hit b fun _ _ t inj => (all _ t inj).2

/-- An actual failure would give a scalar collision for every expansion
at every nonzero shift in every direction of the given observation. -/
def AllCollide (α : K) (q : Request) : Prop :=
  ∀ (d : ℕ), dimQ q = d → ∀ (p : Fin d) (b : K), b ≠ 0 →
    ∀ (r : ℕ) (_ : Fin r) (G : Fin r → Lat d) (a : Fin r → K), (∀ i, a i ≠ 0) →
      (∀ i, 0 ≤ G i) → readP α (graphP q) = form p b G a → Collision p G a b

theorem necessary (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (no : ¬ Pivots α q [1]) : AllCollide α q := by
  intro d hd p b hb r i₀ G a ha hg eq
  by_contra miss
  let m := (∑ i, ∑ j, G i j).toNat
  have bd (i) : ∑ j, G i j ≤ (m:ℤ) :=
    (Finset.single_le_sum (f := fun i => ∑ j, G i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hg i j) (Finset.mem_univ i)).trans
      (by unfold m; omega)
  apply no
  apply single hc hd fit hb i₀ hg m bd eq
  intro n B w V
  exact Classical.byContradiction (fun e =>
    miss (scalarFailure hb V ((R31Roots72.Apply.failure_iff V a ha b).mpr e)))

theorem witnessed [NumberField K] (hi : InputData σ α q) (h : AllCollide α q)
    (p : Fin (dimQ q)) (b : K) (hb : b ≠ 0) :
    ∃ (r : ℕ) (_ : Fin r) (G : Fin r → Lat (dimQ q)) (a : Fin r → K) (m : ℕ),
      R31Roots72.Apply.Expansion (readP α (graphP q)) p b G a m ∧ Collision p G a b := by
  obtain ⟨r,i,G,a,m,exp⟩ := R31Roots72.Apply.expand hi p b
  exact ⟨r,i,G,a,m,exp,h _ rfl p b hb r i G a exp.2.1 exp.2.2.1 exp.2.2.2.2⟩

/-- A Laurent polynomial with simple torus roots over all extensions. -/
def Simple (e : Fin r → ℕ) (c : Fin r → K) : Prop :=
  ∀ (k : Type) [Field k] (φ : K →+* k) (y : k), y ≠ 0 →
    ∑ i, φ (c i) * y ^ e i = 0 → ∑ i, (e i : k) * (φ (c i) * y ^ e i) ≠ 0

def lineExp (U D : Lat 3) (e : Fin r → ℕ) : Fin (r+1) → Lat 3 :=
  Fin.cases (axis 2) (fun i => U + (e i : ℤ) • D)

/-- One more term than a translated line of exponents. The direction may
have negative entries. Only its second component must survive in K. -/
theorem noLineCollision (U D : Lat 3) (e : Fin r → ℕ) (c : Fin (r+1) → K)
    (u₂ : U 2 = 0) (d₂ : D 2 = 0) (dy : (D 1 : K) ≠ 0)
    (inj : Function.Injective e) (simple : Simple e (fun i => c i.succ)) (b : K) :
    ¬ Collision 0 (lineExp U D e) c b := by
  rintro ⟨k,fld,φ,x,W,l,hx,_,nz,zero,flat⟩
  let G := lineExp U D e
  let z := fun i => if W (G i) = W (G l) then φ (c i) * chi x (G i) else 0
  have t : z 0 = 0 := by
    have h : ∑ i, (G i 2 : k) * z i = 0 := flat 2 (by simp)
    simpa [Fin.sum_univ_succ,G,lineExp,axis,u₂,d₂] using h
  have sum : ∑ i : Fin r, z i.succ = 0 := by
    change ∑ i, z i = 0 at zero
    rwa [Fin.sum_univ_succ,t,zero_add] at zero
  obtain ⟨j,hj⟩ : ∃ j : Fin r, z j.succ ≠ 0 := by
    by_contra! h
    have dead (i) : z i = 0 := Fin.cases t h i
    exact nz (dead l)
  have weight (i : Fin r) (h : z i.succ ≠ 0) :
      W U + (e i : ℤ) * W D = W (G l) := by
    by_contra ne
    have bad : W (G i.succ) ≠ W (G l) := by
      simp only [G,lineExp,Fin.cases_succ,map_add,map_smul,smul_eq_mul] at ne ⊢
      exact ne
    exact h (ite_eq_right bad)
  have fixed : W D = 0 := by
    by_contra nd
    have only (i) (ne : i ≠ j) : z (Fin.succ i) = 0 := by
      by_contra live
      have eq := add_left_cancel ((weight i live).trans (weight j hj).symm)
      exact ne (inj (Int.ofNat_inj.mp (mul_right_cancel₀ nd eq)))
    rw [Fintype.sum_eq_single j only] at sum
    exact hj sum
  have lead : W U = W (G l) := by simpa only [fixed,mul_zero,add_zero] using weight j hj
  let y := chi x D
  let p := fun i : Fin r => φ (c i.succ) * y ^ e i
  have eval (i : Fin r) : z i.succ = chi x U * p i := by
    have yes : W (G i.succ) = W (G l) := by
      change W (U + (e i:ℤ) • D) = _
      rw [map_add,map_smul,fixed,smul_zero,add_zero,lead]
    rw [show z i.succ = _ from ite_eq_left yes]
    change φ _ * chi x (U + (e i:ℤ) • D) = _
    rw [chi_add hx,chi_smul,zpow_natCast,mul_left_comm]
  have root : ∑ i, p i = 0 := by
    simp only [eval,← Finset.mul_sum] at sum
    exact (mul_eq_zero.mp sum).resolve_left (chi_nz hx _)
  have h : ∑ i, (G i 1 : k) * z i = 0 := flat 1 (by simp)
  rw [Fin.sum_univ_succ,t,mul_zero,zero_add] at h
  have nzD : (D 1 : k) ≠ 0 := by simpa only [map_intCast] using (map_ne_zero φ).mpr dy
  have moment : ∑ i, (e i:k) * p i ≠ 0 := simple k φ y (chi_nz hx D) root
  have term (i : Fin r) :
      (G i.succ 1 : k) * z i.succ = (U 1 : k) * z i.succ +
        ((D 1 : k) * chi x U) * ((e i:k) * p i) := by
    rw [eval,show G i.succ = _ from (show G i.succ = U + (e i:ℤ) • D from rfl)]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,sum,mul_zero,zero_add] at h
  exact mul_ne_zero (mul_ne_zero nzD (chi_nz hx U)) moment h

theorem linePivots (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (fit : Fits (dimQ q) (graphP q)) (U D : Lat 3) (e : Fin r → ℕ) (c : Fin (r+1) → K)
    (u₂ : U 2 = 0) (d₂ : D 2 = 0) (dy : (D 1 : K) ≠ 0)
    (inj : Function.Injective e) (simple : Simple e (fun i => c i.succ)) (hb : b ≠ 0)
    (ha : ∀ i, c i ≠ 0) (hg : ∀ i, 0 ≤ lineExp U D e i)
    (eq : readP α (graphP q) = form 0 b (lineExp U D e) c) : Pivots α q [1] := by
  by_contra no
  exact noLineCollision U D e c u₂ d₂ dy inj simple b
    (necessary hc fit no _ hd 0 b hb _ 0 _ _ ha hg eq)

/-- Arbitrary multiplicity along x=b, including the order-six live seed.
The two y coefficients need not be equal. -/
def pencil (m : ℕ) (b a c : K) : RingP K :=
  (X 0 - C b)^m * (C a + C c * X 1) + X 2

theorem pencilPivots (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (fit : Fits (dimQ q) (graphP q)) (m : ℕ) (b a c : K)
    (hb : b ≠ 0) (ha : a ≠ 0) (hc' : c ≠ 0)
    (eq : readP α (graphP q) = pencil m b a c) : Pivots α q [1] := by
  let U := (m:ℤ) • axis (0:Fin 3)
  let D := axis (1:Fin 3)
  let e := fun i : Fin 2 => i.val
  let g : Fin (2+1) → K := ![1,a,c]
  have pos : 0 ≤ U := smul_nonneg (Int.natCast_nonneg _) (axisNN _)
  refine linePivots hc hd fit U D e g (by simp [U,axis]) (by simp [D,axis])
    (by simp [D,axis]) Fin.val_injective ?_ hb ?_ ?_ ?_
  · intro k fld φ y ny _
    have nz := (map_ne_zero φ).mpr hc'
    simpa [Fin.sum_univ_two,e,g] using mul_ne_zero nz ny
  · intro i
    fin_cases i <;> simp [g,ha,hc']
  · intro i
    exact Fin.cases (axisNN 2) (fun j => add_nonneg pos
      (smul_nonneg (Int.natCast_nonneg (e j)) (axisNN 1))) i
  rw [eq,R31Roots72.form,Fin.sum_univ_succ,Fin.sum_univ_two]
  have plus : mono (dx 0 b) (down (U+D)) =
      mono (dx 0 b) (down U) * mono (dx 0 b) (down D) := by
    simp only [mono,down,Pi.add_apply,Int.toNat_add (pos _) (axisNN (1:Fin 3) _),
      pow_add,Finset.prod_mul_distrib,D]
  have power : mono (dx 0 b) (down U) = (X 0 - C b)^m := by
    unfold U
    rw [monAxisPower]
    rfl
  simp only [lineExp,Fin.cases_zero,Fin.cases_succ,e,Fin.val_zero,Fin.val_one,Nat.cast_zero,zero_smul,add_zero,Nat.cast_one,one_smul,plus,power]
  simp [g,D,R31Newton67.mono_axis,dx,pencil]
  ring

section Products
open R31Centres67 (Rows)
variable {H : Rows K q} {L : List (Laurent α q)} {t : Laurent α q →+* F}

/-- Homogeneous coordinates in the old range, with a *single* nonzero
factor for all members of the prescribed row. -/
def Principal (H : Rows K q) (t : Laurent α q →+* F) (ι : A →+* F) : Prop :=
  ∃ (z : F) (W : List A), z ≠ 0 ∧ Ideal.span {x | x ∈ W} = ⊤ ∧
    W.map ι = H.map (fun a => z * t (Ideal.Quotient.mk (rel α q) a))

theorem member (L : List (Laurent α q)) (i : Fin L.length) : entries L i.val ∈ L := by
  rw [entries,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  exact List.getElem_mem _

theorem findEntry {x : Laurent α q} (hx : x ∈ L) : ∃ i : Fin L.length, entries L i.val = x := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  exact ⟨i,by rw [entries,List.getElem?_eq_getElem i.isLt,Option.getD_some];exact hi⟩

variable [Algebra K F]

def AwayImage (R S : Subalgebra K F) (u : R) : Prop :=
  R ≤ S ∧ (u.val)⁻¹ ∈ S ∧
    ∀ T : Subalgebra K F, S ≤ T ↔ R ≤ T ∧ (u.val)⁻¹ ∈ T

def image (t : Laurent α q →+* F) (L : List (Laurent α q)) (i j : ℕ) :=
  (pairMap t L.length (entries L) (i,j)).range

theorem imageLe (t : Laurent α q →+* F) (L : List (Laurent α q)) (i j : ℕ)
    (U : Subalgebra K F) :
    image t L i j ≤ U ↔
      (∀ x ∈ L, t x / t (entries L i) ∈ U) ∧
      (∀ l < dimQ q+1, t (column α q l) / t (column α q j) ∈ U) := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨k,rfl⟩ := findEntry hx
      exact h ⟨X (Sum.inl k),by simp [pairMap]⟩
    intro l hl
    exact h ⟨X (Sum.inr ⟨l,hl⟩),by simp [pairMap]⟩
  rintro ⟨row,col⟩ x ⟨f,rfl⟩
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h g => rw [map_add];exact U.add_mem h g
  | mul_X _ i h =>
    rw [map_mul]
    apply U.mul_mem h
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    rcases i with i|i
    · simpa only [pairMap,aeval_X,Sum.elim_inl] using row _ (member L i)
    simpa only [pairMap,aeval_X,Sum.elim_inr] using col i.val i.isLt

/-- Normalization of a generating list detects the missing inverse inside
the actual target, even when no entry is a unit on the entire old chart. -/
theorem inverseMem (R S : Subalgebra K F) (sub : R ≤ S) (W : List R)
    (gen : Ideal.span {x | x ∈ W} = ⊤) (u : R) (nz : u.val ≠ 0)
    (ratios : ∀ w ∈ W, w.val / u.val ∈ S) : u.val⁻¹ ∈ S := by
  let f := Subalgebra.inclusion sub
  let I := Ideal.span ({f u} : Set S)
  have le : Ideal.span {x | x ∈ W} ≤ I.comap f.toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    change f x ∈ I
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨_,ratios x hx⟩,Subtype.ext ?_⟩
    change x.val = u.val * (x.val / u.val)
    rw [mul_div_cancel₀ _ nz]
  rw [gen] at le
  have one : f 1 ∈ I := le (show (1 : R) ∈ (⊤ : Ideal R) from trivial)
  rw [map_one] at one
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp one
  have eq : u.val * w.val = 1 := congrArg Subtype.val hw.symm
  exact (inv_eq_of_mul_eq_one_right eq).symm ▸ w.property

/-- Fix any nonzero product h*l, before the column. In the shared field the
product image is precisely the old image with the normalized h inverted. -/
theorem localImage (it : Function.Injective t)
    (p : Fin L.length) (i j : ℕ) (h : Small K (dimQ q+1)) (hh : h ∈ H)
    (split : entries (blocks α q H L) i = Ideal.Quotient.mk (rel α q) h * entries L p)
    (nz : entries (blocks α q H L) i ≠ 0)
    (pr : Principal H t (image t L p j).val.toRingHom) :
    ∃ u : image t L p j, u.val ≠ 0 ∧
      AwayImage (image t L p j) (image t (blocks α q H L) i j) u := by
  let R := image t L p j
  let D := blocks α q H L
  let S := image t D i j
  let π := Ideal.Quotient.mk (rel α q)
  have ne : t (entries D i) ≠ 0 := (map_ne_zero_iff t it).mpr nz
  have prod : t (entries D i) = t (π h) * t (entries L p) := by rw [show entries D i = _ from split,map_mul]
  have nh := left_ne_zero_of_mul (prod.symm.trans_ne ne)
  have np := right_ne_zero_of_mul (prod.symm.trans_ne ne)
  have mem (a) (ha : a ∈ H) (x) (hx : x ∈ L) : t (π a*x) / t (entries D i) ∈ S :=
    ((imageLe t D i j S).mp le_rfl).1 _
      (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  have sub : R ≤ S := by
    refine (imageLe t L p j S).mpr ⟨?_,((imageLe t D i j S).mp le_rfl).2⟩
    intro x hx
    have m := mem h hh x hx
    rwa [map_mul,prod,mul_div_mul_left _ _ nh] at m
  obtain ⟨z,W,nz',gen,ord⟩ := pr
  have find (a) (ha : a ∈ H) : ∃ u ∈ W, u.val = z * t (π a) := by
    have m : z*t (π a) ∈ W.map R.val.toRingHom := by rw [ord];exact List.mem_map_of_mem ha
    exact List.mem_map.mp m
  obtain ⟨u,_,hu⟩ := find h hh
  have nu := hu.trans_ne (mul_ne_zero nz' nh)
  have inv : u.val⁻¹ ∈ S := by
    apply inverseMem R S sub W gen u nu
    intro x hx
    have hx' : x.val ∈ H.map (fun a => z * t (π a)) := by
      rw [← ord]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hx'
    have m := mem a ha _ (member L p)
    rw [map_mul,prod,mul_div_mul_right _ _ np] at m
    rwa [← e,hu,mul_div_mul_left _ _ nz']
  refine ⟨u,nu,sub,inv,fun T => ⟨fun le => ⟨sub.trans le,le inv⟩,?_⟩⟩
  rintro ⟨le,iv⟩
  obtain ⟨row,col⟩ := (imageLe t L p j T).mp le
  apply (imageLe t D i j T).mpr
  refine ⟨?_,col⟩
  intro y hy
  obtain ⟨a,ha,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨v,_,hv⟩ := find a ha
  have ratio := T.mul_mem (le v.property) iv
  rw [← div_eq_mul_inv,hv,hu,mul_div_mul_left _ _ nz'] at ratio
  rw [map_mul,prod,← div_mul_div_comm]
  exact T.mul_mem ratio (row x hx)

theorem openImage {R S : Subalgebra K F} {u : R} (h : AwayImage R S u) :
    R31Supply72.OpenMap (Subalgebra.inclusion h.1) := by
  let f := Subalgebra.inclusion h.1
  let C := R31Supply72.fractions f
  have ent (a) : f a ∈ C := ⟨a,1,by simp,by simp⟩
  let T : Subalgebra K F :=
    { (C.map S.val.toRingHom) with
      algebraMap_mem' := fun a => ⟨algebraMap K S a,by rw [← f.commutes];exact ent _,rfl⟩ }
  have le : R ≤ T := fun x hx => ⟨f ⟨x,hx⟩,ent _,rfl⟩
  have inv : u.val⁻¹ ∈ T := by
    let v : S := ⟨_,h.2.1⟩
    by_cases z : u.val = 0
    · rw [z,inv_zero];exact T.zero_mem
    have law : v * f u = 1 := Subtype.ext (inv_mul_cancel₀ z)
    refine ⟨v,⟨1,u,IsUnit.of_mul_eq_one v (by rw [mul_comm,law]),?_⟩,rfl⟩
    rw [law,map_one]
  refine ⟨fun _ _ e => Subtype.ext (congrArg (fun a : S => a.val) e),?_⟩
  intro x
  obtain ⟨a,ha,eq⟩ := (h.2.2 T).mpr ⟨le,inv⟩ x.property
  exact (show a = x from Subtype.ext eq) ▸ ha

/-- The isomorphism is by inclusion into F. Every element on the right
clears by a power of the very same normalized pivot. -/
theorem powerDenominator {R S : Subalgebra K F} {u : R} (h : AwayImage R S u) (nz : u.val ≠ 0)
    (x : F) : x ∈ S ↔ ∃ n : ℕ, x * u.val ^ n ∈ R := by
  let T : Subalgebra K F :=
    { carrier := {y | ∃ n : ℕ, y * u.val ^ n ∈ R}
      algebraMap_mem' := fun a => ⟨0,by simp⟩
      zero_mem' := ⟨0,by simp⟩
      one_mem' := ⟨0,by simp⟩
      mul_mem' := by
        rintro a b ⟨m,hm⟩ ⟨n,hn⟩
        exact ⟨m+n,by rw [pow_add,mul_mul_mul_comm];exact R.mul_mem hm hn⟩
      add_mem' := by
        rintro a b ⟨m,hm⟩ ⟨n,hn⟩
        refine ⟨m+n,?_⟩
        rw [add_mul,pow_add,← mul_assoc,← mul_assoc]
        apply R.add_mem (R.mul_mem hm (R.pow_mem u.property _))
        rw [mul_right_comm]
        exact R.mul_mem hn (R.pow_mem u.property _) }
  have le : S ≤ T := (h.2.2 T).mpr
    ⟨fun _ hx => ⟨0,by simpa using hx⟩,⟨1,by rw [pow_one,inv_mul_cancel₀ nz];exact R.one_mem⟩⟩
  refine ⟨fun hx => le hx,?_⟩
  rintro ⟨n,hn⟩
  have m := S.mul_mem (h.1 hn) (S.pow_mem h.2.1 n)
  rwa [mul_assoc,← mul_pow,mul_inv_cancel₀ nz,one_pow,mul_one] at m
end Products

open R31Centres67 (Rows)
variable {H : Rows K q} {L : List (Laurent α q)} {t : Laurent α q →+* F}

def ChartPrincipal (H : Rows K q) (t : Laurent α q →+* F)
    (L : List (Laurent α q)) (i j : ℕ) : Prop :=
  letI : Algebra K F := (t.comp (scalar α q)).toAlgebra
  Principal H t (image t L i j).val.toRingHom

theorem attach (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (it : Function.Injective t) (i j : ℕ)
    (hi : i < (blocks α q H L).length) (nz : entries (blocks α q H L) i ≠ 0)
    (good : ∀ p : Fin L.length, entries L p ≠ 0 →
      ChartTest t L.length (entries L) (p.val,j) ∧ ChartPrincipal H t L p j) :
    ChartTest t (blocks α q H L).length (entries (blocks α q H L)) (i,j) := by
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let B := blocks α q H L
  obtain ⟨h,hh,m⟩ := List.mem_flatMap.mp (member B ⟨i,hi⟩)
  obtain ⟨x,hx,e⟩ := List.mem_map.mp m
  obtain ⟨p,ep⟩ := findEntry hx
  have split : entries B i = Ideal.Quotient.mk (rel α q) h * entries L p := by rw [ep];exact e.symm
  obtain ⟨test,pr⟩ := good p (right_ne_zero_of_mul (split.symm.trans_ne nz))
  obtain ⟨u,_,inv⟩ := localImage it p i j h hh split nz pr
  let E := pairMap t L.length (entries L) (p.val,j)
  let T := pairMap t B.length (entries B) (i,j)
  let f : E.range →ₐ[K] T.range := Subalgebra.inclusion inv.1
  have op : R31Supply72.OpenMap f := openImage inv
  let c := fun l => E.rangeRestrict (colVar K L.length (dimQ q+1) l)
  let b := fun l => T.rangeRestrict (colVar K B.length (dimQ q+1) l)
  have eq (l) (hl : l < dimQ q+1) : f (c l) = b l := by
    apply Subtype.ext
    change E (colVar K L.length (dimQ q+1) l) = T (colVar K B.length (dimQ q+1) l)
    simp [E,T,pairMap,colVar,hl]
  have sur : Function.Surjective T.rangeRestrict := by rintro ⟨_,z,rfl⟩;exact ⟨z,rfl⟩
  have ft : Algebra.FiniteType K T.range := Algebra.FiniteType.of_surjective T.rangeRestrict sur
  have old := R31Supply72.Apply.replaceSupport hc fit (p.val,j) c test
  change Crosses K (dimQ q) (R31Histories70.support α q (i,j) b)
  refine ⟨R31Supply72.smooth op old.1,?_⟩
  intro k fld ρ onto
  obtain ⟨y,I,par,mark,law⟩ :=
    R31Supply72.ascend op (old.2 k _ (R31Supply72.restrictSurjective op onto))
  refine ⟨y,I,par,mark,?_⟩
  intro P hp le
  exact (R31Supply72.Apply.supports hc fit (i,j) b P).trans
    ((R31Supply72.suppEq f (AlgHom.id K T.range) c b eq P).symm.trans (law P le))

/-- L, F and t are fixed before all the pivots. -/
def Base (α : K) (q : Request) (H : Rows K q) (L : List (Laurent α q))
    (t : Laurent α q →+* F) : Prop :=
  ∀ (p : Fin L.length) (j : ℕ), j < dimQ q+1 → entries L p ≠ 0 → column α q j ≠ 0 →
    ChartTest t L.length (entries L) (p.val,j) ∧ ChartPrincipal H t L p j

theorem productPivots (hc : Isolates (fieldQ q) (σ α)) (fit : Fits (dimQ q) (graphP q))
    (unit : ∃ z ∈ L, IsUnit z) (it : Function.Injective t) (base : Base α q H L t) :
    Pivots α q H := by
  refine ⟨L,unit,F,inferInstance,t,it,?_⟩
  intro B i j hj nz nj
  exact attach hc fit it _ j i.isLt nz (fun p np => base p j hj np nj)

/-- The uninflated product list and its single denominator in the *same*
Laurent ring. The exceptional factor is retained by the equality of lists. -/
theorem clearedProduct [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    {β : Laurent α q} (unit : IsUnit β) (it : Function.Injective t)
    (base : Base α q H (β :: L) t) :
    Pivots α q H ∧
    ∃ G : Rows K q, G.length = L.length + 1 ∧ R31Centres67.PowerRow q G ∧
      R31Seven70.Cleared α q β L G ∧ ∃ u : Laurent α q, IsUnit u ∧
        (R31Centres67.tensorRows q H G).map (Ideal.Quotient.mk (rel α q)) =
          (blocks α q H (β :: L)).map (fun x => u*x) := by
  obtain ⟨G,len,pw,cl⟩ := R31Seven70.clearing hi hd β L unit
  exact ⟨productPivots hi.isolated hi.boundedGraph ⟨β,List.mem_cons_self,unit⟩ it base,
    G,len,pw,cl,R31Seven70.blocksMap cl H⟩

section Cusps
open R31Roots72.Seed (slice Paired noConstant born)
open R31Centres67 (Actual)
open R31Plane68 (centreU)
open R31Image68 (trim retract)
open R31Rows69 (Axis Col Table Substitution69 Leaf PatchOK pointIdeal regularRows sections)

theorem unpaired (hd : dimQ q = 3) (act : Actual α q) (c : Bool)
    (eq : readP α (graphP q) = cuspPoly K c) :
    ¬ Paired (MvPolynomial.map σ (readP α q.2.2.2.1.1)) := by
  have h := act.2.2.2.1
  rw [hd,eq,cuspPoly,add_comm (X 2)] at h
  have base : readP α q.2.2.2.1.1 = (X 1-1)^2 - (centreU c (X 0))^3 :=
    add_right_cancel h.symm
  rw [base]
  intro pair
  cases c
  · apply noConstant pair 0 1 (c := 1) one_ne_zero
    norm_num [slice,centreU]
  apply noConstant pair 0 1 (c := 7) (by norm_num)
  rw [map_ofNat]
  norm_num [slice,centreU]

def IsSeed (a : State) := ∃ d k, live d = true ∧ a = seedState d k

theorem noSeed {f : Solver} {a : State} (req : Required f a) (hd : dimQ (ask a) = 3) :
    let o := observed req
    letI := o.fld
    Actual o.α (ask a) → ∀ c, readP o.α (graphP (ask a)) = cuspPoly o.K c → ¬ IsSeed a := by
  intro o act c eq seed
  obtain ⟨d,k,hl,rfl⟩ := seed
  let := o.fld
  let := o.nf
  exact unpaired hd act c eq (born hl k req.2.1 o.input)

def evaluation (t : Laurent α q →+* F) :=
  t.comp ((Ideal.Quotient.mk (rel α q)).comp (trim K (dimQ q+1)))

/-- The leaf data involve only a point generator, nonzero coordinates and
the three homogeneous relations in the original field. -/
def LeafData (c : Bool) (t : Laurent α q →+* F) (ι : A →+* F) : Prop :=
  let d := degreeP (graphP q)
  let φ := evaluation t
  ∃ (T : Table) (s : Substitution69) (z : Axis → A) (e : A),
    let v := s z
    Leaf c d T s ∧ PatchOK c (v 0) (v 1) (v 2) (v 3) (v 4) ∧
    pointIdeal c (v 0) (v 1) (v 2) (v 4) = Ideal.span {e} ∧
    e ≠ 0 ∧ (∀ i, z i ≠ 0) ∧ v 0 ≠ 0 ∧ v 3 ≠ 0 ∧
    ι (v 1) = ι (v 0) * φ (X 0) ∧ ι (v 2) = ι (v 0) * φ (X 1) ∧
    ι (v 4) = ι (v 3) * ι (v 0)^d * φ (X 2)

theorem principalLeaf [IsDomain A] {c : Bool} (prep : Prepared α q c)
    (ι : A →+* F) (inj : Function.Injective ι) (data : LeafData c t ι) :
    Principal (pointRows K q c) t ι := by
  obtain ⟨T,s,z,e,leaf,patch,ep,ne,nz,nh,ns,hx,hy,ht⟩ := data
  obtain ⟨k,W,_,_,eq,gen⟩ := regularRows leaf z patch e ep ne nz
  let d := degreeP (graphP q)
  let v := s z
  let D := e * R31Rows69.mono T z k
  let g := ι (v 3) * ι (v 0) ^ (d+2)
  have nd : ι D ≠ 0 := (map_ne_zero_iff ι inj).mpr
    (mul_ne_zero ne (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (nz i)))
  have ng : g ≠ 0 := mul_ne_zero ((map_ne_zero_iff ι inj).mpr ns)
    (pow_ne_zero _ ((map_ne_zero_iff ι inj).mpr nh))
  refine ⟨g / ι D,W,div_ne_zero ng nd,gen,?_⟩
  apply List.map_injective_iff.mpr (show Function.Injective (fun x => ι D * x) from
    fun _ _ h => mul_left_cancel₀ nd h)
  have law := (prep.2.1 (evaluation t) (ι (v 0)) (ι (v 3))).1
  have sec : (sections c d (v 0) (v 1) (v 2) (v 3) (v 4)).map ι =
      ((pointRows K q c).map inc).map (fun p => g * evaluation t p) := by
    refine Eq.trans ?_ law
    cases c <;> simp [sections,R31Rows69.coeffU,R31Rows69.up,hx,hy,ht,d,v]
  have mapped := congrArg (List.map ι) eq
  refine Eq.trans ?_ (Eq.trans mapped (Eq.trans sec ?_))
  · simp only [List.map_map,Function.comp_def,map_mul,D]
  simp only [List.map_map,Function.comp_def,← mul_assoc,mul_div_cancel₀ _ nd]
  apply List.map_inj_left.mpr
  intro a _
  simp only [evaluation,RingHom.comp_apply,retract]

def LeafBase (c : Bool) (t : Laurent α q →+* F) (L : List (Laurent α q)) : Prop :=
  ∀ (i : Fin L.length) (j : ℕ), j < dimQ q+1 → entries L i ≠ 0 → column α q j ≠ 0 →
    ChartTest t L.length (entries L) (i.val,j) ∧
    letI : Algebra K F := (t.comp (scalar α q)).toAlgebra
    LeafData c t (image t L i j).val.toRingHom

theorem leafBase {c : Bool} (prep : Prepared α q c) (data : LeafBase c t L) :
    Base α q (pointRows K q c) L t := by
  intro i j hj ni nj
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  obtain ⟨cross,leaf⟩ := data i j hj ni nj
  exact ⟨cross,principalLeaf prep (image t L i j).val.toRingHom
    (fun _ _ h => Subtype.ext h) leaf⟩

def PresentedCusp (α : K) (q : Request) (c : Bool) : Prop :=
  ∃ (β : Laurent α q) (L : List (Laurent α q)), IsUnit β ∧
    ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
      LeafBase c t (β :: L)

theorem cuspPivots [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    {c : Bool} (prep : Prepared α q c) (data : PresentedCusp α q c) :
    Pivots α q (pointRows K q c) := by
  obtain ⟨β,L,unit,F,fld,t,it,base⟩ := data
  exact (clearedProduct hi hd unit it (leafBase prep base)).1
end Cusps

/-- Sharpness of the global principalization criterion. On a product
chart the whole point row can be normalized in the actual range. -/
theorem blockPrincipal (it : Function.Injective t)
    (i : Fin (blocks α q H L).length) (j : ℕ) (nz : entries (blocks α q H L) i ≠ 0) :
    ChartPrincipal H t (blocks α q H L) i j := by
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let π := Ideal.Quotient.mk (rel α q)
  let B := blocks α q H L
  let R := image t B i j
  obtain ⟨h,hh,m⟩ := List.mem_flatMap.mp (member B i)
  obtain ⟨x,hx,e⟩ := List.mem_map.mp m
  have split : entries B i = π h * x := e.symm
  have nz' : t (π h) * t x ≠ 0 := by
    rw [← map_mul,← split]
    exact (map_ne_zero_iff t it).mpr nz
  have nh := left_ne_zero_of_mul nz'
  have nx := right_ne_zero_of_mul nz'
  have mem (a) (ha : a ∈ H) : (t (π h))⁻¹ * t (π a) ∈ R := by
    have u := ((imageLe t B i j R).mp le_rfl).1 (π a * x)
      (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
    rwa [split,map_mul,map_mul,mul_div_mul_right _ _ nx,div_eq_inv_mul] at u
  let f := fun a : Small K (dimQ q+1) =>
    if ha : a ∈ H then (⟨_,mem a ha⟩ : R) else 0
  refine ⟨_,H.map f,inv_ne_zero nh,?_,?_⟩
  · have one : f h = 1 := Subtype.ext (by
      rw [show f h = _ from dite_eq_left hh]
      exact inv_mul_cancel₀ nh)
    apply (Ideal.eq_top_iff_one _).mpr
    apply Ideal.subset_span
    exact List.mem_map.mpr ⟨h,hh,one⟩
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro a ha
  simp only [Function.comp_apply,f,dite_eq_left ha]
  rfl

theorem principalCriterion (hc : Isolates (fieldQ q) (σ α))
    (fit : Fits (dimQ q) (graphP q))
    (unit : ∃ h ∈ H, IsUnit (Ideal.Quotient.mk (rel α q) h)) :
    Pivots α q H ↔
    ∃ L : List (Laurent α q), (∃ z ∈ L, IsUnit z) ∧
      ∃ (F : Type) (_ : Field F) (t : Laurent α q →+* F), Function.Injective t ∧
        Base α q H L t := by
  constructor
  · rintro ⟨L,⟨x,hx,ux⟩,F,fld,t,it,test⟩
    obtain ⟨h,hh,uh⟩ := unit
    exact ⟨blocks α q H L,⟨_,List.mem_flatMap.mpr ⟨h,hh,List.mem_map.mpr ⟨x,hx,rfl⟩⟩,
      uh.mul ux⟩,F,fld,t,it,fun i j hj nz nj =>
        ⟨test i j hj nz nj,blockPrincipal it i j nz⟩⟩
  rintro ⟨L,hit,F,fld,t,it,base⟩
  exact productPivots hc fit hit it base

end R31Pivots76
end
