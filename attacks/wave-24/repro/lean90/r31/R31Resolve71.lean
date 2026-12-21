import R31Resolve71Freeze

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Resolve71
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69 R31Histories70

variable {K A B F k : Type} [Field K] [CommRing A] [CommRing B] [Field F] [Field k]
  {d n : ℕ} {α : K} {σ : K →+* ℂ} {q : Request} {v : Pivot}

section Frames
variable [Algebra K A] {ρ : A →+* k} {x : Fin d → A}

theorem combine {δ ε : A → k} (hδ : DerivAt (K := K) ρ δ)
    (hε : DerivAt (K := K) ρ ε) (a b : k) :
    DerivAt (K := K) ρ (fun p => a * δ p + b * ε p) := by
  refine ⟨fun r => ?_,fun p q => ?_,fun p q => ?_⟩
  · simp [hδ.1,hε.1]
  · dsimp only; rw [hδ.2.1,hε.2.1]; ring
  dsimp only; rw [hδ.2.2,hε.2.2]
  simp only [smul_eq_mul]
  ring

/-- A tangent direction annihilating the marked parameters detects a free pivot. -/
theorem pivot {I : Finset (Fin d)} {b : A} (h : Parameters K ρ x)
    (τ : A → k) (ht : DerivAt (K := K) ρ τ) (kill : ∀ i ∈ I, τ (x i) = 0)
    (live : τ b ≠ 0) :
    ∃ j ∉ I, ∃ D : A → k, DerivAt (K := K) ρ D ∧
      (∀ l, D (x l) = if j = l then 1 else 0) ∧ D b ≠ 0 := by
  obtain ⟨D,hD,dx⟩ := basisFromScalars h
  obtain ⟨L,hL⟩ := hD.2.2 k τ ht
  have nz : ∃ j ∉ I, D b j ≠ 0 := by
    by_contra! hz
    have e : D b = ∑ i, D b i • D (x i) := by
      funext j
      simp [Finset.sum_apply,dx]
    apply live
    rw [← hL,e,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [L.map_smul,hL]
    by_cases hi : i ∈ I
    · rw [kill i hi,smul_zero]
    rw [hz i hi,zero_smul]
  obtain ⟨j,hj,nj⟩ := nz
  refine ⟨j,hj,fun a => D a j,⟨fun c => ?_,fun a b => ?_,fun a b => ?_⟩,fun l => dx l j,nj⟩
  · dsimp only; rw [hD.1.1]; rfl
  · dsimp only; rw [hD.1.2.1]; rfl
  dsimp only; rw [hD.1.2.2]; rfl

theorem exchange {j : Fin d} {b : A} {D : A → k} (h : Parameters K ρ x)
    (hd : DerivAt (K := K) ρ D) (dx : ∀ l, D (x l) = if j = l then 1 else 0)
    (nz : D b ≠ 0) :
    Parameters K ρ (fun l => if j = l then b else x l) := by
  let y := fun l => if j = l then b else x l
  constructor
  · intro i
    by_cases e : i = j
    · subst i
      refine ⟨_,combine hd hd (D b)⁻¹ 0,?_⟩
      intro l
      by_cases hl : j = l <;> simp [hl,dx,nz]
    obtain ⟨δ,hδ,val⟩ := h.1 i
    refine ⟨_,combine hδ hd 1 (-(δ b / D b)),?_⟩
    intro l
    by_cases hl : j = l
    · subst l; simp [e,div_mul_cancel₀ _ nz]
    simp [hl,dx,val]
  intro δ hδ z a
  have onX : ∀ l, 1 * δ (x l) + (-δ (x j)) * D (x l) = 0 := by
    intro l
    by_cases e : j = l
    · subst l; simp [dx]
    simpa [dx,e] using z l
  have zero := h.2 _ (combine hδ hd 1 (-δ (x j))) onX
  have zb : δ b = 0 := by simpa using z j
  have zj : δ (x j) = 0 := by simpa [zb,nz] using zero b
  simpa [zj] using zero a

/-- The marked subset is exact at the residue, including the empty subset. -/
def Adapted (K : Type) [Field K] [Algebra K A] (d : ℕ) (ρ : A →+* k) (S : Set A) : Prop :=
  ∃ (x : Fin d → A) (I : Finset (Fin d)), Parameters K ρ x ∧
    ∀ a, a ∈ S ∧ ρ a = 0 ↔ ∃ i ∈ I, x i = a

theorem addBranch {S : Set A} {b : A} (h : Adapted K d ρ S)
    (τ : A → k) (ht : DerivAt (K := K) ρ τ) (kill : ∀ a ∈ S, ρ a = 0 → τ a = 0)
    (live : ρ b = 0 → τ b ≠ 0) : Adapted K d ρ (insert b S) := by
  obtain ⟨x,I,hx,cover⟩ := h
  by_cases z : ρ b = 0
  · obtain ⟨j,hj,D,hD,dx,nz⟩ := pivot hx (I := I) τ ht (fun i hi => by
      obtain ⟨m,h⟩ := (cover (x i)).mpr ⟨i,hi,rfl⟩
      exact kill _ m h) (live z)
    refine ⟨_,insert j I,exchange hx hD dx nz,?_⟩
    intro a
    constructor
    · rintro ⟨rfl|m,za⟩
      · exact ⟨j,Finset.mem_insert_self _ _,ite_eq_left rfl⟩
      obtain ⟨i,hi,rfl⟩ := (cover a).mp ⟨m,za⟩
      exact ⟨i,Finset.mem_insert_of_mem hi,ite_eq_right (fun (e : j = i) => hj (e.symm ▸ hi))⟩
    rintro ⟨i,hi,rfl⟩
    rcases Finset.mem_insert.mp hi with rfl|m
    · simp [z]
    rw [ite_eq_right (show j ≠ i from fun e => hj (e.symm ▸ m))]
    obtain ⟨p,r⟩ := (cover _).mpr ⟨i,m,rfl⟩
    exact ⟨Set.mem_insert_of_mem _ p,r⟩
  refine ⟨x,I,hx,fun a => ?_⟩
  rw [← cover]
  exact ⟨fun ⟨m,v⟩ => ⟨(Set.mem_insert_iff.mp m).resolve_left (fun e => z (e ▸ v)),v⟩,
    fun ⟨m,v⟩ => ⟨Set.mem_insert_of_mem _ m,v⟩⟩
end Frames

/-- Fractions with denominators already units in the target. -/
def OpenImage [Algebra K A] (f : Small K d →ₐ[K] A) : Prop :=
  Function.Injective f ∧ ∀ a : A, ∃ p u, IsUnit (f u) ∧ a * f u = f p

section Transfer
variable [Algebra K A] {f : Small K d →ₐ[K] A} {ρ : A →+* k}

def denominators (f : Small K d →ₐ[K] A) : Submonoid (Small K d) :=
  (IsUnit.submonoid A).comap f.toMonoidHom

theorem localized (hf : OpenImage f) :
    letI := f.toRingHom.toAlgebra
    IsLocalization (denominators f) A := by
  let : Algebra (Small K d) A := f.toRingHom.toAlgebra
  refine ⟨⟨fun u => u.property,?_,?_⟩⟩
  · intro a
    obtain ⟨p,u,hu,h⟩ := hf.2 a
    exact ⟨(p,⟨u,hu⟩),h⟩
  intro x y h
  exact ⟨1,congrArg (fun z => (1 : Small K d)*z) (hf.1 h)⟩

theorem smooth (hf : OpenImage f) : Algebra.FormallySmooth K A := by
  let : Algebra (Small K d) A := f.toRingHom.toAlgebra
  have : IsScalarTower K (Small K d) A := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : IsLocalization (denominators f) A := localized hf
  have : Algebra.FormallySmooth (Small K d) A := Algebra.FormallySmooth.of_isLocalization (denominators f)
  exact Algebra.FormallySmooth.comp K (Small K d) A

open TrivSqZeroExt in
theorem liftTangent (hf : OpenImage f) {D : Small K d → k}
    (hd : DerivAt (K := K) (ρ.comp f.toRingHom) D) :
    ∃ δ : A → k, DerivAt (K := K) ρ δ ∧ ∀ p, δ (f p) = D p := by
  let : Algebra (Small K d) A := f.toRingHom.toAlgebra
  have : IsLocalization (denominators f) A := localized hf
  let g : Small K d →+* DualNumber k := {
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
  have units (u : denominators f) : IsUnit (g u.val) :=
    isUnit_iff_isUnit_fst.mpr ((show IsUnit (f u.val) from u.property).map ρ)
  let G : A →+* DualNumber k := IsLocalization.lift units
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

theorem transport (hf : OpenImage f) {x : Fin d → Small K d}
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

/-- No factoriality hypothesis on the range. A passing parameter has one
passing prime factor upstairs. Its remaining factor is a local unit. -/
theorem passingPrime (hf : OpenImage f) {p : Small K d}
    (zero : ρ (f p) = 0) (δ : A → k) (hd : DerivAt (K := K) ρ δ)
    (one : δ (f p) = 1) : PrimeHere ρ (f p) := by
  let M := RingHom.ker (ρ.comp f.toRingHom)
  have hm : M.IsPrime := RingHom.ker_isPrime _
  have ne : p ≠ 0 := by
    intro e
    rw [e,map_zero,← map_zero (algebraMap K A),hd.1] at one
    exact zero_ne_one one
  obtain ⟨r,hr,pr,s,eq⟩ := R31Model69.primeIn M p ne zero
  have rs : ρ (f r) = 0 := hr
  have ns : ρ (f s) ≠ 0 := by
    intro z
    rw [eq,map_mul,hd.2.2,rs,z,zero_smul,zero_smul,zero_add] at one
    exact zero_ne_one one
  have out (a : A) (t u : Small K d) (hu : IsUnit (f u)) (e : a * f u = f t)
      (dv : r ∣ t) : ∃ w, ρ w ≠ 0 ∧ f p ∣ w * a := by
    obtain ⟨z,rfl⟩ := dv
    refine ⟨f s * f u,by rw [map_mul];exact mul_ne_zero ns (hu.map ρ).ne_zero,f z,?_⟩
    rw [eq,map_mul,mul_assoc,mul_comm (f u),e,map_mul]
    ring
  intro a b ab
  obtain ⟨l,u,hu,ea⟩ := hf.2 a
  obtain ⟨m,v,hv,eb⟩ := hf.2 b
  obtain ⟨c,hc⟩ := ab
  obtain ⟨n,w,hw,ec⟩ := hf.2 c
  have dvd : r ∣ l*m*w := by
    refine ⟨s*n*(u*v),hf.1 ?_⟩
    rw [map_mul,map_mul,← ea,← eb,mul_mul_mul_comm a,hc,eq]
    simp only [map_mul,← ec]
    ring
  have d := (pr.dvd_or_dvd dvd).resolve_right (fun h => (hw.map ρ).ne_zero
    (show w ∈ M from M.mem_of_dvd h hr))
  exact (pr.dvd_or_dvd d).imp (out a l u hu ea) (out b m v hv eb)

/-- Descent of the entire passing set to the actual image, tested on all
primes below the residue kernel. No extension of that residue is used. -/
theorem openCrosses (hf : OpenImage f) (S : Set (Small K d)) (Z : Ideal A → Prop)
    (hs : ∀ (P : Ideal A) [P.IsPrime], Z P ↔ ∃ x ∈ S, f x ∈ P)
    (frames : ∀ (k : Type) [Field k] (r : Small K d →+* k), Adapted K d r S) :
    Crosses K d Z := by
  refine ⟨smooth hf,?_⟩
  intro k fld ρ _
  obtain ⟨x,I,hx,cover⟩ := frames k (ρ.comp f.toRingHom)
  have par := transport hf hx
  refine ⟨_,I,par,?_,?_⟩
  · intro i hi
    obtain ⟨δ,hδ,val⟩ := par.1 i
    have z : ρ (f (x i)) = 0 := ((cover _).mpr ⟨i,hi,rfl⟩).2
    exact ⟨z,passingPrime hf z δ hδ ((val i).trans (ite_eq_left rfl))⟩
  intro P hp le
  rw [hs]
  constructor
  · rintro ⟨a,m,mem⟩
    obtain ⟨i,hi,rfl⟩ := (cover _).mp ⟨m,le mem⟩
    exact ⟨i,hi,mem⟩
  rintro ⟨i,hi,mem⟩
  exact ⟨x i,((cover _).mpr ⟨i,hi,rfl⟩).1,mem⟩
end Transfer

/- Charts are described by exponent vectors. Negative entries occur only in
the generic field. Every polynomial evaluation below is checked nonnegative. -/
abbrev V := ℤ × ℤ × ℤ × ℤ
abbrev Four (K : Type) [Field K] := Small K 4
def unitV : Fin 4 → V := ![(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def entryV (a : V) : Fin 4 → ℤ := ![a.1,a.2.1,a.2.2.1,a.2.2.2]
def pos (a : V) : Prop := 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2.1 ∧ 0 ≤ a.2.2.2
instance (a : V) : Decidable (pos a) := by unfold pos; infer_instance
def dot (w a : V) : ℤ := w.1*a.1 + w.2.1*a.2.1 + w.2.2.1*a.2.2.1 + w.2.2.2*a.2.2.2
def mix (B : Fin 4 → V) (a : V) : V :=
  let t := fun i => entryV (B 0) i * a.1 + entryV (B 1) i * a.2.1 +
    entryV (B 2) i * a.2.2.1 + entryV (B 3) i * a.2.2.2
  (t 0,t 1,t 2,t 3)
def mon (x : Fin 4 → A) (a : V) : A :=
  x 0 ^ a.1.toNat * x 1 ^ a.2.1.toNat * x 2 ^ a.2.2.1.toNat * x 3 ^ a.2.2.2.toNat
def ratM (x : Fin 4 → F) (a : V) : F :=
  x 0 ^ a.1 * x 1 ^ a.2.1 * x 2 ^ a.2.2.1 * x 3 ^ a.2.2.2

theorem mapMon (f : A →+* B) (x : Fin 4 → A) (a : V) :
    f (mon x a) = mon (fun i => f (x i)) a := by simp [mon]

theorem ratPos (x : Fin 4 → F) {a : V} (p : pos a) : ratM x a = mon x a := by
  simp only [ratM,mon,← zpow_natCast,Int.toNat_of_nonneg p.1,Int.toNat_of_nonneg p.2.1,
    Int.toNat_of_nonneg p.2.2.1,Int.toNat_of_nonneg p.2.2.2]

theorem ratNZ {x : Fin 4 → F} (nz : ∀ i, x i ≠ 0) (a : V) : ratM x a ≠ 0 := by
  unfold ratM
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (nz _)) (zpow_ne_zero _ (nz _)))
    (zpow_ne_zero _ (nz _))) (zpow_ne_zero _ (nz _))

theorem ratUnit (x : Fin 4 → F) (i : Fin 4) : ratM x (unitV i) = x i := by
  fin_cases i <;> simp [unitV,ratM]

theorem ratDiff {x : Fin 4 → F} (nz : ∀ i, x i ≠ 0) (a b : V) :
    ratM x (a-b) = ratM x a / ratM x b := by
  simp only [ratM,Prod.fst_sub,Prod.snd_sub,zpow_sub₀ (nz _),div_mul_div_comm]

theorem ratMix {x : Fin 4 → F} (nz : ∀ i, x i ≠ 0) (B : Fin 4 → V) (a : V) :
    ratM x (mix B a) = ratM (fun i => ratM x (B i)) a := by
  simp only [ratM,mix,entryV,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    zpow_add₀ (nz _),mul_zpow]
  simp only [← zpow_mul]
  ac_rfl

theorem monPlus (x : Fin 4 → A) {a b : V} (ha : pos a) (hb : pos b) :
    mon x (a+b) = mon x a * mon x b := by
  simp only [mon,Prod.fst_add,Prod.snd_add,Int.toNat_add ha.1 hb.1,Int.toNat_add ha.2.1 hb.2.1,
    Int.toNat_add ha.2.2.1 hb.2.2.1,Int.toNat_add ha.2.2.2 hb.2.2.2,pow_add]
  ring

def logD (K : Type) [Field K] (w : V) : Derivation K (Four K) (Four K) :=
  mkDerivation K (fun i => (entryV w i : Four K) * X i)

theorem logMon (w : V) {a : V} (pa : pos a) :
    logD K w (mon X a) = (dot w a : Four K) * mon X a := by
  have pw (i : Fin 4) (n : ℕ) : logD K w (X i ^ n) =
      (entryV w i : Four K) * (n : Four K) * X i ^ n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow,show logD K w (X i) = _ from mkDerivation_X K _ i]
      simp only [Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,pow_succ]
      ring
  have cast (m : ℤ) (h : 0 ≤ m) : (m.toNat : Four K) = (m : Four K) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
  simp only [mon,Derivation.leibniz,pw,smul_eq_mul,dot,Int.cast_add,Int.cast_mul,
    cast _ pa.1,cast _ pa.2.1,cast _ pa.2.2.1,cast _ pa.2.2.2]
  simp only [entryV,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

theorem logDer (ρ : Four K →+* k) (w : V) :
    DerivAt (K := K) ρ (fun a => ρ (logD K w a)) := by
  exact ⟨fun a => by simp,fun a b => by simp,fun a b => by simp [Derivation.leibniz]⟩

def axes4 (K : Type) [Field K] (a : V) : Set (Four K) :=
  {p | ∃ i : Fin 4, entryV a i ≠ 0 ∧ X i = p}

theorem axesMem (P : Ideal (Four K)) [hp : P.IsPrime] {a : V} (pa : pos a) :
    mon X a ∈ P ↔ ∃ x ∈ axes4 K a, x ∈ P := by
  have law (i : Fin 4) (z : ℤ) (h : 0 ≤ z) :
      (X i : Four K) ^ z.toNat ∈ P ↔ z ≠ 0 ∧ X i ∈ P := by
    by_cases e : z = 0
    · simp [e,P.ne_top_iff_one.mp hp.ne_top]
    exact ⟨fun m => ⟨e,hp.mem_of_pow_mem _ m⟩,fun m => P.pow_mem_of_mem m.2 _ (by omega)⟩
  have unfoldAxes : (∃ x ∈ axes4 K a, x ∈ P) ↔ ∃ i, entryV a i ≠ 0 ∧ X i ∈ P := by
    constructor
    · rintro ⟨_,⟨i,h,rfl⟩,m⟩; exact ⟨i,h,m⟩
    rintro ⟨i,h,m⟩; exact ⟨_,⟨i,h,rfl⟩,m⟩
  rw [unfoldAxes,mon,hp.mul_mem_iff_mem_or_mem,hp.mul_mem_iff_mem_or_mem,hp.mul_mem_iff_mem_or_mem,
    law _ _ pa.1,law _ _ pa.2.1,law _ _ pa.2.2.1,law _ _ pa.2.2.2]
  simp [Fin.exists_fin_succ,entryV,or_assoc]

theorem pairFrame (ρ : Four K →+* k) (a w r : V) (b g : Four K)
    (hb : logD K w b = b - 1) (hg : logD K r g = g - 1) (hz : logD K r b = 0) :
    Adapted K 4 ρ (insert g (insert b (axes4 K a))) := by
  classical
  have h : Adapted K 4 ρ (axes4 K a) := by
    let I := Finset.univ.filter fun i => entryV a i ≠ 0 ∧ ρ (X i) = 0
    refine ⟨X,I,affineParameters (AlgEquiv.refl (R := K) (A₁ := Four K)) ρ,?_⟩
    intro p
    constructor
    · rintro ⟨⟨i,e,rfl⟩,z⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,z⟩,rfl⟩
    rintro ⟨i,m,rfl⟩
    exact ⟨⟨i,(Finset.mem_filter.mp m).2.1,rfl⟩,(Finset.mem_filter.mp m).2.2⟩
  have kill (v : V) : ∀ p ∈ axes4 K a, ρ p = 0 → ρ (logD K v p) = 0 := by
    rintro _ ⟨i,_,rfl⟩ hi
    simp [logD,hi]
  have h' := addBranch h _ (logDer ρ w) (kill w) (b := b) (fun z => by simp [hb,z])
  apply addBranch h' _ (logDer ρ r)
  · rintro p (rfl|m) e
    · rw [hz,map_zero]
    exact kill r p m e
  intro z; simp [hg,z]

structure Cell where
  b : Fin 4 → V
  back : Fin 4 → V
  vertex : Fin 59
  anchor : V
  col : Fin 5 → V
  common : V
  extra : V
  lead : V
  head : Fin 4
  w : V
  r : V

namespace Cell
def graph (c : Cell) : Fin 4 → V :=
  ![c.col 1 + c.col 1,c.col 0 + c.col 2,c.col 0 + c.col 3,c.col 0 + c.col 4]
def strict (c : Cell) (i : Fin 4) := c.graph i - c.lead
def mult (c : Cell) := c.col 0 + c.common + c.col 2 + c.col 3 + c.col 4 + c.lead
def admissible (c : Cell) : Prop :=
  (∀ i, mix c.back (c.b i) = unitV i) ∧
  (∀ i, pos (c.col i)) ∧
  mix c.b (c.col 0) = 0 - c.anchor ∧
  (∀ i : Fin 4, mix c.b (c.col i.succ) = unitV i - c.anchor) ∧
  pos c.common ∧ pos c.extra ∧
  ((c.col 0 = c.common ∧ c.col 1 = c.common + c.extra) ∨
   (c.col 1 = c.common ∧ c.col 0 = c.common + c.extra)) ∧
  pos c.lead ∧ pos c.mult ∧
  (∀ i, pos (c.strict i) ∧ c.graph i = c.lead + c.strict i) ∧
  c.strict c.head = 0 ∧ dot c.w c.extra = 1 ∧ dot c.r c.extra = 0 ∧
  (∀ i, dot c.r (c.strict i) = if i = c.head then 0 else 1)
instance (c : Cell) : Decidable c.admissible := by unfold admissible; infer_instance
end Cell
/-- Lexicographic order in the translated variables u,y,z,t. -/
def row : Fin 59 → V := ![(0,0,0,2),(0,0,0,3),(0,0,1,1),(0,0,1,2),(0,0,2,0),(0,0,2,1),(0,0,3,0),(0,1,0,1),(0,1,0,2),(0,1,1,0),(0,1,1,1),(0,1,2,0),(0,2,0,0),(0,2,0,1),(0,2,1,0),(0,3,0,0),(1,0,0,1),(1,0,0,2),(1,0,0,3),(1,0,1,0),(1,0,1,1),(1,0,1,2),(1,0,2,0),(1,0,2,1),(1,0,3,0),(1,1,0,0),(1,1,0,1),(1,1,0,2),(1,1,1,0),(1,1,1,1),(1,1,2,0),(1,2,0,0),(1,2,0,1),(1,2,1,0),(1,3,0,0),(2,0,0,1),(2,0,0,2),(2,0,1,0),(2,0,1,1),(2,0,2,0),(2,1,0,0),(2,1,0,1),(2,1,1,0),(2,2,0,0),(3,0,0,0),(3,0,0,1),(3,0,0,2),(3,0,1,0),(3,0,1,1),(3,0,2,0),(3,1,0,0),(3,1,0,1),(3,1,1,0),(3,2,0,0),(4,0,0,0),(4,0,0,1),(4,0,1,0),(4,1,0,0),(5,0,0,0)]
def cells : Fin 17 → Cell := ![
  /- A -/ ⟨![(1,0,0,0),(-2,1,0,0),(-2,0,1,0),(-2,0,0,1)],![(1,0,0,0),(2,1,0,0),(2,0,1,0),(2,0,0,1)],44,(0,0,0,0),![(0,0,0,0),(1,0,0,0),(2,1,0,0),(2,0,1,0),(2,0,0,1)],(0,0,0,0),(1,0,0,0),(2,0,0,0),0,(1,-2,-2,-2),(0,1,1,1)⟩,
  /- E -/ ⟨![(-1,0,0,0),(-1,1,0,0),(-1,0,1,0),(-1,0,0,1)],![(-1,0,0,0),(-1,1,0,0),(-1,0,1,0),(-1,0,0,1)],58,(1,0,0,0),![(1,0,0,0),(0,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)],(0,0,0,0),(1,0,0,0),(0,0,0,0),0,(1,1,1,1),(0,1,1,1)⟩,
  /- B0 -/ ⟨![(-1,1,0,0),(2,-1,0,0),(0,-1,1,0),(0,-1,0,1)],![(1,1,0,0),(2,1,0,0),(2,1,1,0),(2,1,0,1)],25,(0,0,0,0),![(0,0,0,0),(1,1,0,0),(2,1,0,0),(2,1,1,0),(2,1,0,1)],(0,0,0,0),(1,1,0,0),(2,1,0,0),1,(-1,2,0,0),(-1,1,1,1)⟩,
  /- C0 -/ ⟨![(0,1,0,0),(1,-1,0,0),(0,-1,1,0),(0,-1,0,1)],![(1,1,0,0),(1,0,0,0),(1,0,1,0),(1,0,0,1)],12,(0,0,0,0),![(0,0,0,0),(1,1,0,0),(1,0,0,0),(1,0,1,0),(1,0,0,1)],(0,0,0,0),(1,1,0,0),(1,0,0,0),1,(0,1,0,0),(-1,1,1,1)⟩,
  /- D0 -/ ⟨![(0,-1,0,0),(1,0,0,0),(0,-1,1,0),(0,-1,0,1)],![(0,1,0,0),(-1,0,0,0),(-1,0,1,0),(-1,0,0,1)],15,(0,1,0,0),![(1,0,0,0),(1,1,0,0),(0,0,0,0),(0,0,1,0),(0,0,0,1)],(1,0,0,0),(0,1,0,0),(1,0,0,0),1,(0,1,0,0),(1,0,1,1)⟩,
  /- F0 -/ ⟨![(1,-1,0,0),(-2,1,0,0),(0,-1,1,0),(0,-1,0,1)],![(-1,-1,0,0),(-2,-1,0,0),(-2,-1,1,0),(-2,-1,0,1)],53,(0,1,0,0),![(2,1,0,0),(1,0,0,0),(0,0,0,0),(0,0,1,0),(0,0,0,1)],(1,0,0,0),(1,1,0,0),(2,0,0,0),0,(-1,2,0,0),(-1,1,0,0)⟩,
  /- G0 -/ ⟨![(2,-1,0,0),(-1,0,0,0),(0,-1,1,0),(0,-1,0,1)],![(0,-1,0,0),(-1,-2,0,0),(-1,-2,1,0),(-1,-2,0,1)],34,(0,1,0,0),![(1,2,0,0),(1,1,0,0),(0,0,0,0),(0,0,1,0),(0,0,0,1)],(1,1,0,0),(0,1,0,0),(1,2,0,0),1,(-2,1,0,0),(1,0,1,1)⟩,
  /- B1 -/ ⟨![(-1,0,1,0),(2,0,-1,0),(0,1,-1,0),(0,0,-1,1)],![(1,1,0,0),(2,1,1,0),(2,1,0,0),(2,1,0,1)],19,(0,0,0,0),![(0,0,0,0),(1,1,0,0),(2,1,1,0),(2,1,0,0),(2,1,0,1)],(0,0,0,0),(1,1,0,0),(2,1,0,0),2,(-1,2,0,0),(-1,1,1,1)⟩,
  /- C1 -/ ⟨![(0,0,1,0),(1,0,-1,0),(0,1,-1,0),(0,0,-1,1)],![(1,1,0,0),(1,0,1,0),(1,0,0,0),(1,0,0,1)],4,(0,0,0,0),![(0,0,0,0),(1,1,0,0),(1,0,1,0),(1,0,0,0),(1,0,0,1)],(0,0,0,0),(1,1,0,0),(1,0,0,0),2,(0,1,0,0),(-1,1,1,1)⟩,
  /- D1 -/ ⟨![(0,0,-1,0),(1,0,0,0),(0,1,-1,0),(0,0,-1,1)],![(0,1,0,0),(-1,0,1,0),(-1,0,0,0),(-1,0,0,1)],6,(0,0,1,0),![(1,0,0,0),(1,1,0,0),(0,0,1,0),(0,0,0,0),(0,0,0,1)],(1,0,0,0),(0,1,0,0),(1,0,0,0),2,(0,1,0,0),(1,0,1,1)⟩,
  /- F1 -/ ⟨![(1,0,-1,0),(-2,0,1,0),(0,1,-1,0),(0,0,-1,1)],![(-1,-1,0,0),(-2,-1,1,0),(-2,-1,0,0),(-2,-1,0,1)],49,(0,0,1,0),![(2,1,0,0),(1,0,0,0),(0,0,1,0),(0,0,0,0),(0,0,0,1)],(1,0,0,0),(1,1,0,0),(2,0,0,0),0,(-1,2,0,0),(-1,1,0,0)⟩,
  /- G1 -/ ⟨![(2,0,-1,0),(-1,0,0,0),(0,1,-1,0),(0,0,-1,1)],![(0,-1,0,0),(-1,-2,1,0),(-1,-2,0,0),(-1,-2,0,1)],24,(0,0,1,0),![(1,2,0,0),(1,1,0,0),(0,0,1,0),(0,0,0,0),(0,0,0,1)],(1,1,0,0),(0,1,0,0),(1,2,0,0),2,(-2,1,0,0),(1,0,1,1)⟩,
  /- B2 -/ ⟨![(-1,0,0,1),(2,0,0,-1),(0,1,0,-1),(0,0,1,-1)],![(1,1,0,0),(2,1,1,0),(2,1,0,1),(2,1,0,0)],16,(0,0,0,0),![(0,0,0,0),(1,1,0,0),(2,1,1,0),(2,1,0,1),(2,1,0,0)],(0,0,0,0),(1,1,0,0),(2,1,0,0),3,(-1,2,0,0),(-1,1,1,1)⟩,
  /- C2 -/ ⟨![(0,0,0,1),(1,0,0,-1),(0,1,0,-1),(0,0,1,-1)],![(1,1,0,0),(1,0,1,0),(1,0,0,1),(1,0,0,0)],0,(0,0,0,0),![(0,0,0,0),(1,1,0,0),(1,0,1,0),(1,0,0,1),(1,0,0,0)],(0,0,0,0),(1,1,0,0),(1,0,0,0),3,(0,1,0,0),(-1,1,1,1)⟩,
  /- D2 -/ ⟨![(0,0,0,-1),(1,0,0,0),(0,1,0,-1),(0,0,1,-1)],![(0,1,0,0),(-1,0,1,0),(-1,0,0,1),(-1,0,0,0)],1,(0,0,0,1),![(1,0,0,0),(1,1,0,0),(0,0,1,0),(0,0,0,1),(0,0,0,0)],(1,0,0,0),(0,1,0,0),(1,0,0,0),3,(0,1,0,0),(1,0,1,1)⟩,
  /- F2 -/ ⟨![(1,0,0,-1),(-2,0,0,1),(0,1,0,-1),(0,0,1,-1)],![(-1,-1,0,0),(-2,-1,1,0),(-2,-1,0,1),(-2,-1,0,0)],46,(0,0,0,1),![(2,1,0,0),(1,0,0,0),(0,0,1,0),(0,0,0,1),(0,0,0,0)],(1,0,0,0),(1,1,0,0),(2,0,0,0),0,(-1,2,0,0),(-1,1,0,0)⟩,
  /- G2 -/ ⟨![(2,0,0,-1),(-1,0,0,0),(0,1,0,-1),(0,0,1,-1)],![(0,-1,0,0),(-1,-2,1,0),(-1,-2,0,1),(-1,-2,0,0)],18,(0,0,0,1),![(1,2,0,0),(1,1,0,0),(0,0,1,0),(0,0,0,1),(0,0,0,0)],(1,1,0,0),(0,1,0,0),(1,2,0,0),3,(-2,1,0,0),(1,0,1,1)⟩]
def atRow : Fin 59 → Fin 17 := ![13,14,8,9,8,9,9,3,4,3,4,4,3,4,4,4,12,1,16,7,1,11,1,11,11,2,1,6,1,6,6,1,6,6,6,0,0,0,0,0,0,0,0,0,0,0,15,0,10,10,0,5,5,5,0,1,1,1,1]
def neighbor : Fin 59 → Fin 4 → Fin 59 := ![![1,16,7,2],![0,18,8,3],![5,16,7,0],![0,21,8,1],![6,19,9,2],![2,23,10,3],![4,24,11,5],![13,16,2,0],![0,27,3,1],![14,19,4,2],![2,29,5,3],![4,30,6,5],![15,25,9,7],![7,32,10,8],![9,33,11,10],![12,34,14,13],![0,44,25,19],![0,8,3,1],![46,1,27,21],![4,44,25,16],![2,10,5,3],![46,3,27,18],![4,11,6,5],![48,5,29,21],![49,6,30,23],![12,44,19,16],![7,13,10,8],![46,8,21,18],![9,14,11,10],![48,10,23,21],![49,11,24,23],![12,15,14,13],![51,13,29,27],![52,14,30,29],![53,15,33,32],![45,7,2,0],![46,8,3,1],![47,9,4,2],![48,10,5,3],![49,11,6,5],![50,12,9,7],![51,13,10,8],![52,14,11,10],![53,15,14,13],![54,25,19,16],![55,26,20,17],![55,18,51,48],![56,28,22,20],![55,23,51,46],![56,24,52,48],![57,31,28,26],![55,32,48,46],![56,33,49,48],![57,34,52,51],![58,40,37,35],![45,51,48,46],![47,52,49,48],![50,53,52,51],![54,57,56,55]]

def powers (c : Cell) (i : Fin 59) := mix c.back (row i - row c.vertex)
def spreads (c : Cell) (i : Fin 59) : Prop :=
  pos (powers c i) ∧ mix c.b (powers c i) = row i - row c.vertex
instance (c : Cell) (i : Fin 59) : Decidable (spreads c i) := by unfold spreads; infer_instance

set_option maxHeartbeats 12000000 in
theorem tables :
    (∀ i, pos (row i)) ∧ (∀ j, (cells j).admissible) ∧
    (∀ i l, row (neighbor i l) - row i = (cells (atRow i)).b l) ∧
    (∀ j i, spreads (cells j) i) := by
  decide +kernel

namespace Cell
variable (c : Cell)

def lin (K : Type) [Field K] : Four K := 1 + mon X c.extra
def sumG (K : Type) [Field K] : Four K := ∑ i, mon X (c.strict i)
def N (K : Type) [Field K] (i : Fin 5) : Four K :=
  if i = 1 then mon X (c.col 0) + mon X (c.col 1) else mon X (c.col i)
def marks (K : Type) [Field K] := insert (c.sumG K) (insert (c.lin K) (axes4 K c.mult))

theorem frame (hc : c.admissible) (ρ : Four K →+* k) :
    Adapted K 4 ρ (c.marks K) := by
  obtain ⟨_,_,_,_,_,pe,_,_,_,ps,zh,ew,er,gr⟩ := hc
  apply pairFrame ρ c.mult c.w c.r
  · rw [lin,map_add,logMon _ pe,ew]
    simp
  · rw [sumG,map_sum]
    have eq (i) : logD K c.r (mon X (c.strict i)) =
        mon X (c.strict i) - if i = c.head then 1 else 0 := by
      rw [logMon _ (ps i).1,gr]
      by_cases h : i = c.head
      · subst i; simp [zh,mon]
      simp [h]
    simp only [eq,Finset.sum_sub_distrib]
    simp
  rw [lin,map_add,logMon _ pe,er]
  simp

def equation (x : Fin 5 → A) : A :=
  (x 0*x 1*x 2*x 3*x 4)*((x 1-x 0)^2 + x 0*(x 2+x 3+x 4))

theorem factor (hc : c.admissible) :
    equation (c.N K) = mon X c.mult * c.lin K * c.sumG K := by
  obtain ⟨_,pc,_,_,pa,pe,alt,pl,_,ps,_⟩ := hc
  have pplus {x y : V} (a : pos x) (b : pos y) : pos (x+y) := by
    exact ⟨add_nonneg a.1 b.1,add_nonneg a.2.1 b.2.1,add_nonneg a.2.2.1 b.2.2.1,
      add_nonneg a.2.2.2 b.2.2.2⟩
  have b : c.N K 1 = mon X c.common * c.lin K := by
    simp [N,lin]
    rcases alt with ⟨h,u⟩|⟨u,h⟩ <;> rw [h,u,monPlus X pa pe] <;> ring
  have diff : c.N K 1 - c.N K 0 = mon X (c.col 1) := by simp [N]
  have g : (c.N K 1 - c.N K 0)^2 + c.N K 0*(c.N K 2 + c.N K 3 + c.N K 4) =
      mon X c.lead * c.sumG K := by
    have term (i) : mon (X (R := K)) c.lead * mon X (c.strict i) = mon X (c.graph i) := by
      rw [← monPlus X pl (ps i).1,← (ps i).2]
    rw [diff,sumG,Fin.sum_univ_four]
    simp only [mul_add,term]
    have a (i j) : mon (X (R := K)) (c.col i + c.col j) =
        mon X (c.col i) * mon X (c.col j) := monPlus _ (pc _) (pc _)
    simp [N,graph,a]
    ring
  have base := pplus (pc 0) pa
  have yz := pplus (pplus base (pc 2)) (pc 3)
  rw [equation,g,b,mult,monPlus _ (pplus yz (pc 4)) pl,monPlus _ yz (pc 4),
    monPlus _ (pplus base (pc 2)) (pc 3),monPlus _ base (pc 2),monPlus _ (pc 0) pa]
  simp [N]
  ring

theorem marked (hc : c.admissible) (P : Ideal (Four K)) [hp : P.IsPrime] :
    equation (c.N K) ∈ P ↔ ∃ p ∈ c.marks K, p ∈ P := by
  have pm := hc.2.2.2.2.2.2.2.2.1
  rw [c.factor hc,hp.mul_mem_iff_mem_or_mem,hp.mul_mem_iff_mem_or_mem,axesMem P pm]
  simp only [marks,Set.mem_insert_iff,or_and_right,exists_or,exists_eq_left]
  rw [or_comm]
  exact or_congr Iff.rfl or_comm

end Cell

/-- A chart can be verified entirely inside the polynomial parameter ring,
even when a change of projective pivot forces extra inversions. -/
theorem cellCrosses [Algebra K A] (c : Cell) (hc : c.admissible)
    (f : Four K →ₐ[K] A) (hf : OpenImage f) (Z : Ideal A → Prop)
    (supportLaw : ∀ (P : Ideal A) [P.IsPrime], Z P ↔ f (Cell.equation (c.N K)) ∈ P) :
    Crosses K 4 Z := by
  apply openCrosses hf (c.marks K) Z _ (fun _ _ ρ => c.frame hc ρ)
  intro P hp
  rw [supportLaw]
  exact c.marked hc (P.comap f.toRingHom)

/-- A polynomial subalgebra, saturated only by denominators that
are units in the actual target. -/
def fractions [Algebra K A] (f : Small K d →ₐ[K] A) : Subalgebra K A where
  carrier := {a | ∃ p u, IsUnit (f u) ∧ a * f u = f p}
  algebraMap_mem' r := ⟨algebraMap K _ r,1,by simp,by simp⟩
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

theorem byGenerators [Algebra K A] {f : Small K d →ₐ[K] A}
    {ι : Type} (e : MvPolynomial ι K →ₐ[K] A)
    (onto : Function.Surjective e) (inj : Function.Injective f)
    (gen : ∀ i, e (X i) ∈ fractions f) : OpenImage f := by
  refine ⟨inj,?_⟩
  intro a
  obtain ⟨p,rfl⟩ := onto a
  change e p ∈ fractions f
  induction p using MvPolynomial.induction_on with
  | C a => exact (show e (C a) = algebraMap K A a from e.commutes a).symm ▸
      (fractions f).algebraMap_mem a
  | add p q h k => rw [map_add]; exact (fractions f).add_mem h k
  | mul_X p i h => rw [map_mul]; exact (fractions f).mul_mem h (gen i)

/-- Every change of row and column pivot is an actual principal localization.
The overlap is expressed as equality after adjoining the indicated inverse. -/
theorem changeRange [Algebra K F] {t : Laurent α q →+* F} {H : ℕ → Laurent α q}
    {u v : Pivot} (hu : u.1 < n) (iu : u.2 < dimQ q+1)
    (hv : v.1 < n) (iv : v.2 < dimQ q+1)
    (ru : t (H u.1) ≠ 0) (cu : t (column α q u.2) ≠ 0)
    (rv : t (H v.1) ≠ 0) (cv : t (column α q v.2) ≠ 0) :
    let R := (pairMap t n H u).range
    let S := (pairMap t n H v).range
    let z := t (H v.1) / t (H u.1) * (t (column α q v.2) / t (column α q u.2))
    z ∈ R ∧ z⁻¹ ∈ S ∧ ∀ U : Subalgebra K F, R ≤ U → (S ≤ U ↔ z⁻¹ ∈ U) := by
  intro R S z
  have rowIn (a : Pivot) (i) (hi : i < n) :
      t (H i) / t (H a.1) ∈ (pairMap t n H a).range :=
    ⟨X (Sum.inl ⟨i,hi⟩),by simp [pairMap]⟩
  have colIn (a : Pivot) (i) (hi : i < dimQ q+1) :
      t (column α q i) / t (column α q a.2) ∈ (pairMap t n H a).range :=
    ⟨X (Sum.inr ⟨i,hi⟩),by simp [pairMap]⟩
  have h : z⁻¹ ∈ S := by
    rw [show z⁻¹ = t (H u.1) / t (H v.1) * (t (column α q u.2) / t (column α q v.2)) from
      by simp [z,mul_comm]]
    exact S.mul_mem (rowIn v _ hu) (colIn v _ iu)
  refine ⟨R.mul_mem (rowIn u _ hv) (colIn u _ iv),h,fun U le => ⟨fun l => l h,?_⟩⟩
  intro hz x hx
  obtain ⟨p,rfl⟩ := hx
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q h k => rw [map_add]; exact U.add_mem h k
  | mul_X p i h =>
    rw [map_mul]
    apply U.mul_mem h
    rcases i with i|i
    · change (pairMap t n H v) (X (Sum.inl i)) ∈ U
      simp only [pairMap,aeval_X,Sum.elim_inl]
      have m := U.mul_mem (U.mul_mem (le (rowIn u i i.isLt)) (le (colIn u _ iv))) hz
      convert m using 1
      unfold z; field_simp
    change (pairMap t n H v) (X (Sum.inr i)) ∈ U
    simp only [pairMap,aeval_X,Sum.elim_inr]
    have m := U.mul_mem (U.mul_mem (le (rowIn u _ hv)) (le (colIn u i i.isLt))) hz
    convert m using 1
    unfold z; field_simp

section Coordinates
theorem rawIndependent (hc : Isolates (fieldQ q) (σ α)) (t : Laurent α q →+* F)
    (inj : Function.Injective t) [Algebra K F] (co : ∀ a, algebraMap K F a = t (scalar α q a))
    (d : ℕ) (hd : dimQ q = d) :
    Function.Injective (aeval (R := K) (fun i : Fin d => t (column α q (i.val+1)))) := by
  subst d
  let s := algebraMap (Small K (dimQ q)) (FractionRing (Small K (dimQ q)))
  let r := (aeval (R := K) (fun i : Fin (dimQ q) => t (column α q (i.val+1)))).toRingHom
  obtain ⟨u,uc,ux⟩ := secondary hc 0
  refine independentChart t u inj (scalar α q) (fun i => column α q (i.val+1))
    1 (by simp) r s (IsFractionRing.injective _ _) ?_ (fun a => (uc a).symm) ?_ ?_
  · intro a; simpa [r] using co a
  · intro i; simp [r]
  intro i
  rw [ux _ (Nat.succ_lt_succ i.isLt)]
  simp [s,affineZero,affineSucc]

def orig (α : K) (q : Request) : Fin 4 → Laurent α q :=
  fun i => if i = 0 then column α q 1 - 1 else column α q (i.val+1)

theorem translated (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (t : Laurent α q →+* F) (inj : Function.Injective t) [Algebra K F]
    (co : ∀ a, algebraMap K F a = t (scalar α q a)) :
    Function.Injective (aeval (R := K) (fun i => t (orig α q i))) := by
  let r := aeval (R := K) (fun i : Fin 4 => t (column α q (i.val+1)))
  let f : Four K →ₐ[K] Four K := aeval fun i => if i = 0 then X 0 - 1 else X i
  let g : Four K →ₐ[K] Four K := aeval fun i => if i = 0 then X 0 + 1 else X i
  have e : g.comp f = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = 0 <;> simp [f,g,h]
  have eq : aeval (R := K) (fun i => t (orig α q i)) = r.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i = 0 <;> simp [orig,f,r,h]
  rw [eq]
  intro a b h
  have u := rawIndependent hc t inj co 4 hd (show r (f a) = r (f b) from h)
  have z : g.comp f a = g.comp f b := congrArg g u
  simpa [e] using z

def tuple (α : K) (q : Request) (i : ℕ) : Laurent α q :=
  if h : i < 59 then mon (orig α q) (row ⟨i,h⟩) else 0

theorem tupleVal (t : Laurent α q →+* F) (i : Fin 59) :
    t (tuple α q i) = ratM (fun j => t (orig α q j)) (row i) := by
  rw [ratPos _ (tables.1 i)]
  simp only [tuple,dite_eq_left i.isLt,Fin.eta,mapMon]

theorem nonzeroX {x : Fin 4 → F} [Algebra K F]
    (inj : Function.Injective (aeval (R := K) x)) (i) : x i ≠ 0 := by
  intro h
  exact X_ne_zero i (inj (by rw [aeval_X,h,map_zero]))

theorem changed {x : Fin 4 → F} [Algebra K F]
    (inj : Function.Injective (aeval (R := K) x)) (i : Fin 59) :
    Function.Injective (aeval (R := K) (fun j => ratM x ((cells (atRow i)).b j))) := by
  let c := cells (atRow i)
  let E := FractionRing (Four K)
  let s := algebraMap (Four K) E
  let Xs := fun j => s (X j)
  have si : Function.Injective s := IsFractionRing.injective _ _
  have sn (j) : Xs j ≠ 0 := (map_ne_zero_iff s si).mpr (X_ne_zero j)
  let Y := fun j => ratM Xs (c.back j)
  let u := eval₂Hom (s.comp C) Y
  let t := (aeval (R := K) x).toRingHom
  let z := fun j => mon (X (R := K)) (row (neighbor i j))
  let w := mon (X (R := K)) (row i)
  have ev {L : Type} [Field L] (g : Four K →+* L) (l : Fin 59) :
      g (mon X (row l)) = ratM (fun j => g (X j)) (row l) := by
    rw [mapMon,ratPos _ (tables.1 _)]
  have ue (l) : u (mon X (row l)) = ratM Y (row l) := by rw [ev]; simp [u]
  have te (l) : t (mon X (row l)) = ratM x (row l) := by rw [ev]; simp [t]
  have un (j) : Y j ≠ 0 := ratNZ sn _
  have nx := nonzeroX inj
  have uw : u w ≠ 0 := by rw [ue];exact ratNZ un _
  let r := (aeval (R := K) (fun j => ratM x (c.b j))).toRingHom
  refine independentChart t u inj (C (σ := Fin 4)) z w uw r s si ?_ ?_ ?_ ?_
  · intro a; simp [r,t]
  · intro a; simp [u]
  · intro j
    rw [show r (X j) = ratM x (c.b j) from aeval_X _ _]
    unfold w z
    rw [← tables.2.2.1 i j,ratDiff nx,te,te,div_mul_cancel₀ _ (ratNZ nx _)]
  intro j
  have changeY : ratM Y (c.b j) = Xs j := by
    rw [show ratM Y (c.b j) = _ from (ratMix sn c.back (c.b j)).symm,
      (tables.2.1 (atRow i)).1 j,ratUnit]
  change Xs j * u (mon X (row i)) = u (mon X (row (neighbor i j)))
  rw [← changeY,← tables.2.2.1 i j,ratDiff un,ue,ue,div_mul_cancel₀ _ (ratNZ un _)]
end Coordinates

section Build
theorem columnZero (α : K) (q : Request) : column α q 0 = 1 := by
  simp [R31Model69.column,coordP]

theorem columnUnit (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (j : ℕ) (hj : j < 5) : IsUnit (column α q j) := by
  let π := (Ideal.Quotient.mk (rel α q)).comp (trim K (dimQ q+1))
  have z : π (readP α (torusEq q)) = 0 := by
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    change inc (trim K (dimQ q+1) (readP α (torusEq q))) ∈ ideal α [torusEq q]
    have eq : inc (trim K (dimQ q+1) (readP α (torusEq q))) = readP α (torusEq q) := by
      rw [torus_read hc,hd]
      norm_num [inc,trim,productX,show List.range 4 = [0,1,2,3] by decide]
    rw [eq]
    exact gen α List.mem_cons_self
  rw [torus_read hc,show productX K (dimQ q) = productX K 4 from congrArg (productX K) hd,
    map_sub,map_mul,map_one,sub_eq_zero] at z
  have h := IsUnit.of_mul_eq_one _ z
  rw [productX,show List.range 4 = [0,1,2,3] by decide] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,map_mul,
    IsUnit.mul_iff] at h
  change IsUnit (π (coordP K j))
  interval_cases j
  · simp [coordP]
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2.1

theorem covered (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4) :
    Cover 59 (tuple α q) := by
  intro M hm
  have eq : tuple α q 12 = column α q 2 ^ 2 := by
    have h : row 12 = (0,2,0,0) := by decide
    rw [tuple,dite_eq_left (by decide : 12 < 59),show (⟨12,by decide⟩ : Fin 59) = 12 from rfl,h]
    simp [mon,orig]
  refine ⟨12,by decide,?_⟩
  rw [eq]
  exact fun m => M.ne_top_iff_one.mp hm.ne_top (M.mem_of_dvd ((columnUnit hc hd 2 (by decide)).pow 2).dvd m)

theorem evalMon [Algebra K F] {x : Fin 4 → F} (nx : ∀ j, x j ≠ 0)
    (B : Fin 4 → V) {p : V} (hp : pos p) :
    aeval (R := K) (fun i => ratM x (B i)) (mon X p) = ratM x (mix B p) := by
  rw [ratMix nx,ratPos _ hp]
  simp [mon]

theorem normalizedColumns [Algebra K F] (t : Laurent α q →+* F)
    (c : Cell) (hc : c.admissible) (nx : ∀ i, t (orig α q i) ≠ 0) (j : Fin 5) :
    let x := fun i => t (orig α q i)
    aeval (R := K) (fun i => ratM x (c.b i)) (c.N K j) =
      t (column α q j) / ratM x c.anchor := by
  intro x
  obtain ⟨_,pc,p0,p1,_⟩ := hc
  let f := aeval (R := K) (fun i => ratM x (c.b i))
  have zero : f (mon X (c.col 0)) = 1 / ratM x c.anchor := by
    rw [show f _ = _ from evalMon (K := K) nx _ (pc 0),p0,ratDiff nx]
    simp [ratM,x]
  have next (i : Fin 4) : f (mon X (c.col i.succ)) = x i / ratM x c.anchor := by
    rw [show f _ = _ from evalMon (K := K) nx _ (pc _),p1,ratDiff nx,ratUnit]
  change f (c.N K j) = _
  cases j using Fin.cases with
  | zero => simpa [Cell.N,columnZero] using zero
  | succ i =>
    by_cases hi : i = 0
    · subst i
      change f (mon X (c.col 0) + mon X (c.col (Fin.succ (0:Fin 4)))) = _
      rw [map_add,zero,next,← add_div]
      simp [x,orig]
    have ne : i.succ ≠ 1 := fun h => hi (Fin.succ_injective _ h)
    rw [Cell.N,ite_eq_right ne,next]
    simp [x,orig,hi]

theorem anchorCases (j : Fin 17) :
    (cells j).anchor = 0 ∨ ∃ i, (cells j).anchor = unitV i := by
  revert j
  decide +kernel

def Rng [Algebra K F] (t : Laurent α q →+* F) (v : Pivot) :=
  (pairMap t 59 (tuple α q) v).range

/-- The same coordinate map accounts for every row, column and inverse,
including pivots in the interior of a face. -/
theorem atlas [Algebra K F] (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (t : Laurent α q →+* F) (inj : Function.Injective t)
    (co : ∀ a, algebraMap K F a = t (scalar α q a))
    (i : Fin 59) (j : Fin 5) :
    let v : Pivot := (i,j)
    let e := pairMap t 59 (tuple α q) v
    let c := cells (atRow i)
    let D := fun l => e.rangeRestrict (colVar K 59 (dimQ q+1) l)
    let R := fun l => e.rangeRestrict (rowVar K 59 (dimQ q+1) l)
    ∃ f : Four K →ₐ[K] e.range, OpenImage f ∧
      R i = 1 ∧ D j = 1 ∧ IsUnit (f (mon X (powers c i))) ∧ IsUnit (f (c.N K j)) ∧
      (∀ l : Fin 59, R l * f (mon X (powers c i)) = f (mon X (powers c l))) ∧
      (∀ l : Fin 5, D l * f (c.N K j) = f (c.N K l)) := by
  intro v e c D R
  let x := fun l => t (orig α q l)
  have xi : Function.Injective (aeval (R := K) x) := translated hc hd t inj co
  have nx := nonzeroX xi
  let ι := e.range.val
  have faithful : Function.Injective ι := fun _ _ h => Subtype.ext h
  have ec (l : Fin 5) : ι (D l) = t (column α q l) / t (column α q j) := by
    have h : l.val < dimQ q + 1 := by rw [hd];exact l.isLt
    change e (colVar K 59 (dimQ q+1) l) = _
    simp [e,v,pairMap,colVar,h]
  have er (l : Fin 59) : ι (R l) = ratM x (row l) / ratM x (row i) := by
    change e (rowVar K 59 (dimQ q+1) l) = _
    simp [e,v,pairMap,rowVar,tupleVal,x]
  let f : Four K →ₐ[K] e.range := aeval fun l => R (neighbor i l)
  have fe : ι.comp f = aeval (R := K) (fun l => ratM x (c.b l)) := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [AlgHom.comp_apply,aeval_X,aeval_X,er,
      ← tables.2.2.1 i l,ratDiff nx]
  have fi : Function.Injective f := by
    intro a b h
    apply changed xi i
    rw [← fe,AlgHom.comp_apply,AlgHom.comp_apply,h]
  let p := fun l => mon (X (R := K)) (powers c l)
  have fp (l) : ι (f (p l)) = ratM x (row l) / ratM x (row c.vertex) := by
    rw [← AlgHom.comp_apply,fe]
    obtain ⟨posP,eq⟩ := tables.2.2.2 (atRow i) l
    rw [show _ = _ from evalMon (K := K) nx c.b posP,eq,ratDiff nx]
  have fc (l : Fin 5) : ι (f (c.N K l)) = t (column α q l) / ratM x c.anchor := by
    rw [← AlgHom.comp_apply,fe]
    exact normalizedColumns t c (tables.2.1 _) nx l
  have cj := ((columnUnit hc hd j j.isLt).map t).ne_zero
  have ri := ratNZ nx (row i)
  have rlaw (l : Fin 59) : R l * f (p i) = f (p l) := by
    apply faithful
    rw [map_mul,er,fp,fp,div_mul_div_cancel₀ ri]
  have claw (l : Fin 5) : D l * f (c.N K j) = f (c.N K l) := by
    apply faithful
    rw [map_mul,ec,fc,fc,div_mul_div_cancel₀ cj]
  have unitR : IsUnit (f (p i)) := by
    apply IsUnit.of_mul_eq_one (R c.vertex)
    rw [mul_comm,rlaw]
    apply faithful
    rw [fp,div_self (ratNZ nx _),map_one]
  have anchor : ∃ b, ι b = ratM x c.anchor / t (column α q j) := by
    rcases anchorCases (atRow i) with h|⟨l,h⟩
    · refine ⟨D (0:Fin 5).val,?_⟩
      rw [ec,h]
      simp [columnZero,ratM]
    rw [h,ratUnit]
    by_cases hl : l = 0
    · subst l;refine ⟨D (1:Fin 5).val - D (0:Fin 5).val,?_⟩
      rw [map_sub,ec,ec,← sub_div]
      simp [x,orig,columnZero]
    refine ⟨D l.succ,?_⟩
    rw [ec]; simp [x,orig,hl]
  obtain ⟨b,hb⟩ := anchor
  have unitC : IsUnit (f (c.N K j)) := by
    apply IsUnit.of_mul_eq_one b
    apply faithful
    rw [map_mul,fc,hb,div_mul_div_cancel₀ (ratNZ nx _),div_self cj,map_one]
  refine ⟨f,?_,faithful (by rw [er,div_self ri,map_one]),
    faithful (by rw [ec,div_self cj,map_one]),unitR,unitC,rlaw,claw⟩
  have onto : Function.Surjective e.rangeRestrict := by rintro ⟨_,a,rfl⟩;exact ⟨a,rfl⟩
  apply byGenerators e.rangeRestrict onto fi
  rintro (l|l)
  · exact ⟨p l,p i,unitR,by simpa [R,rowVar] using rlaw l⟩
  let h : Fin 5 := ⟨l.val,by have := l.isLt;omega⟩
  exact ⟨c.N K h,c.N K j,unitC,by simpa [D,colVar,h,Nat.lt_succ_iff.mp l.isLt] using claw h⟩

/-- The two adjacent affine rings genuinely differ. At vertex 44 the
row-25 ratio is the second polynomial variable y/u². Its inverse is
required at 25. The column stays fixed. -/
theorem different [Algebra K F] (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (t : Laurent α q →+* F) (inj : Function.Injective t)
    (co : ∀ a, algebraMap K F a = t (scalar α q a)) :
    let z := t (tuple α q 25) / t (tuple α q 44)
    z ∈ Rng t (44,0) ∧ z⁻¹ ∈ Rng t (25,0) ∧ z⁻¹ ∉ Rng t (44,0) ∧
    Rng t (44,0) ≠ Rng t (25,0) ∧
    ∀ U : Subalgebra K F, Rng t (44,0) ≤ U → (Rng t (25,0) ≤ U ↔ z⁻¹ ∈ U) := by
  intro z
  let i : Fin 59 := 44
  let l : Fin 59 := 25
  let j : Fin 5 := 0
  let c := cells (atRow i)
  let e := pairMap t 59 (tuple α q) (44,0)
  let D := fun m => e.rangeRestrict (colVar K 59 (dimQ q+1) m)
  let R := fun m => e.rangeRestrict (rowVar K 59 (dimQ q+1) m)
  have n (a : Fin 59) : t (tuple α q a) ≠ 0 := by
    rw [tupleVal]
    exact ratNZ (nonzeroX (translated hc hd t inj co)) _
  have nz : t (column α q 0) ≠ 0 := by simp [columnZero]
  have link := changeRange (n := 59) (u := (44,0)) (v := (25,0))
    (H := tuple α q) (by decide) (Nat.succ_pos _) (by decide) (Nat.succ_pos _) (n i) nz (n l) nz
  have transition : z ∈ Rng t (44,0) ∧ z⁻¹ ∈ Rng t (25,0) ∧
      ∀ U : Subalgebra K F, Rng t (44,0) ≤ U → (Rng t (25,0) ≤ U ↔ z⁻¹ ∈ U) := by
    simpa only [Rng,z,div_self nz,mul_one] using link
  have miss : z⁻¹ ∉ Rng t (44,0) := by
    intro mem
    obtain ⟨f,hf,_,_,_,_,er,ec⟩ := atlas hc hd t inj co i j
    have ep : powers c i = 0 := by decide +kernel
    have en : c.col j = 0 := by decide +kernel
    have el : powers c l = unitV 1 := by decide +kernel
    have rone : f (mon X (powers c i)) = 1 := by simp [ep,mon]
    have done : f (c.N K j) = 1 := by
      rw [Cell.N,ite_eq_right (show j ≠ 1 by decide),en]
      simp [mon]
    have rr (a : Fin 59) : R a = f (mon X (powers c a)) := by
      have h := er a
      rw [rone,mul_one] at h
      exact h
    have cc (a : Fin 5) : D a = f (c.N K a) := by
      have h := ec a
      rw [done,mul_one] at h
      exact h
    have onto : Function.Surjective f := by
      rintro ⟨_,p,rfl⟩
      change ∃ w, f w = e.rangeRestrict p
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨C a,by simp; rfl⟩
      | add p q h k =>
        obtain ⟨a,ha⟩ := h
        obtain ⟨b,hb⟩ := k
        exact ⟨a+b,by rw [map_add,map_add,ha,hb]⟩
      | mul_X p a h =>
        obtain ⟨b,hb⟩ := h
        rcases a with a|a
        · refine ⟨b*mon X (powers c a),?_⟩
          rw [map_mul,map_mul,hb,← rr]
          simp [R,rowVar]
        let a' : Fin 5 := ⟨a.val,by have := a.isLt;omega⟩
        refine ⟨b*c.N K a',?_⟩
        rw [map_mul,map_mul,hb,← cc]
        simp [D,colVar,a',Nat.lt_succ_iff.mp a.isLt]
    obtain ⟨p,hp⟩ := onto (⟨z⁻¹,mem⟩ : e.range)
    have rz : e.range.val (R l) = z := by
      change e (rowVar K 59 (dimQ q+1) 25) = _
      simp [e,rowVar,pairMap,z]
    have fx : e.range.val (f (X 1)) = z := by
      rw [rr,el] at rz
      simpa [unitV,mon] using rz
    have eq : X (1:Fin 4) * p = (1 : Four K) := by
      apply hf.1
      apply Subtype.ext
      change e.range.val (f _) = e.range.val (f _)
      rw [map_mul,map_one,map_mul,fx,hp,map_one]
      exact mul_inv_cancel₀ (div_ne_zero (n l) (n i))
    exact (X_prime (R := K) (i := (1:Fin 4))).not_isUnit (IsUnit.of_mul_eq_one _ eq)
  exact ⟨transition.1,transition.2.1,miss,fun h => miss (h.symm ▸ transition.2.1),transition.2.2⟩

end Build

/-- Semantic equality permits different codes, orderings, cancellations and padding. -/
def Shape (α : K) (q : Request) : Prop :=
  dimQ q = 4 ∧ readP α (graphP q) = (X 0 - 1)^2 + X 1 + X 2 + X 3

theorem sampleShape (α : K) (c : FieldCode) : Shape α (Checks.cornerQ c) := by
  refine ⟨rfl,?_⟩
  change readP α (sampleWord ++ atom 3) = _
  rw [read_append,read_atom]
  simp [sampleWord,R31Atlas59.readP,word_eval,Coeff.eval]
  rw [map_ofNat]
  ring

def normalQ (q : Request) : Request := (q.1,[],4,(sampleWord,atom 1),0)

theorem normalShape (α : K) (q : Request) : Shape α (normalQ q) := by
  refine ⟨rfl,?_⟩
  change readP α (sampleWord ++ atom 3) = _
  rw [read_append,read_atom]
  simp [sampleWord,R31Atlas59.readP,word_eval,Coeff.eval]
  rw [map_ofNat]
  ring

theorem normalHom (α : K) (q : Request) (v : Pivot) :
    let s := normalQ q
    let u := fun i => (X (slot s (v.1,i)) : RingP K)
    readP α (graphHom s v) = (u 1-u 0)^2 + u 0 * (u 2+u 3+u 4) := by
  intro s u
  change readP α ((sampleWord ++ atom 3).map fun t =>
    ((List.replicate (2 - t.1.length) 0 ++ t.1.map (fun i => i+1)).map
      (fun j => slot s (v.1,j)),t.2)) = _
  simp [sampleWord,atom,R31Atlas59.readP,word_eval,Coeff.eval,u]
  rw [map_ofNat]
  ring

theorem compareSupport [Algebra K A] (hc : Isolates (fieldQ q) (σ α))
    (shape : Shape α q) (v : Pivot) (D : ℕ → A) (s : Request)
    (code : fieldQ s = fieldQ q) (ss : Shape α s)
    (hom : readP α (graphHom s v) =
      (X (slot s (v.1,1)) - X (slot s (v.1,0)))^2 +
        X (slot s (v.1,0)) * (X (slot s (v.1,2)) + X (slot s (v.1,3)) + X (slot s (v.1,4))))
    (P : Ideal A) [hp : P.IsPrime] :
    R31Histories70.support α q v D P ↔ Cell.equation (fun i => D i.val) ∈ P := by
  have iso : Isolates (fieldQ s) (σ α) := by rw [code];exact hc
  have eq : readP α (graphP q) = readP α (graphP s) := shape.2.trans ss.2.symm
  have dim : dimQ q = dimQ s := shape.1.trans ss.1.symm
  have idx : slot q = slot s := by funext u; rw [slot,slot,dim]
  have he : actualHom α q v = actualHom α s v := by
    unfold actualHom homAt liftIndex
    rw [eq,idx]
  have de : readP α (divisorP q v) = readP α (divisorP s v) := by
    rw [divisorP,divisorP,read_prod hc,read_prod iso,y0,y0,tailY,tailY,idx,dim]
  let π : RingP K →+* A := eval₂Hom (algebraMap K A) (fun i => D (i % (dimQ q+1)))
  have law : R31Histories70.support α q v D P ↔ π (readP α (boundary s v)) ∈ P := by
    change π (readP α (divisorP q v)) ∈ P ∨ π (actualHom α q v) ∈ P ↔ _
    rw [he,de]
    exact (true_support iso v (P.comap π) inferInstance).symm
  have val (i : ℕ) (hi : i < 5) : π (X (slot s (v.1,i))) = D i := by
    simp [π,shape.1,slot,ss.1,Nat.mod_eq_of_lt hi]
  rw [law,boundary,read_mul iso,map_mul,rowProduct iso,hom,ss.1]
  change (List.map (fun j => π (X (slot s (v.1,j)))) (List.range 5)).prod *
    π ((X (slot s (v.1,1)) - X (slot s (v.1,0)))^2 +
      X (slot s (v.1,0)) * (X (slot s (v.1,2)) + X (slot s (v.1,3)) + X (slot s (v.1,4)))) ∈ P ↔ _
  rw [show List.range 5 = [0,1,2,3,4] by decide]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_add,map_mul,map_pow,map_sub,val 0 (by decide),val 1 (by decide),val 2 (by decide),
    val 3 (by decide),val 4 (by decide),mul_assoc]
  change _ ∈ P ↔ (D 0*D 1*D 2*D 3*D 4)*((D 1-D 0)^2+D 0*(D 2+D 3+D 4)) ∈ P
  simp only [mul_assoc]

theorem supportEquation [Algebra K A] (hc : Isolates (fieldQ q) (σ α))
    (shape : Shape α q) (v : Pivot) (D : ℕ → A) (P : Ideal A) [hp : P.IsPrime] :
    R31Histories70.support α q v D P ↔ Cell.equation (fun i => D i.val) ∈ P := by
  exact compareSupport hc shape v D (normalQ q) rfl (normalShape α q) (normalHom α q v) P

theorem rescale [Algebra K A] (c : Cell) (f : Four K →ₐ[K] A)
    (D : Fin 5 → A) (u : A) (hu : IsUnit u) (h : ∀ i, D i * u = f (c.N K i))
    (P : Ideal A) :
    Cell.equation D ∈ P ↔ f (Cell.equation (c.N K)) ∈ P := by
  have e : f (Cell.equation (c.N K)) = Cell.equation D * u ^ 7 := by
    simp only [Cell.equation,map_mul,map_pow,map_sub,map_add,← h]
    ring
  rw [e]
  constructor
  · exact P.mul_mem_right _
  intro m
  obtain ⟨a,e'⟩ := (hu.pow 7).exists_right_inv
  simpa only [mul_assoc,e',mul_one] using P.mul_mem_right a m

theorem allPivots (hc : Isolates (fieldQ q) (σ α)) (shape : Shape α q)
    (t : Laurent α q →+* F) (inj : Function.Injective t)
    (v : Pivot) (hi : v.1 < 59) (hj : v.2 < dimQ q + 1) :
    ChartTest t 59 (tuple α q) v := by
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  let i : Fin 59 := ⟨v.1,hi⟩
  let j : Fin 5 := ⟨v.2,by rw [shape.1] at hj;exact hj⟩
  let e := pairMap t 59 (tuple α q) v
  let D := fun l => e.rangeRestrict (colVar K 59 (dimQ q+1) l)
  let c := cells (atRow i)
  obtain ⟨f,hf,_,_,_,unit,_,eq⟩ := atlas hc shape.1 t inj (fun _ => rfl) i j
  change Crosses K (dimQ q) (R31Histories70.support α q v D)
  have cr : Crosses K 4 (R31Histories70.support α q v D) := by
    apply cellCrosses c (tables.2.1 _) f hf
    intro P hp
    exact (supportEquation hc shape v D P).trans
      (rescale c f (fun l => D l.val) _ unit eq P)
  exact (congrArg (fun d => Crosses K d (R31Histories70.support α q v D)) shape.1).mpr cr

theorem resolve (hc : Isolates (fieldQ q) (σ α)) (shape : Shape α q) :
    Resolved α q := by
  refine ⟨59,tuple α q,covered hc shape.1,?_⟩
  intro dom v hi hj _
  exact allPivots hc shape _ (IsFractionRing.injective _ _) v hi hj

theorem model (hc : Isolates (fieldQ q) (σ α)) (shape : Shape α q)
    (fit : Fits (dimQ q) (graphP q)) : Resolved α q ∧ Modification α q :=
  ⟨resolve hc shape,construct hc fit (resolve hc shape)⟩

/-- This example meets the algebraic guards. It does not assert a stuck execution. -/
def Trial : Prop :=
  ∃ q : Request, dimQ q = 4 ∧ R31Centres67.Actual (0:ℚ) q ∧
    R31Faces66.Singular (readP (0:ℚ) (graphP q)) ∧ ¬ R31Centres67.Arrangement (0:ℚ) q ∧
    IsDomain (Laurent (0:ℚ) q) ∧ Resolved (0:ℚ) q ∧ Modification (0:ℚ) q ∧
    ∀ (F : Type) [Field F] (t : Laurent (0:ℚ) q →+* F), Function.Injective t →
      ¬ ChartTest t 1 (fun _ => 1) (0,4) ∧
      ∀ v : Pivot, v.1 < 59 → v.2 < dimQ q + 1 → ChartTest t 59 (tuple (0:ℚ) q) v

theorem trial : Trial := by
  obtain ⟨c,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q := Checks.cornerQ c
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero]; exact hc
  have shape : Shape (0:ℚ) q := sampleShape _ c
  have good : R31Query57.Good 2 sampleWord := by simp [R31Query57.Good,sampleWord]
  have ac : R31Centres67.Actual (0:ℚ) q :=
    ⟨by change 3 ≤ 4; decide,by change 1 ≤ 2; decide,R31Resolve60.true_degree _ _,
      by rw [graphP,shiftP,read_append,read_atom],R31Atlas59.transverse _ _ good,good⟩
  have fit : Fits (dimQ q) (graphP q) := R31Atlas59.graph_fits (r := 2) rfl good
  have ns : ¬ R31Centres67.Arrangement (0:ℚ) q := by
    rintro ⟨L,hL,h⟩
    exact Control.noLines ⟨L,Control.word.symm.trans hL,fun p hp => (h p hp).1⟩
  obtain ⟨res,modif⟩ := model iso shape fit
  have face : R31Faces66.Singular (readP (0:ℚ) (graphP q)) := by
    rw [shape.2];exact Control.face
  refine ⟨q,rfl,ac,face,ns,domain iso,res,modif,?_⟩
  intro F field t inj
  refine ⟨?_,allPivots iso shape t inj⟩
  let : Algebra ℚ F := (t.comp (scalar (0:ℚ) q)).toAlgebra
  obtain ⟨g,ge⟩ := chartCoordinates iso t inj (fun _ => rfl) (0,4) (show 4 < 5 by decide)
  exact Checks.cornerFailure c hc g _ ge

def Matches {f : Solver} {a : State} (req : Required f a) : Prop :=
  @Shape (observed req).K (observed req).fld (observed req).α (ask a)

def Elsewhere {f : Solver} {a : State} (req : Required f a) : Prop :=
  ¬ Matches req → AtResolution req

def Selected {f : Solver} {a : State} (req : Required f a) : Prop :=
  Matches req → AtResolution req

theorem atSelected {f : Solver} {a : State} (req : Required f a) : Selected req := by
  let o := observed req
  let := o.fld
  let := o.nf
  exact fun h => resolve o.input.isolated h

theorem resolvedHistories : OnRoots @Selected ∧ OnChildren @Selected := by
  constructor
  · intro f hr hp d k live phase away stuck req bad sq high ns
    exact atSelected req
  intro f hr hp t path j job i mem b op away stuck req bad sq high ns
  exact atSelected req

theorem completeAt {f : Solver} {a : State} (req : Required f a)
    (h : Elsewhere req) : AtResolution req := by
  by_cases m : Matches req
  · exact atSelected req m
  exact h m

theorem reduceRoots (h : OnRoots @Elsewhere) : OnRoots @AtResolution := by
  intro f hr hp d k live phase away stuck req bad sq high ns
  exact completeAt req (h f hr hp d k live phase away stuck req bad sq high ns)

theorem reduceChildren (h : OnChildren @Elsewhere) : OnChildren @AtResolution := by
  intro f hr hp t path j job i mem b op away stuck req bad sq high ns
  exact completeAt req (h f hr hp t path j job i mem b op away stuck req bad sq high ns)

theorem reduction (r : OnRoots @Elsewhere) (c : OnChildren @Elsewhere) :
    Freeze.Target := ⟨reduceRoots r,reduceChildren c⟩

end R31Resolve71
end
