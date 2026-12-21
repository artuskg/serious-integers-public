import R31ArrangementTypes68
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Arrangement68
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion)
open R31Centres67
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ} {q : R31Query57.Request}
  {H G : Rows K q} {v : Pivot} {f : Solver} {a : State}

open R31Centres67 (entry)

section Entries
theorem tensorLength : (tensorRows q H G).length = H.length * G.length := by
  induction H with
  | nil => simp [tensorRows]
  | cons a H ih =>
    simp only [tensorRows,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.succ_mul] at *
    omega

theorem atTensor {a b : ℕ} (ha : a < H.length) (hb : b < G.length) :
    atRow q (tensorRows q H G) (a * G.length + b) = atRow q H a * atRow q G b := by
  induction H generalizing a with
  | nil => simp at ha
  | cons z H ih =>
    cases a with
    | zero =>
      have h : b < (G.map (z * ·)).length := by simpa using hb
      simp [atRow,tensorRows,List.getElem?_append_left h,List.getElem?_eq_getElem hb,inc]
    | succ a =>
      rw [Nat.succ_mul,add_right_comm]
      have h : (G.map (z * ·)).length ≤ a * G.length + b + G.length := by simp
      simp only [atRow,tensorRows,List.flatMap_cons,List.getElem?_append_right h,
        List.length_map,Nat.add_sub_cancel,List.getElem?_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ ha)

theorem atSlot {a j : ℕ} (ha : a < H.length) (hj : j < dimQ q + 1) :
    R31Centres67.entry q H (slot q (a,j)) = atRow q H a * coordP K j := by
  induction H generalizing a with
  | nil => simp at ha
  | cons z H ih =>
    let block := inc z :: (List.range (dimQ q)).map (fun i => inc z * X i)
    have len : block.length = dimQ q + 1 := by simp [block]
    change ((block ++ R31Centres67.segre q H)[a*(dimQ q+1)+j]?).getD 0 = _
    cases a with
    | zero =>
      have lt : j < block.length := by rwa [len]
      rw [Nat.zero_mul,zero_add,List.getElem?_append_left lt]
      cases j with
      | zero => simp [block,atRow,coordP]
      | succ j =>
        have jlt := Nat.lt_of_succ_lt_succ hj
        simp [block,atRow,coordP,List.getElem?_range jlt]
    | succ a =>
      rw [Nat.succ_mul,add_right_comm,List.getElem?_append_right (by rw [len]; omega),len,
        Nat.add_sub_cancel]
      exact ih (Nat.lt_of_succ_lt_succ ha)

theorem indexBound {a m w j : ℕ} (ha : a < m) (hj : j < w) : a*w+j < m*w := by
  have le := Nat.mul_le_mul_right w ha
  rw [Nat.succ_mul] at le
  omega

theorem decompose {i m w : ℕ} (hi : i < m*w) :
    ∃ a < m, ∃ j < w, i = a*w+j := by
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  exact ⟨i/w,(Nat.div_lt_iff_lt_mul hw).mpr hi, i%w,Nat.mod_lt i hw,
    by rw [Nat.mul_comm,Nat.div_add_mod]⟩

theorem quotient {a j w : ℕ} (hj : j < w) :
    (a*w+j)/w = a ∧ (a*w+j)%w = j := by
  have hw : 0 < w := by omega
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hw,Nat.div_eq_of_lt hj,zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl⟩

theorem crossEntry {a k j : ℕ} (ha : a < H.length) (hk : k < G.length)
    (hj : j < dimQ q + 1) :
    R31Centres67.entry q (tensorRows q H G) (crossSlot q G.length a k j) =
      R31Centres67.entry q H (slot q (a,j)) * atRow q G k := by
  have h : a*G.length+k < (tensorRows q H G).length := by
    rw [tensorLength]; exact indexBound ha hk
  rw [show crossSlot q G.length a k j = slot q (a*G.length+k,j) from rfl,
    atSlot h hj,atSlot ha hj,atTensor ha hk,mul_right_comm]

theorem inverseLaw : InverseLaw := by
  intro E M _ _ b u W v hv hj τ ρ pt y
  have eq (j : ℕ) (lt : j < dimQ u + 1) :
      ρ (X (slot u (v.1,j))) * τ (coordP E v.2) = τ (coordP E j) := by
    have a := pt.2.2.2 (slot u (v.1,j)) (indexBound hv lt)
    have nz := pt.2.1
    rw [show v = (v.1,v.2) from rfl,atSlot hv hj,map_mul] at nz
    rw [atSlot hv hj,atSlot hv lt,map_mul,map_mul,mul_left_comm] at a
    exact mul_left_cancel₀ (left_ne_zero_of_mul nz) a
  have one : y * τ (coordP E v.2) = 1 := by
    simpa only [coordP,map_one] using eq 0 (Nat.succ_pos _)
  refine ⟨one,?_⟩
  intro j lt
  apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one one)
  rw [eq _ (Nat.succ_lt_succ lt),mul_right_comm,one,one_mul,coordP]

end Entries

section Graph
variable {I J : Ideal (RingP K)} {φ : RingP K →+* RingP K} {D : RingP K}
  {N : ℕ → RingP K}

/-- Clear every polynomial in the new variables with a power of the same D.
    Both identities use exactly the same old polynomial and exponent. -/
theorem clearing (φ : RingP K →+* RingP K) (D : RingP K) (N : ℕ → RingP K)
    (I : Ideal (RingP K)) (hC : ∀ c, φ (C c) = C c) (p : RingP K) :
    ∃ (n : ℕ) (b : RingP K),
      φ D ^ n * p - φ b ∈ relations φ D N I ∧
      ∀ (E : Type) [Field E] (ρ r : RingP K →+* E),
        (∀ c, r (C c) = ρ (C c)) → (∀ i, ρ D * r (X i) = ρ (N i)) →
          ρ D ^ n * r p = ρ b := by
  let A := relations φ D N I
  let π := Ideal.Quotient.mk A
  have mem (u v : RingP K) : u - v ∈ A ↔ π u = π v := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,?_,?_⟩
    · simp [hC]
    intro E _ ρ r co _
    simp [co]
  | add p q hp hq =>
    obtain ⟨n,b,a,h⟩ := hp
    obtain ⟨m,c,d,g⟩ := hq
    refine ⟨n+m,D^m*b+D^n*c,?_,?_⟩
    · have ha := (mem _ _).mp a
      have hd := (mem _ _).mp d
      apply (mem _ _).mpr
      simp only [map_add,map_pow,map_mul] at ha hd ⊢
      rw [← ha,← hd]; ring
    intro E _ ρ r co rel
    simp only [map_add,map_mul,map_pow]
    rw [← h E ρ r co rel,← g E ρ r co rel]; ring
  | mul_X p i hp =>
    obtain ⟨n,b,a,h⟩ := hp
    refine ⟨n+1,b*N i,?_,?_⟩
    · have ha := (mem _ _).mp a
      have hi : φ D * X i - φ (N i) ∈ A :=
        (show Ideal.span (Set.range (fun i => φ D * X i - φ (N i))) ≤ A from le_sup_right)
          (Ideal.subset_span ⟨i,rfl⟩)
      have hx := (mem _ _).mp hi
      apply (mem _ _).mpr
      simp only [map_mul,map_pow] at ha hx ⊢
      rw [← ha,← hx]; ring
    intro E _ ρ r co rel
    rw [map_mul,map_mul,← h E ρ r co rel,← rel i]; ring

/-- The contraction of the graph over D ≠ 0 is the whole new ideal. -/
theorem graphIdeal {w : Pivot} (old : ImageIdeal α q H v I)
    (new : ImageIdeal α q G w J) (co : ∀ c, φ (C c) = C c)
    (down : ∀ (E : Type) [Field E] (τ r : RingP K →+* E), Ratio α q G w τ r →
      Ratio α q H v τ (r.comp φ) ∧ r (φ D) ≠ 0 ∧
      ∀ i, r (φ D) * r (X i) = r (φ (N i)))
    (up : ∀ (E : Type) [Field E] (τ ρ : RingP K →+* E), Ratio α q H v τ ρ →
      ρ D ≠ 0 → ∃ r, Ratio α q G w τ r ∧ ∀ i, ρ D * r (X i) = ρ (N i)) :
    Saturated φ D N I J := by
  intro p
  constructor
  · intro hp
    obtain ⟨n,b,rel,ev⟩ := clearing φ D N I co p
    have hb : D*b ∈ I := by
      apply (old _).mpr
      intro E _ τ ρ pt
      rw [map_mul]
      by_cases hz : ρ D = 0
      · rw [hz,zero_mul]
      obtain ⟨r,hr,eq⟩ := up E τ ρ pt hz
      rw [← ev E ρ r (fun c => (hr.2.2.1 c).trans (pt.2.2.1 c).symm) eq,
        (new _).mp hp E τ r hr,mul_zero,mul_zero]
    have incI : I.map φ ≤ relations φ D N I := le_sup_left
    have sub := (relations φ D N I).mul_mem_left (φ D) rel
    have add := (relations φ D N I).add_mem sub (incI (Ideal.mem_map_of_mem φ hb))
    rw [map_mul,mul_sub,sub_add_cancel,← mul_assoc,← pow_succ'] at add
    exact ⟨n+1,add⟩
  rintro ⟨n,h⟩
  apply (new p).mpr
  intro E _ τ r pt
  obtain ⟨hr,hz,eq⟩ := down E τ r pt
  have sub : relations φ D N I ≤ RingHom.ker r := by
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      exact RingHom.mem_ker.mpr ((old x).mp hx E τ _ hr)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub,map_mul,eq,sub_self]
  have z := RingHom.mem_ker.mp (sub h)
  rw [map_mul,map_pow] at z
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ hz)
end Graph

section Chart
variable {k : ℕ} {τ ρ r : RingP K →+* F}

theorem sliceC (m w k : ℕ) (c : K) : sliceHom K q m w k (C c) = C c := by
  simp [sliceHom]

theorem sliceX {a j : ℕ} (ha : a < H.length) (hj : j < dimQ q+1) (w k : ℕ) :
    sliceHom K q (sizeQ q H) w k (X (slot q (a,j))) = X (crossSlot q w a k j) := by
  simp [sliceHom,slot,sizeQ,ite_eq_left (indexBound ha hj),
    (quotient (a := a) hj).1,(quotient (a := a) hj).2]

theorem lowerRatio (hv : v.1 < H.length) (hj : v.2 < dimQ q+1) (hk : k < G.length)
    (pt : Ratio α q (tensorRows q H G) (joined G.length v k) τ r) :
    Ratio α q H v τ (r.comp (sliceHom K q (sizeQ q H) G.length k)) ∧
      τ (atRow q G k) ≠ 0 := by
  have h := pt.2.1
  have he : R31Centres67.entry q (tensorRows q H G) (slot q (joined G.length v k)) =
      R31Centres67.entry q H (slot q v) * atRow q G k := crossEntry hv hk hj
  rw [he,map_mul] at h
  refine ⟨⟨pt.1,left_ne_zero_of_mul h,?_,?_⟩,right_ne_zero_of_mul h⟩
  · intro c; rw [RingHom.comp_apply,sliceC,pt.2.2.1]
  intro i hi
  obtain ⟨a,ha,j,lt,rfl⟩ := decompose hi
  change r (sliceHom K q (sizeQ q H) G.length k (X (slot q (a,j)))) * _ = _
  rw [sliceX ha lt]
  have b : a * G.length + k < (tensorRows q H G).length := by
    rw [tensorLength]; exact indexBound ha hk
  have eq := pt.2.2.2 (crossSlot q G.length a k j) (indexBound b lt)
  rw [he,crossEntry ha hk lt,map_mul,map_mul,← mul_assoc] at eq
  exact mul_right_cancel₀ (right_ne_zero_of_mul h) eq

theorem numEq (hv : v.1 < H.length) (hj : v.2 < dimQ q+1) (hk : k < G.length)
    (c : ℕ → RingP K) (read : Reads α q H G v c) (pt : Ratio α q H v τ ρ)
    (i : ℕ) (hi : i < sizeQ q (tensorRows q H G)) :
    ∃ u : F, u ≠ 0 ∧
      τ (R31Centres67.entry q (tensorRows q H G) (slot q (joined G.length v k))) =
        ρ (c k) * u ∧
      τ (R31Centres67.entry q (tensorRows q H G) i) =
        ρ (numer q (sizeQ q (tensorRows q H G)) G.length k c i) * u := by
  obtain ⟨u,hu,scale⟩ := read F τ ρ pt
  refine ⟨τ (R31Centres67.entry q H (slot q v)) * u,mul_ne_zero pt.2.1 hu,?_,?_⟩
  · change τ (R31Centres67.entry q _ (crossSlot q G.length v.1 k v.2)) = _
    rw [crossEntry hv hk hj,map_mul,← scale k hk,mul_left_comm]
  have hi' := hi
  rw [sizeQ,tensorLength] at hi'
  obtain ⟨b,hb,j,hj',rfl⟩ := decompose hi'
  obtain ⟨a,ha,l,hl,rfl⟩ := decompose hb
  change τ (R31Centres67.entry q _ (crossSlot q G.length a l j)) = _
  rw [crossEntry ha hl hj',map_mul,← scale l hl]
  simp only [numer,ite_eq_left hi,(quotient (a := a*G.length+l) hj').1,
    (quotient (a := a*G.length+l) hj').2,(quotient (a := a) hl).1,
    (quotient (a := a) hl).2,map_mul]
  rw [← pt.2.2.2 (slot q (a,j)) (indexBound ha hj')]
  ring

theorem transform (α : K) (q : R31Query57.Request) (H G : Rows K q) :
    Transform α q H G := by
  intro v hv hj c read k hk φ N I J old new
  apply graphIdeal old new (sliceC _ _ _)
  · intro E _ τ r pt
    obtain ⟨base,nz⟩ := lowerRatio hv hj hk pt
    obtain ⟨u,_,val⟩ := read E τ _ base
    have ne : r (φ (c k)) ≠ 0 :=
      left_ne_zero_of_mul (show (r.comp φ) (c k) * u ≠ 0 by rw [val k hk]; exact nz)
    refine ⟨base,ne,?_⟩
    intro i
    by_cases hi : i < sizeQ q (tensorRows q H G)
    · obtain ⟨a,ha,p,e⟩ := numEq hv hj hk c read base i hi
      have eq := pt.2.2.2 i hi
      rw [p,e,mul_left_comm,← mul_assoc] at eq
      exact mul_right_cancel₀ ha eq
    have lower : sizeQ q H ≤ sizeQ q (tensorRows q H G) := by
      rw [sizeQ,sizeQ,tensorLength]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    have back : φ (X i) = X i := by
      simp [φ,sliceHom,not_lt.mpr (lower.trans (le_of_not_gt hi))]
    change _ = r (φ (numer q _ _ _ _ i))
    simp only [numer,ite_eq_right hi,map_mul,back,mul_comm]
    rfl
  intro E _ τ ρ pt nz
  let r : RingP K →+* E := eval₂Hom (ρ.comp C) (fun i => ρ (N i) / ρ (c k))
  have eq (i : ℕ) : ρ (c k) * r (X i) = ρ (N i) := by simp [r,mul_div_cancel₀ _ nz]
  refine ⟨r,⟨pt.1,?_,?_,?_⟩,eq⟩
  · have lt : 0 < sizeQ q (tensorRows q H G) := by
      rw [sizeQ,tensorLength]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos _)
    obtain ⟨u,hu,p,_⟩ := numEq hv hj hk c read pt 0 lt
    rw [p]; exact mul_ne_zero nz hu
  · intro z; simpa [r] using pt.2.2.1 z
  intro i hi
  obtain ⟨u,_,p,e⟩ := numEq hv hj hk c read pt i hi
  rw [p,e,mul_left_comm,← mul_assoc,eq]

theorem kernelLaw : KernelLaw := by
  intro E _ b u W B
  refine ⟨transform b u W B,?_⟩
  intro v
  let I : Ideal (RingP E) :=
    { carrier := {p | ∀ (F : Type) [Field F] (τ ρ : RingP E →+* F),
          Ratio b u W v τ ρ → ρ p = 0}
      zero_mem' := by intro F _ τ ρ _; exact map_zero ρ
      add_mem' := by
        intro x y hx hy F _ τ ρ h
        rw [map_add,hx F τ ρ h,hy F τ ρ h,zero_add]
      smul_mem' := by
        intro a x hx F _ τ ρ h
        rw [smul_eq_mul,map_mul,hx F τ ρ h,mul_zero] }
  have im : ImageIdeal b u W v I := fun _ => Iff.rfl
  exact ⟨I,im,fun _ h => uniqueImage h im⟩

theorem initialCharts (sub : G ⊆ H) : ChartsFor α q H G := by
  classical
  intro v hv hj
  have ex (k : ℕ) : ∃ a : ℕ, k < G.length → a < H.length ∧ atRow q H a = atRow q G k := by
    by_cases lt : k < G.length
    · obtain ⟨a,ha⟩ := List.mem_iff_get.mp (sub (List.getElem_mem lt))
      refine ⟨a.val,fun _ => ⟨a.isLt,?_⟩⟩
      simp only [atRow,List.getElem?_eq_getElem a.isLt,List.getElem?_eq_getElem lt,Option.getD_some]
      exact congrArg inc ha
    exact ⟨0,fun h => False.elim (lt h)⟩
  choose idx spec using ex
  refine ⟨fun k => X (slot q (idx k,v.2)),?_⟩
  intro E _ τ ρ pt
  have nz := pt.2.1
  rw [atSlot hv hj,map_mul] at nz
  refine ⟨τ (atRow q H v.1),left_ne_zero_of_mul nz,?_⟩
  intro j lt
  obtain ⟨a,b⟩ := spec j lt
  have e := pt.2.2.2 (slot q (idx j,v.2)) (indexBound a hj)
  rw [atSlot hv hj,atSlot a hj,b,map_mul,map_mul,← mul_assoc] at e
  exact mul_right_cancel₀ (right_ne_zero_of_mul nz) e

theorem retainCharts {B : Rows K q} (h : ChartsFor α q H B) :
    ChartsFor α q (tensorRows q H G) B := by
  rintro ⟨i,j⟩ hi hj
  change i < (tensorRows q H G).length at hi
  rw [tensorLength] at hi
  obtain ⟨a,ha,k,hk,rfl⟩ := decompose hi
  obtain ⟨c,hc⟩ := h (a,j) ha hj
  refine ⟨fun b => sliceHom K q (sizeQ q H) G.length k (c b),?_⟩
  intro E _ τ r pt
  exact hc E τ _ (lowerRatio (v := (a,j)) ha hj hk pt).1
end Chart

section Flats

theorem sortedFlats {α β : Type} (tag : α → Set β) (t : Finset (Set β))
    (P : α → Prop) (e : ∀ z ∈ t, ∃ p, P p ∧ tag p = z) :
    ∃ S : List α, (∀ p ∈ S, P p) ∧ (∀ z, z ∈ S.map tag ↔ z ∈ t) ∧
      (S.map tag).Nodup ∧ S.Pairwise (fun A B => ¬ tag B ⊆ tag A) := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : t.Nonempty
    · obtain ⟨z,hz,minimal⟩ := t.exists_minimal h
      obtain ⟨p,hp,rfl⟩ := e z hz
      obtain ⟨S,ok,iff',uniq,pair⟩ := ih (t.erase (tag p)) (Finset.erase_ssubset hz)
        (fun x hx => e x (Finset.mem_erase.mp hx).2)
      refine ⟨p::S,?_,?_,?_,?_⟩
      · intro x hx
        exact (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ hp) (ok x)
      · intro x
        rw [List.map_cons,List.mem_cons,iff',Finset.mem_erase]
        by_cases eq : x = tag p
        · subst x; simp [hz]
        simp [eq]
      · rw [List.map_cons,List.nodup_cons,iff']
        exact ⟨Finset.notMem_erase _ _,uniq⟩
      rw [List.pairwise_cons]
      refine ⟨?_,pair⟩
      intro x hx le
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ((iff' _).mp (List.mem_map_of_mem hx))
      exact ne (le.antisymm (minimal mem le))
    have ht := Finset.not_nonempty_iff_eq_empty.mp h
    exact ⟨[],by simp,by simp [ht],by simp,by simp⟩

theorem schedule (n : ℕ) (L : List (RingP K)) : ∃ S, Schedule n L S := by
  classical
  let T := (axes K n ++ L).sublists.toFinset.filter (marked n L)
  have eq (A) : A ∈ T ↔ marked n L A :=
    ⟨fun ha => (Finset.mem_filter.mp ha).2,fun ha =>
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha.2.1,ha⟩⟩
  obtain ⟨S,ok,mem,nd,pair⟩ := sortedFlats (locus n) (T.image (locus n)) (marked n L)
    (fun z hz => by
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨A,(eq A).mp hA,rfl⟩)
  exact ⟨S,ok,fun A h => (mem _).mpr (Finset.mem_image_of_mem _ ((eq A).mpr h)),nd,pair⟩

theorem separation : Separation := by
  intro E V W _ _ _ _ _ π A B sub
  have eq : A.map π ⊓ B.map π = (A ⊓ B).map π := by
    ext w
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
      have m : x-y ∈ LinearMap.ker π := by rw [LinearMap.mem_ker,map_sub,e,sub_self]
      exact ⟨x,⟨hx,by simpa using B.add_mem (sub m).2 hy⟩,rfl⟩
    rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨x,hy,rfl⟩⟩
  refine ⟨eq,?_⟩
  intro ker w hw
  rw [eq,← ker] at hw
  obtain ⟨x,hx,rfl⟩ := hw
  exact LinearMap.mem_ker.mp hx

theorem lifted : Lifted := by
  intro E V _ _ _ a L e t r w u
  have eq : (L.map (fun l => l (e • w))).prod = e^L.length * (L.map (fun l => l w)).prod := by
    simp only [map_smul,smul_eq_mul,List.prod_map_mul,List.map_const',List.prod_replicate]
  refine ⟨?_,?_,?_⟩
  · rw [eq,map_smul,smul_eq_mul]; unfold u; ring
  · intro he hl hit
    simpa only [he,zero_pow (List.length_pos_of_ne_nil hl).ne',zero_mul,add_zero] using hit
  intro ne x hx
  rw [hx,mul_div_cancel_left₀ _ ne]

theorem sumDegree (L : List (RingP K)) (nz : L.prod ≠ 0) :
    L.prod.totalDegree = (L.map (fun p => p.totalDegree)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.prod_cons] at nz
    rw [List.map_cons,List.sum_cons,List.prod_cons,totalDegree_mul_of_isDomain
      (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),ih (right_ne_zero_of_mul nz)]

theorem padding : Padding := by
  intro E _ L D hd ne m
  have h : m ≤ D := (sumDegree L ne).symm.le.trans hd
  refine ⟨h,?_⟩
  intro t x
  have eq : (L.map (fun p => t^p.totalDegree)).prod = t^m := by
    unfold m
    clear h m ne hd
    induction L with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add,ih]
  rw [List.prod_map_mul,eq,← mul_assoc,← pow_add,Nat.sub_add_cancel h,map_list_prod]

theorem keepSmall {p : RingP K} (h : ∀ i ∈ p.vars, i ≤ dimQ q) :
    inc (shrink q p) = p := by
  rw [inc,shrink,rename_rename,p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [monomial_eq,map_mul,rename_C,Finsupp.prod,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [map_pow,rename_X]
  have le := h i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨e,he,hi⟩)
  simp [restrictIndex,min_eq_left le]

def kept (q : R31Query57.Request) (p : RingP K) := inc (shrink q p) = p

theorem keepMul {p r : RingP K} (a : kept q p) (b : kept q r) : kept q (p*r) := by
  unfold kept inc shrink at *
  rw [map_mul,map_mul,a,b]

theorem keepX {i : ℕ} (hi : i ≤ dimQ q) : kept q (X i : RingP K) := by
  simp [kept,inc,shrink,restrictIndex,min_eq_left hi]

theorem keepAxes {p : RingP K} (h : p ∈ axes K (dimQ q-1)) : kept q p := by
  rcases List.mem_cons.mp h with rfl|h
  · simp [kept,inc,shrink]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  exact keepX (by omega)

theorem keepWords {p : RingP K} (m : ℕ) (h : p ∈ wordsOf (axes K (dimQ q-1)) m) :
    kept q p := by
  induction m generalizing p with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    simp [kept,inc,shrink]
  | succ m ih =>
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact keepMul (keepAxes hb) (ih hw)

theorem keepProduct (q : R31Query57.Request) : kept q (productX K (dimQ q)) := by
  unfold kept inc shrink productX
  simp only [map_list_prod,List.map_map,Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact keepX (List.mem_range.mp hi).le

theorem powerPacket (q : R31Query57.Request) (A : List (RingP K)) : PowerRow q (packet q A) :=
  ⟨shrink q (productX K (dimQ q)),List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩,
    1,by rw [pow_one]; exact keepProduct q⟩

theorem packetExact {L A : List (RingP K)} (h : splitList α q L)
    (sub : A ⊆ axes K (dimQ q-1) ++ L) : (packet q A).map inc = raw q A := by
  rw [packet,List.map_map]
  refine Eq.trans ?_ (List.map_id (raw q A))
  apply List.map_congr_left
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact keepProduct q
  obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  apply keepMul _ (keepWords _ hw)
  rcases List.mem_cons.mp hz with rfl|hz
  · exact keepX (by omega)
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  apply keepMul _ (keepWords _ hx)
  rcases List.mem_append.mp (sub hb) with hax|hl
  · exact keepAxes hax
  apply keepSmall
  intro i hi
  have := (h.2 b hl).2 i hi
  omega

theorem packetSub {A L : List (RingP K)} (h : A ⊆ L) : packet q A ⊆ packet q L := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  apply List.mem_map_of_mem
  rcases List.mem_cons.mp ha with rfl|ha
  · exact List.mem_cons_self
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp ha
  apply List.mem_cons_of_mem
  refine List.mem_flatMap.mpr ⟨x,?_,hm⟩
  rcases List.mem_cons.mp hx with rfl|hx
  · exact List.mem_cons_self
  obtain ⟨b,hb,e⟩ := List.mem_flatMap.mp hx
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b,h hb,e⟩)
end Flats

section Homogeneous
def homAdd (q : R31Query57.Request) (v : Pivot) (d : ℕ) : RingP K →+ RingP K where
  toFun := homAt q v d
  map_zero' := by simp [homAt]
  map_add' := hom_add q v d

theorem homMono (q : R31Query57.Request) (v : Pivot) (d : ℕ) (e : ℕ →₀ ℕ) (a : K) :
    homAt q v d (monomial e a) =
      X (slot q (v.1,0)) ^ (d-Finsupp.degree e) * rename (liftIndex q v) (monomial e a) := by
  have he : (monomial e a).coeff = Finsupp.single e a := by
    ext i
    simp [coeff_monomial,Finsupp.single_apply]
  rw [homAt,he,Finsupp.sum_single_index (by simp)]

theorem homMul (q : R31Query57.Request) (v : Pivot) {p r : RingP K} {d l : ℕ}
    (hp : p.totalDegree ≤ d) (hr : r.totalDegree ≤ l) :
    homAt q v (d+l) (p*r) = homAt q v d p * homAt q v l r := by
  change homAdd q v _ (p*r) = homAdd q v d p * homAdd q v l r
  rw [p.as_sum,r.as_sum,Finset.sum_mul,map_sum,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have a : Finsupp.degree i ≤ d := (le_totalDegree hi).trans hp
  have b : Finsupp.degree j ≤ l := (le_totalDegree hj).trans hr
  change homAt q v (d+l) _ = homAt q v d _ * homAt q v l _
  rw [monomial_mul_monomial,homMono,homMono,homMono,map_add,
      show d+l-(Finsupp.degree i+Finsupp.degree j) =
        d-Finsupp.degree i+(l-Finsupp.degree j) by omega,
      pow_add,← monomial_mul_monomial,map_mul,mul_mul_mul_comm]

theorem homProduct (q : R31Query57.Request) (v : Pivot) (L : List (RingP K)) :
    homAt q v L.prod.totalDegree L.prod =
      (L.map (fun p => homAt q v p.totalDegree p)).prod := by
  induction L with
  | nil =>
    rw [List.prod_nil,List.map_nil,List.prod_nil,totalDegree_one]
    have e := homMono q v 0 0 (1:K)
    simpa using e
  | cons p L ih =>
    rw [List.prod_cons,List.map_cons,List.prod_cons,← ih]
    by_cases a : p = 0
    · simp [a,homAt]
    by_cases b : L.prod = 0
    · simp [b,homAt]
    rw [totalDegree_mul_of_isDomain a b,homMul q v le_rfl le_rfl]

theorem homPad (q : R31Query57.Request) (v : Pivot) (p : RingP K) (d : ℕ)
    (h : p.totalDegree ≤ d) :
    homAt q v d p = X (slot q (v.1,0))^(d-p.totalDegree) * homAt q v p.totalDegree p := by
  rw [homAt,homAt,sum_def,sum_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have le : Finsupp.degree e ≤ p.totalDegree := le_totalDegree he
  rw [← mul_assoc,← pow_add,show d-p.totalDegree+(p.totalDegree-Finsupp.degree e) =
    d-Finsupp.degree e by omega]

theorem degreeAppend (a b : Poly) : degreeP a ≤ degreeP (a ++ b) := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons x a ih => exact max_le_max le_rfl ih

theorem factorLaw : FactorLaw := by
  intro E _ _ b ι u hi L split v D h
  have f := (actual hi).2.2.2.1
  have bound : L.prod.totalDegree ≤ D := by
    rw [← split.1]
    exact (true_degree b _).trans (degreeAppend _ (shiftP u))
  rw [graphHom,padded,f,split.1,hom_add,homPad u v L.prod _ bound,homProduct]
  have x := homMono u v D (Finsupp.single (dimQ u-1) 1) (1:E)
  rw [Finsupp.degree_single] at x
  change homAt u v D (X (dimQ u-1)) = h^(D-1) * rename (liftIndex u v) (X (dimQ u-1)) at x
  rw [rename_X] at x
  rw [x]
end Homogeneous

section Concrete

/-- A proper meeting with *any* remaining member already occurs in the prefix
    before A. The same applies to a second flat, including incomparable pairs. -/
theorem earlier {n : ℕ} {L A B : List (RingP K)} {P T : List (List (RingP K))}
    (s : Schedule n L (P ++ A::T)) (b : B ⊆ axes K n ++ L)
    (meet : (locus n A ∩ locus n B).Nonempty) (proper : ¬ locus n A ⊆ locus n B) :
    locus n A ∩ locus n B ∈ P.map (locus n) := by
  classical
  obtain ⟨nz,sa,_,p,hp,nc,r,hr,ne⟩ := s.1 A (by simp)
  let U := axes K n ++ L
  let D := U.filter (fun x => decide (x ∈ A ∨ x ∈ B))
  have md (x) : x ∈ D ↔ x ∈ A ∨ x ∈ B := by
    simp only [D,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨h.elim (fun e => (List.mem_sublists.mp sa).subset e)
      (fun e => b e),h⟩⟩
  have eq : locus n D = locus n A ∩ locus n B := by
    ext z
    simp only [locus,Set.mem_ofPred_eq,Set.mem_inter_iff,md]
    exact ⟨fun ⟨h,f⟩ => ⟨⟨h,fun p a => f p (.inl a)⟩,h,fun p b => f p (.inr b)⟩,
      fun ⟨⟨h,f⟩,_,g⟩ => ⟨h,fun p e => e.elim (f p) (g p)⟩⟩
  have m : marked n L D :=
    ⟨nz,List.mem_sublists.mpr List.filter_sublist,eq.symm ▸ meet,p,
      (md _).mpr (.inl hp),nc,r,(md _).mpr (.inl hr),ne⟩
  have h := s.2.1 _ m
  rw [eq,List.map_append,List.map_cons] at h
  rcases List.mem_append.mp h with done|later
  · exact done
  rcases List.mem_cons.mp later with same|after
  · exact False.elim (proper (fun _ hx => (show _ ∈ locus n A ∩ locus n B from
      same.symm ▸ hx).2))
  obtain ⟨C,hc,e⟩ := List.mem_map.mp after
  have hpair := (List.pairwise_cons.mp (List.pairwise_append.mp s.2.2.2).2.1).1 C hc
  rw [e] at hpair
  exact False.elim (hpair Set.inter_subset_left)

/-- A pivot chart is affine in the kernel of its pivot functional.
    Its other linear forms become affine functions with unchanged linear parts. -/
theorem directionChart {V : Type} [AddCommGroup V] [Module K V]
    (l : V →ₗ[K] K) (w : V) (hw : l w = 1) :
    (∀ x : V, l x ≠ 0 → ∃! z : LinearMap.ker l, x = l x • (w + (z:V))) ∧
    (∀ z : LinearMap.ker l, l (w+(z:V)) = 1 ∧
      ∀ (f : V →ₗ[K] K) (e : K), f (e • (w+(z:V))) = e * (f w + f z)) := by
  constructor
  · intro x ne
    let z : LinearMap.ker l := ⟨(l x)⁻¹ • x - w,by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,inv_mul_cancel₀ ne,hw,sub_self]⟩
    refine ⟨z,?_,?_⟩
    · change x = l x • (w + ((l x)⁻¹ • x - w))
      rw [add_sub_cancel,smul_inv_smul₀ ne]
    intro a ha
    apply Subtype.ext
    change (a:V) = (l x)⁻¹ • x - w
    have eq := congrArg (fun y : V => (l x)⁻¹ • y) ha
    simp only [inv_smul_smul₀ ne] at eq
    rw [eq,add_sub_cancel_left]
  intro z
  have ez := LinearMap.mem_ker.mp z.property
  exact ⟨by rw [map_add,hw,ez,add_zero],fun f e => by rw [map_smul,map_add,smul_eq_mul]⟩

theorem wordsOne (n m : ℕ) : (1 : RingP K) ∈ wordsOf (axes K n) m := by
  induction m with
  | zero => simp [wordsOf]
  | succ m ih =>
    exact List.mem_flatMap.mpr ⟨1,List.mem_cons_self,List.mem_map.mpr ⟨1,ih,one_mul _⟩⟩

/-- On the chart h=U=1 this is equality of the *ideals*, before taking radicals.
    It includes the extra power row. -/
theorem affineIdeal (q : R31Query57.Request) (hd : 0 < dimQ q) (A : List (RingP K)) :
    Ideal.span {p | p ∈ raw q A} =
    Ideal.span {p | p ∈ (X (dimQ q-1) :: A)} := by
  let I := Ideal.span {p | p ∈ (X (dimQ q-1) :: A)}
  have fibre : X (dimQ q-1) ∈ I := Ideal.subset_span List.mem_cons_self
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · have h (n : ℕ) : productX K (n+1) = productX K n * X n := by
        simp [productX,List.range_succ]
      rw [show productX K (dimQ q) = productX K (dimQ q-1) * X (dimQ q-1) by
        simpa only [Nat.sub_add_cancel hd] using h (dimQ q-1)]
      exact I.mul_mem_left _ fibre
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hm
    apply I.mul_mem_right
    rcases List.mem_cons.mp hz with rfl|hz
    · exact fibre
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact I.mul_mem_right _ (Ideal.subset_span (List.mem_cons_of_mem _ hb))
  apply Ideal.span_le.mpr
  intro p hp
  apply Ideal.subset_span
  apply List.mem_cons_of_mem
  refine List.mem_flatMap.mpr ⟨p,?_,List.mem_map.mpr ⟨1,wordsOne _ _,mul_one _⟩⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨p,hp,List.mem_map.mpr ⟨1,wordsOne _ _,mul_one _⟩⟩)

theorem cancelled {a k j : ℕ} (ha : a < H.length) (hk : k < G.length)
    (hj : j < dimQ q+1) (zero : atRow q G k = 0)
    {J : Ideal (RingP K)} (im : ImageIdeal α q (tensorRows q H G)
      (joined G.length (a,j) k) J) : J = ⊤ := by
  apply (Ideal.eq_top_iff_one J).mpr
  apply (im _).mpr
  intro E _ τ ρ h
  exact False.elim ((lowerRatio (v := (a,j)) ha hj hk h).2 (by rw [zero,map_zero]))
end Concrete

section Assemble
def Starts (α : K) (q : R31Query57.Request) (H : Rows K q) (s : Stage) : Prop :=
  ∃ (M : Type) (phase : M → Stage) (rows : M → Rows K q) (x : M),
    rows x = H ∧ phase x = s ∧
    (∀ y, phase y ≠ Stage.done →
      ∃ z, Extend q (rows y) (rows z) ∧ Move (phase y) (phase z)) ∧
    (∀ y, phase y = Stage.done → Correction α q (rows y))

theorem prepend {s t : Stage} (e : Extend q H G) (step : Move s t)
    (h : Starts α q G t) : Starts α q H s := by
  obtain ⟨M,phase,rows,x,rfl,rfl,progress,finish⟩ := h
  refine ⟨Option M,(fun o => Option.elim o s phase),(fun o => Option.elim o H rows),none,rfl,rfl,?_,?_⟩
  · rintro (_|y) ne
    · exact ⟨some x,e,step⟩
    obtain ⟨z,a,b⟩ := progress y ne
    exact ⟨some z,a,b⟩
  rintro (_|y) eq
  · change s = .done at eq
    subst s
    cases step
  exact finish y eq

theorem prefixTower (B : List (Rows K q)) (ok : ∀ G ∈ B, PowerRow q G)
    (t : Tail α q (grow q H B)) : Starts α q H (.flats B.length) := by
  induction B generalizing H with
  | nil =>
    obtain ⟨M,phase,rows,x,l,eq,h,m,c⟩ := t
    have hx : Starts α q H (.monomial l) := ⟨M,phase,rows,x,eq,h,m,c⟩
    exact prepend (.inl rfl) (.arranged l) hx
  | cons b B ih =>
    have hx : Starts α q (tensorRows q H b) (.flats B.length) :=
      ih (fun G h => ok G (List.mem_cons_of_mem _ h)) t
    exact prepend (.inr ⟨b,ok b List.mem_cons_self,rfl⟩) (.flat B.length) hx

theorem growPower (h : PowerRow q H) {B : List (Rows K q)}
    (ok : ∀ G ∈ B, PowerRow q G) : PowerRow q (grow q H B) := by
  induction B generalizing H with
  | nil => exact h
  | cons b B ih =>
    exact ih (powerTensor h (ok b List.mem_cons_self)) (fun G hb => ok G (List.mem_cons_of_mem _ hb))

theorem growCharts (B : List (Rows K q)) (h : ChartsFor α q H G) :
    ChartsFor α q (grow q H B) G := by
  induction B generalizing H with
  | nil => exact h
  | cons b B ih => exact ih (H := tensorRows q H b) (retainCharts h)

theorem prefixLaw : PrefixLaw := by
  intro E _ _ b ι u hi L sl
  refine ⟨schedule _ _,?_⟩
  intro S hs
  unfold PrefixResult
  intro H B
  have sub (A) (h : A ∈ S) : A ⊆ axes E (dimQ u-1) ++ L :=
    (List.mem_sublists.mp (hs.1 A h).2.1).subset
  have ok (G) (h : G ∈ B) : PowerRow u G ∧ G ⊆ H := by
    obtain ⟨A,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨powerPacket u A,packetSub (sub A ha)⟩
  have first : PowerRow u H := powerPacket u _
  have power (G) (h : G ∈ B) := (ok G h).1
  have last := growPower first power
  refine ⟨first,fun A h => packetExact sl (sub A h),?_,last,(powerFree hi.isolated last).2,?_⟩
  · intro P G T split W
    have mem : G ∈ B := by rw [split]; simp
    have part : ∀ G ∈ P, PowerRow u G := by
      intro Z hz
      apply power
      rw [split]
      exact List.mem_append_left _ hz
    exact ⟨growPower first part,power G mem,.inr ⟨G,power G mem,rfl⟩,
      growCharts P (initialCharts (ok G mem).2),transform b u W G⟩
  intro rest
  obtain ⟨M,phase,rows,x,eq,_,next,done⟩ := prefixTower B power rest
  have ht : Tower b u H := ⟨M,phase,rows,x,eq,next,done⟩
  obtain ⟨_,proj,simul,localData⟩ := towerLaw hi H first ht
  exact ⟨ht,proj,(projectionLaw hi).1.mp proj,simul,localData⟩

theorem ofTail : Remaining → Strong ∧ SplitFallback := by
  intro tail
  have strong : Strong := by
    intro g a aw st req bad large sp r
    let := r.fld
    let := r.nf
    obtain ⟨L,S,sl,sch,rest⟩ := tail g a aw st req bad large sp
    obtain ⟨_,pr,_,simul,loc⟩ := ((prefixLaw r.input L sl).2 S sch).2.2.2.2.2 rest
    exact ⟨pr,simul,loc⟩
  refine ⟨strong,?_⟩
  intro g a aw st req bad large sp
  let r := observed req
  let := r.fld
  let := r.nf
  exact (projectionLaw r.input).1.mp (strong g a aw st req bad large sp).1

theorem finalUse : FinalUse := by
  intro split plane
  exact R31Centres67.application ⟨roots plane split,children plane split⟩
end Assemble

/-- Exact residual for a fixed prefix. In the reverse direction the stages
    count an already supplied list. They certify no geometric property. -/
theorem tailIff (pow : PowerRow q H) :
    Tail α q H ↔ ∃ B : List (Rows K q), (∀ G ∈ B, PowerRow q G) ∧
      OnImages α q (grow q H B) := by
  constructor
  · rintro ⟨M,phase,rows,x,_,rfl,_,move,finish⟩
    obtain ⟨y,path,done⟩ := descent phase (fun i j => Extend q (rows i) (rows j)) move x
    obtain ⟨B,ok,eq,pr⟩ := traceRows rows path pow
    obtain ⟨T,good,_,charts⟩ := finishRows pr (finish y done)
    refine ⟨B ++ T,fun G h => (List.mem_append.mp h).elim (ok G) (good G),?_⟩
    rw [grow,List.foldl_append]
    change OnImages α q (grow q (grow q (rows x) B) T)
    rw [eq]
    exact charts
  rintro ⟨B,ok,im⟩
  have model : Starts α q H (.monomial [B.length]) := by
    clear pow
    induction B generalizing H with
    | nil =>
      have corr : Correction α q H :=
        ⟨Unit,Unit,fun _ => 0,fun _ => ∅,fun _ => H,(),rfl,
          by simp,by simp,fun _ _ => im⟩
      have endModel : Starts α q H .done :=
        ⟨Unit,fun _ => .done,fun _ => H,(),rfl,rfl,by simp,fun _ _ => corr⟩
      exact prepend (.inl rfl) (.finished [0] rfl) endModel
    | cons G B ih =>
      have prev := ih (H := tensorRows q H G) (fun b hb => ok b (List.mem_cons_of_mem _ hb)) im
      exact prepend (.inr ⟨G,ok G List.mem_cons_self,rfl⟩) (.strip [] [] B.length) prev
  obtain ⟨M,s,r,x,e,h,m,c⟩ := model
  exact ⟨M,s,r,x,[B.length],e,h,m,c⟩

/-- Every legal old pivot and every new generator, even with no nonempty
    image, have actual ideals with the displayed contraction. -/
theorem atStep {S : List (Rows K q)} (h : SequenceLaw α q H S)
    (P T : List (Rows K q)) (cut : S = P ++ G :: T) (v : Pivot)
    (ha : v.1 < (grow q H P).length) (hj : v.2 < dimQ q + 1) :
    let W := grow q H P
    ∃ c I, Reads α q W G v c ∧ ImageIdeal α q W v I ∧
      ∀ k < G.length, ∃ J,
        ImageIdeal α q (tensorRows q W G) (joined G.length v k) J ∧
        Saturated (sliceHom K q (sizeQ q W) G.length k) (c k)
          (numer q (sizeQ q (tensorRows q W G)) G.length k c) I J := by
  intro W
  obtain ⟨_,_,_,charts,trans⟩ := h P G T cut
  obtain ⟨c,read⟩ := charts v ha hj
  obtain ⟨I,im,_⟩ := (kernelLaw α q W G).2 v
  refine ⟨c,I,read,im,?_⟩
  intro k hk
  obtain ⟨J,tgt,_⟩ := (kernelLaw α q (tensorRows q W G) G).2 (joined G.length v k)
  exact ⟨J,tgt,trans v ha hj c read k hk I J im tgt⟩

end R31Arrangement68
end
