import R31FanData67
import R31Shift66
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Fan67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65 R31Faces66
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace

open scoped Classical
variable {d : ℕ} {F : Finset (Cone d)} {A B : Cone d} {i j : Fin d} {r s : Dual d}

lemma row_apply (A : Cone d) (i : Fin d) (x : Z d) : A.row i x = A.N x i := rfl
lemma coord (A : Cone d) (i j : Fin d) :
    A.row i (A.edge j) = if i = j then 1 else 0 := by simp [row_apply,Cone.edge,unitVec]
lemma coord_self (A : Cone d) (i : Fin d) : A.row i (A.edge i) = 1 := by rw [coord,ite_eq_left rfl]
lemma unique_row (A : Cone d) : Function.Injective A.row := by
  intro i j h
  by_contra ne
  have t := congrArg (fun l : Dual d => l (A.edge i)) h
  simp only [coord_self, coord, ite_eq_right (Ne.symm ne)] at t
  omega

lemma decomp (A : Cone d) (x : Z d) :
    ∑ i, A.row i x • A.edge i = x := by
  apply A.N.injective
  rw [map_sum]
  funext k
  simp only [map_smul,Cone.edge,Finset.sum_apply,Pi.smul_apply,LinearEquiv.apply_symm_apply,
    unitVec,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

lemma cone_pos {l : Dual d} (h : ∀ i, 0 ≤ l (A.edge i))
    {x : Z d} (hx : ∀ i, 0 ≤ A.row i x) : 0 ≤ l x := by
  rw [← decomp A x,map_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (hx i) (h i)

lemma Regular.minAt (H : Regular F) (ha : A ∈ F) {l : Dual d} (h : ∀ i, 0 ≤ l (A.edge i))
    (hb : B ∈ F) : l A.v ≤ l B.v := by
  rw [← sub_nonneg, ← map_sub]
  exact cone_pos h fun i => by rw [map_sub]; exact sub_nonneg.mpr (H.lower A ha B hb i)

lemma Regular.exists (H : Regular F) : F.Nonempty := by
  obtain ⟨A,ha,_⟩ := H.cover 0
  exact ⟨A,ha⟩

/-- Perturb the sum of the other incident rows. The minimizer differs only in
    coordinate i, by a positive integral amount. -/
theorem neighbor (H : Regular F) (ha : A ∈ F) (i : Fin d) :
    ∃ B ∈ F, ∃ k : ℤ, 0 < k ∧ B.v - A.v = k • A.edge i := by
  let T := Finset.univ.erase i
  let L := ∑ j ∈ T, A.row j
  obtain ⟨C,hc,high⟩ := Finset.exists_max_image F (fun B => A.row i (B.v - A.v)) H.exists
  let k := A.row i (C.v - A.v) + 1
  have hk : 0 < k := by
    have h := H.lower A ha C hc i
    unfold k; rw [map_sub]; omega
  let l : Dual d := k • L - A.row i
  obtain ⟨B,hb,hl⟩ := H.cover l
  have eq : B.v ≠ A.v := by
    intro e
    have le : 0 ≤ l (A.edge i) := by
      apply cone_pos hl
      intro j
      obtain ⟨p,hp⟩ := H.tight B hb A ha j (by rw [e])
      rw [← hp,coord]
      split <;> omega
    have hz : L (A.edge i) = 0 := by
      rw [show L = _ from rfl,LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun j hj => by rw [coord,ite_eq_right (Finset.mem_erase.mp hj).1]
    change 0 ≤ k * L (A.edge i) - A.row i (A.edge i) at le
    rw [hz,coord_self] at le
    omega
  let x := B.v - A.v
  have nn (j) : 0 ≤ A.row j x := by
    dsimp [x]; rw [map_sub]; exact sub_nonneg.mpr (H.lower A ha B hb j)
  have small : L x ≤ 0 := by
    have le := H.minAt hb hl ha
    have t : k * L x - A.row i x ≤ 0 := show l (B.v - A.v) ≤ 0 by rw [map_sub]; omega
    have lt : A.row i x < k := Int.lt_add_one_of_le (high B hb)
    by_contra! pos
    have := mul_le_mul_of_nonneg_left (show 1 ≤ L x by omega) hk.le
    nlinarith
  have val : x = A.row i x • A.edge i := by
    calc
      x = ∑ j, A.row j x • A.edge j := (decomp A x).symm
      _ = _ := by
        apply Finset.sum_eq_single i
        · intro j hj ne
          have le : A.row j x ≤ L x := by
            change _ ≤ (∑ j ∈ T, A.row j) x
            rw [LinearMap.sum_apply]
            exact Finset.single_le_sum (f := fun p => A.row p x)
              (fun p _ => nn p) (Finset.mem_erase.mpr ⟨ne,hj⟩)
          rw [le_antisymm (le.trans small) (nn j),zero_smul]
        · simp
  refine ⟨B,hb,A.row i x,lt_of_le_of_ne (nn i) ?_,val⟩
  intro he
  rw [← he, zero_smul] at val
  exact eq (sub_eq_zero.mp val)

lemma step_min (H : Regular F) (ha : A ∈ F) (i : Fin d) (l : Dual d) (c : ℤ)
    (low : ∀ B ∈ F, c ≤ l B.v) : c ≤ l (A.v + A.edge i) := by
  obtain ⟨B,hb,k,hk,eq⟩ := neighbor H ha i
  have t := congrArg l eq
  rw [map_sub,map_smul,smul_eq_mul] at t
  have := low B hb
  have := low A ha
  rw [map_add]
  nlinarith

lemma step_nn (H : Regular F) (ha : A ∈ F) (i : Fin d) : 0 ≤ A.v + A.edge i :=
  fun j => step_min H ha i (LinearMap.proj j) 0 fun B hb => H.nonneg B hb j

/-- The integral shear and its inverse. -/
def shear (i j : Fin d) (h : i ≠ j) : Iso d where
  toFun x k := if k = i then x i + x j else x k
  invFun x k := if k = i then x i - x j else x k
  left_inv x := by funext k; by_cases e : k = i <;> simp [e,h.symm]
  right_inv x := by funext k; by_cases e : k = i <;> simp [e,h.symm]
  map_add' x y := by funext k; by_cases e : k = i <;> simp [e,add_add_add_comm]
  map_smul' a x := by funext k; by_cases e : k = i <;> simp [e,mul_add]

def twice (A : Cone d) : Cone d := ⟨A.v + A.v,A.N⟩
def cut (A : Cone d) (i j : Fin d) (h : i ≠ j) : Cone d :=
  ⟨A.v + (A.v + A.edge i), A.N.trans (shear i j h)⟩

lemma cut_row (h : i ≠ j) (k : Fin d) :
    (cut A i j h).row k = if k = i then A.row i + A.row j else A.row k := by
  apply LinearMap.ext
  intro x
  by_cases e : k = i <;> simp [row_apply,cut,shear,e]

lemma cut_edge (h : i ≠ j) (k : Fin d) :
    (cut A i j h).edge k = if k = j then A.edge j - A.edge i else A.edge k := by
  apply A.N.injective
  change A.N (A.N.symm ((shear i j h).symm (unitVec k))) = _
  rw [LinearEquiv.apply_symm_apply]
  by_cases e : k = j
  · subst k
    rw [ite_eq_left rfl,map_sub]
    funext t
    by_cases f : t = i <;> simp [Cone.edge,shear,unitVec,f,h]
  rw [ite_eq_right e]
  funext t
  by_cases f : t = i <;> simp [Cone.edge,shear,unitVec,f,Ne.symm e]

def Both (A : Cone d) (r s : Dual d) := A.has r ∧ A.has s
def Side (A : Cone d) (r s : Dual d) (i j : Fin d) :=
  (A.row i = r ∧ A.row j = s) ∨ (A.row i = s ∧ A.row j = r)
def kids (A : Cone d) (r s : Dual d) : Finset (Cone d) :=
  if Both A r s then
    (Finset.univ.filter fun ij : Fin d × Fin d => ij.1 ≠ ij.2 ∧ Side A r s ij.1 ij.2).attach.image
      fun t => cut A t.val.1 t.val.2 (Finset.mem_filter.mp t.property).2.1
  else {twice A}

lemma side_both (p : Side A r s i j) : Both A r s := by
  rcases p with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨⟨i,e⟩,⟨j,f⟩⟩
  exact ⟨⟨j,f⟩,⟨i,e⟩⟩

lemma mem_kids {C : Cone d} : C ∈ kids A r s ↔
    (¬ Both A r s ∧ C = twice A) ∨ ∃ (i j : Fin d) (h : i ≠ j), Side A r s i j ∧ C = cut A i j h := by
  unfold kids
  split
  next both =>
    constructor
    · intro hm
      obtain ⟨⟨⟨i,j⟩,p⟩,_,rfl⟩ := Finset.mem_image.mp hm
      exact Or.inr ⟨i,j,_,(Finset.mem_filter.mp p).2.2,rfl⟩
    rintro (⟨ne,_⟩|⟨i,j,h,p,rfl⟩)
    · exact (ne both).elim
    exact Finset.mem_image.mpr ⟨⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,p⟩⟩,
      Finset.mem_attach _ _,rfl⟩
  next nb =>
    rw [Finset.mem_singleton]
    exact ⟨fun e => Or.inl ⟨nb,e⟩,fun p => p.elim And.right
      fun ⟨_,_,_,hp,_⟩ => (nb (side_both hp)).elim⟩

variable {C D : Cone d} {t : Dual d}

lemma old_support (H : Regular F) (ha : A ∈ F) (ht : A.has t) (hb : B ∈ F)
    (hc : C ∈ kids B r s) :
    2 * t A.v ≤ t C.v ∧ (2 * t A.v = t C.v → C.has t) := by
  obtain ⟨k,rfl⟩ := ht
  have ge := H.lower A ha B hb k
  rcases mem_kids.mp hc with ⟨_,rfl⟩|⟨i,j,h,_,rfl⟩
  · change _ ≤ A.row k (B.v + B.v) ∧ (_ = A.row k (B.v + B.v) → _)
    rw [map_add]
    exact ⟨by omega,fun e => H.tight A ha B hb k (by omega)⟩
  change _ ≤ A.row k (B.v + (B.v + B.edge i)) ∧
    (_ = A.row k (B.v + (B.v + B.edge i)) → _)
  rw [map_add]
  have ge' := step_min H hb i (A.row k) (A.row k A.v) (fun X hx => H.lower A ha X hx k)
  refine ⟨by omega,?_⟩
  intro e
  obtain ⟨l,hl⟩ := H.tight A ha B hb k (by omega)
  have ne : l ≠ i := by
    rintro rfl
    rw [map_add,← hl,coord_self] at e
    rw [← hl] at ge
    omega
  exact ⟨l,by rw [cut_row,ite_eq_right ne,hl]⟩

lemma cut_sum (p : Side A r s i j) : A.row i + A.row j = r + s := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact add_comm _ _

lemma cut_level (h : i ≠ j) (p : Side A r s i j) :
    (r+s) (cut A i j h).v = 2 * (r+s) A.v + 1 := by
  rw [← cut_sum p]
  change (A.row i + A.row j) (A.v + (A.v + A.edge i)) = _
  rw [map_add,map_add,LinearMap.add_apply _ _ (A.edge i),coord_self,coord,ite_eq_right h.symm]
  omega

lemma same_level (H : Regular F) (ha : A ∈ F) (ht : A.has t) (hb : B ∈ F)
    (hu : B.has t) : t A.v = t B.v := by
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨j,hj⟩ := hu
  exact le_antisymm (H.lower A ha B hb i) (by rw [← hj]; exact H.lower B hb A ha j)

lemma new_support (H : Regular F) (ha : A ∈ F) (p : Both A r s) (hb : B ∈ F)
    (hc : C ∈ kids B r s) :
    2 * (r+s) A.v + 1 ≤ (r+s) C.v ∧ (2 * (r+s) A.v + 1 = (r+s) C.v → C.has (r+s)) := by
  rcases mem_kids.mp hc with ⟨nb,rfl⟩|⟨i,j,h,p',rfl⟩
  · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := p
    have lt : A.row i A.v + A.row j A.v < A.row i B.v + A.row j B.v := by
      have := H.lower A ha B hb i
      have := H.lower A ha B hb j
      by_contra! hh
      exact nb ⟨H.tight A ha B hb i (by omega), H.tight A ha B hb j (by omega)⟩
    simp only [twice,LinearMap.add_apply,map_add]
    exact ⟨by omega,fun e => by omega⟩
  rw [cut_level h p']
  have e : (r+s) A.v = (r+s) B.v := by
    rw [LinearMap.add_apply,LinearMap.add_apply,same_level H ha p.1 hb (side_both p').1,
      same_level H ha p.2 hb (side_both p').2]
  rw [e]
  exact ⟨le_rfl,fun _ => ⟨i,by rw [cut_row,ite_eq_left rfl,cut_sum p']⟩⟩

def subdiv (F : Finset (Cone d)) (r s : Dual d) := F.biUnion fun A => kids A r s

lemma support (H : Regular F) (hc : C ∈ subdiv F r s) (hd : D ∈ subdiv F r s) (k : Fin d) :
    C.row k C.v ≤ C.row k D.v ∧ (C.row k C.v = C.row k D.v → D.has (C.row k)) := by
  obtain ⟨A,ha,hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨B,hb,hd⟩ := Finset.mem_biUnion.mp hd
  rcases mem_kids.mp hc with ⟨_,rfl⟩|⟨i,j,h,p,rfl⟩
  · have hs := old_support H ha (show A.has (A.row k) from ⟨k,rfl⟩) hb hd
    have e : (twice A).row k (twice A).v = 2 * A.row k A.v := by
      change A.row k (A.v + A.v) = _
      rw [map_add,two_mul]
    rw [e]
    exact hs
  rw [cut_row]
  by_cases eq : k = i
  · rw [ite_eq_left eq,cut_sum p,cut_level h p]
    exact new_support H ha (side_both p) hb hd
  rw [ite_eq_right eq]
  have e : A.row k (cut A i j h).v = 2 * A.row k A.v := by
    change A.row k (A.v + (A.v + A.edge i)) = _
    rw [map_add,map_add,coord,ite_eq_right eq]
    omega
  rw [e]
  exact old_support H ha ⟨k,rfl⟩ hb hd

lemma inherit_cover (l : Dual d) (pos : ∀ k, 0 ≤ l (A.edge k)) (h : i ≠ j)
    (le : l (A.edge i) ≤ l (A.edge j)) : ∀ k, 0 ≤ l ((cut A i j h).edge k) := by
  intro k
  rw [cut_edge]
  split
  · rw [map_sub]; exact sub_nonneg.mpr le
  exact pos k

theorem regular_subdiv (H : Regular F) (ne : r ≠ s) : Regular (subdiv F r s) where
  nonneg C hc := by
    obtain ⟨A,ha,hc⟩ := Finset.mem_biUnion.mp hc
    rcases mem_kids.mp hc with ⟨_,rfl⟩|⟨i,j,h,_,rfl⟩
    · exact add_nonneg (H.nonneg A ha) (H.nonneg A ha)
    exact add_nonneg (H.nonneg A ha) (step_nn H ha i)
  lower _ hc _ hd k := (support H hc hd k).1
  tight _ hc _ hd k := (support H hc hd k).2
  cover l := by
    obtain ⟨A,ha,pos⟩ := H.cover l
    by_cases inc : Both A r s
    · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := inc
      have h : i ≠ j := fun e => ne (congrArg A.row e)
      rcases le_total (l (A.edge i)) (l (A.edge j)) with le|le
      · exact ⟨_,Finset.mem_biUnion.mpr ⟨A,ha,mem_kids.mpr
          (.inr ⟨i,j,h,.inl ⟨rfl,rfl⟩,rfl⟩)⟩,inherit_cover l pos h le⟩
      exact ⟨_,Finset.mem_biUnion.mpr ⟨A,ha,mem_kids.mpr
        (.inr ⟨j,i,h.symm,.inr ⟨rfl,rfl⟩,rfl⟩)⟩,inherit_cover l pos h.symm le⟩
    exact ⟨_,Finset.mem_biUnion.mpr ⟨A,ha,mem_kids.mpr (.inl ⟨inc,rfl⟩)⟩,pos⟩

lemma row_cases (hc : C ∈ kids A r s) (ht : C.has t) :
    A.has t ∨ (t = r + s ∧ Both A r s) := by
  obtain ⟨k,rfl⟩ := ht
  rcases mem_kids.mp hc with ⟨_,rfl⟩|⟨i,j,h,p,rfl⟩
  · exact Or.inl ⟨k,rfl⟩
  rw [cut_row]
  split
  · exact Or.inr ⟨cut_sum p,side_both p⟩
  exact Or.inl ⟨k,rfl⟩

lemma missing (A : Cone d) (h : i ≠ j) : ¬ (cut A i j h).has (A.row i) := by
  rintro ⟨k,hk⟩
  rw [cut_row] at hk
  split at hk
  · have eq := congrArg (fun l : Dual d => l (A.edge j)) hk
    change (A.row i + A.row j) (A.edge j) = A.row i (A.edge j) at eq
    rw [LinearMap.add_apply,coord_self] at eq
    omega
  next ne => exact ne (unique_row _ hk)

lemma disjoint_kids (hc : C ∈ kids A r s) : ¬ Both C r s := by
  rcases mem_kids.mp hc with ⟨nb,rfl⟩|⟨i,j,h,p,rfl⟩
  · exact nb
  intro both
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact missing A h both.1
  exact missing A h both.2

def rays (A : Cone d) : Finset (Dual d) := Finset.univ.image A.row
def conflict (x : Z d) (F : Finset (Cone d)) : Finset (Edge (Dual d)) :=
  (F.biUnion fun A => (rays A) ×ˢ (rays A)).filter fun p => 0 < p.1 x ∧ p.2 x < 0

lemma mem_conflict {x : Z d} : (r,s) ∈ conflict x F ↔
    (∃ A ∈ F, Both A r s) ∧ 0 < r x ∧ s x < 0 := by
  simp [conflict,rays,Both,Cone.has]

theorem move_star (x : Z d) (e : Edge (Dual d)) (he : e ∈ conflict x F) :
    Star (fun l : Dual d => l x) (conflict x F) (conflict x (subdiv F e.1 e.2)) e := by
  obtain ⟨r,s⟩ := e
  obtain ⟨_,hr,hs⟩ := mem_conflict.mp he
  refine ⟨hr,hs,?_⟩
  rintro ⟨a,b⟩ hab
  obtain ⟨⟨C,hc,pa,pb⟩,pl,pr⟩ := mem_conflict.mp hab
  obtain ⟨A,ha,hc⟩ := Finset.mem_biUnion.mp hc
  rcases row_cases hc pa with oa|⟨rfl,both⟩ <;> rcases row_cases hc pb with ob|⟨rfl,both'⟩
  · exact .inl ⟨mem_conflict.mpr ⟨⟨A,ha,oa,ob⟩,pl,pr⟩,by
      rintro e
      cases e
      exact disjoint_kids hc ⟨pa,pb⟩⟩
  · exact .inr (.inr ⟨rfl,pr,mem_conflict.mpr ⟨⟨A,ha,oa,both'.2⟩,pl,hs⟩⟩)
  · exact .inr (.inl ⟨rfl,pl,mem_conflict.mpr ⟨⟨A,ha,both.1,ob⟩,hr,pr⟩⟩)
  exact (lt_asymm pl pr).elim

def FixedSign (F : Finset (Cone d)) (x : Z d) : Prop :=
  ∀ A ∈ F, (0 ≤ A.N x) ∨ (0 ≤ A.N (-x))

lemma fixed_subdiv {x : Z d} (hx : FixedSign F x) (r s : Dual d) :
    FixedSign (subdiv F r s) x := by
  intro C hc
  obtain ⟨A,ha,hc⟩ := Finset.mem_biUnion.mp hc
  have sub (y : Z d) (h : 0 ≤ A.N y) : 0 ≤ C.N y := by
    intro k
    change 0 ≤ C.row k y
    rcases row_cases hc (show C.has (C.row k) from ⟨k,rfl⟩) with ⟨i,e⟩|⟨e,⟨i,rfl⟩,⟨j,rfl⟩⟩
    · rw [← e]; exact h i
    rw [e,LinearMap.add_apply]
    exact add_nonneg (h i) (h j)
  exact (hx A ha).imp (sub _) (sub _)

lemma no_conflict {x : Z d} (h : conflict x F = ∅) : FixedSign F x := by
  intro A ha
  by_cases pos : ∀ i, 0 ≤ A.row i x
  · exact .inl pos
  push Not at pos
  obtain ⟨i,hi⟩ := pos
  right
  intro j
  change 0 ≤ A.row j (-x)
  rw [map_neg,neg_nonneg]
  by_contra! he
  have mem : (A.row j,A.row i) ∈ conflict x F :=
    mem_conflict.mpr ⟨⟨A,ha,⟨j,rfl⟩,⟨i,rfl⟩⟩,he,hi⟩
  rw [h] at mem
  exact Finset.notMem_empty _ mem

theorem refine_sign (H : Regular F) (x : Z d) :
    ∃ G, Regular G ∧ FixedSign G x ∧ ∀ y, FixedSign F y → FixedSign G y := by
  let M := {G : Finset (Cone d) // Regular G ∧ ∀ y, FixedSign F y → FixedSign G y}
  let edges := fun m : M => conflict x m.val
  let val := fun l : Dual d => l x
  have pos (m : M) (e : Edge (Dual d)) (he : e ∈ edges m) : 0 < val e.1 ∧ val e.2 < 0 :=
    (Finset.mem_filter.mp he).2
  let step := fun (m n : M) => ∃ e ∈ edges m, n.val = subdiv m.val e.1 e.2
  have move (m : M) (e : Edge (Dual d)) (he : e ∈ edges m) :
      ∃ n, step m n ∧ Star val (edges m) (edges n) e := by
    obtain ⟨hp,hn⟩ := pos m e he
    have ne : e.1 ≠ e.2 := fun p => (ne_of_gt (hn.trans hp)) (congrArg val p)
    exact ⟨⟨_,regular_subdiv m.property.1 ne,fun y hy => fixed_subdiv (m.property.2 y hy) _ _⟩,
      ⟨e,he,rfl⟩,move_star x e he⟩
  obtain ⟨m,_,hem⟩ := terminate val edges step pos move ⟨F,H,fun _ h => h⟩
  exact ⟨m.val,m.property.1,no_conflict hem,m.property.2⟩

theorem refine_many (H : Regular F) (T : Finset (Z d)) :
    ∃ G, Regular G ∧ ∀ x ∈ T, FixedSign G x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨F,H,by simp⟩
  | @insert x T _ ih =>
    obtain ⟨B,hb,good⟩ := ih
    obtain ⟨G,hg,fx,keep⟩ := refine_sign hb x
    exact ⟨G,hg,fun y hy => (Finset.mem_insert.mp hy).elim
      (fun e => e.symm ▸ fx) (fun hm => keep y (good y hm))⟩

def diffs (T : Finset (Z d)) := T.biUnion fun x => T.image fun y => x - y

lemma common_min (T : Finset (Z d)) (ne : T.Nonempty)
    (h : ∀ x ∈ diffs T, FixedSign F x) : Common F T := by
  intro A ha
  obtain ⟨b,hb,lo⟩ := Finset.exists_min_image T (fun x => ∑ i, A.row i x) ne
  refine ⟨b,hb,?_⟩
  intro a hm
  rcases h (a-b) (Finset.mem_biUnion.mpr ⟨a,hm,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩) A ha with p|n
  · exact p
  intro k
  change 0 ≤ A.row k (a - b)
  rw [map_sub,sub_nonneg]
  have le (i) : A.row i a ≤ A.row i b := by
    have t : 0 ≤ A.row i (-(a-b)) := n i
    rw [map_neg,map_sub] at t
    omega
  by_contra! lt
  exact (not_lt.mpr (lo a hm)) (Finset.sum_lt_sum (fun i _ => le i) ⟨k,Finset.mem_univ _,lt⟩)

def signs (b : Fin d → Bool) : Iso d where
  toFun x i := if b i then -x i else x i
  invFun x i := if b i then -x i else x i
  left_inv x := by funext i; cases h : b i <;> simp [h]
  right_inv x := by funext i; cases h : b i <;> simp [h]
  map_add' x y := by funext i; cases h : b i <;> simp [h,add_comm]
  map_smul' a x := by funext i; cases h : b i <;> simp [h]

def corner (b : Fin d → Bool) : Cone d :=
  ⟨fun i => if b i then 1 else 0,signs b⟩
def box (d : ℕ) := Finset.univ.image (@corner d)

theorem box_regular (d : ℕ) : Regular (box d) where
  nonneg A ha := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    intro i
    change (0:ℤ) ≤ if b i then 1 else 0
    split <;> omega
  lower A ha B hb i := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    cases h : a i <;> cases g : b i <;> simp [row_apply,corner,signs,h,g]
  tight A ha B hb i := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    intro e
    have t : a i = b i := by
      cases h : a i <;> cases g : b i <;> simp_all [row_apply,corner,signs]
    exact ⟨i,LinearMap.ext fun x => by simp [row_apply,corner,signs,t]⟩
  cover l := by
    let b := fun i => decide (l (unitVec i) < 0)
    refine ⟨corner b,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    intro i
    have e : (corner b).edge i = if b i then -unitVec i else unitVec i := by
      funext j
      by_cases h : j = i
      · subst j
        cases g : b i <;> simp [Cone.edge,corner,signs,g]
      split <;> simp [Cone.edge,corner,signs,unitVec,h]
    rw [e]
    simp only [b,decide_eq_true_eq]
    split
    · rw [map_neg]; omega
    omega

theorem common_fan (T : Finset (Z d)) (ne : T.Nonempty) :
    ∃ F, Regular F ∧ Common F (delta d) ∧ Common F T := by
  obtain ⟨F,hf,h⟩ := refine_many (box_regular d) (diffs (delta d) ∪ diffs T)
  exact ⟨F,hf, common_min _ (Finset.insert_nonempty _ _) (fun x hx => h x (Finset.mem_union_left _ hx)),
    common_min _ ne (fun x hx => h x (Finset.mem_union_right _ hx))⟩

/- Integer homogeneous coordinates. No convex-hull library or field choice is needed. -/
section ClearingWeights
variable {J : Type} {z : J → Z d} {V : Cone d → J}

abbrev FaceIx (d : ℕ) := Cone d × Fin d
def facets (F : Finset (Cone d)) : Finset (FaceIx d) := F ×ˢ Finset.univ
def ray (p : FaceIx d) := p.1.row p.2
def slack (z : J → Z d) (V : Cone d → J) (n : ℤ) (x : Z d) (p : FaceIx d) :=
  ray p x - n * ray p (z (V p.1))
def Feas (F : Finset (Cone d)) (z : J → Z d) (V : Cone d → J) (n : ℤ) (x : Z d) :=
  ∀ p ∈ facets F, 0 ≤ slack z V n x p
def Loose (F : Finset (Cone d)) (z : J → Z d) (V : Cone d → J) (n : ℤ) (x : Z d) :=
  (facets F).filter fun p => 0 < slack z V n x p

lemma bounded_dir (H : Regular F) {x : Z d}
    (hx : ∀ p ∈ facets F, 0 ≤ ray p x) : x = 0 := by
  have nn (l : Dual d) : 0 ≤ l x := by
    obtain ⟨A,ha,hl⟩ := H.cover l
    exact cone_pos hl fun i => hx (A,i) (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
  funext i
  have p : 0 ≤ x i := nn (LinearMap.proj i)
  have m : 0 ≤ -x i := nn (-LinearMap.proj i)
  change x i = 0
  omega

lemma min_ratio {I : Type} (T : Finset I) (hn : T.Nonempty) (f g : I → ℤ)
    (hp : ∀ i ∈ T, 0 < g i) :
    ∃ i ∈ T, ∀ j ∈ T, f i * g j ≤ g i * f j := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image T (fun i => (f i : ℚ) / g i) hn
  refine ⟨i,hi,fun j hj => ?_⟩
  have le := (div_le_div_iff₀ (show (0:ℚ) < g i by exact_mod_cast hp i hi)
    (show (0:ℚ) < g j by exact_mod_cast hp j hj)).mp (h j hj)
  rw [mul_comm (g i)]
  exact_mod_cast le

variable {n : ℤ} {x : Z d}
lemma active_vertex (H : Regular F) (hz : ∀ j, Feas F z V 1 (z j))
    (hn : 0 < n) (hx : Feas F z V n x) :
    ∃ A ∈ F, ∀ p ∈ facets F, slack z V n x p = 0 → slack z V 1 (z (V A)) p = 0 := by
  let T := (facets F).filter fun p => slack z V n x p = 0
  let l := ∑ p ∈ T, ray p
  obtain ⟨A,ha,hl⟩ := H.cover l
  refine ⟨A,ha,?_⟩
  have nn : 0 ≤ l (x - n • z (V A)) := by
    apply cone_pos hl
    intro i
    have t := hx (A,i) (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
    rw [map_sub,map_smul,smul_eq_mul]
    exact t
  have e (p) (hp : p ∈ T) :
      ray p (x - n • z (V A)) = -n * slack z V 1 (z (V A)) p := by
    have h := (Finset.mem_filter.mp hp).2
    unfold slack at *
    rw [map_sub,map_smul,smul_eq_mul]
    nlinarith
  unfold l at nn
  rw [LinearMap.sum_apply, Finset.sum_congr rfl e,← Finset.mul_sum] at nn
  have nonneg (p) (hp : p ∈ T) := hz (V A) p (Finset.mem_filter.mp hp).1
  have eq : ∑ p ∈ T, slack z V 1 (z (V A)) p = 0 := by
    have := Finset.sum_nonneg nonneg
    nlinarith
  exact fun p hp h => (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp eq p
    (Finset.mem_filter.mpr ⟨hp,h⟩)

lemma peel (H : Regular F) (hz : ∀ j, Feas F z V 1 (z j))
    (hn : 0 < n) (hx : Feas F z V n x) (v : J)
    (tight : ∀ p ∈ facets F, slack z V n x p = 0 → slack z V 1 (z v) p = 0)
    (ne : x ≠ n • z v) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ 0 < b*n-a ∧ Feas F z V (b*n-a) (b • x - a • z v) ∧
      Loose F z V (b*n-a) (b • x - a • z v) ⊂ Loose F z V n x := by
  let f := slack z V n x
  let g := slack z V 1 (z v)
  let T := Loose F z V 1 (z v)
  have low : ∃ p ∈ facets F, f p < n * g p := by
    by_contra! contra
    apply ne
    apply sub_eq_zero.mp
    apply bounded_dir H
    intro p hp
    have h := contra p hp
    unfold f g slack at h
    rw [map_sub,map_smul,smul_eq_mul]
    nlinarith
  obtain ⟨q,hq,lq⟩ := low
  have mq : q ∈ T := by
    have h : 0 ≤ f q := hx q hq
    exact Finset.mem_filter.mpr ⟨hq,by change 0 < g q; nlinarith⟩
  obtain ⟨p,hp,best⟩ := min_ratio T ⟨q,mq⟩ f g (fun t ht => (Finset.mem_filter.mp ht).2)
  obtain ⟨mp,bp⟩ := Finset.mem_filter.mp hp
  change 0 < g p at bp
  have ap : 0 < f p := lt_of_le_of_ne (hx p mp)
    (fun e => bp.ne' (tight p mp e.symm))
  have bn : 0 < g p * n - f p := by
    have b := best q mq
    have bq : 0 < g q := (Finset.mem_filter.mp mq).2
    have t := mul_lt_mul_of_pos_left lq bp
    by_contra! hn'
    have le := mul_le_mul_of_nonneg_right (show g p * n ≤ f p by omega) bq.le
    nlinarith
  let y := g p • x - f p • z v
  have form (t) : slack z V (g p * n - f p) y t = g p * f t - f p * g t := by
    unfold y f g slack
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  refine ⟨f p,g p,ap,bp,bn,?_,?_,?_⟩
  · intro t ht
    rw [form,sub_nonneg]
    by_cases h : 0 < g t
    · exact best t (Finset.mem_filter.mpr ⟨ht,h⟩)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos ap.le (not_lt.mp h))
      (mul_nonneg bp.le (hx t ht))
  · intro t ht
    obtain ⟨mt,lt⟩ := Finset.mem_filter.mp ht
    rw [form] at lt
    refine Finset.mem_filter.mpr ⟨mt,?_⟩
    have ge : 0 ≤ g t := hz v t mt
    change 0 < f t
    nlinarith
  intro sub
  have lt := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mp,ap⟩))).2
  rw [form] at lt
  nlinarith

variable [Fintype J]

/-- Integer coefficients are accumulated directly during the descent. -/
theorem decompose (H : Regular F) (hz : ∀ j, Feas F z V 1 (z j))
    (hn : 0 < n) (hx : Feas F z V n x) :
    ∃ A ∈ F, ∃ (k : ℤ) (u : J → ℤ), 0 < k ∧ (∀ j, 0 ≤ u j) ∧
      (∑ j, u j) = k * n ∧ 0 < u (V A) ∧ (∑ j, u j • z j) = k • x := by
  generalize ht : Loose F z V n x = T
  induction T using Finset.strongInductionOn generalizing n x with
  | _ T ih =>
    obtain ⟨A,ha,tight⟩ := active_vertex H hz hn hx
    by_cases e : x = n • z (V A)
    · refine ⟨A,ha,1,(fun j => if j = V A then n else 0),by decide,?_,?_,?_,?_⟩
      · intro j; dsimp only; split <;> omega
      · simp
      · simpa using hn
      simp [ite_smul,e]
    obtain ⟨a,b,ap,bp,pos,feas,sub⟩ := peel H hz hn hx (V A) tight e
    rw [ht] at sub
    obtain ⟨_,_,k,u,kp,nn,sm,_,eq⟩ := ih _ sub pos feas rfl
    refine ⟨A,ha,k*b,fun j => u j + if j = V A then k*a else 0,mul_pos kp bp,?_,?_,?_,?_⟩
    · intro j
      exact add_nonneg (nn j) (by split; exact (mul_pos kp ap).le; exact le_rfl)
    · rw [Finset.sum_add_distrib,sm]
      simp; ring
    · simp only [ite_true]
      exact add_pos_of_nonneg_of_pos (nn _) (mul_pos kp ap)
    simp only [add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,eq,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,smul_sub,← mul_smul,sub_add_cancel]

theorem weights (H : Regular F) (hz : ∀ j, Feas F z V 1 (z j)) (w : J) :
    ∃ A ∈ F, ∃ (m : ℕ) (u : J → ℕ), 0 < m ∧ (∑ j, u j) = m ∧ 0 < u (V A) ∧
      ∀ i, (∑ j, (u j : ℤ) * z j i) = (m : ℤ) * z w i := by
  obtain ⟨A,ha,k,u,kp,nn,sm,hot,eq⟩ := decompose H hz (by decide) (hz w)
  refine ⟨A,ha,k.toNat,fun j => (u j).toNat,by omega,?_,by dsimp only; omega,?_⟩
  · apply Int.natCast_inj.mp
    simp only [Nat.cast_sum,Int.toNat_of_nonneg (nn _),Int.toNat_of_nonneg kp.le,sm,mul_one]
  intro i
  have he := congrFun eq i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  simp only [Int.toNat_of_nonneg (nn _),Int.toNat_of_nonneg kp.le]
  exact he
end ClearingWeights

/- Monomial coding and the actual Segre list. -/
def spell (x : Z d) : Words :=
  (List.ofFn (fun i : Fin d => i)).flatMap fun i => List.replicate (x i).toNat i.val

lemma spell_value {x : Z d} (h : 0 ≤ x) : wordZ d (spell x) = x := by
  funext i
  simp only [wordZ,spell,List.count_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    List.count_replicate,beq_iff_eq,Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact Int.toNat_of_nonneg (h i)

lemma spell_legal (x : Z d) : ∀ i ∈ spell x, i < d := by
  intro i hi
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  rw [(List.mem_replicate.mp hj).2]
  exact j.isLt

def rowsOf (F : Finset (Cone d)) : List Words :=
  ((F.biUnion pointSet).image spell).sort

lemma mem_rows {w : Words} : w ∈ rowsOf F ↔ ∃ x ∈ F.biUnion pointSet, spell x = w := by
  rw [rowsOf, Finset.mem_sort, Finset.mem_image]

lemma point_nn (H : Regular F) {x : Z d} (hx : x ∈ F.biUnion pointSet) : 0 ≤ x := by
  obtain ⟨A,ha,p⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_insert.mp p with rfl|p
  · exact H.nonneg _ ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp p
  exact step_nn H ha i

lemma rows_exact (H : Regular F) :
    ((rowsOf F).map (wordZ d)).toFinset = F.biUnion pointSet := by
  ext x
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_rows.mp hw
    rw [spell_value (point_nn H hx)]
    exact hx
  exact fun hx => ⟨spell x,mem_rows.mpr ⟨x,hx,rfl⟩,spell_value (point_nn H hx)⟩

lemma rows_once (H : Regular F) : ((rowsOf F).map (wordZ d)).Nodup := by
  apply List.Nodup.map_on _ (Finset.sort_nodup _ _)
  intro u hu v hv e
  obtain ⟨x,hx,rfl⟩ := mem_rows.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_rows.mp hv
  rw [spell_value (point_nn H hx),spell_value (point_nn H hy)] at e
  rw [e]

lemma rows_bound (H : Regular F) : (rowsOf F).length ≤ F.card * (d+1) := by
  have e := List.toFinset_card_of_nodup (rows_once H)
  rw [rows_exact H,List.length_map] at e
  rw [← e]
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _A ∈ F, (d+1) := by
      apply Finset.sum_le_sum
      intro A _
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans (by simp)) _)
    _ = _ := by simp

variable {q : Request} {W : List Words}
lemma rows_legal {G : Finset (Cone (dimQ q))} (H : Regular G) : Legal q (rowsOf G) := by
  constructor
  · obtain ⟨A,ha⟩ := H.exists
    have h : spell A.v ∈ rowsOf G := mem_rows.mpr
      ⟨A.v,Finset.mem_biUnion.mpr ⟨A,ha,Finset.mem_insert_self _ _⟩,rfl⟩
    exact List.ne_nil_of_mem h
  intro w hw
  obtain ⟨x,_,rfl⟩ := mem_rows.mp hw
  exact spell_legal x

lemma append_single (w : Words) (i : Fin d) :
    wordZ d (w ++ [i.val]) = wordZ d w + unitVec i := by
  funext j
  by_cases e : j = i
  · subst j; simp [wordZ,unitVec]
  simp [wordZ,unitVec,e,Ne.symm e,Fin.val_inj]

lemma slots (x : Z (dimQ q)) :
    (∃ j : Ix q W, betaZ q W j = x) ↔
    ∃ y ∈ (W.map (wordZ (dimQ q))).toFinset, ∃ z ∈ delta (dimQ q), y + z = x := by
  constructor
  · rintro ⟨j,rfl⟩
    have h := (columns q W).get_mem j
    obtain ⟨w,hw,p⟩ := List.mem_flatMap.mp h
    refine ⟨wordZ _ w,List.mem_toFinset.mpr (List.mem_map_of_mem hw),?_⟩
    change ∃ z ∈ _, _ + z = wordZ _ ((columns q W).get j)
    rcases List.mem_cons.mp p with e|p
    · exact ⟨0,Finset.mem_insert_self _ _,by rw [e,add_zero]⟩
    obtain ⟨i,hi,e⟩ := List.mem_map.mp p
    let k : Fin (dimQ q) := ⟨i,List.mem_range.mp hi⟩
    exact ⟨unitVec k,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)),by
      rw [← e]; exact (append_single w k).symm⟩
  rintro ⟨y,hy,z,hz,rfl⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have get (u : Words) (hu : u ∈ columns q W) : ∃ j : Ix q W, betaZ q W j = wordZ _ u := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
    exact ⟨j,rfl⟩
  rcases Finset.mem_insert.mp hz with rfl|hz
  · rw [add_zero]
    exact get _ (List.mem_flatMap.mpr ⟨w,hw,List.mem_cons_self⟩)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  rw [← append_single]
  exact get _ (List.mem_flatMap.mpr ⟨w,hw,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)⟩)

lemma row_min (H : Regular F) (ha : A ∈ F) {x : Z d} (hx : x ∈ F.biUnion pointSet)
    (i : Fin d) : A.row i A.v ≤ A.row i x := by
  obtain ⟨B,hb,p⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_insert.mp p with rfl|p
  · exact H.lower A ha B hb i
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp p
  exact step_min H hb k _ _ (fun D hd => H.lower A ha D hd i)

def Vertex (q : Request) (W : List Words) (A : Cone (dimQ q)) (v : Ix q W) :=
  (∀ j, 0 ≤ A.N (betaZ q W j - betaZ q W v)) ∧
  ∀ i, ∃ j, A.N (betaZ q W j - betaZ q W v) = unitVec i

section Combine
variable {G : Finset (Cone (dimQ q))} {S : Finset Power}

lemma vertex_slots (H : Regular G) (hd : Common G (delta (dimQ q)))
    (rows : (W.map (wordZ (dimQ q))).toFinset = G.biUnion pointSet)
    {A : Cone (dimQ q)} (ha : A ∈ G) : ∃ v, Vertex q W A v := by
  obtain ⟨u,hu,least⟩ := hd A ha
  obtain ⟨v,hv⟩ := (slots (W := W) (A.v + u)).mpr
    ⟨A.v,by rw [rows]; exact Finset.mem_biUnion.mpr ⟨A,ha,Finset.mem_insert_self _ _⟩,u,hu,rfl⟩
  refine ⟨v,?_,?_⟩
  · intro j
    obtain ⟨x,hx,y,hy,e⟩ := (slots (betaZ q W j)).mp ⟨j,rfl⟩
    rw [rows] at hx
    rw [hv,← e,show x + y - (A.v + u) = x - A.v + (y - u) by abel,map_add]
    refine add_nonneg ?_ (least y hy)
    intro i
    change 0 ≤ A.row i (x - A.v)
    rw [map_sub]
    exact sub_nonneg.mpr (row_min H ha hx i)
  intro i
  have mem : A.v + A.edge i ∈ (W.map (wordZ (dimQ q))).toFinset := by
    rw [rows]
    exact Finset.mem_biUnion.mpr ⟨A,ha,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun k => A.v + A.edge k) (Finset.mem_univ i))⟩
  obtain ⟨j,hj⟩ := (slots (W := W) (A.v + A.edge i + u)).mpr ⟨_,mem,u,hu,rfl⟩
  refine ⟨j,?_⟩
  rw [hj,hv,show A.v + A.edge i + u - (A.v + u) = A.edge i by abel]
  exact A.N.apply_symm_apply _

theorem assemble (H : Regular G) (hd : Common G (delta (dimQ q)))
    (hs : Common G (S.image (powerZ (dimQ q))))
    (rows : (W.map (wordZ (dimQ q))).toFinset = G.biUnion pointSet) :
    Data q S W := by
  intro w
  have pick (A : Cone (dimQ q)) : ∃ v, A ∈ G → Vertex q W A v := by
    by_cases ha : A ∈ G
    · obtain ⟨v,hv⟩ := vertex_slots H hd rows ha
      exact ⟨v,fun _ => hv⟩
    exact ⟨w,fun p => (ha p).elim⟩
  choose V hV using pick
  have hz (j) : Feas G (betaZ q W) V 1 (betaZ q W j) := by
    rintro ⟨A,i⟩ hp
    have h : 0 ≤ A.row i (betaZ q W j - betaZ q W (V A)) :=
      (hV A (Finset.mem_product.mp hp).1).1 j i
    rw [map_sub] at h
    unfold slack
    rw [one_mul]
    exact h
  obtain ⟨A,ha,n,u,hn,hu,hot,eq⟩ := weights H hz w
  choose e he using (hV A ha).2
  obtain ⟨y,hy,lo⟩ := hs A ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨V A,e,A.N,b,n,u,?_,?_,(hV A ha).1,he,hb,
    fun a hm => lo _ (Finset.mem_image_of_mem _ hm),hn,hu,hot,?_⟩
  · intro i j h
    have f := he i
    rw [h,he j] at f
    by_contra ne
    have l := congrFun f j
    simp [unitVec,Ne.symm ne] at l
  · intro i h
    have f := he i
    rw [h,sub_self,map_zero] at f
    have l := congrFun f i
    simp [unitVec] at l
  intro i
  apply Int.natCast_inj.mp
  rw [Nat.cast_sum,Nat.cast_mul]
  simp only [Nat.cast_mul]
  exact eq i

theorem produce : Produce := by
  intro u T hT
  obtain ⟨G,H,hd,hs⟩ := common_fan _ (hT.image (powerZ (dimQ u)))
  exact ⟨rowsOf G,rows_legal H,assemble H hd hs (rows_exact H),
    G,H,hd,hs,rows_once H,rows_exact H,rows_bound H⟩
end Combine

section Observations
variable {K : Type} [Field K]
lemma supported (α : K) {m : ℕ} {p : Poly} (hf : Fits m p) :
    ∀ b ∈ (readP α p).support, ∀ i, m ≤ i → b i = 0 := by
  induction p with
  | nil => rw [show R31Atlas59.readP α [] = 0 from rfl,MvPolynomial.support_zero]; simp
  | cons a p ih =>
    intro b hb i hi
    change b ∈ (MvPolynomial.monomial (expo a.1) (a.2.eval α) + readP α p).support at hb
    rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with ha|h
    · obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
      rw [expo_apply,List.count_eq_zero.mpr (fun e => (not_lt.mpr hi)
        ((hf a List.mem_cons_self).1 i e))]
    exact ih (fun t ht => hf t (List.mem_cons_of_mem _ ht)) b h i hi

lemma graph_live [NumberField K] {σ : K →+* ℂ} {α : K} (hi : InputData σ α q) :
    readP α (graphP q) ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,der,_⟩ := hi.basis
  intro e
  rw [e,map_zero] at der
  exact zero_ne_one der

theorem observed_menu (proof : Produce) : Realize := by
  intro f a req
  let r := observed req
  let := r.fld
  let := r.nf
  have hn := graph_live r.input
  obtain ⟨W,hw,data,sp⟩ := proof (ask a) _ (MvPolynomial.support_nonempty.mpr hn)
  exact ⟨hn,supported r.α r.input.boundedGraph,W,hw,data,sp,R31Faces66.menu r.input W hw⟩

theorem to_newton (sol : Realize) (clear : Clearing) : NewtonStep := by
  intro f a away stuck req good
  obtain ⟨_,_,W,hw,data,_,_⟩ := sol f a req
  exact ⟨W,hw,clear f a away stuck req good W hw data⟩

theorem consumeFan (proof : Produce) : UseFan := by
  have sol := observed_menu proof
  refine ⟨sol,to_newton sol,?_⟩
  intro clear ro ch hs
  obtain ⟨roots,children,_⟩ := residual (criterion (to_newton sol clear))
  exact R31Shift66.application (roots.mpr ro) (children.mpr ch) hs

theorem realized : Realize := observed_menu produce
theorem application : Clearing → ResidualRoots → ResidualChildren → solveSpec → Application :=
  (consumeFan produce).2.2
end Observations

/- Exact rational halfspace description of the intermediate polytopes.
   x represents x/n. Only n > 0 is used. -/
def Inside (F : Finset (Cone d)) (n : ℤ) (x : Z d) :=
  ∀ A ∈ F, ∀ k, n * A.row k A.v ≤ A.row k x

lemma expose (H : Regular F) {n : ℤ} {x : Z d} (hx : Inside F n x) (l : Dual d) :
    ∃ A ∈ F, n * l A.v ≤ l x := by
  obtain ⟨A,ha,hl⟩ := H.cover l
  refine ⟨A,ha,?_⟩
  have t : 0 ≤ l (x - n • A.v) := by
    apply cone_pos hl
    intro i
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_nonneg.mpr (hx A ha i)
  rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at t

theorem exact_cut (H : Regular F) (ne : r ≠ s) (ha : A ∈ F) (inc : Both A r s)
    {n : ℤ} (hn : 0 < n) (x : Z d) :
    Inside (subdiv F r s) n x ↔
    Inside F (2*n) x ∧ n * (2 * (r+s) A.v + 1) ≤ (r+s) x := by
  constructor
  · intro hx
    have hg := regular_subdiv H ne
    constructor
    · intro B hb i
      obtain ⟨C,hc,le⟩ := expose hg hx (B.row i)
      obtain ⟨D,hd,hc⟩ := Finset.mem_biUnion.mp hc
      have t := (old_support H hb (show B.has (B.row i) from ⟨i,rfl⟩) hd hc).1
      rw [show 2*n * B.row i B.v = n * (2 * B.row i B.v) by ring]
      exact (mul_le_mul_of_nonneg_left t hn.le).trans le
    obtain ⟨C,hc,le⟩ := expose hg hx (r+s)
    obtain ⟨D,hd,hc⟩ := Finset.mem_biUnion.mp hc
    exact (mul_le_mul_of_nonneg_left (new_support H ha inc hd hc).1 hn.le).trans le
  rintro ⟨hx,cutlow⟩ C hc k
  obtain ⟨B,hb,hc⟩ := Finset.mem_biUnion.mp hc
  have old (t : Dual d) (ht : B.row k = t) (eq : t C.v = 2 * t B.v) :
      n * t C.v ≤ t x := by
    subst t
    rw [eq,show n * (2 * B.row k B.v) = 2*n * B.row k B.v by ring]
    exact hx B hb k
  rcases mem_kids.mp hc with ⟨_,rfl⟩|⟨i,j,h,p,rfl⟩
  · change n * B.row k (twice B).v ≤ B.row k x
    apply old _ rfl
    change B.row k (B.v + B.v) = _
    rw [map_add,two_mul]
  rw [cut_row]
  by_cases eq : k = i
  · rw [ite_eq_left eq,cut_sum p,cut_level h p]
    have same : (r+s) B.v = (r+s) A.v := by
      rw [LinearMap.add_apply,LinearMap.add_apply,same_level H hb (side_both p).1 ha inc.1,
        same_level H hb (side_both p).2 ha inc.2]
    rw [same]
    exact cutlow
  rw [ite_eq_right eq]
  apply old _ rfl
  change B.row k (B.v + (B.v + B.edge i)) = _
  rw [map_add,map_add,coord,ite_eq_right eq]
  omega

/-- Homogeneous rational segment test, with the first endpoint integral.
    A point passing this test must be one of the listed vertices. -/
def Extreme (F : Finset (Cone d)) (n : ℤ) (x : Z d) : Prop :=
  Inside F n x ∧ ∀ (v : Z d) (a b : ℤ), 0 < a → 0 < b → 0 < b*n-a →
    Inside F 1 v → Inside F (b*n-a) (b • x - a • v) → x = n • v

lemma extreme_at (H : Regular F) (ha : A ∈ F) {n : ℤ} (hn : 0 < n) :
    Extreme F n (n • A.v) := by
  constructor
  · intro B hb i
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.lower B hb A ha i) hn.le
  intro v a b hp _ _ hv hx
  have e : v = A.v := by
    apply A.N.injective
    funext i
    change A.row i v = A.row i A.v
    have low := hv A ha i
    have high := hx A ha i
    rw [map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at high
    nlinarith
  rw [e]

theorem exact_vertices (H : Regular F) {n : ℤ} (hn : 0 < n) (x : Z d) :
    Extreme F n x ↔ ∃ A ∈ F, x = n • A.v := by
  constructor
  · rintro ⟨hx,extreme⟩
    obtain ⟨B,hb⟩ := H.exists
    let z : ↥F → Z d := fun C => C.val.v
    let V : Cone d → ↥F := fun A => if h : A ∈ F then ⟨A,h⟩ else ⟨B,hb⟩
    have eq (A) (ha : A ∈ F) : z (V A) = A.v := by simp [z,V,ha]
    have iffFeas (m : ℤ) (y : Z d) : Feas F z V m y ↔ Inside F m y := by
      constructor
      · intro hy A ha i
        have h := hy (A,i) (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
        change 0 ≤ A.row i y - m * A.row i (z (V A)) at h
        rwa [eq A ha,sub_nonneg] at h
      rintro hy ⟨A,i⟩ hp
      have ha := (Finset.mem_product.mp hp).1
      change 0 ≤ A.row i y - m * A.row i (z (V A))
      rw [eq A ha,sub_nonneg]
      exact hy A ha i
    have hz (j : ↥F) : Feas F z V 1 (z j) := by
      rw [iffFeas]
      intro C hc i
      rw [one_mul]
      exact H.lower C hc j.val j.property i
    have feas := (iffFeas n x).mpr hx
    obtain ⟨A,ha,tight⟩ := active_vertex H hz hn feas
    refine ⟨A,ha,?_⟩
    rw [← eq A ha]
    by_contra ne
    obtain ⟨a,b,ap,bp,hp,hy,_⟩ := peel H hz hn feas (V A) tight ne
    exact ne (extreme _ a b ap bp hp ((iffFeas _ _).mp (hz _)) ((iffFeas _ _).mp hy))
  rintro ⟨A,ha,rfl⟩
  exact extreme_at H ha hn

/-- In particular every real linear cost restricted to the lattice is covered. -/
theorem real_cover (H : Regular F) (l : Z d →+ ℝ) :
    ∃ A ∈ F, ∀ i, 0 ≤ l (A.edge i) := by
  obtain ⟨A,ha,h⟩ := Finset.exists_min_image F (fun A => l A.v) H.exists
  refine ⟨A,ha,?_⟩
  intro i
  obtain ⟨B,hb,k,hk,e⟩ := neighbor H ha i
  have t := congrArg l e
  rw [map_sub,map_zsmul,zsmul_eq_mul] at t
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  exact nonneg_of_mul_nonneg_right (t ▸ sub_nonneg.mpr (h B hb)) hp

lemma same_points (H : Regular F) (ha : A ∈ F) (hb : B ∈ F) (e : A.v = B.v) :
    pointSet A ⊆ pointSet B := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact Finset.mem_insert.mpr (.inl e)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj⟩ := H.tight A ha B hb i (by rw [e])
  have eq : A.edge i = B.edge j := by
    apply B.N.injective
    funext k
    change B.row k (A.edge i) = B.row k (B.edge j)
    obtain ⟨l,hl⟩ := H.tight B hb A ha k (by rw [e])
    rw [coord B k j,← hl,coord]
    have iff : l = i ↔ k = j := by
      constructor
      · intro h; exact unique_row _ (hl.symm.trans ((congrArg A.row h).trans hj.symm))
      intro h; exact unique_row _ (hl.trans ((congrArg B.row h).trans hj))
    simp [iff]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [e,eq]⟩)

theorem sparse_bound (H : Regular F) :
    (rowsOf F).length ≤ (F.image Cone.v).card * (d+1) := by
  let U := F.image Cone.v
  let P := fun v => (F.filter (fun A => A.v = v)).biUnion pointSet
  have sub : F.biUnion pointSet ⊆ U.biUnion P := by
    intro x hx
    obtain ⟨A,ha,hm⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨A.v,Finset.mem_image_of_mem _ ha,
      Finset.mem_biUnion.mpr ⟨A,Finset.mem_filter.mpr ⟨ha,rfl⟩,hm⟩⟩
  have e := List.toFinset_card_of_nodup (rows_once H)
  rw [rows_exact H,List.length_map] at e
  rw [← e]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _v ∈ U, (d+1) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hv
      have sub' : P B.v ⊆ pointSet B := by
        intro y hy
        obtain ⟨A,ha,hm⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨ha,eq⟩ := Finset.mem_filter.mp ha
        exact same_points H ha hb eq hm
      exact (Finset.card_le_card sub').trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _))
    _ = _ := by simp [U]

/-- The public theorem keeps the single row list outside every pivot choice. -/
theorem fan (u : Request) (T : Finset Power) (ne : T.Nonempty) :
    ∃ G : Finset (Cone (dimQ u)), Regular G ∧ Common G (delta (dimQ u)) ∧
      Common G (T.image (powerZ (dimQ u))) ∧ Legal u (rowsOf G) ∧
      (rowsOf G).length ≤ (G.image Cone.v).card * (dimQ u+1) ∧
      Data u T (rowsOf G) := by
  obtain ⟨G,H,hd,hs⟩ := common_fan _ (ne.image (powerZ (dimQ u)))
  exact ⟨G,H,hd,hs,rows_legal H,sparse_bound H,assemble H hd hs (rows_exact H)⟩

end R31Fan67
end
