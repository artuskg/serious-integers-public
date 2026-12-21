import R31HistoryApply70
import R31SevenApply70
import Refine70Apply

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Resolve71.Freeze
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31Image68 R31Model69 R31Histories70

def Target : Prop :=
  R31Image68.Freeze.RootsLiteral @AtResolution ∧
  R31Image68.Freeze.ChildrenLiteral @AtResolution

theorem exactType : Target ↔ OnRoots @AtResolution ∧ OnChildren @AtResolution := Iff.rfl

def Result : Prop :=
  R31Seven70.Bounded ∧ R31Rows69.Need ∧ R31Plane68.SurfaceInput ∧
  R31Plane68.Outside ∧ SkolemPositivity.Statement ∧ R31ShiftFreeze66.Full

def Consumer : Prop := Target → R31Seven70.Guarded @R31Seven70.Incidence →
  R31Refine70.Bridge → solveSpec → Result

theorem consume (h : Target) (g : R31Seven70.Guarded @R31Seven70.Incidence)
    (b : R31Refine70.Bridge) (s : solveSpec) : Result :=
  R31Seven70.Apply.fullUse g (R31Histories70.roots h.1) (R31Histories70.children h.2)
    (R31Refine70.supplyOfBridge b) s

/-- Both tests use the same affine chart, its own fraction field and two rational residues.
The test at the kernel itself forces the passing set to have the stated size condition. -/
def AtPoint {A : Type} [CommRing A] [Algebra ℚ A] (d : ℕ) (Z : Ideal A → Prop)
    (hit : Prop) : Prop :=
  ∃ ρ : A →+* ℚ, Function.Surjective ρ ∧ (Z (RingHom.ker ρ) ↔ hit) ∧
    ∃ (x : Fin d → A) (I : Finset (Fin d)), Parameters ℚ ρ x ∧
      (∀ i ∈ I, ρ (x i) = 0 ∧ PrimeHere ρ (x i)) ∧
      (∀ (P : Ideal A) [P.IsPrime], P ≤ RingHom.ker ρ → (Z P ↔ ∃ i ∈ I, x i ∈ P)) ∧
      (I.Nonempty ↔ hit) ∧ (I = ∅ ↔ ¬ hit)

def Legal : Prop :=
  ∃ q : Request, dimQ q = 4 ∧ Isolates (fieldQ q) 0 ∧
    ∃ _ : IsDomain (Laurent (0:ℚ) q),
    let t := algebraMap (Laurent (0:ℚ) q) (FractionRing (Laurent (0:ℚ) q))
    letI := (t.comp (scalar (0:ℚ) q)).toAlgebra
    let H : ℕ → Laurent (0:ℚ) q := fun _ => 1
    let e := pairMap t 1 H (0,0)
    let c := fun j => e.rangeRestrict (colVar ℚ 1 (dimQ q+1) j)
    let Z := R31Histories70.support (0:ℚ) q (0,0) c
    Cover 1 H ∧ H 0 ≠ 0 ∧ ChartTest t 1 H (0,0) ∧
      AtPoint (dimQ q) Z True ∧ AtPoint (dimQ q) Z False

theorem legal : Legal := by
  obtain ⟨code,hc⟩ := isolate (show IsAlgebraic ℤ (0:ℂ) from
    (isIntegral_zero : IsIntegral ℤ (0:ℂ)).isAlgebraic)
  let q : Request := ((Checks.cornerQ code).1,[],4,([],atom 1),0)
  have iso : Isolates (fieldQ q) ((algebraMap ℚ ℂ) 0) := by rw [map_zero]; exact hc
  have hd : 0 < dimQ q := by change 0 < 4; decide
  have hz : readP (0:ℚ) q.2.2.2.1.1 = 0 := rfl
  let := domain iso
  refine ⟨q,rfl,hc,inferInstance,?_⟩
  let F := FractionRing (Laurent (0:ℚ) q)
  let t := algebraMap (Laurent (0:ℚ) q) F
  let : Algebra ℚ F := (t.comp (scalar (0:ℚ) q)).toAlgebra
  let e := pairMap t 1 (fun _ => 1) (0,0)
  let c := fun j => e.rangeRestrict (colVar ℚ 1 (dimQ q+1) j)
  let Z := R31Histories70.support (0:ℚ) q (0,0) c
  have inj : Function.Injective t := IsFractionRing.injective _ _
  have test := coordinateTest iso hd hz (0,0) (Nat.succ_pos _) t inj
  have cr : Crosses ℚ (dimQ q) Z := test
  obtain ⟨g,ge⟩ := chartCoordinates iso t inj (fun _ => rfl) (0,0) (Nat.succ_pos _)
  have point (b : ℚ) (hit : Prop) (hb : b = 0 ↔ hit) : AtPoint (dimQ q) Z hit := by
    let ρ := (MvPolynomial.eval (fun _ : Fin (dimQ q) => b)).comp g.symm.toRingEquiv.toRingHom
    have onto : Function.Surjective ρ := fun a => ⟨g (C a),by simp [ρ]⟩
    have val (i) (hi : i < dimQ q+1) : ρ (c i) = if i = 0 then 1 else b := by
      have eq : g (affineCoord ℚ (dimQ q) i) = c i := by simpa [c,e] using ge i hi
      rw [← eq]
      cases i with
      | zero => simp [affineZero]
      | succ j =>
        let l : Fin (dimQ q) := ⟨j,Nat.lt_of_succ_lt_succ hi⟩
        rw [show j+1 = l.val+1 from rfl,affineSucc]
        simp [ρ]
    have kp : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
    have iff : Z (RingHom.ker ρ) ↔ hit := by
      rw [show Z _ ↔ _ from shiftSupport iso hd hz (0,0) c (RingHom.ker ρ),← hb]
      constructor
      · rintro ⟨i,hi,mem⟩
        have h := RingHom.mem_ker.mp mem
        rw [val i hi] at h
        split at h
        · exact (one_ne_zero h).elim
        exact h
      intro h
      refine ⟨1,Nat.succ_lt_succ hd,RingHom.mem_ker.mpr ?_⟩
      rw [val 1 (Nat.succ_lt_succ hd),ite_eq_right one_ne_zero,h]
    obtain ⟨x,I,hx,hI,eq⟩ := cr.2 ℚ ρ onto
    have ne : I.Nonempty ↔ hit := by
      rw [← iff,eq _ le_rfl]
      exact ⟨fun ⟨i,hi⟩ => ⟨i,hi,RingHom.mem_ker.mpr (hI i hi).1⟩,fun ⟨i,hi,_⟩ => ⟨i,hi⟩⟩
    exact ⟨ρ,onto,iff,x,I,hx,hI,eq,ne,by rw [← ne,Finset.not_nonempty_iff_eq_empty]⟩
  refine ⟨?_,one_ne_zero,test,point 0 True (by simp),point 1 False (by simp)⟩
  intro M hm
  exact ⟨0,by decide,M.ne_top_iff_one.mp hm.ne_top⟩

open R31Model69.Tests in
def Near : Prop := splitTest ∧ ¬ Crosses ℚ 2 (fun J : Ideal P => cone ∈ J)

theorem near : Near := ⟨R31Model69.Tests.noDescent,Checks.conjugateFails⟩

/-- Cover does not license division at every bounded row. -/
def Boundary : Prop :=
  ∀ {K F : Type} [Field K] [Field F] {α : K} {q : Request}
    (t : Laurent α q →+* F),
    letI := (t.comp (scalar α q)).toAlgebra
    let H : ℕ → Laurent α q := fun i => if i = 0 then 0 else 1
    let e := pairMap t 2 H (0,0)
    Cover 2 H ∧ H 0 = 0 ∧ H 1 ≠ 0 ∧
      e.rangeRestrict (rowVar K 2 (dimQ q+1) 0) ≠ 1 ∧
      e (rowVar K 2 (dimQ q+1) 1) * t (H 0) ≠ t (H 1)

theorem boundary : Boundary := by
  intro K F k f α q t H e
  let : Algebra K F := (t.comp (scalar α q)).toAlgebra
  have nz : (1 : Laurent α q) ≠ 0 := fun h => one_ne_zero (by
    simpa only [map_one,map_zero] using congrArg t h : (1:F) = 0)
  refine ⟨?_,rfl,nz,?_,?_⟩
  · intro M hm
    exact ⟨1,by decide,M.ne_top_iff_one.mp hm.ne_top⟩
  · intro eq
    have h := congrArg (fun z : e.range => (z : F)) eq
    change e (rowVar K 2 (dimQ q+1) 0) = 1 at h
    simp [e,pairMap,rowVar,H] at h
  simp [H]

theorem controls : Legal ∧ Near ∧ Boundary := ⟨legal,near,boundary⟩
end R31Resolve71.Freeze
end
