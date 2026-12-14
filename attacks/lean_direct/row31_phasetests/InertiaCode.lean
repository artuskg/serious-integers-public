import row31_phasetests.EuclidCode
import row31_phasetests.Pivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

open Hermite Hermite.Sym

instance alg_diagFirst : Prog diagFirst := by
  unfold diagFirst
  code_proof

instance alg_allPairs : Prog allPairs := by
  unfold allPairs
  code_proof

instance alg_rest : Prog Sym.rest := by
  unfold Sym.rest
  code_proof

instance alg_tableOf : Prog tableOf := by
  unfold tableOf
  code_proof

instance alg_column : Prog column := by
  unfold column
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance alg_pivot : Prog pivot := by
  unfold pivot
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance alg_schur : Prog schur := by
  unfold schur
  code_proof

def pivotStep (f : Mat → Branch ℤ) (A : Mat) : Branch ℤ :=
  chain (pick A (diagFirst A.length ++ allPairs A.length)) fun m =>
    opt m (give 0) fun t =>
      chain (fsign (pivot A t.1 t.2)) fun s =>
        if s = 0 then give 0 else
          chain (f (tableOf (Sym.rest A.length t.1) (schur A t.1 t.2))) (fun r => give (s+r))

instance pivotStep_prog : Prog pivotStep := by
  unfold pivotStep
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance inertia_prog : Prog inertia := by
  have h : Prog (fun n => Nat.repeat pivotStep n (fun _ => give 0)) := by code_proof
  apply h.change
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat,ih]
    funext A k
    rw [inertia_step,pivotStep,chain]
    apply congrArg (pick A (diagFirst A.length ++ allPairs A.length))
    funext m
    rcases m with _|⟨i,j⟩
    · rfl
    · dsimp only [opt_some,nextPivot,chain]
      apply congrArg (fsign (pivot A i j))
      funext s
      split <;> rfl

instance signature_prog : Prog signature := by unfold signature; code_proof

def momentStep (a : Poly × Fin 3) (_ps : List (Poly × Fin 3))
    (f : Poly → Branch ℤ) (g : Poly) : Branch ℤ :=
  let s := a.2
  let p := a.1
  chain (if inv2 s 0 = 0 then give 0 else f g) fun x =>
    chain (if inv2 s 1 = 0 then give 0 else f (mul g p)) fun y =>
      chain (f (mul (mul g p) p)) fun z =>
        give (inv2 s 0 * x + inv2 s 1 * y + inv2 s 2 * z)

instance momentStep_prog : Prog momentStep := by
  unfold momentStep
  simp only [← Bool.cond_decide,d_eq]
  code_proof

instance moments_prog : Prog moments := by
  have h : Prog (fun t => recList (signature t) momentStep) := by code_proof
  apply h.change
  funext t ps
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    rw [recList,ih]
    funext g
    rw [moments,momentStep]
    by_cases ha : inv2 s 0 = 0 <;> by_cases hb : inv2 s 1 = 0 <;>
      simp only [ha,hb,↓reduceIte] <;> rfl

instance process_prog : Prog process := by
  have h : Prog (recList (give ([] : List (Poly × Fin 3))) (fun (a : Poly × Fin 3) _ r =>
      chain (trim a.1) fun p => chain r fun ps => give ((p,a.2)::ps))) := by code_proof
  apply h.change
  funext ps
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    rw [recList,ih,process]
    rfl

instance tail_prog : Prog tail := by
  have h : Prog (fun m : Bool => recList (give true) (fun (t : Poly × Fin 3) _ r =>
      chain (fsign (t.1.getLast?.getD (scalar 0))) fun a =>
        let b := if m && (t.1.length-1) % 2 == 1 then -a else a
        if b = node t.2 then r else give false)) := by
    simp only [← Bool.cond_decide,d_eq]
    code_proof
  apply h.change
  funext m ps
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨p,s⟩ := a
    rw [recList,ih,tail]
    rfl

end Row31.Machine
