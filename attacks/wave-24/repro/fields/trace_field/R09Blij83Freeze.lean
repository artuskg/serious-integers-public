import R09Trace80Apply

open scoped NumberField Matrix BigOperators nonZeroDivisors
open NumberField R09Trace80
namespace R09Blij83
noncomputable section

-- The common interface uses precisely the inherited scoped notation and coercions.
def PairingTrace : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : 𝓞 F →+ ℤ),
    Decomposition.Perfect t →
    ∃ w : 𝓞 F,
      (∀ x, parity (t (x^2) : Oct) = parity (t (x*w) : Oct)) ∧
      ∀ k : 𝓞 F, parity (t (k*w^2) : Oct) =
        ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit)

def DyadicPair : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FI F), I ≠ 0 →
    ∃ a ∈ I⁻¹, ∃ b ∈ I, ∃ u : 𝓞 F, a*b = 1+2*algebraMap (𝓞 F) F u

def NormParity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : 𝓞 F),
    IsSquare (Algebra.norm ℚ (algebraMap (𝓞 F) F (1+4*k))) →
    ((Algebra.trace ℤ (𝓞 F) k : ℤ) : Bit) = 0

def SignedComposition := DyadicPair → NormParity → PairingTrace → VanDerBlij → FieldGoal
def Target83 : Prop := VanDerBlij
def Guarded : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ β : F) (I : FI F),
    FiniteUnramified σ → β ≠ 0 → principal β * delta F = I^2 →
    sig (negatives β) = 0 → |sig (negatives (β*σ))| ≤ 4 → sig (negatives (β*σ)) = 0

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def form (G : Matrix ι ι ℤ) (x y : ι → ℤ) : ℤ :=
  ∑ i, ∑ j, x i * G i j * y j

def CharVec (G : Matrix ι ι ℤ) (w : ι → ℤ) : Prop :=
  ∀ x, (2 : ℤ) ∣ form G x x - form G x w

def inertia (s : κ → Bool) : ℤ :=
  ((Finset.univ.filter (fun i => s i = false)).card : ℤ) -
  ((Finset.univ.filter (fun i => s i = true)).card : ℤ)

/-- Actual congruence G = Cᵀ diag(signs) C over the reals, with C invertible. -/
def Congruent (G : Matrix ι ι ℤ) (s : κ → Bool) : Prop :=
  ∃ C : Matrix κ ι ℝ, Function.Bijective C.mulVec ∧
    ∀ i j, (G i j : ℝ) = ∑ k, (line (s k) : ℝ) * C k i * C k j

def MatrixLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ),
    G.IsSymm → IsUnit G.det → ∀ w, CharVec G w →
    ∀ (κ : Type) [Fintype κ] (s : κ → Bool), Congruent G s →
      (inertia s : Oct) = (form G w w : Oct)

def Comparison : Prop := MatrixLaw → VanDerBlij

theorem consumer (v : VanDerBlij) (a : SignedComposition) :
    (ArithmeticFactors → FieldGoal) ∧ (ArithmeticFactors → Guarded) ∧
    (DyadicPair → NormParity → PairingTrace → FieldGoal) :=
  ⟨fun f => arithmeticAssembly f v, fun f _ _ _ => fieldQuartic f v,
    fun d n p => a d n p v⟩

namespace Controls

def l (a : ℤ) : Matrix (Fin 1) (Fin 1) ℤ := !![a]
def hyp : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,0]
def sh : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;1,2]
def d (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a,0;0,a]
def both (b : Bool) : Fin 2 → Bool := fun _ => b
def split : Fin 2 → Bool := ![false,true]

theorem sq (n : ℤ) : (2 : ℤ) ∣ n*n-n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  exact (by decide : ∀ x : Bit, x*x-x = 0) _

theorem lineChar (a : ℤ) : CharVec (l a) (fun _ => 1) := by
  intro x
  obtain ⟨z,h⟩ := sq (x 0)
  refine ⟨z*a,?_⟩
  simp [form,l]
  linear_combination a * h

theorem lineReal (a : ℤ) (b : Bool) (t : ℝ) (ht : t ≠ 0)
    (he : (a : ℝ) = line b * t * t) : Congruent (l a) (fun _ : Fin 1 => b) := by
  refine ⟨!![t],⟨?_,?_⟩,?_⟩
  · intro x y h
    funext i
    fin_cases i
    simpa [Matrix.mulVec,dotProduct,ht] using congrFun h 0
  · intro y
    refine ⟨fun _ => y 0 / t,?_⟩
    ext i
    fin_cases i
    simp [Matrix.mulVec,dotProduct]
    field_simp
  · intro i j
    fin_cases i
    fin_cases j
    simpa [l] using he

theorem negative :
    (l (-1)).IsSymm ∧ IsUnit (l (-1)).det ∧ CharVec (l (-1)) (fun _ => 1) ∧
    Congruent (l (-1)) (fun _ : Fin 1 => true) ∧
    (inertia (fun _ : Fin 1 => true) : Oct) =
      (form (l (-1)) (fun _ => 1) (fun _ => 1) : Oct) := by
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl,by simp [l],
    lineChar _,lineReal _ _ 1 one_ne_zero (by norm_num [line]),?_⟩
  norm_num [inertia,form,l]

theorem plane (a : ℤ) (t : ℝ) (ht : t ≠ 0) (he : (a : ℝ) = 2*t) :
    Congruent !![(0 : ℤ),a;a,0] split := by
  refine ⟨!![t,1;t,-1],⟨?_,?_⟩,?_⟩
  · intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i
    · apply mul_left_cancel₀ ht
      change t * x 0 = t * y 0
      linarith
    · change x 1 = y 1
      linarith
  · intro y
    refine ⟨![(y 0+y 1)/(2*t),(y 0-y 1)/2],?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> field_simp <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two,line,split,he] <;> ring

theorem hyperbolic :
    hyp.IsSymm ∧ IsUnit hyp.det ∧ CharVec hyp 0 ∧ Congruent hyp split ∧
    inertia split = 0 ∧ form hyp 0 0 = 0 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by norm_num [hyp,Matrix.det_fin_two],?_,plane 1 (1/2) (by norm_num) (by norm_num),
    by decide,by simp [form]⟩
  intro x
  refine ⟨x 0 * x 1,?_⟩
  simp [form,hyp,Fin.sum_univ_two]
  ring

theorem shear :
    sh.IsSymm ∧ IsUnit sh.det ∧ CharVec sh ![0,1] ∧ Congruent sh (both false) ∧
    inertia (both false) = 2 ∧ form sh ![0,1] ![0,1] = 2 ∧
    sh = (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * !![1,1;0,1] ∧
    (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧ sh 0 1 ≠ 0 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by norm_num [sh,Matrix.det_fin_two],?_,?_,by decide,by norm_num [form,sh,Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [sh,Matrix.mul_apply,Fin.sum_univ_two],
    by norm_num [Matrix.det_fin_two],by decide⟩
  · intro x
    obtain ⟨z,hz⟩ := sq (x 0)
    refine ⟨z+x 0*x 1+x 1*x 1-x 1,?_⟩
    simp [form,sh,Fin.sum_univ_two]
    linarith
  · refine ⟨!![1,1;0,1],⟨?_,?_⟩,?_⟩
    · intro x y h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
      ext i
      fin_cases i <;> simp [h1]
      linarith
    · intro y
      refine ⟨![y 0-y 1,y 1],?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [sh,both,line,Fin.sum_univ_two]

theorem diagFacts (b : Bool) :
    (d (line b)).IsSymm ∧ (d (line b)).det = 1 ∧ CharVec (d (line b)) 1 ∧
    Congruent (d (line b)) (both b) ∧ form (d (line b)) 1 1 = 2 * line b := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by cases b <;> norm_num [d,line,Matrix.det_fin_two],?_,?_,?_⟩
  · intro x
    obtain ⟨z,hz⟩ := sq (x 0)
    obtain ⟨u,hu⟩ := sq (x 1)
    refine ⟨(z+u)*line b,?_⟩
    simp [form,d,Fin.sum_univ_two]
    linear_combination line b * hz + line b * hu
  · refine ⟨1,by rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec = id from funext Matrix.one_mulVec]; exact Function.bijective_id,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [d,both,Matrix.one_apply]
  · simp [form,d,Fin.sum_univ_two,two_mul]

/-- Determinant and norm mod four do not select the phase. -/
theorem rival :
    (d 1).det = (d (-1)).det ∧ CharVec (d 1) 1 ∧ CharVec (d (-1)) 1 ∧
    Congruent (d 1) (both false) ∧ Congruent (d (-1)) (both true) ∧
    (form (d 1) 1 1 : ZMod 4) = (form (d (-1)) 1 1 : ZMod 4) ∧
    (inertia (both false) : Oct) ≠ (inertia (both true) : Oct) := by
  obtain ⟨_,a,b,c,h⟩ := diagFacts false
  obtain ⟨_,a',b',c',h'⟩ := diagFacts true
  refine ⟨a.trans a'.symm,b,b',c,c',?_,by decide⟩
  change (form (d (line false)) 1 1 : ZMod 4) = (form (d (line true)) 1 1 : ZMod 4)
  rw [h,h']
  decide

theorem missingChar :
    (l 1).IsSymm ∧ IsUnit (l 1).det ∧ Congruent (l 1) (fun _ : Fin 1 => false) ∧
    ¬ CharVec (l 1) 0 ∧ (inertia (fun _ : Fin 1 => false) : Oct) ≠ (form (l 1) 0 0 : Oct) := by
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl,by simp [l],
    lineReal _ _ 1 one_ne_zero (by norm_num [line]),?_,?_⟩
  · intro h
    have H := h 1
    norm_num [form,l] at H
  · norm_num [form,inertia]
    decide

theorem missingUnit :
    (l 3).IsSymm ∧ ¬ IsUnit (l 3).det ∧ CharVec (l 3) 1 ∧
    Congruent (l 3) (fun _ : Fin 1 => false) ∧
    (inertia (fun _ : Fin 1 => false) : Oct) ≠ (form (l 3) 1 1 : Oct) := by
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl,
    by norm_num [l,Matrix.det_fin_one,Int.isUnit_iff],lineChar _,
    lineReal _ _ (Real.sqrt 3) (by positivity) ?_,?_⟩
  · simp [line,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · norm_num [inertia,form,l]
    decide

/-- Weight -i gives the real trace matrix with both off-diagonals equal to two. -/
theorem complexPlane :
    (-Complex.I).im ≠ 0 ∧
    (∀ x y : ℝ, 2*((-Complex.I)*((x : ℂ)+y*Complex.I)^2).re = 4*x*y) ∧
    Congruent !![(0 : ℤ),2;2,0] split ∧ inertia split = 0 := by
  refine ⟨by simp,?_,plane 2 1 one_ne_zero (by norm_num),by decide⟩
  intro x y
  simp [pow_two]
  ring

end Controls
end
end R09Blij83
#check R09Trace80.VanDerBlij
#print R09Trace80.VanDerBlij
#print axioms R09Trace80.VanDerBlij
#check R09Trace80.SelfDual
#print R09Trace80.SelfDual
#print axioms R09Trace80.SelfDual
#check R09Trace80.FieldGoal
#print R09Trace80.FieldGoal
#print axioms R09Trace80.FieldGoal
#check R09Trace80.arithmeticAssembly
#print R09Trace80.arithmeticAssembly
#print axioms R09Trace80.arithmeticAssembly
#check R09Trace80.fieldQuartic
#print R09Trace80.fieldQuartic
#print axioms R09Trace80.fieldQuartic
#check R09Blij83.PairingTrace
#print R09Blij83.PairingTrace
#print axioms R09Blij83.PairingTrace
#check R09Blij83.DyadicPair
#print R09Blij83.DyadicPair
#print axioms R09Blij83.DyadicPair
#check R09Blij83.NormParity
#print R09Blij83.NormParity
#print axioms R09Blij83.NormParity
#check R09Blij83.SignedComposition
#print R09Blij83.SignedComposition
#print axioms R09Blij83.SignedComposition
#check R09Blij83.Target83
#print R09Blij83.Target83
#print axioms R09Blij83.Target83
#check R09Blij83.Guarded
#print R09Blij83.Guarded
#print axioms R09Blij83.Guarded
#check R09Blij83.form
#print R09Blij83.form
#print axioms R09Blij83.form
#check R09Blij83.CharVec
#print R09Blij83.CharVec
#print axioms R09Blij83.CharVec
#check R09Blij83.inertia
#print R09Blij83.inertia
#print axioms R09Blij83.inertia
#check R09Blij83.Congruent
#print R09Blij83.Congruent
#print axioms R09Blij83.Congruent
#check R09Blij83.MatrixLaw
#print R09Blij83.MatrixLaw
#print axioms R09Blij83.MatrixLaw
#check R09Blij83.Comparison
#print R09Blij83.Comparison
#print axioms R09Blij83.Comparison
#check R09Blij83.consumer
#print R09Blij83.consumer
#print axioms R09Blij83.consumer
#check R09Blij83.Controls.sq
#print R09Blij83.Controls.sq
#print axioms R09Blij83.Controls.sq
#check R09Blij83.Controls.lineChar
#print R09Blij83.Controls.lineChar
#print axioms R09Blij83.Controls.lineChar
#check R09Blij83.Controls.lineReal
#print R09Blij83.Controls.lineReal
#print axioms R09Blij83.Controls.lineReal
#check R09Blij83.Controls.negative
#print R09Blij83.Controls.negative
#print axioms R09Blij83.Controls.negative
#check R09Blij83.Controls.plane
#print R09Blij83.Controls.plane
#print axioms R09Blij83.Controls.plane
#check R09Blij83.Controls.hyperbolic
#print R09Blij83.Controls.hyperbolic
#print axioms R09Blij83.Controls.hyperbolic
#check R09Blij83.Controls.shear
#print R09Blij83.Controls.shear
#print axioms R09Blij83.Controls.shear
#check R09Blij83.Controls.diagFacts
#print R09Blij83.Controls.diagFacts
#print axioms R09Blij83.Controls.diagFacts
#check R09Blij83.Controls.rival
#print R09Blij83.Controls.rival
#print axioms R09Blij83.Controls.rival
#check R09Blij83.Controls.missingChar
#print R09Blij83.Controls.missingChar
#print axioms R09Blij83.Controls.missingChar
#check R09Blij83.Controls.missingUnit
#print R09Blij83.Controls.missingUnit
#print axioms R09Blij83.Controls.missingUnit
#check R09Blij83.Controls.complexPlane
#print R09Blij83.Controls.complexPlane
#print axioms R09Blij83.Controls.complexPlane
