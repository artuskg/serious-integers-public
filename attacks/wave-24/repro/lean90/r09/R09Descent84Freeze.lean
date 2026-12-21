import R09Swap80Apply

/-! Frozen statement and finite controls. All edges and twists use the inherited
destination convention. The two removed fields occur only on the output side
or in the explicit comparison with the old interface. -/
namespace R09Descent84
open R09Swap80
set_option maxHeartbeats 4000000

section
variable {G : Type} [Group G] (ρ : G →* P) (w s x : G → W)

def Trans : Prop := ∀ i : Fin 3, ∃ g, ρ g 0 = i

def Test : Prop := ∀ g, ρ g 0 = 0 → coord (w g) 0 = 0 →
  coord (s g) 0 = coord (x g) 0

def Factor : Prop := ∃ e : F, ∀ g, ρ g 0 = 0 →
  coord (s g) 0 + coord (x g) 0 = e * coord (w g) 0

def AddBit (χ : G → F) : Prop := ∀ g h, χ (g*h) = χ g + χ h

def ram (I : Set (Subgroup G)) : Set G := {g | ∃ H ∈ I, g ∈ H}

def Detects (I : Set (Subgroup G)) : Prop :=
  ∀ χ : G → F, AddBit χ → (∀ g ∈ ram I, χ g = 0) → ∀ g, χ g = 0

def Difference (f k : Co G) : Prop :=
  ∃! χ : G → F, AddBit χ ∧ ∀ g v, f g v + k g v = χ g

def Laws : Prop :=
  (Trans ρ → ∀ a b d : G → W, One ρ a → One ρ b → One ρ d →
    (Test ρ a b d → Factor ρ a b d) ∧ (ModEdge ρ a b d ↔ Test ρ a b d)) ∧
  (∀ I : Set (Subgroup G), Subgroup.normalClosure (ram I) = ⊤ → Detects I) ∧
  (∀ (a d : G → W) (f k : Co G), Coc ρ a f → Coc ρ a k → Edges f d → Edges k d →
    Difference f k ∧ ∀ I : Set (Subgroup G), Detects I →
      (∀ H ∈ I, ∃ A, Fixed ρ a H A) → (∀ H ∈ I, On ρ a H f) →
      (∀ H ∈ I, On ρ a H k) → f = k) ∧
  (∀ (a : G → W) H f T, On ρ a H f → On ρ a H (f + delta ρ a T))
end

section
variable {V D G : Type} [AddCommGroup V] [Module F V] [AddCommGroup D] [Module F D]
  [Group G] {M : Marks V D} {ρ : G →* P}

structure Input (M : Marks V D) (ρ : G →* P) where
  tr : V → G → W
  rep : V → V → Co G
  inertia : Set (Subgroup G)
  c : G
  invol : c*c = 1
  one : ∀ m, One ρ (tr m)
  finiteFix : ∀ H ∈ inertia, ∀ m, ∃ A, Fixed ρ (tr m) H A
  realFix : ∀ m, ∃ A, move ρ (tr m) c A = A
  raw : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n →
    Coc ρ (tr m) (rep m n) ∧ (∀ g, plane (rep m n g)) ∧
    (∀ H ∈ inertia, On ρ (tr m) H (rep m n))
  realEval : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → ∀ A, move ρ (tr m) c A = A →
    rep m n c A = M.ev m (M.q m n)
  trans : Trans ρ
  detects : Detects inertia
  test : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → ∀ s,
    One ρ s → Edges (rep m n) s → Test ρ (tr m) s (tr n)

structure Fields (N : Input M ρ) : Prop where
  restrictKer : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → ∀ s,
    One ρ s → Edges (N.rep m n) s → ModEdge ρ (N.tr m) s (N.tr n)
  inject : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → ∀ f,
    Coc ρ (N.tr m) f → (∀ H ∈ N.inertia, On ρ (N.tr m) H f) → Edges f (N.tr n) →
    ∃ T, f = N.rep m n + delta ρ (N.tr m) T

def pack (N : Input M ρ) (h : Fields N) : Bridge M ρ :=
  ⟨N.tr, N.rep, N.inertia, N.c, N.invol, N.one, N.finiteFix, N.realFix, N.raw,
    h.restrictKer, h.inject, N.realEval⟩

def Same (N : Input M ρ) (L : Bridge M ρ) : Prop :=
  L.tr = N.tr ∧ L.rep = N.rep ∧ L.inertia = N.inertia ∧ L.c = N.c

theorem projections (N : Input M ρ) (h : Fields N) : Same N (pack N h) :=
  ⟨rfl, rfl, rfl, rfl⟩

def Recovery (M : Marks V D) (ρ : G →* P) : Prop :=
  (∀ N : Input M ρ, Fields N) ∧
  (∀ L : Bridge M ρ, Trans ρ → Detects L.inertia →
    ∃ (N : Input M ρ) (h : Fields N), Same N L ∧ pack N h = L)

variable [Fintype V] [Finite G]

def Output (N : Input M ρ) (L : Bridge M ρ) : Prop :=
  Same N L ∧ (∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → PairResult L m n) ∧ Result M

theorem consume (N : Input M ρ) (h : Fields N) : Output N (pack N h) :=
  ⟨projections N h, R09Swap80.applied V D G M ρ (pack N h)⟩
end

def Target : Prop :=
  (∀ (G : Type) [Group G] [Finite G] (ρ : G →* P), Laws ρ) ∧
  (∀ (V D G : Type) [AddCommGroup V] [Module F V] [AddCommGroup D] [Module F D]
    [Group G] [Finite G] (M : Marks V D) (ρ : G →* P), Recovery M ρ)

def Rival : Prop :=
  ∀ (V D G : Type) [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup D] [Module F D]
    [Group G] [Finite G] (M : Marks V D) (ρ : G →* P) (N : Input M ρ) (h : Fields N),
    Output N (pack N h)

def Consumer : Prop :=
  ∀ (V D G : Type) [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup D] [Module F D]
    [Group G] [Finite G] (M : Marks V D) (ρ : G →* P) (N : Input M ρ),
    ∃ L : Bridge M ρ, Output N L

theorem rival : Rival := by
  intro V D G _ _ _ _ _ _ _ M ρ N h
  exact consume N h

theorem adapter (h : Target) : Consumer := by
  intro V D G _ _ _ _ _ _ _ M ρ N
  exact ⟨_, rival V D G M ρ N ((h.2 V D G M ρ).1 N)⟩

namespace Examples
open R09Swap80.Controls

def marks : Marks W F := model 0
def shift (m : W) (p : P) := m + act p m

theorem marksData :
    (∀ m n, marks.q m n = dot m n) ∧ (∀ m, marks.ev m = 0) ∧
    (∀ m, m ≠ 0 → ∀ n, marks.q m n = 0 ↔ n = 0 ∨ n = m) ∧
    A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧ marks.q A B = 1 :=
  ⟨fun _ _ => rfl, fun _ => rfl, marks.kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

theorem transP : Trans r := fun i => ⟨Equiv.swap 0 i, Equiv.swap_apply_left _ _⟩

theorem shiftOne : ∀ m, One r (shift m) := by
  unfold R09Swap80.One
  decide +kernel

theorem shiftFix : ∀ m, Fixed r (shift m) ⊤ m :=
  fun m g _ => (by decide +kernel : ∀ a p, move r (shift a) p a = a) m g

theorem zeroBit : ∀ m g, r g 0 = 0 → coord (shift m g) 0 = 0 := by decide +kernel

theorem slopeZero (s : P → W) (he : Edges 0 s) (g : P) : s g = 0 := by
  have h0 := he g 0 0
  have h1 := he g 0 1
  simp [coord] at h0 h1
  exact Prod.ext h0.symm h1.symm

theorem topDetect : Detects ({⊤} : Set (Subgroup P)) :=
  fun _ _ h g => h g ⟨⊤, rfl, Subgroup.mem_top _⟩

def legal : Input marks r where
  tr := shift
  rep := fun _ _ => 0
  inertia := {⊤}
  c := 1
  invol := one_mul _
  one := shiftOne
  finiteFix := fun H _ m => ⟨m, fun g _ => shiftFix m g (Subgroup.mem_top _)⟩
  realFix := fun m => ⟨m, shiftFix m 1 (Subgroup.mem_top _)⟩
  raw := by
    intro _ _ _ _ _
    refine ⟨?_, ?_, fun _ _ => ⟨0, ?_⟩⟩
    · simp [Coc]
    · simp [plane]
    · simp [delta]
  realEval := by simp [marks, model]
  trans := transP
  detects := topDetect
  test := by
    intro m n _ _ _ s _ he g hg _
    rw [slopeZero s he g, zeroBit n g hg]
    rfl

/-- Direct validation of this model alone. No general recovery theorem is assumed. -/
theorem modelFields : Fields legal := by
  constructor
  · intro m n _ _ _ s _ he
    refine ⟨n, 0, fun g => ?_⟩
    rw [slopeZero s he g]
    change (0 : W) = shift n g + (act g n + n) + (0 : F) • shift m g
    rw [zero_smul, add_zero]
    exact (by decide +kernel : ∀ a b : W, 0 = a + b + (b + a)) _ _
  · intro m n _ _ _ f _ ho _
    obtain ⟨T,hT⟩ := ho ⊤ rfl
    refine ⟨T, ?_⟩
    change f = 0 + delta r (shift m) T
    rw [zero_add]
    exact funext fun g => funext (hT g (Subgroup.mem_top _))

theorem actual : PairResult (pack legal modelFields) A B ∧ Result marks := by
  obtain ⟨_,pairs,res⟩ := consume legal modelFields
  obtain ⟨_,_,_,ha,hb,hab,_⟩ := marksData
  exact ⟨pairs A B ha hb hab, res⟩

/-- The semidirect product with the destination action. -/
structure Aff where
  a : W
  p : P

instance affGroup : Group Aff where
  mul g h := ⟨g.a + act g.p h.a, g.p*h.p⟩
  one := ⟨0,1⟩
  inv g := ⟨act g.p⁻¹ g.a, g.p⁻¹⟩
  mul_assoc := by
    rintro ⟨a,p⟩ ⟨b,q'⟩ ⟨d,k⟩
    exact congrArg₂ Aff.mk
      ((by decide +kernel : ∀ (p q' : P) (a b d : W),
        a + act p b + act (p*q') d = a + act p (b + act q' d)) p q' a b d)
      (mul_assoc p q' k)
  one_mul := by
    rintro ⟨a,p⟩
    exact congrArg₂ Aff.mk ((by decide +kernel : ∀ a, 0 + act 1 a = a) a) (one_mul p)
  mul_one := by
    rintro ⟨a,p⟩
    exact congrArg₂ Aff.mk ((by decide +kernel : ∀ a p, a + act p 0 = a) a p) (mul_one p)
  inv_mul_cancel := by
    rintro ⟨a,p⟩
    exact congrArg₂ Aff.mk ((by decide +kernel : ∀ b : W, b+b = 0) (act p⁻¹ a))
      (inv_mul_cancel p)

instance affFinite : Finite Aff :=
  Finite.of_injective (fun g => (g.a,g.p)) (by
    rintro ⟨a,p⟩ ⟨b,k⟩ h
    exact congrArg₂ Aff.mk (congrArg Prod.fst h) (congrArg Prod.snd h))

def proj : Aff →* P where
  toFun := Aff.p
  map_one' := rfl
  map_mul' := fun _ _ => rfl

def pure : Aff := ⟨(1,0),1⟩

theorem nonzero :
    Trans proj ∧ One proj Aff.a ∧ One proj 0 ∧ Test proj Aff.a Aff.a 0 ∧
    ModEdge proj Aff.a Aff.a 0 ∧ proj pure 0 = 0 ∧ coord pure.a 0 = 1 ∧
    (∀ t e, (∀ g : Aff, g.a = (0 : W) + (act (proj g) t + t) + e • g.a) → e = (1 : F)) ∧
    ¬ (∃ t, ∀ g : Aff, g.a = act (proj g) t + t) := by
  refine ⟨fun i => ⟨⟨0, Equiv.swap 0 i⟩, Equiv.swap_apply_left _ _⟩,
    fun _ _ => rfl, ?_, fun _ _ h => h, ⟨0, 1, ?_⟩, rfl, rfl, ?_, ?_⟩
  · exact fun g _ => (by decide +kernel : ∀ p, (0 : W) = 0 + act p 0) (proj g)
  · intro g
    change g.a = (0 : W) + (act (proj g) 0 + 0) + (1 : F) • g.a
    rw [one_smul, (by decide +kernel : ∀ p, act p 0 = 0) (proj g)]
    simp
  · intro t e h
    exact (by decide +kernel : ∀ (y : W) (z : F),
      pure.a = (0 : W) + (act (proj pure) y + y) + z • pure.a → z = 1) t e (h pure)
  · rintro ⟨t,ht⟩
    exact (by decide +kernel : ∀ y, pure.a ≠ act (proj pure) y + y) t (ht pure)

def second (g : C) : W := (0, g.toAdd)

theorem missingTrans :
    ¬ Trans idP ∧ cc * cc = 1 ∧ cc ≠ 1 ∧ One idP 0 ∧ One idP second ∧
    Test idP 0 second 0 ∧ second cc = (0,1) ∧ ¬ ModEdge idP 0 second 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, negative.2.1, ?_, fun _ _ _ => rfl,
    rfl, ?_⟩
  · intro h
    obtain ⟨g,hg⟩ := h 1
    exact (by decide +kernel : ∀ k, idP k 0 ≠ 1) g hg
  · unfold R09Swap80.One
    decide +kernel
  · rintro ⟨t,e,h⟩
    exact (by decide +kernel : ∀ (y : W) (z : F),
      second cc ≠ (0 : W) + (act (idP cc) y + y) + z • (0 : W)) t e (h cc)

theorem missingDetection :
    ¬ Detects ({⊥} : Set (Subgroup C)) ∧ One idP 0 ∧
    Coc idP 0 neg ∧ Coc idP 0 0 ∧ Edges neg 0 ∧ Edges (0 : Co C) 0 ∧
    Fixed idP 0 ⊥ A ∧ On idP 0 ⊥ neg ∧ On idP 0 ⊥ 0 ∧
    (∀ v, neg cc v = 1) ∧ ¬ (∃ T, neg = 0 + delta idP 0 T) := by
  refine ⟨?_, negative.2.1, negative.2.2.1, ?_, ?_, ?_, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩,
    fun _ => rfl, ?_⟩
  · intro h
    have e := h Multiplicative.toAdd (fun _ _ => rfl) (by
      rintro g ⟨H,rfl,hg⟩
      rw [show g = 1 from hg]
      rfl) cc
    exact (by decide +kernel : cc.toAdd ≠ 0) e
  · simp [Coc]
  · unfold Edges
    decide +kernel
  · unfold Edges
    decide +kernel
  · exact fun g _ => negative.2.2.2.1 g (Subgroup.mem_top _)
  · intro g hg v'
    rw [show g = 1 from hg]
    simp [neg, delta]
  · simp [delta]
  · rintro ⟨T,h⟩
    rw [zero_add] at h
    have e := congrFun (congrFun h cc) A
    rw [zeroFix (negative.2.2.2.1 cc (Subgroup.mem_top _)) T] at e
    exact (by decide +kernel : neg cc A ≠ 0) e

theorem destination :
    (u*v)^3 = 1 ∧ u*v ≠ 1 ∧
    coord (act (u*v) A) 0 = coord A ((u*v)⁻¹ 0) ∧
    coord (act (u*v) A) 0 ≠ coord A ((u*v) 0) := by decide +kernel

/- Quantifier checks in isolation. These weakened alternatives deliberately
lack some of the hypotheses of Laws, as witnessed below. -/
abbrev K := C × C
def small : K →* P := 1
def step (g : K) : W := (g.1.toAdd, g.2.toAdd)
def varying (g : K) : W := g.2.toAdd • step g
def varyingBit (g : K) (_ : W) : F := g.1.toAdd * g.2.toAdd

theorem separateScalars :
    One small step ∧ ¬ One small varying ∧
    (∀ g, ∃ e : F, varying g = e • step g) ∧ ¬ ModEdge small step varying 0 := by
  refine ⟨?_, ?_, fun g => ⟨g.2.toAdd, rfl⟩, ?_⟩
  · unfold R09Swap80.One
    decide +kernel
  · unfold R09Swap80.One
    decide +kernel
  · rintro ⟨t,e,h⟩
    exact (by decide +kernel : ∀ (a : W) (z : F), ¬ ∀ g,
      varying g = (0 : W) + (act (small g) a + a) + z • step g) t e h

theorem separateAlignments :
    (∀ g, ∃ T, ∀ y, varyingBit g y = delta small step T g y) ∧
    ¬ Coc small step varyingBit ∧ ¬ (∃ T, varyingBit = delta small step T) := by
  have bad : ¬ Coc small step varyingBit := by
    unfold Coc
    decide +kernel
  refine ⟨fun g => ⟨fun y => g.2.toAdd * y.1, ?_⟩, bad, ?_⟩
  · exact (by decide +kernel : ∀ k y,
      varyingBit k y = delta small step (fun a => k.2.toAdd * a.1) k y) g
  · rintro ⟨T,h⟩
    exact bad (h.symm ▸ (actLaw separateScalars.1).2.2.2 T)

def folded (g : K) : W := (g.1.toAdd + g.2.toAdd, 0)
def localBit (g : K) (_ : W) : F := g.1.toAdd

theorem separateTwists :
    One small folded ∧ Coc small folded localBit ∧
    On small folded (MonoidHom.snd C C).ker localBit ∧
    On small folded (MonoidHom.fst C C).ker localBit ∧
    ¬ (∃ T, localBit = delta small folded T) := by
  refine ⟨?_, ?_, ⟨Prod.fst, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · unfold R09Swap80.One
    decide +kernel
  · unfold Coc
    decide +kernel
  · exact fun g hg => (by decide +kernel : ∀ k : K, k.2 = 1 → ∀ y,
      localBit k y = delta small folded Prod.fst k y) g (MonoidHom.mem_ker.mp hg)
  · exact fun g hg => (by decide +kernel : ∀ k : K, k.1 = 1 → ∀ y,
      localBit k y = delta small folded 0 k y) g (MonoidHom.mem_ker.mp hg)
  · rintro ⟨T,h⟩
    have e := congrFun (congrFun h (cc,cc)) A
    rw [zeroFix (by decide +kernel : move small folded (cc,cc) A = A) T] at e
    exact (by decide +kernel : localBit (cc,cc) A ≠ 0) e

end Examples
end R09Descent84
