import Mathlib

/-! Frozen interface. Every bit is at the destination vertex. The coordinates of W are
the first two labels. A mark and an ordinary character are written in that order. -/
namespace R09Swap80
abbrev F := ZMod 2
abbrev W := F × F
abbrev P := Equiv.Perm (Fin 3)
abbrev Co (G : Type) := G → W → F

def coord (a : W) : Fin 3 → F := ![a.1, a.2, a.1 + a.2]
def edge : Fin 3 → W := ![(0,1), (1,0), (1,1)]
def dot (a b : W) : F := a.1 * b.2 + a.2 * b.1
def act (p : P) (v : W) : W := (coord v (p⁻¹ 0), coord v (p⁻¹ 1))
def lin (t v : W) : F := dot t v
def ind (v : W) : F := if v = 0 then 1 else 0
def plane (u : W → F) : Prop := u (0,0) + u (0,1) + u (1,0) + u (1,1) = 0
def affine (b : F) (s : W) (v : W) : F := b + dot s v
def swapBit {G : Type} (w x : G → W) (b : G → F) (g : G) := b g + dot (w g) (x g)
def form {G : Type} (b : G → F) (s : G → W) : Co G := fun g => affine (b g) (s g)
def Edges {G : Type} (f : Co G) (s : G → W) : Prop :=
  ∀ g v i, f g v + f g (v + edge i) = coord (s g) i

section
variable {G : Type} [Group G] (ρ : G →* P) (w : G → W)
def One : Prop := ∀ g h, w (g*h) = w g + act (ρ g) (w h)
def move (g : G) (v : W) : W := w g + act (ρ g) v
def back (g : G) (v : W) : W := act (ρ g)⁻¹ (v + w g)
def Coc (f : Co G) : Prop := ∀ g h v, f (g*h) v = f g v + f h (back ρ w g v)
def delta (T : W → F) : Co G := fun g v => T v + T (back ρ w g v)
def On (H : Subgroup G) (f : Co G) : Prop :=
  ∃ T, ∀ g ∈ H, ∀ v, f g v = delta ρ w T g v
def Fixed (H : Subgroup G) (A : W) : Prop := ∀ g ∈ H, move ρ w g A = A
def ModEdge (s x : G → W) : Prop :=
  ∃ (t : W) (e : F), ∀ g, s g = x g + (act (ρ g) t + t) + e • w g
def Aligned (x : G → W) (f : Co G) (T : W → F) (b : G → F) : Prop :=
  form b x = f + delta ρ w T ∧ Coc ρ w (form b x) ∧ Edges (form b x) x
def ActionLaw : Prop :=
  (∀ v, move ρ w 1 v = v) ∧ (∀ g h v, move ρ w (g*h) v = move ρ w g (move ρ w h v)) ∧
  (∀ g v, move ρ w g (back ρ w g v) = v ∧ back ρ w g (move ρ w g v) = v) ∧
  (∀ T, Coc ρ w (delta ρ w T))
def ChangeLaw : Prop :=
  (∀ t g, ∃ d, delta ρ w (lin t) g = affine d (act (ρ g) t + t)) ∧
  (∀ g, ∃ d, delta ρ w ind g = affine d (w g))
def RawLaw (f : Co G) : Prop :=
  ∃ b s, f = form b s ∧ One ρ s ∧ Edges f s ∧
    ∀ x, One ρ x → ModEdge ρ w s x → ∃ T b', Aligned ρ w x f T b'
def BitLaw (x : G → W) (b : G → F) : Prop :=
  ∀ g h, b (g*h) = b g + b h + dot (w g) (act (ρ g) (x h))
def LocalLaw (x : G → W) (b : G → F) : Prop :=
  ∀ (H : Subgroup G) A B, Fixed ρ w H A → Fixed ρ x H B →
    (∀ g ∈ H, w g = A + act (ρ g) A ∧ x g = B + act (ρ g) B ∧
      form (swapBit w x b) w g B = form b x g A) ∧
    (On ρ w H (form b x) → ∀ g ∈ H, ∀ v,
      form (swapBit w x b) w g v = delta ρ x (lin A) g v)
def SwapLaw (x : G → W) (b : G → F) : Prop :=
  BitLaw ρ w x b ∧ BitLaw ρ x w (swapBit w x b) ∧
  Coc ρ x (form (swapBit w x b) w) ∧ Edges (form (swapBit w x b) w) w ∧
  swapBit x w (swapBit w x b) = b ∧ LocalLaw ρ w x b
end

def Geometry : Prop :=
  (∀ u : Fin 3 → F, u 0 + u 1 + u 2 = 0 ↔ ∃! v, u = coord v) ∧
  (∀ a b, dot a b = coord a 0 * coord b 0 + coord a 1 * coord b 1 + coord a 2 * coord b 2) ∧
  (∀ a, dot a a = 0) ∧ (∀ a, (∀ b, dot a b = 0) → a = 0) ∧
  (∀ p v i, coord (act p v) i = coord v (p⁻¹ i)) ∧
  (∀ u, plane u ↔ ∃! z : F × W, u = affine z.1 z.2)
def Calculus : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* P) (w : G → W), One ρ w →
    ActionLaw ρ w ∧ ChangeLaw ρ w ∧
    (∀ f, Coc ρ w f → (∀ g, plane (f g)) → RawLaw ρ w f) ∧
    (∀ x b, One ρ x → Coc ρ w (form b x) → SwapLaw ρ w x b)

section
variable {V D G : Type} [AddCommGroup V] [Module F V] [AddCommGroup D] [Module F D]
/-- Embed the ordinary images in a common ambient D. Surjectivity is only onto each image. -/
structure Marks (V D : Type) [AddCommGroup V] [Module F V] [AddCommGroup D] [Module F D] where
  q : V → V →ₗ[F] D
  ev : V → D →ₗ[F] F
  kernel : ∀ m, m ≠ 0 → ∀ n, q m n = 0 ↔ n = 0 ∨ n = m

open scoped Classical in
noncomputable def sign (M : Marks V D) (m n : V) : F :=
  if m = 0 then 0 else M.ev m (M.q m n)

variable [Group G]
/-- Arithmetic interface. The uniqueness input is up to a global change of roots.
It has no evaluation or sign conclusion. The real input evaluates only the original
representatives. All primes use the same action, representatives and translations. -/
structure Bridge (M : Marks V D) (ρ : G →* P) where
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
  restrictKer : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → ∀ s,
    One ρ s → Edges (rep m n) s → ModEdge ρ (tr m) s (tr n)
  inject : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → ∀ f,
    Coc ρ (tr m) f → (∀ H ∈ inertia, On ρ (tr m) H f) → Edges f (tr n) →
    ∃ T, f = rep m n + delta ρ (tr m) T
  realEval : ∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → ∀ A, move ρ (tr m) c A = A →
    rep m n c A = M.ev m (M.q m n)

def PairResult {M : Marks V D} {ρ : G →* P} (L : Bridge M ρ) (m n : V) : Prop :=
  ∃ T b, Aligned ρ (L.tr m) (L.tr n) (L.rep m n) T b ∧
    SwapLaw ρ (L.tr m) (L.tr n) b ∧
    (∀ H ∈ L.inertia, On ρ (L.tr n) H (form (swapBit (L.tr m) (L.tr n) b) (L.tr m))) ∧
    (∃ U, form (swapBit (L.tr m) (L.tr n) b) (L.tr m) =
      L.rep n m + delta ρ (L.tr n) U) ∧
    (∀ A B, move ρ (L.tr m) L.c A = A → move ρ (L.tr n) L.c B = B →
      L.rep m n L.c A = L.rep n m L.c B)

def Result (M : Marks V D) [Fintype V] : Prop :=
  (∀ n, sign M 0 n = 0 ∧ sign M n 0 = 0) ∧
  ∃ S : V →ₗ[F] V →ₗ[F] F, (∀ m n, S m n = sign M m n) ∧
    (∀ m n, S m n = S n m) ∧ (∀ m, S m m = 0) ∧
    (∀ m, m ∈ LinearMap.ker S ↔ ∀ n, sign M m n = 0) ∧
    Nat.card {m : V // m ≠ 0 ∧ ∀ n, sign M m n = 0} =
      2 ^ Module.finrank F (LinearMap.ker S) - 1 ∧
    Even (Module.finrank F (LinearMap.range S)) ∧
    (Odd (Module.finrank F V) → 1 ≤ Nat.card {m : V // m ≠ 0 ∧ ∀ n, sign M m n = 0})
end

def Consumer : Prop :=
  ∀ (V D G : Type) [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup D] [Module F D]
    [Group G] [Finite G] (M : Marks V D) (ρ : G →* P) (L : Bridge M ρ),
    (∀ m n, m ≠ 0 → n ≠ 0 → m ≠ n → PairResult L m n) ∧ Result M

def Target : Prop := Geometry ∧ Calculus ∧ Consumer

theorem adapter (h : Target) : Consumer := h.2.2

/-! Private finite controls. -/
namespace Controls
def A : W := (1,1)
def B : W := (0,1)
def r : P →* P := MonoidHom.id _
def w (p : P) : W := A + act p A
def x (p : P) : W := B + act p B
def b (p : P) : F := dot (x p) A
def f (p : P) (v : W) : F := dot (x p) (v + A)
def u : P := Equiv.swap 0 1
def v : P := Equiv.swap 1 2
def z : P := Equiv.swap 0 2
theorem transpositions :
    coord A = ![1,1,0] ∧ coord B = ![0,1,1] ∧
    dot (w u) (x u) = 0 ∧ dot (w v) (x v) = 0 ∧ dot (w z) (x z) = 0 ∧
    dot (w (u*v)) (x (u*v)) = 1 ∧ (u*v)^3 = 1 ∧ u*v ≠ 1 := by decide +kernel
theorem excluded : ¬ Coc r x (form b w) := by
  intro h
  exact (by decide +kernel : form b w (u*v) 0 ≠ form b w u 0 + form b w v (back r x u 0)) (h u v 0)


set_option maxHeartbeats 8000000 in
theorem legal :
    One r w ∧ One r x ∧ Fixed r w ⊤ A ∧ Fixed r x ⊤ B ∧ f = form b x ∧
    Coc r w f ∧ On r w ⊤ f ∧ Coc r x (form (swapBit w x b) w) ∧
    (∀ g : P, ∀ y, form (swapBit w x b) w g y = delta r x (lin A) g y) := by
  refine ⟨?_, ?_, ?_, ?_, funext fun g => funext fun y => ?_, ?_, ⟨lin B, ?_⟩, ?_, ?_⟩
  · unfold One
    decide +kernel
  · unfold One
    decide +kernel
  · exact fun g _ => (by decide +kernel : ∀ k : P, move r w k A = A) g
  · exact fun g _ => (by decide +kernel : ∀ k : P, move r x k B = B) g
  · exact (by decide +kernel : ∀ k : P, ∀ a : W, f k a = form b x k a) g y
  · unfold Coc
    decide +kernel
  · exact fun g _ => (by decide +kernel : ∀ k : P, ∀ a : W, f k a = delta r w (lin B) k a) g
  · unfold Coc
    decide +kernel
  · decide +kernel

abbrev C := Multiplicative F
def idP : C →* P := 1
def neg (g : C) (_ : W) : F := g.toAdd
def cc : C := Multiplicative.ofAdd 1
theorem negative : cc * cc = 1 ∧ One idP 0 ∧ Coc idP 0 neg ∧
    Fixed idP 0 ⊤ A ∧ Fixed idP 0 ⊤ B ∧
    (∀ a, neg cc a = 1) ∧
    form (swapBit (0 : C → W) 0 Multiplicative.toAdd) 0 cc B = neg cc A ∧
    ¬ On idP 0 ⊤ neg := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, fun _ => rfl, by decide +kernel, ?_⟩
  · unfold One
    decide +kernel
  · unfold Coc
    decide +kernel
  · exact fun g _ => (by decide +kernel : ∀ k : C, move idP 0 k A = A) g
  · exact fun g _ => (by decide +kernel : ∀ k : C, move idP 0 k B = B) g
  · rintro ⟨T,h⟩
    have e := h cc (Subgroup.mem_top _) A
    rw [delta, show back idP 0 cc A = A by decide +kernel] at e
    exact (by decide +kernel : ∀ a : F, neg cc A ≠ a + a) (T A) e


def q (m : W) : W →ₗ[F] F where
  toFun := dot m
  map_add' := (by decide +kernel : ∀ a b c, dot a (b+c) = dot a b + dot a c) m
  map_smul' := (by decide +kernel : ∀ a (r : F) b, dot a (r • b) = r • dot a b) m

def model (e : F →ₗ[F] F) : Marks W F where
  q := q
  ev := fun _ => e
  kernel := by
    change ∀ m : W, m ≠ 0 → ∀ n : W, dot m n = 0 ↔ n = 0 ∨ n = m
    decide +kernel

theorem identityDiagonal :
    (∀ n, sign (model LinearMap.id) 0 n = 0) ∧
    (∀ m, sign (model LinearMap.id) m m = 0) := by
  constructor
  · simp [sign]
  · intro m
    by_cases h : m = 0
    · simp [sign,h]
    · rw [sign, ite_eq_right h, ((model LinearMap.id).kernel m h m).mpr (.inr rfl), map_zero]

theorem fullRadical : ∀ m n, sign (model 0) m n = 0 := by
  simp [sign, model]

theorem hyperbolic :
    (∀ m n, sign (model LinearMap.id) m n = dot m n) ∧
    sign (model LinearMap.id) A B = 1 ∧
    (∀ m, (∀ n, sign (model LinearMap.id) m n = 0) → m = 0) ∧
    Module.finrank F W = 2 := by
  have d : ∀ m n, sign (model LinearMap.id) m n = dot m n := by
    intro m n
    by_cases h : m = 0
    · simp [sign,h,dot]
    · rw [sign, ite_eq_right h]
      rfl
  refine ⟨d, (d A B).trans (by decide +kernel), ?_, ?_⟩
  · simp only [d]
    decide +kernel
  · simp [W, Module.finrank_prod]

/-- Component model only. The full group is allowed as inertia. -/
def inhabited : Bridge (model 0) idP where
  tr := fun _ => 0
  rep := fun _ _ => 0
  inertia := Set.univ
  c := cc
  invol := negative.1
  one := fun _ => negative.2.1
  finiteFix := fun H _ _ => ⟨A, fun g _ => negative.2.2.2.1 g (Subgroup.mem_top _)⟩
  realFix := fun _ => ⟨A, negative.2.2.2.1 cc (Subgroup.mem_top _)⟩
  raw := by
    intro _ _ _ _ _
    refine ⟨?_, ?_, fun _ _ => ⟨0, ?_⟩⟩
    · simp [Coc]
    · simp [plane]
    · simp [delta]
  restrictKer := by
    intro _ _ _ _ _ s _ he
    refine ⟨0, 0, fun g => ?_⟩
    have h0 := he g 0 0
    have h1 := he g 0 1
    simp [coord] at h0 h1
    have p : s g = 0 := Prod.ext h0.symm h1.symm
    rw [p]
    simp [idP, act, coord]
    rfl
  inject := by
    intro _ _ _ _ _ a _ ha _
    obtain ⟨T,hT⟩ := ha ⊤ (Set.mem_univ _)
    exact ⟨T, by rw [zero_add]; exact funext fun g => funext (hT g (Subgroup.mem_top _))⟩
  realEval := by simp [model]

theorem legalFamily : Nonempty (Bridge (model 0) idP) ∧
    A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧ cc ≠ 1 ∧ (⊤ : Subgroup C) ∈ inhabited.inertia := by
  exact ⟨⟨inhabited⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, Set.mem_univ _⟩

theorem rival :
    (One r w ∧ One r x ∧ Coc r w (form b x) ∧ On r w ⊤ (form b x)) ∧
    Coc r x (form (swapBit w x b) w) ∧ ¬ Coc r x (form b w) := by
  obtain ⟨hw,hx,_,_,hf,hc,ho,hs,_⟩ := legal
  rw [hf] at hc ho
  exact ⟨⟨hw,hx,hc,ho⟩,hs,excluded⟩

end Controls
#check Geometry
#print Geometry
#print axioms Geometry
#check Calculus
#print Calculus
#print axioms Calculus
#check Consumer
#print Consumer
#print axioms Consumer
#check Target
#print Target
#print axioms Target
#check adapter
#print adapter
#print axioms adapter
#check Controls.transpositions
#print Controls.transpositions
#print axioms Controls.transpositions
#check Controls.excluded
#print Controls.excluded
#print axioms Controls.excluded
#check Controls.legal
#print Controls.legal
#print axioms Controls.legal
#check Controls.negative
#print Controls.negative
#print axioms Controls.negative
#check Controls.identityDiagonal
#print Controls.identityDiagonal
#print axioms Controls.identityDiagonal
#check Controls.fullRadical
#print Controls.fullRadical
#print axioms Controls.fullRadical
#check Controls.hyperbolic
#print Controls.hyperbolic
#print axioms Controls.hyperbolic
#check Controls.legalFamily
#print Controls.legalFamily
#print axioms Controls.legalFamily
#check Controls.rival
#print Controls.rival
#print axioms Controls.rival
#print Bridge
#print Result
#print PairResult
#print LocalLaw
#print ModEdge
#print Aligned
#print RawLaw
#print SwapLaw
end R09Swap80
