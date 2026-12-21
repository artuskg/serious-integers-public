import Mathlib

/-!
80-R09-QUOTIENT. Conditional mathematical specification. All types are small.
The field dictionary is external. A and V denote *characters*, never class groups.
The marked interface describes just one fixed system of roots, pair and edge fields.
-/
noncomputable section
open Function
namespace R09Quotient80

abbrev S := Multiplicative (ZMod 2)
def minus : S := Multiplicative.ofAdd 1
theorem binary : ∀ s : S, s = 1 ∨ s = minus := by decide
theorem neg_ne : minus ≠ 1 := by decide
theorem signSize : Nat.card S = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl
theorem signSquare : ∀ s : S, s * s = 1 := by decide

inductive Sig | mixed | real deriving DecidableEq
def Sig.c : Sig → ℕ | .mixed => 1 | .real => 3
def Sig.k (s : Sig) := s.c + 1

structure Cubic where
  sig : Sig
  A : Type
  [group : CommGroup A]
  [fin : Finite A]
  quadratic : ∀ x : A, x * x = 1
  ev : A →* (Fin sig.c → S)
attribute [instance] Cubic.group Cubic.fin

structure Quartic (s : Sig) where
  V : Type
  [group : CommGroup V]
  [fin : Finite V]
  quadratic : ∀ v : V, v * v = 1
  ev : V →* (Fin s.k → S)
attribute [instance] Quartic.group Quartic.fin

abbrev Cubic.X (E : Cubic) := E.ev.ker
abbrev Cubic.Marks (E : Cubic) := {w : E.X // w ≠ 1}
def Cubic.h (E : Cubic) := Nat.card E.X
def Cubic.hp (E : Cubic) := Nat.card E.A
abbrev Quartic.Y {s : Sig} (K : Quartic s) := K.ev.ker
def Quartic.h {s : Sig} (K : Quartic s) := Nat.card K.Y
def Quartic.hp {s : Sig} (K : Quartic s) := Nat.card K.V

/-- Literal ordinary and narrow duals. The real dictionary identifies the
pullback subgroup with the kernel of the actual sign evaluation. -/
structure Classes (n : ℕ) where
  narrow : Type
  [ng : CommGroup narrow]
  [nf : Finite narrow]
  ordinary : Type
  [og : CommGroup ordinary]
  forget : narrow →* ordinary
  onto : Surjective forget
  ev : (narrow →* S) →* (Fin n → S)
  dictionary : ev.ker = (MonoidHom.compHom' (P := S) forget).range
attribute [instance] Classes.ng Classes.nf Classes.og

def cubicDual (s : Sig) (C : Classes s.c) : Cubic where
  sig := s
  A := C.narrow →* S
  fin := Finite.of_injective (fun f : C.narrow →* S => (f : C.narrow → S)) DFunLike.coe_injective
  quadratic x := by ext a; exact signSquare (x a)
  ev := C.ev

def quarticDual (s : Sig) (C : Classes s.k) : Quartic s where
  V := C.narrow →* S
  fin := Finite.of_injective (fun f : C.narrow →* S => (f : C.narrow → S)) DFunLike.coe_injective
  quadratic x := by ext a; exact signSquare (x a)
  ev := C.ev

namespace Quartic
variable {s : Sig} (K : Quartic s)
def psi : Subgroup K.V where
  carrier := {v | ∀ i j, K.ev v i = K.ev v j}
  one_mem' := by simp
  mul_mem' := by
    intro v w hv hw i j
    simp only [map_mul, Pi.mul_apply, hv i j, hw i j]
  inv_mem' := by
    intro v hv i j
    simp only [map_inv, Pi.inv_apply, hv i j]
def common : K.psi →* S where
  toFun v := K.ev v.val ⟨0, Nat.zero_lt_succ _⟩
  map_one' := by simp
  map_mul' v w := by simp
def negative := ∃ v : K.V, ∀ i, K.ev v i = minus
end Quartic

abbrev SF := {q : ℚˣ // ∃ z : ℤ, (q : ℚ) = z ∧ Squarefree z.natAbs}
def sfOne : SF := ⟨1, 1, by simp, by simp⟩
abbrev Line := Option ℚ  -- none is the point at infinity
abbrev Prime := {p : ℕ // p.Prime}
abbrev omegaChar {E : Cubic} (w : E.Marks) : E.A := w.val.val

/-- A fixed marking, not a choice per label or per prime.
U models raw K classes, L sextic square classes. Rep d x a asserts both
trace-zero entries of a in d*x and d*x*omega. theta is the pair sum.
H refers to the quotient of first entries. The residual assumptions are
named by the portion of the arithmetic they require. -/
structure Data (E : Cubic) (w : E.Marks) where
  K : Quartic E.sig
  radicand : E.A → Fin 3 → ℂ
  roots : Fin 3 → ℂ
  rootSq : ∀ i, roots i ^ 2 = radicand (omegaChar w) i
  oriented : ∃ t : ℚ, 0 < t ∧ ∏ i, roots i = (t : ℂ)
  L : Type
  [lg : CommGroup L]
  U : Type
  [ug : CommGroup U]
  r : E.A →* L
  restriction : ∀ x, r x = 1 ↔ x = 1 ∨ x = omegaChar w
  incl : K.V →* U
  faithful : Injective incl
  scalar : ℚˣ →* U
  edge : U →* L
  rationalEdge : ∀ q, edge (scalar q) = 1
  rationalUnramified : ∀ v q, incl v = scalar q → v = 1
  Delta : Type
  Pair : Type
  theta : Pair → U
  rep : Delta → E.A → Pair → Prop
  good : Delta → Prop
  roster : ∃ d, good d ∧ ∀ x, ∃ a, rep d x a
  H : Pair → Pair → Prop
  sameDelta : ∀ {d x y a b}, rep d x a → rep d y b → H a b
  correction : ∀ {a b}, H a b → ∃! c : SF, ∃ v, incl v = scalar c.val * (theta a / theta b)
  pairChange : ∀ {d x y a b}, rep d x a → rep d y b →
    (x = y ∨ x = y * omegaChar w) → ∃ q, theta a = scalar q * theta b
  edgeRatio : ∀ {d x a b}, rep d x a → rep d 1 b → edge (theta a / theta b) = r x
  signRatio : ∀ {d x a b}, rep d x a → rep d 1 b → x ∈ E.X →
    ∀ v q, incl v = scalar q * (theta a / theta b) → v ∈ K.psi
  realL : Type
  evalL : L → realL → S
  extendsReal : ∀ i, ∃ j, ∀ x, evalL (r x) j = E.ev x i
  positiveEdge : ∀ v, v ∈ K.psi → ∀ j, evalL (edge (incl v)) j = 1
  indefinite : Pair → K.V → Prop
  inertia : ∀ {d b}, good d → rep d 1 b → ∀ v, indefinite b v
  Lift : Type
  isotropic : Pair → K.V → Lift → Prop
  zero : Lift → Line → Prop
  twoLines : ∀ {b v}, indefinite b v →
    ∃ z, isotropic b v z ∧ ∃ i j, i ≠ j ∧ zero z i ∧ zero z j
  Raw : Type
  factors : Lift → Line → Line → Raw → Prop
  recover : ∀ {b v z i j}, isotropic b v z → i ≠ j → zero z i → zero z j →
    ∃ a, factors z i j a
  normRatio : Raw → Pair → ℚˣ
  localSquare : Raw → Pair → ℚˣ → Prime → Prop
  divideIdentity : ∀ {b v z i j a}, isotropic b v z → factors z i j a →
    ∀ p, localSquare a b (normRatio a b) p
  rescale : Raw → ℚˣ → Pair
  classify : ∀ {d b a q}, rep d 1 b → (∀ p, localSquare a b q p) →
    ∃ x, rep d x (rescale a q)
  pairRatio : ∀ {b v z i j a}, isotropic b v z → factors z i j a →
    ∀ q, ∃ t, incl v = scalar t * (theta (rescale a q) / theta b)
attribute [instance] Data.lg Data.ug

namespace Data
variable {E : Cubic} {w : E.Marks} (D : Data E w)
def P := D.edge.comp D.incl
def delta := D.roster.choose
def pick (x : E.A) := (D.roster.choose_spec.2 x).choose
theorem picked (x : E.A) : D.rep D.delta x (D.pick x) :=
  (D.roster.choose_spec.2 x).choose_spec
def ratio (a b : D.Pair) := D.theta a / D.theta b
def corrector (a b : D.Pair) (h : D.H a b) : SF := (D.correction h).exists.choose
def normalize (a b : D.Pair) (h : D.H a b) : D.K.V :=
  (D.correction h).exists.choose_spec.choose
def f (x : E.A) : D.K.V :=
  D.normalize (D.pick x) (D.pick 1) (D.sameDelta (D.picked x) (D.picked 1))

/-- Separate the construction from its numerical consequences. -/
def Maps : Prop :=
  (∀ (a b : D.Pair) (h : D.H a b),
    D.incl (D.normalize a b h) = D.scalar (D.corrector a b h).val * D.ratio a b ∧
    ∀ c : SF, (∃ v, D.incl v = D.scalar c.val * D.ratio a b) → c = D.corrector a b h) ∧
  (∀ x a (ha : D.rep D.delta x a), D.normalize a (D.pick 1)
    (D.sameDelta ha (D.picked 1)) = D.f x) ∧
  (∀ x, D.f (x * omegaChar w) = D.f x) ∧
  (∀ x y, D.r x = D.r y → D.f x = D.f y) ∧
  (∀ x, D.P (D.f x) = D.r x) ∧ Surjective D.f ∧ Injective D.P ∧
  D.P.range = D.r.range ∧ D.r.ker = Subgroup.zpowers (omegaChar w) ∧
  ∃ F : E.A →* D.K.V, (∀ x, F x = D.f x) ∧ F.ker = D.r.ker ∧
    (F.comp E.X.subtype).ker = Subgroup.zpowers w.val ∧
    (F.comp E.X.subtype).range = D.K.psi ∧
    ∃ e : (E.A ⧸ Subgroup.zpowers (omegaChar w)) ≃* D.K.V,
      (∀ x, e (QuotientGroup.mk x) = D.f x) ∧
      (∀ x, e.symm (D.f x) = QuotientGroup.mk x) ∧
      (∀ v x, e.symm v = QuotientGroup.mk x → D.r x = D.P v)

def Counts : Prop :=
  2 * D.K.hp = E.hp ∧ E.h = 2 * Nat.card D.K.psi ∧
  Nat.card D.K.common.ker = D.K.h ∧
  E.h = 2 * Nat.card D.K.common.range * D.K.h ∧
  (E.h = 4 * D.K.h ↔ D.K.negative) ∧
  (E.h = 2 * D.K.h ∨ E.h = 4 * D.K.h) ∧
  E.h ≤ min (4 * D.K.h) (2 * D.K.hp)
end Data

abbrev Family (E : Cubic) := ∀ w : E.Marks, Data E w
def mass {E : Cubic} [Fintype E.Marks] (D : Family E) := ∑ w, (D w).K.h
def Transfer (h B : ℕ) := 2 * h ≤ 1 + Nat.sqrt (1 + 16 * B)

def Bridge (E : Cubic) [Fintype E.Marks] (D : Family E) : Prop :=
  Fintype.card E.Marks = E.h - 1 ∧
  (E.h = 1 → mass D = 0) ∧
  E.h * (E.h - 1) ≤ 4 * mass D ∧
  (∀ B, mass D ≤ B → Transfer E.h B) ∧
  (∀ B, (1 < E.h → ∃ w, (D w).K.h ≤ B) → E.h ≤ max 1 (4 * B)) ∧
  (∀ (I : Type) [Fintype I] (u : I → ℕ) (e : E.Marks ≃ I × Fin 3),
    (∀ w, (D w).K.h = u (e w).1) →
    mass D = 3 * ∑ i, u i ∧ E.h * (E.h - 1) ≤ 12 * ∑ i, u i ∧
    ∀ B, (∑ i, u i) ≤ B → Transfer E.h (3 * B))

/-- Exact external binders. Single-mark work needs no other mark. -/
def Target : Prop :=
  (∀ (E : Cubic) (w : E.Marks) (D : Data E w), D.Maps ∧ D.Counts) ∧
  (∀ (E : Cubic) [Fintype E.Marks] (D : Family E), Bridge E D)

/-- Compare the one-sided ordinary-roster rival on the very same inputs. -/
def Rival {E : Cubic} {w : E.Marks} (D : Data E w) : Prop :=
  E.h ≤ 2 * Nat.card D.K.psi ∧ E.h ≤ min (4 * D.K.h) (2 * D.K.hp)

def Delivery : Prop :=
  (∀ (E : Cubic) (w : E.Marks) (D : Data E w), D.Maps ∧ D.Counts ∧ Rival D) ∧
  (∀ (E : Cubic) [Fintype E.Marks] (D : Family E), Bridge E D) ∧
  (∀ (s : Sig) (C : Classes s.c) (w : (cubicDual s C).Marks)
     (D : Data (cubicDual s C) w) (J : Classes s.k), D.K = quarticDual s J →
     2 * Nat.card (J.narrow →* S) = Nat.card (C.narrow →* S) ∧
     Nat.card (cubicDual s C).X ≤ 4 * Nat.card (quarticDual s J).Y)

theorem consume (t : Target) : Delivery := by
  refine ⟨?_, t.2, ?_⟩
  · intro E w D
    obtain ⟨a,b⟩ := t.1 E w D
    exact ⟨a,b,b.2.1.le,b.2.2.2.2.2.2⟩
  · intro s C w D J h
    have ht := (t.1 _ w D).2
    have hn := ht.1
    have ho := le_trans ht.2.2.2.2.2.2 (min_le_left _ _)
    rw [h] at hn ho
    exact ⟨hn,ho⟩

/- PRIVATE COMPONENT CONTROLS. These model the interface, not number fields. -/
namespace Controls
def plane (s : Sig) : Cubic where
  sig := s
  A := S × S
  quadratic x := Prod.ext (signSquare x.1) (signSquare x.2)
  ev := 1

def diag (s : Sig) : Quartic s where
  V := S
  quadratic := signSquare
  ev := { toFun := fun v _ => v
          map_one' := rfl
          map_mul' := fun _ _ => rfl }

def positive (s : Sig) : Quartic s where
  V := S
  quadratic := signSquare
  ev := 1

def mark (s : Sig) : (plane s).Marks :=
  ⟨⟨(minus,1), rfl⟩, fun h => neg_ne (congrArg (fun x : (plane s).X => (x.val : S × S).1) h)⟩

theorem planeKernel (x : S × S) : x.2 = 1 ↔ x = 1 ∨ x = (minus,1) := by
  rcases x with ⟨x,y⟩
  change y = 1 ↔ (x,y) = (1,1) ∨ (x,y) = (minus,1)
  rcases binary x with rfl | rfl <;> simp

/-- A full satisfier of the abstract laws. The rational coordinate records
the multiplier faithfully. Its presence does not simulate local arithmetic. -/
def legal (s : Sig) : Data (plane s) (mark s) where
  K := diag s
  radicand := fun _ _ => 1
  roots := fun _ => 1
  rootSq := by simp
  oriented := ⟨1, by decide, by simp⟩
  L := S
  U := ℚˣ × S
  r := MonoidHom.snd S S
  restriction := planeKernel
  incl := MonoidHom.inr ℚˣ S
  faithful := fun _ _ h => congrArg Prod.snd h
  scalar := MonoidHom.inl ℚˣ S
  edge := MonoidHom.snd ℚˣ S
  rationalEdge := fun _ => rfl
  rationalUnramified := fun _ _ h => congrArg Prod.snd h
  Delta := Unit
  Pair := S × S
  theta := fun a => (1,a.2)
  rep := fun _ x a => a = x
  good := fun _ => True
  roster := ⟨(), trivial, fun x => ⟨x,rfl⟩⟩
  H := fun _ _ => True
  sameDelta := fun _ _ => trivial
  correction := by
    intro a b _
    refine ⟨sfOne, ⟨a.2 / b.2, ?_⟩, ?_⟩
    · change ((1 : ℚˣ), a.2 / b.2) = (1,1) * ((1,a.2) / (1,b.2))
      apply Prod.ext
      · change (1 : ℚˣ) = 1 * (1 / 1)
        simp
      · change a.2 / b.2 = 1 * (a.2 / b.2)
        rw [one_mul]
    · rintro c ⟨v,h⟩
      have e := congrArg Prod.fst h
      change (1 : ℚˣ) = c.val * (1 / 1) at e
      exact Subtype.ext (by change c.val = 1; simpa using e.symm)
  pairChange := by
    rintro d x y a b rfl rfl (h|h)
    · exact ⟨1, by rw [map_one,one_mul,h]⟩
    · refine ⟨1, ?_⟩
      rw [map_one,one_mul]
      rw [h]
      change ((1 : ℚˣ), b.2 * 1) = (1,b.2)
      rw [mul_one]
  edgeRatio := by
    rintro d x a b rfl hb
    rw [hb]
    change a.2 / 1 = a.2
    exact div_one _
  signRatio := fun _ _ _ _ _ _ _ _ => rfl
  realL := Unit
  evalL := fun _ _ => 1
  extendsReal := fun _ => ⟨(),fun _ => rfl⟩
  positiveEdge := fun _ _ _ => rfl
  indefinite := fun b _ => b.2 = 1
  inertia := by
    intro d b _ hb v
    rw [hb]
    rfl
  Lift := S
  isotropic := fun b v z => z = v ∧ b.2 = 1
  zero := fun _ l => l = none ∨ l = some 0
  twoLines := fun {_ v} h => ⟨v,⟨rfl,h⟩,none,some 0,by decide,Or.inl rfl,Or.inr rfl⟩
  Raw := S
  factors := fun z _ _ a => a = z
  recover := fun {_ _ z _ _} _ _ _ _ => ⟨z,rfl⟩
  normRatio := fun _ _ => 1
  localSquare := fun _ _ q _ => q = 1
  divideIdentity := fun _ _ _ => rfl
  rescale := fun a _ => (1,a)
  classify := fun _ _ => ⟨_,rfl⟩
  pairRatio := by
    rintro b v z i j a ⟨hz,hb⟩ ha q
    subst a
    subst z
    refine ⟨1, ?_⟩
    rw [map_one,one_mul]
    apply Prod.ext
    · change (1 : ℚˣ) = 1 / 1
      rw [div_one]
    · change v = @Div.div S _ v b.2
      rw [hb]
      exact (div_one v).symm

theorem fullSize {A : Type} [CommGroup A] (G : Subgroup A) (u : ∀ x, x ∈ G) :
    Nat.card G = Nat.card A :=
  Nat.card_congr (Equiv.ofBijective (fun v : G => v.val)
    ⟨Subtype.val_injective, fun x => ⟨⟨x,u x⟩,rfl⟩⟩)

theorem planeSize (s : Sig) : (plane s).h = 4 ∧ (plane s).hp = 4 := by
  have e : (plane s).hp = 4 := by
    change Nat.card (S × S) = 4
    rw [Nat.card_prod, signSize]
  exact ⟨(fullSize _ (fun _ => rfl)).trans e, e⟩

theorem diagSize (s : Sig) : (diag s).h = 1 ∧ (diag s).hp = 2 := by
  refine ⟨Nat.card_eq_one_iff_exists.mpr ⟨1, ?_⟩, signSize⟩
  intro x
  exact Subtype.ext (congrFun (show (diag s).ev x.val = 1 from x.property)
    ⟨0,Nat.zero_lt_succ _⟩)

def Sharp (s : Sig) :=
  Nonempty (Data (plane s) (mark s)) ∧
  (∀ x, (legal s).r x = 1 ↔ x = 1 ∨ x = omegaChar (mark s)) ∧
  (plane s).h = 4 ∧ (plane s).hp = 4 ∧ (legal s).K.h = 1 ∧ (legal s).K.hp = 2 ∧
  (legal s).K.negative ∧ ¬ (plane s).h ≤ 2 * (legal s).K.h

theorem sharp (s : Sig) : Sharp s := by
  have ho : (legal s).K.h = 1 := (diagSize s).1
  have he := planeSize s
  refine ⟨⟨legal s⟩,(legal s).restriction,he.1,he.2,ho,(diagSize s).2,
    ⟨minus,fun _ => rfl⟩,?_⟩
  rw [he.1, ho]
  decide

theorem both : Sig.mixed.k = 2 ∧ Sig.real.k = 4 ∧ Sharp .mixed ∧ Sharp .real :=
  ⟨rfl,rfl,sharp _,sharp _⟩

theorem entirelyPositive (s : Sig) : (∀ v, (positive s).ev v = 1) ∧
    (positive s).h = 2 ∧ (plane s).h = 2 * (positive s).h := by
  have h : (positive s).h = 2 := (fullSize _ (fun _ => rfl)).trans signSize
  exact ⟨fun _ => rfl,h,by rw [h,(planeSize s).1]⟩

def line (s : Sig) : Cubic where
  sig := s
  A := S
  quadratic := signSquare
  ev := 1

theorem two (s : Sig) : (line s).h = 2 ∧
    (∃ w : (line s).Marks, ∀ x : (line s).A, x = 1 ∨ x = omegaChar w) ∧
    Nat.card PUnit.{1} = 1 ∧ (line s).h = 2 * Nat.card PUnit.{1} := by
  have h : (line s).h = 2 := (fullSize _ (fun _ => rfl)).trans signSize
  have k : Nat.card PUnit.{1} = 1 := Nat.card_eq_one_iff_exists.mpr ⟨PUnit.unit,fun _ => rfl⟩
  refine ⟨h,⟨⟨⟨minus,rfl⟩,fun e => neg_ne (congrArg Subtype.val e)⟩,binary⟩,k,?_⟩
  rw [h,k]

theorem excluded (s : Sig) : ¬ ∃ w : (plane s).Marks, omegaChar w = 1 := by
  rintro ⟨w,e⟩
  exact w.property (Subtype.ext e)

def thin : S × S →* S × S := (MonoidHom.inr S S).comp (MonoidHom.snd S S)
theorem missingConverse :
    (∀ x, MonoidHom.snd S S (thin x) = MonoidHom.snd S S x) ∧
    (∀ x, MonoidHom.snd S S x = 1 ↔ x = 1 ∨ x = (minus,1)) ∧
    (∀ x y, MonoidHom.snd S S x = MonoidHom.snd S S y → thin x = thin y) ∧
    ¬ Surjective thin ∧ ¬ Injective (MonoidHom.snd S S) ∧
    2 * Nat.card (S × S) ≠ Nat.card (S × S) := by
  refine ⟨fun _ => rfl,planeKernel,fun _ _ h => congrArg (MonoidHom.inr S S) h,?_,?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := h (minus,1)
    exact neg_ne (congrArg Prod.fst hx.symm)
  · intro h
    exact neg_ne (congrArg Prod.fst (h (a₁ := (minus,1)) (a₂ := (1,1)) rfl))
  · rw [Nat.card_prod,signSize]
    decide

theorem oneBoundary : (1 : ℕ) * (1-1) = 4 * (∑ _i : Fin 0, (1 : ℕ)) ∧
    (∀ B : ℕ, 1 ≤ max 1 (4 * B)) ∧ Transfer 1 0 := by
  exact ⟨by simp,fun _ => le_max_left _ _,by unfold Transfer; decide⟩

theorem threeMarks :
    (∑ _i : Fin 3, (1 : ℕ)) = 3 ∧ Transfer 4 3 ∧
    (4 : ℕ) * (4 - 1) = 4 * 3 ∧ ¬ (4 : ℕ) * (4 - 1) ≤ 4 * 1 :=
  ⟨by simp,by unfold Transfer; norm_num,by decide,by decide⟩

end Controls
end R09Quotient80

open R09Quotient80
#print Target
#print Data
#print Data.Maps
#print Data.Counts
#print Bridge
#print Delivery
#print consume
#print axioms consume
#check binary
#print binary
#print axioms binary
#check neg_ne
#print neg_ne
#print axioms neg_ne
#check signSize
#print signSize
#print axioms signSize
#check signSquare
#print signSquare
#print axioms signSquare
#check Data.picked
#print Data.picked
#print axioms Data.picked
#check Controls.legal
#print Controls.legal
#print axioms Controls.legal
#check Controls.planeKernel
#print Controls.planeKernel
#print axioms Controls.planeKernel
#check Controls.fullSize
#print Controls.fullSize
#print axioms Controls.fullSize
#check Controls.planeSize
#print Controls.planeSize
#print axioms Controls.planeSize
#check Controls.diagSize
#print Controls.diagSize
#print axioms Controls.diagSize
#check Controls.sharp
#print Controls.sharp
#print axioms Controls.sharp
#check Controls.both
#print Controls.both
#print axioms Controls.both
#check Controls.entirelyPositive
#print Controls.entirelyPositive
#print axioms Controls.entirelyPositive
#check Controls.two
#print Controls.two
#print axioms Controls.two
#check Controls.excluded
#print Controls.excluded
#print axioms Controls.excluded
#check Controls.missingConverse
#print Controls.missingConverse
#print axioms Controls.missingConverse
#check Controls.oneBoundary
#print Controls.oneBoundary
#print axioms Controls.oneBoundary
#check Controls.threeMarks
#print Controls.threeMarks
#print axioms Controls.threeMarks
