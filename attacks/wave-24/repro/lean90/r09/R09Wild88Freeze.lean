import Mathlib

namespace Wild88
abbrev k := ZMod 2

structure Frame (V W : Type) where
  h : V → V → k
  H : W → W → k
  i : V → W
  N : W → V
  v : V → k
  w : W → k
  m : V
  d : V
  b : V

structure Point (V W : Type) where
  x : V
  y : V
  z : V
  c : V
  t : V
  s : W
  ξ : W
  α : k
  β : k

section Local
variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (q : Frame V W) (p : Point V W)

structure Laws : Prop where
  ha : ∀ u v z, q.h (u+v) z = q.h u z + q.h v z
  hs : ∀ u v, q.h u v = q.h v u
  hl : ∀ (r : k) u v, q.h (r • u) v = r * q.h u v
  Ha : ∀ u v z, q.H (u+v) z = q.H u z + q.H v z
  Hs : ∀ u v, q.H u v = q.H v u
  Hl : ∀ (r : k) u v, q.H (r • u) v = r * q.H u v
  ia : ∀ u v, q.i (u+v) = q.i u + q.i v
  il : ∀ (r : k) u, q.i (r • u) = r • q.i u
  Na : ∀ u v, q.N (u+v) = q.N u + q.N v
  Nl : ∀ (r : k) u, q.N (r • u) = r • q.N u
  va : ∀ u v, q.v (u+v) = q.v u + q.v v
  vl : ∀ (r : k) u, q.v (r • u) = r * q.v u
  wa : ∀ u v, q.w (u+v) = q.w u + q.w v
  wl : ∀ (r : k) u, q.w (r • u) = r * q.w u
  restrict : ∀ u, q.w (q.i u) = q.v u
  proj : ∀ u z, q.H (q.i u) z = q.h u (q.N z)
  unram : ∀ u, q.h q.b u = q.v u
  diag : ∀ z, q.H z z = q.H z (q.i q.m)
  dm : q.h q.d q.m = 0
  ib : q.i q.b = 0
  Ni : ∀ u, q.N (q.i u) = 0

def eta : W := p.ξ + q.i (p.c + p.z) + p.s

def Tests : Prop :=
  q.N p.s = q.m + q.b ∧ q.N p.ξ = q.b ∧ q.w p.ξ = p.α + q.v p.z ∧
  q.H (q.i p.t + p.ξ) (eta q p) = 0 ∧ q.w (q.i p.t + p.ξ) = 0 ∧
  q.H (q.i p.x + p.ξ) (q.i p.y + p.s + p.ξ) = 0

def NormBit : Prop := q.v (q.d + p.y + p.c + p.z) = 0

def Core : Prop := Tests q p ∧ q.v p.c = p.α + p.β ∧ NormBit q p

def Ready : Prop := Core q p ∧ q.w p.s = p.β

def Slots : Prop :=
  q.h p.t q.m = q.h (q.d+p.x) q.m + q.h q.d q.b ∧
  q.h p.t q.b = q.h (q.d+p.y) q.b + p.β ∧
  q.h p.t q.b = q.h (q.d+p.z) q.b + q.h q.d q.b + p.α

def Outcome : Prop := q.N (eta q p) = q.m ∧ q.w (eta q p) = 0 ∧
  q.h p.t q.m = q.h p.x q.m + q.v p.y + q.v p.z + q.v p.c ∧ Slots q p

def Cross : Prop :=
  q.H (q.i p.x) (q.i p.y) = 0 ∧
  q.H (q.i p.x) p.s = q.h p.x q.m + q.v p.x ∧
  q.H (q.i p.x) p.ξ = q.v p.x ∧
  q.H p.ξ (q.i p.y) = q.v p.y ∧
  q.H p.ξ p.ξ = q.v q.m ∧
  q.H p.ξ (q.i (p.c+p.z)) = q.v p.c + q.v p.z ∧
  q.H p.ξ p.s = q.h p.x q.m + q.v p.y + q.v q.m

def Diagnostic : Prop := ∀ (U T : Type) [AddCommGroup U] [Module k U]
    [AddCommGroup T] [Module k T] (f : Frame U T) (r : Point U T),
  Laws f → f.w r.ξ = r.α + f.v r.z → f.v r.c = r.α + r.β →
    f.w (eta f r) = r.β + f.w r.s

def LocalClaim : Prop := ∀ (U T : Type) [AddCommGroup U] [Module k U]
    [AddCommGroup T] [Module k T] (f : Frame U T) (r : Point U T),
  Laws f → Ready f r → Cross f r ∧ Outcome f r
end Local

namespace Model
abbrev V := k × k × k
abbrev W := k × k × k × k
def m : V := (1,0,0)
def d : V := (0,1,0)
def b : V := (0,0,1)
def f0 : W := (1,0,0,0)
def f1 : W := (0,1,0,0)
def f2 : W := (0,0,1,0)
def f3 : W := (0,0,0,1)

def q : Frame V W where
  h u v := u.1*v.1 + u.2.1*v.2.2 + u.2.2*v.2.1
  H u v := u.1*v.2.2.1 + u.2.2.1*v.1 + u.2.1*v.2.2.2 +
    u.2.2.2*v.2.1 + u.2.2.1*v.2.2.1
  i u := (u.1,u.2.1,0,0)
  N u := (u.2.2.1,0,u.2.2.2)
  v u := u.2.1
  w u := u.2.1
  m := m
  d := d
  b := b

def failed : Point V W := ⟨0,0,0,d,m,f2+f3,f3,0,1⟩
def positive : Point V W := ⟨m,0,0,d,0,f1+f2+f3,f3,0,1⟩

theorem oldBoundary : Core q failed ∧ q.w failed.s = 0 ∧ failed.β = 1 ∧
    q.w (eta q failed) = 1 ∧ q.w (eta q failed) ≠ 0 ∧ q.w failed.s ≠ failed.β ∧
    ¬ Ready q failed := by
  unfold Ready Core Tests NormBit
  decide +kernel

theorem betaOne : Ready q positive ∧ positive.β = 1 ∧ eta q positive = f2 ∧
    Cross q positive ∧ Outcome q positive := by
  unfold Ready Core NormBit Tests Cross Outcome Slots
  decide +kernel

theorem basis : q.i m = f0 ∧ q.i d = f1 ∧ q.i b = 0 ∧
    q.N f0 = 0 ∧ q.N f1 = 0 ∧ q.N f2 = m ∧ q.N f3 = b ∧
    q.v d = 1 ∧ q.w f1 = 1 ∧ q.h d b = 1 := by decide +kernel

theorem laws : Laws q := by
  constructor
  · intros; simp [q]; ring
  · intros; simp [q]; ring
  · intros; simp [q]; ring
  · intros; simp [q]; ring
  · intros; simp [q]; ring
  · intros; simp [q]; ring
  · intros; simp [q]
  · intros; simp [q]
  · intros; simp [q]
  · intros; simp [q]
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro; rfl
  · intros; simp [q]
  · intros; simp [q,b]
  · intro u
    have dbl : ∀ a : k, a+a=0 := by decide
    have sq : ∀ a : k, a*a=a := by decide
    simp only [q,m,mul_zero,add_zero,mul_one]
    rw [mul_comm u.2.2.1 u.1, dbl, zero_add, mul_comm u.2.2.2 u.2.1, dbl, zero_add, sq, zero_add]
  · rfl
  · rfl
  · intro; rfl

def base : Point V W := ⟨m,d,0,0,0,f2+f3,f3,0,0⟩
def shifted : Point V W :=
  let g := m+d
  {base with x := base.x+g, y := base.y+g, z := base.z+g, t := base.t+g, ξ := base.ξ+q.i g}

theorem betaZero : Ready q base ∧ Cross q base ∧ Outcome q base := by
  unfold Ready Core Tests NormBit Cross Outcome Slots
  decide +kernel

theorem shift : Ready q shifted ∧ Cross q shifted ∧ Outcome q shifted ∧
    q.h shifted.t m = 1 ∧ q.h shifted.t b = 1 ∧
    q.h (d+shifted.x) m + q.h d b = 1 ∧ q.h (d+shifted.y) b + shifted.β = 1 ∧
    q.h (d+shifted.z) b + q.h d b + shifted.α = 1 := by
  unfold Ready Core Tests NormBit Cross Outcome Slots
  decide +kernel

theorem dropFirst : q.h base.t m ≠ q.h (d+base.x) m := by decide +kernel
theorem dropThird : q.h base.t b ≠ q.h (d+base.z) b + base.α := by decide +kernel
theorem dropTwo : 0 + q.v base.y + q.v base.c + q.v base.z ≠ 0 := by decide +kernel
theorem excluded : ¬ Ready q {base with t := d} ∧ q.w (q.i d + base.ξ) ≠ 0 := by
  unfold Ready Core Tests NormBit
  decide +kernel
end Model

def RootClaim : Prop := ∀ (s b B : ℤ), 2*s = b → b = 2*B → s = B ∧ (s : k) = (B : k)
def FactorClaim : Prop := ∀ (a b c A B : ℤ), a = b + 2*c → a = 2*A → b = 2*B →
  c = A-B ∧ (c : k) = (A : k) + (B : k)

def FieldClaim : Prop := ∀ (K : Type) [Field K] [CharZero K] (x b y c z : K),
  b ≠ 0 → x^2 - b*y^2 = b*c^2*z^2 → (y+c*z)^2 - b*(x/b)^2 = 2*y*c*z

def AddOrd {K : Type} [Field K] (o : K → ℤ) : Prop :=
  ∀ u v, u ≠ 0 → v ≠ 0 → o (u*v) = o u + o v

def NormEven {K : Type} [Field K] (o : K → ℤ) (b : K) : Prop :=
  ∀ u v, u^2 - b*v^2 ≠ 0 → Even (o (u^2 - b*v^2))

def BridgeClaim : Prop := ∀ (K : Type) [Field K] [CharZero K] (o : K → ℤ) (x b y c z : K),
  AddOrd o → NormEven o b → b ≠ 0 → y ≠ 0 → c ≠ 0 → z ≠ 0 →
  x^2 - b*y^2 = b*c^2*z^2 → 2*y*c*z ≠ 0 ∧ Even (o (2*y*c*z)) ∧
    (o 2 : k) + (o y : k) + (o c : k) + (o z : k) = 0

structure Arithmetic (K E : Type) [Field K] [CharZero K] [Field E] where
  j : K →+* E
  o : K → ℤ
  O : E → ℤ
  mulK : AddOrd o
  mulE : AddOrd O
  same : ∀ u, u ≠ 0 → O (j u) = o u
  a : K
  b : K
  x : K
  y : K
  c : K
  z : K
  s : E
  A : ℤ
  B : ℤ
  bn : b ≠ 0
  yn : y ≠ 0
  cn : c ≠ 0
  zn : z ≠ 0
  root : s^2 = j b
  factor : a = b*c^2
  oa : o a = 2*A
  ob : o b = 2*B
  evenN : NormEven o b
  conic : x^2 - b*y^2 = b*c^2*z^2

def Reads {K E V W : Type} [Field K] [CharZero K] [Field E] (a : Arithmetic K E)
    (q : Frame V W) (p : Point V W) : Prop :=
  p.α = (a.A : k) ∧ p.β = (a.B : k) ∧ q.w p.s = (a.O a.s : k) ∧
  q.v p.c = (a.o a.c : k) ∧ q.v q.d = (a.o 2 : k) ∧
  q.v p.y = (a.o a.y : k) ∧ q.v p.z = (a.o a.z : k)

def ArithmeticClaim : Prop :=
  ∀ (K E V W : Type) [Field K] [CharZero K] [Field E] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : Arithmetic K E) (q : Frame V W) (p : Point V W),
    Laws q → Reads a q p → Tests q p →
    a.s ≠ 0 ∧ a.a ≠ 0 ∧ a.O a.s = a.B ∧ a.o a.c = a.A-a.B ∧
    Ready q p ∧ Cross q p ∧ Outcome q p

theorem polynomialOnly : let x : ℚ := 2; let b : ℚ := 2; let y : ℚ := 1
    let c : ℚ := 1; let z : ℚ := 1
    b ≠ 0 ∧ x^2 - b*y^2 = b*c^2*z^2 ∧
      (y+c*z)^2 - b*(x/b)^2 = 2*y*c*z ∧ 2*y*c*z ≠ 0 := by norm_num

theorem oddRootControl : (2 : ℤ)*(-1) = -2 ∧ ((-1 : ℤ) : k) = 1 ∧
    ((-2 : ℤ) : k) = 0 ∧ ((-1 : ℤ) : k) ≠ 0 := by decide +kernel

structure Row where
  finite : Bool
  δa : k
  δb : k
  α : k
  β : k
  X : k
  Y : k
  Z : k
  D : k
  A : k
  B : k
  C : k
  minus : k

def corrA (r : Row) : k := if r.finite then r.δa*r.β else 0
def corrB (r : Row) : k := if r.finite then r.δb*r.α else 0
def Identities (r : Row) : Prop :=
  r.A = r.X + r.D ∧ r.B = r.Y + corrA r ∧ r.C = r.Z + r.D + corrB r
def Addition (r : Row) : Prop := r.minus = r.A + r.B + r.C

def wildRow {V W : Type} [AddCommGroup V] (q : Frame V W) (p : Point V W) : Row :=
  ⟨true,1,1,p.α,p.β,q.h (q.d+p.x) q.m,q.h (q.d+p.y) q.b,q.h (q.d+p.z) q.b,
    q.h q.d q.b,q.h p.t q.m,q.h p.t q.b,q.h p.t q.b,q.h p.t q.m⟩

inductive Wild : Row → Prop where
  | intro {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (q : Frame V W) (p : Point V W) (laws : Laws q) (ready : Ready q p) : Wild (wildRow q p)

def WildClaim : Prop := ∀ r, Wild r → Identities r ∧ Addition r

def Columns {ι : Type} (S : Finset ι) (r : ι → Row) : Prop :=
  (∑ i ∈ S, (r i).X) = 0 ∧ (∑ i ∈ S, (r i).Y) = 0 ∧
  (∑ i ∈ S, (r i).Z) = 0 ∧ (∑ i ∈ S, (r i).D) = 0

def Sums {ι : Type} (S : Finset ι) (r : ι → Row) : Prop :=
  (∑ i ∈ S, (r i).A) = 0 ∧
  (∑ i ∈ S, (r i).B) = (∑ i ∈ S, corrA (r i)) ∧
  (∑ i ∈ S, (r i).C) = (∑ i ∈ S, corrB (r i)) ∧
  (∑ i ∈ S, (r i).minus) = (∑ i ∈ S, corrA (r i)) + (∑ i ∈ S, corrB (r i))

def SumClaim : Prop := ∀ (ι : Type) (S : Finset ι) (r : ι → Row),
  (∀ i ∈ S, Identities (r i)) → (∀ i ∈ S, Addition (r i)) → Columns S r → Sums S r

def MixedClaim : Prop := ∀ (ι : Type) [DecidableEq ι] (U T : Finset ι) (r : ι → Row),
  Disjoint U T → (∀ i ∈ U, Wild (r i)) →
  (∀ i ∈ T, Identities (r i) ∧ Addition (r i)) → Columns (U ∪ T) r → Sums (U ∪ T) r

structure Contract : Prop where
  root : RootClaim
  factor : FactorClaim
  diagnostic : Diagnostic
  fieldEq : FieldClaim
  bridge : BridgeClaim
  localBits : LocalClaim
  adapter : ArithmeticClaim
  wild : WildClaim
  sums : SumClaim
  mixed : MixedClaim

namespace Model

def other : Row := ⟨true,0,0,0,0,1,1,1,1,0,1,0,1⟩
def rows (i : Bool) : Row := if i then wildRow q positive else other
def U : Finset Bool := {true}
def T : Finset Bool := {false}

theorem infinity : ∀ r : Row, r.finite = false → corrA r = 0 ∧ corrB r = 0 := by
  intro r h
  simp [corrA,corrB,h]

theorem split : Disjoint U T ∧ U.Nonempty ∧ T.Nonempty := by
  simp [U,T]

theorem useWild : ∀ i ∈ U, Wild (rows i) := by
  intro i hi
  have : i = true := Finset.mem_singleton.mp hi
  subst i
  exact Wild.intro q positive laws betaOne.1

theorem useOther : ∀ i ∈ T, Identities (rows i) ∧ Addition (rows i) := by
  intro i hi
  have : i = false := Finset.mem_singleton.mp hi
  subst i
  unfold Identities Addition
  decide +kernel

theorem cancel : Columns (U ∪ T) rows := by
  unfold Columns
  decide +kernel

theorem checkTotal : (∑ i ∈ U ∪ T, (rows i).minus) = 1 ∧
    (∑ i ∈ U ∪ T, corrA (rows i)) = 1 ∧ (∑ i ∈ U ∪ T, corrB (rows i)) = 0 := by
  decide +kernel

theorem consumeMixed (h : MixedClaim) : Sums (U ∪ T) rows :=
  h Bool U T rows split.1 useWild useOther cancel

theorem consumeLocal (h : LocalClaim) : Cross q positive ∧ Outcome q positive :=
  h V W q positive laws betaOne.1

theorem consume (h : Contract) : (Cross q positive ∧ Outcome q positive) ∧
    Sums (U ∪ T) rows ∧ (∑ i ∈ U ∪ T, (rows i).minus) = 1 := by
  have s := consumeMixed h.mixed
  refine ⟨consumeLocal h.localBits,s,?_⟩
  rw [s.2.2.2,checkTotal.2.1,checkTotal.2.2,add_zero]

end Model
end Wild88
