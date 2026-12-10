import Mathlib
import ArtinHolomorphy

/-!
File:
Wave8_Wall3_A5_CartierManin_And_NonAbelianObstruction.lean

Corrected certificate statements, compiled and kernel-verified on local
Lean 4.34.1 + Mathlib (d13f23b7) against unmodified ArtinHolomorphy.
Adapted from W8-02r with restored `ofCoeffList` helpers, fast A5 enumeration
(`enumA5` + `signed5Fast`), and minimal Mathlib 4.34.1 API fixes.
The false incoming-homomorphism assertion is explicitly refuted.
The imported ArtinHolomorphy.statement is never used.
-/

set_option maxHeartbeats 1600000

namespace Wave8Wall3

open Polynomial
open scoped BigOperators

namespace Cartier

abbrev K := ZMod 11

noncomputable def ofCoeffList : List K → K[X]
  | [] => 0
  | a :: as => C a + X * ofCoeffList as

@[simp] private theorem ofCoeffList_nil : ofCoeffList [] = 0 := rfl

private theorem ofCoeffList_cons (a : K) (as : List K) :
    ofCoeffList (a :: as) = C a + X * ofCoeffList as := rfl

private theorem ofCoeffList_zero_cons (as : List K) :
    ofCoeffList (0 :: as) = X * ofCoeffList as := by
  simp [ofCoeffList]

private theorem ofCoeffList_map_mul (c : K) (a : List K) :
    ofCoeffList (a.map (fun b => c * b)) = C c * ofCoeffList a := by
  induction a with
  | nil => simp [ofCoeffList]
  | cons x xs ih =>
      simp only [List.map_cons, ofCoeffList_cons, ih, map_mul]
      ring

private theorem ofCoeffList_zipWithAll_add (a b : List K) :
    ofCoeffList (List.zipWithAll (fun x y => x.getD 0 + y.getD 0) a b) =
      ofCoeffList a + ofCoeffList b := by
  induction a generalizing b with
  | nil =>
      simp [List.zipWithAll, ofCoeffList]
  | cons x xs ihx =>
      cases b with
      | nil =>
          simp [List.zipWithAll, ofCoeffList_cons]
      | cons y ys =>
          simp only [List.zipWithAll, Option.getD_some, ofCoeffList_cons, ihx ys, map_add]
          ring

private theorem coeff_ofCoeffList (a : List K) (n : ℕ) :
    (ofCoeffList a).coeff n = a.getD n 0 := by
  induction a generalizing n with
  | nil => simp [ofCoeffList]
  | cons x xs ih =>
      cases n with
      | zero => simp [ofCoeffList]
      | succ n => simp [ofCoeffList, ih]

def ladd (a b : List K) : List K :=
  List.zipWithAll (fun x y => x.getD 0 + y.getD 0) a b

def lmul : List K → List K → List K
  | [], _ => []
  | a :: as, bs =>
      ladd (bs.map (fun b => a * b)) (0 :: lmul as bs)

def lpow (a : List K) : ℕ → List K
  | 0 => [1]
  | n + 1 => lmul (lpow a n) a

private theorem of_ladd (a b : List K) :
    ofCoeffList (ladd a b) = ofCoeffList a + ofCoeffList b := by
  exact ofCoeffList_zipWithAll_add a b

private theorem of_lmul (a b : List K) :
    ofCoeffList (lmul a b) = ofCoeffList a * ofCoeffList b := by
  induction a with
  | nil =>
      simp [lmul]
  | cons a as ih =>
      rw [lmul, of_ladd, ofCoeffList_map_mul,
        ofCoeffList_zero_cons, ih, ofCoeffList_cons]
      ring

private theorem of_lpow (a : List K) (n : ℕ) :
    ofCoeffList (lpow a n) = ofCoeffList a ^ n := by
  induction n with
  | zero =>
      simp [lpow, ofCoeffList_cons]
  | succ n ih =>
      rw [lpow, of_lmul, ih, pow_succ]

def inflate : List K → List K
  | [] => []
  | a :: as => a :: 0 :: 0 :: 0 :: 0 :: inflate as

private theorem of_inflate (a : List K) :
    ofCoeffList (inflate a) =
      (ofCoeffList a).comp (X ^ 5) := by
  induction a with
  | nil =>
      simp [inflate]
  | cons a as ih =>
      simp only [inflate, ofCoeffList_cons, C_0, zero_add,
        add_comp, mul_comp, C_comp, X_comp, ih]
      ring

def hc : List K := [1, 8, 10, 3, 1]
def bc : List K := [-1, 0, 1]
def gc : List K := [1, 0, 2, 10, 2, 5, 2, 6, 2, 1, 2, 0, 1]

def ac : List K :=
  [1,0,10,6,6,7,4,4,3,1,8,7,7,8,7,9,5,0,6,10,1,
   0,2,9,4,2,8,10,9,10,4,1,9,1,8,9,4,2,2,0,1,1,
   6,0,5,2,7,3,7,4,8,10,3,7,4,4,6,5,10,0,1]

private theorem gc_check :
    ladd (lpow hc 3)
      ((0 :: lpow bc 5).map (fun a => 2 * a)) = gc := by
  decide

private theorem ac_check : lpow gc 5 = ac := by
  decide +kernel

noncomputable def h : K[X] :=
  X ^ 4 + 3 * X ^ 3 + 10 * X ^ 2 + 8 * X + 1

noncomputable def F : K[X] := X ^ 11 - X

noncomputable def H : K[X] :=
  X ^ 20 + 3 * X ^ 15 + 10 * X ^ 10 + 8 * X ^ 5 + 1

noncomputable def G : K[X] := H ^ 3 + 2 * F ^ 5

private theorem of_hc : ofCoeffList hc = h := by
  simp [hc, h, ofCoeffList_cons, map_ofNat]
  ring

private theorem of_bc :
    ofCoeffList bc = (X : K[X]) ^ 2 - 1 := by
  simp [bc, ofCoeffList_cons]
  ring

private theorem of_gc :
    ofCoeffList gc = h ^ 3 + 2 * X * (X ^ 2 - 1) ^ 5 := by
  calc
    ofCoeffList gc =
        ofCoeffList
          (ladd (lpow hc 3)
            ((0 :: lpow bc 5).map (fun a => 2 * a))) :=
      congrArg ofCoeffList gc_check.symm
    _ = h ^ 3 + 2 * X * (X ^ 2 - 1) ^ 5 := by
      rw [of_ladd, of_lpow, ofCoeffList_map_mul,
        ofCoeffList_zero_cons, of_lpow, of_hc, of_bc]
      simp [map_ofNat]
      ring

private theorem G_composition :
    G = (ofCoeffList gc).comp (X ^ 5) := by
  rw [of_gc]
  simp only [h, add_comp, mul_comp, pow_comp, X_comp,
    ofNat_comp, one_comp, sub_comp]
  dsimp [G, H, F]
  ring

theorem source_fifth_power :
    G ^ 5 = ofCoeffList (inflate ac) := by
  have hp : (ofCoeffList gc) ^ 5 = ofCoeffList ac := by
    rw [← of_lpow gc 5, ac_check]
  calc
    G ^ 5 = ((ofCoeffList gc).comp (X ^ 5)) ^ 5 := by
      rw [G_composition]
    _ = ((ofCoeffList gc) ^ 5).comp (X ^ 5) :=
      (pow_comp _ _ _).symm
    _ = (ofCoeffList ac).comp (X ^ 5) := by rw [hp]
    _ = ofCoeffList (inflate ac) := (of_inflate ac).symm

theorem source_coefficient (n : ℕ) :
    (G ^ 5).coeff n = (inflate ac).getD n 0 := by
  rw [source_fifth_power, coeff_ofCoeffList]

def M (i j : Fin 29) : K :=
  if j.val + 1 ≤ 11 * (i.val + 1) then
    (inflate ac).getD
      (11 * (i.val + 1) - (j.val + 1)) 0
  else 0

theorem M_source (i j : Fin 29) :
    M i j =
      if j.val + 1 ≤ 11 * (i.val + 1) then
        (G ^ 5).coeff (11 * (i.val + 1) - (j.val + 1))
      else 0 := by
  simp only [M, source_coefficient]

def U (i : Fin 29) (j : Fin 3) : K :=
  match j.val, i.val with
  | 0, 3 => 3
  | 0, 8 => 3
  | 0, 18 => 9
  | 0, 23 => 9
  | 0, 28 => 8
  | 1, 4 => 10
  | 1, 9 => 6
  | 1, 19 => 6
  | 1, 24 => 1
  | 2, 0 => 8
  | 2, 5 => 2
  | 2, 10 => 9
  | 2, 20 => 3
  | 2, 25 => 8
  | _, _ => 0

def Up (i : Fin 29) (j : Fin 3) : K :=
  match j.val, i.val with
  | 0, 1 => 10
  | 0, 6 => 6
  | 0, 11 => 1
  | 0, 16 => 2
  | 0, 26 => 3
  | 1, 2 => 3
  | 1, 12 => 2
  | 1, 17 => 10
  | 1, 22 => 6
  | 1, 27 => 1
  | 2, 4 => 6
  | 2, 24 => 5
  | _, _ => 0

theorem M_U :
    ∀ (i : Fin 29) (j : Fin 3),
      (∑ k : Fin 29, M i k * U k j) = 7 * U i j := by
  decide

theorem M_Up :
    ∀ (i : Fin 29) (j : Fin 3),
      (∑ k : Fin 29, M i k * Up k j) = 4 * Up i j := by
  decide

theorem U_minor :
    U 8 0 = 3 ∧ U 8 1 = 0 ∧ U 8 2 = 0 ∧
    U 9 0 = 0 ∧ U 9 1 = 6 ∧ U 9 2 = 0 ∧
    U 10 0 = 0 ∧ U 10 1 = 0 ∧ U 10 2 = 9 ∧
    (3 * 6 * 9 : K) = 8 ∧ (8 : K) ≠ 0 := by
  decide

theorem Up_minor :
    Up 1 0 = 10 ∧ Up 1 1 = 0 ∧ Up 1 2 = 0 ∧
    Up 2 0 = 0 ∧ Up 2 1 = 3 ∧ Up 2 2 = 0 ∧
    Up 4 0 = 0 ∧ Up 4 1 = 0 ∧ Up 4 2 = 6 ∧
    (10 * 3 * 6 : K) = 4 ∧ (4 : K) ≠ 0 := by
  decide

def R (i j : Fin 29) : K :=
  if i = j then 3 ^ (j.val + 1) else 0

def S (i j : Fin 29) : K :=
  (10 : K) ^ j.val *
    ∑ a : Fin 29,
      if a.val ≤ j.val ∧ a.val ≤ i.val then
        (Nat.choose j.val a.val : K) *
          2 ^ (j.val - a.val) *
          (Nat.choose (28 - j.val) (i.val - a.val) : K)
      else 0

def r3 : Matrix (Fin 3) (Fin 3) K :=
  !![4,0,0; 0,1,0; 0,0,3]

def s3 : Matrix (Fin 3) (Fin 3) K :=
  !![1,4,4; 10,8,9; 1,2,1]

def r3p : Matrix (Fin 3) (Fin 3) K :=
  !![9,0,0; 0,5,0; 0,0,1]

def s3p : Matrix (Fin 3) (Fin 3) K :=
  !![9,3,8; 4,9,1; 5,7,3]

theorem generator_actions :
    ∀ (i : Fin 29) (j : Fin 3),
      (∑ k : Fin 29, R i k * U k j) =
        (∑ k : Fin 3, U i k * r3 k j) ∧
      (∑ k : Fin 29, S i k * U k j) =
        (∑ k : Fin 3, U i k * s3 k j) ∧
      (∑ k : Fin 29, R i k * Up k j) =
        (∑ k : Fin 3, Up i k * r3p k j) ∧
      (∑ k : Fin 29, S i k * Up k j) =
        (∑ k : Fin 3, Up i k * s3p k j) := by
  decide +kernel

theorem projected_negative_control :
    (∑ k : Fin 29, M 8 k * U k 0) = 10 ∧
      (10 : K) ≠ 0 := by
  decide

end Cartier

namespace Golden

abbrev O := QuadraticAlgebra ℤ 1 1

def phi : O := ⟨0, 1⟩
def phiConj : O := 1 - phi
def sqrtFive : O := phi - phiConj

theorem phi_relations :
    phi ^ 2 = phi + 1 ∧
    phi + phiConj = 1 ∧
    phi * phiConj = -1 ∧
    sqrtFive ^ 2 = 5 := by
  decide

def reduction11 : O →ₐ[ℤ] ZMod 11 :=
  QuadraticAlgebra.lift ⟨8, by decide⟩

def reduction11Conj : O →ₐ[ℤ] ZMod 11 :=
  QuadraticAlgebra.lift ⟨4, by decide⟩

def reduction121 : O →ₐ[ℤ] ZMod 121 :=
  QuadraticAlgebra.lift ⟨85, by decide⟩

abbrev Jet := QuadraticAlgebra O 0 0

def trueJet : Jet := ⟨1, sqrtFive⟩
def pJet : Jet := ⟨1, -phi⟩
def pConjJet : Jet := ⟨1, -phiConj⟩
def inversePConjJet : Jet := ⟨1, phiConj⟩
def fakeJet : Jet := trueJet * pJet * inversePConjJet

theorem original_jet_certificate :
    pConjJet * inversePConjJet = 1 ∧
    trueJet.im = sqrtFive ∧ fakeJet.im = 0 := by
  decide

theorem mod11_separation :
    reduction11 trueJet.im = 4 ∧
    reduction11Conj trueJet.im = 7 ∧
    reduction11 fakeJet.im = 0 ∧
    reduction11Conj fakeJet.im = 0 ∧
    (4 : ZMod 11) ≠ 0 ∧ (7 : ZMod 11) ≠ 0 := by
  simp only [reduction11, reduction11Conj,
    QuadraticAlgebra.lift_apply_apply,
    trueJet, fakeJet, pJet, inversePConjJet,
    sqrtFive, phiConj, phi,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  decide

private theorem pair_identity
    {A : Type*} [CommRing A]
    (a b u : A) (hs : a + b = 1) (hp : a * b = -1) :
    (1 - a * u + u ^ 2) * (1 - b * u + u ^ 2) =
      1 - u + u ^ 2 - u ^ 3 + u ^ 4 := by
  calc
    (1 - a * u + u ^ 2) * (1 - b * u + u ^ 2) =
        (1 + u ^ 2) ^ 2 -
          (a + b) * u * (1 + u ^ 2) + (a * b) * u ^ 2 := by
      ring
    _ = 1 - u + u ^ 2 - u ^ 3 + u ^ 4 := by
      rw [hs, hp]
      ring

noncomputable def Q : O[X] :=
  1 - C (11 * phi) * X ^ 2 + 121 * X ^ 4

noncomputable def QConj : O[X] :=
  1 - C (11 * phiConj) * X ^ 2 + 121 * X ^ 4

theorem quartic_norm :
    Q * QConj =
      1 - 11 * X ^ 2 + 121 * X ^ 4 -
        1331 * X ^ 6 + 14641 * X ^ 8 := by
  have hs : (C phi : O[X]) + C phiConj = 1 := by
    calc
      (C phi : O[X]) + C phiConj = C (phi + phiConj) :=
        (map_add C phi phiConj).symm
      _ = 1 := by rw [phi_relations.2.1]; simp
  have hp : (C phi : O[X]) * C phiConj = -1 := by
    calc
      (C phi : O[X]) * C phiConj = C (phi * phiConj) :=
        (map_mul C phi phiConj).symm
      _ = -1 := by rw [phi_relations.2.2.1]; simp
  calc
    Q * QConj =
        (1 - C phi * (11 * X ^ 2) + (11 * X ^ 2) ^ 2) *
        (1 - C phiConj * (11 * X ^ 2) + (11 * X ^ 2) ^ 2) := by
      simp [Q, QConj, map_mul, map_ofNat]
      ring
    _ = 1 - (11 * X ^ 2) + (11 * X ^ 2) ^ 2 -
        (11 * X ^ 2) ^ 3 + (11 * X ^ 2) ^ 4 :=
      pair_identity _ _ _ hs hp
    _ = 1 - 11 * X ^ 2 + 121 * X ^ 4 -
        1331 * X ^ 6 + 14641 * X ^ 8 := by
      ring

theorem quartic_difference :
    Q - QConj = -C (11 * sqrtFive) * X ^ 2 := by
  simp [Q, QConj, sqrtFive, map_mul, map_sub]
  ring

theorem quartic_mod11 (f : O →+* ZMod 11) :
    Q.map f = 1 ∧ QConj.map f = 1 := by
  have h11 : f 11 = 0 := by rw [map_ofNat]; decide
  have h121 : (121 : (ZMod 11)[X]) = 0 := by
    rw [← map_ofNat C 121, show (121 : ZMod 11) = 0 by decide, map_zero]
  constructor <;> simp [Q, QConj, map_mul, h11, h121]

theorem mod121_control :
    reduction121 sqrtFive = 48 ∧
    reduction121 (11 - 11 * sqrtFive) = 88 ∧
    reduction121 (11 : O) = 11 ∧
    (88 : ZMod 121) ≠ 11 := by
  simp only [reduction121, QuadraticAlgebra.lift_apply_apply,
    sqrtFive, phiConj, phi,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  decide

end Golden

namespace RationalWitness

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def phiConj : ℝ := 1 - phi

noncomputable def L (s : ℝ) : ℝ[X] :=
  1 + C s * X + 11 * X ^ 2

noncomputable def Q (t : ℝ) : ℝ[X] :=
  1 - C (11 * t) * X ^ 2 + 121 * X ^ 4

noncomputable def embed : ℝ[X] →+* RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ)

noncomputable def fake3 : RatFunc ℝ :=
  embed (L (Real.sqrt 5)) * embed (Q phi) / embed (Q phiConj)

noncomputable def fake3Conj : RatFunc ℝ :=
  embed (L (-Real.sqrt 5)) * embed (Q phiConj) / embed (Q phi)

private theorem Q_ne_zero (t : ℝ) : Q t ≠ 0 := by
  intro h
  have he := congrArg (fun p : ℝ[X] => p.eval 0) h
  norm_num [Q] at he

private theorem embed_Q_ne_zero (t : ℝ) :
    embed (Q t) ≠ 0 := by
  exact RatFunc.algebraMap_ne_zero (Q_ne_zero t)

theorem rational_pair_product :
    fake3 * fake3Conj =
      embed (L (Real.sqrt 5)) * embed (L (-Real.sqrt 5)) := by
  have hq := embed_Q_ne_zero phi
  have hqc := embed_Q_ne_zero phiConj
  dsimp [fake3, fake3Conj]
  field_simp [hq, hqc]

end RationalWitness

namespace GroupTheory

abbrev A5 := alternatingGroup (Fin 5)

def doubleSwap : A5 :=
  ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3,
    by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide⟩

theorem doubleSwap_controls :
    doubleSwap ^ 2 = 1 ∧ doubleSwap ≠ 1 := by
  decide

def unit3Hom : (ZMod 3)ˣ →* A5 where
  toFun u := if u = 1 then 1 else doubleSwap
  map_one' := by simp
  map_mul' := by decide

theorem unit3Hom_nontrivial :
    unit3Hom (-1) ≠ 1 := by
  decide

theorem false_residue_target :
    ¬ (∀ N : ℕ, ∀ f : (ZMod N)ˣ →* A5, ∀ u, f u = 1) := by
  intro h
  exact unit3Hom_nontrivial (h 3 unit3Hom (-1))

def cyclePerm : Equiv.Perm (Fin 5) where
  toFun i := i + 1
  invFun i := i + 4
  left_inv := by decide
  right_inv := by decide

def cycle5 : A5 :=
  ⟨cyclePerm, by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide⟩

theorem cycle5_controls :
    cycle5 ^ 5 = 1 ∧ cycle5 ≠ 1 := by
  decide

private def mulTwoAdd (k : Fin 5) : Equiv.Perm (Fin 5) where
  toFun i := 2 * i + k
  invFun i := 3 * (i - k)
  left_inv := by intro i; fin_cases k <;> fin_cases i <;> decide
  right_inv := by intro i; fin_cases k <;> fin_cases i <;> decide

private theorem mulTwoAdd_sign (k : Fin 5) :
    Equiv.Perm.sign (mulTwoAdd k) = -1 := by
  fin_cases k <;> decide

theorem no_even_conjugator :
    ∀ h : A5, h * cycle5 * h⁻¹ ≠ cycle5 ^ 2 := by
  intro h heq
  have hmul : h * cycle5 = cycle5 ^ 2 * h := by
    rw [← heq]
    group
  have hstep : ∀ i : Fin 5, h.1 (i + 1) = h.1 i + 2 := by
    intro i
    have hi := congrArg (fun g : A5 => g.1 i) hmul
    have hi' : h.1 (i + 1) = h.1 i + 1 + 1 := by
      simpa [cycle5, cyclePerm, sq, Equiv.Perm.mul_apply] using hi
    rw [hi', add_assoc]
    rfl
  have h1 : h.1 1 = h.1 0 + 2 := by simpa using hstep 0
  have h2 : h.1 2 = h.1 0 + 4 := by
    have := hstep 1; rw [h1] at this; simpa [add_assoc] using this
  have h3 : h.1 3 = h.1 0 + 1 := by
    have := hstep 2; rw [h2] at this; simpa [add_assoc] using this
  have h4 : h.1 4 = h.1 0 + 3 := by
    have := hstep 3; rw [h3] at this; simpa [add_assoc] using this
  have hperm : h.1 = mulTwoAdd (h.1 0) := by
    ext i
    fin_cases i
    · simp [mulTwoAdd]
    · simp [mulTwoAdd, h1, add_comm]
    · simp [mulTwoAdd, h2, add_comm]
    · simp [mulTwoAdd, h3, add_comm]
    · simp [mulTwoAdd, h4, add_comm]
  have hs1 : Equiv.Perm.sign h.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp h.2
  rw [hperm, mulTwoAdd_sign] at hs1
  exact absurd hs1 (by decide)

theorem five_classes_distinct :
    ¬ IsConj cycle5 (cycle5 ^ 2) := by
  rw [isConj_iff]
  exact not_exists.mpr no_even_conjugator

private def negPerm : Equiv.Perm (Fin 5) where
  toFun i := -i
  invFun i := -i
  left_inv := by decide
  right_inv := by decide

theorem even_inverse_control :
    ∃ h : A5, h * cycle5 * h⁻¹ = cycle5 ^ 4 := by
  refine ⟨⟨negPerm, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
  ext i
  fin_cases i <;> decide

theorem A5_perfect :
    commutator A5 = ⊤ := by
  exact commutator_alternatingGroup_eq_top (by simp)

theorem A5_to_abelian_trivial
    {A : Type*} [CommGroup A]
    (f : A5 →* A) (g : A5) :
    f g = 1 := by
  have hker : commutator A5 ≤ f.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    change f (a * b * a⁻¹ * b⁻¹) = 1
    simp [map_mul, map_inv, mul_assoc]
  have hg : g ∈ commutator A5 := by
    rw [A5_perfect]
    trivial
  exact hker hg

def signed5Z (g : A5) : ℤ :=
  if (∃ h : A5, h * cycle5 * h⁻¹ = g) then 1
  else if (∃ h : A5, h * cycle5 ^ 2 * h⁻¹ = g) then -1
  else 0

def characterSumZ (g : A5) : ℤ :=
  if g = 1 then 6
  else if g ^ 2 = 1 then -2
  else if g ^ 3 = 1 then 0
  else 1

def chi3 (g : A5) : Golden.O :=
  if g = 1 then 3
  else if g ^ 2 = 1 then -1
  else if g ^ 3 = 1 then 0
  else if signed5Z g = 1 then Golden.phi
  else Golden.phiConj

def chi3Conj (g : A5) : Golden.O :=
  if g = 1 then 3
  else if g ^ 2 = 1 then -1
  else if g ^ 3 = 1 then 0
  else if signed5Z g = 1 then Golden.phiConj
  else Golden.phi

private def c3Perm : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 3
    | 4 => 4
  invFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 3
    | 4 => 4
  left_inv := by decide
  right_inv := by decide

private def c3Elem : A5 :=
  ⟨c3Perm, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def v4Elem : Fin 4 → A5
  | 0 => 1
  | 1 => doubleSwap
  | 2 => ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3,
          by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  | 3 => ⟨Equiv.swap (0 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2,
          by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def a4Elem (i : Fin 3) (j : Fin 4) : A5 :=
  c3Elem ^ i.val * v4Elem j

private def enumA5 (p : Fin 5 × Fin 3 × Fin 4) : A5 :=
  cycle5 ^ p.1.val * a4Elem p.2.1 p.2.2

private theorem a4Elem_fix4 (i : Fin 3) (j : Fin 4) :
    (a4Elem i j).1 4 = 4 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem cycle5_pow_apply4 (k : Fin 5) :
    (cycle5 ^ k.val).1 4 = 4 + k := by
  fin_cases k <;> decide

private theorem a4Elem_inj :
    ∀ a b : Fin 3 × Fin 4, a4Elem a.1 a.2 = a4Elem b.1 b.2 → a = b := by
  decide +kernel

private theorem enumA5_injective : Function.Injective enumA5 := by
  intro p q hpq
  have h4 := congrArg (fun g : A5 => g.1 4) hpq
  simp only [enumA5, Subgroup.coe_mul, Equiv.Perm.mul_apply, a4Elem_fix4,
    cycle5_pow_apply4] at h4
  have hk : p.1 = q.1 := by
    have : p.1 = q.1 := add_left_cancel h4
    exact this
  have ha : a4Elem p.2.1 p.2.2 = a4Elem q.2.1 q.2.2 := by
    have hpq' : cycle5 ^ p.1.val * a4Elem p.2.1 p.2.2 =
        cycle5 ^ p.1.val * a4Elem q.2.1 q.2.2 := by
      simpa [enumA5, hk] using hpq
    exact mul_left_cancel hpq'
  have h2 := a4Elem_inj p.2 q.2 ha
  exact Prod.ext hk h2

private theorem perm_eq_of_vals (p q : Equiv.Perm (Fin 5))
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) (h4 : p 4 = q 4) :
    p = q := by
  ext x
  fin_cases x
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2
  · exact congrArg Fin.val h3
  · exact congrArg Fin.val h4

private theorem fix34_mem_c3 (b : A5) (h3 : b.1 3 = 3) (h4 : b.1 4 = 4) :
    ∃ i : Fin 3, b = c3Elem ^ i.val := by
  have hs1 : Equiv.Perm.sign b.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp b.2
  have h03 : b.1 0 ≠ 3 := fun h => by have := b.1.injective (h.trans h3.symm); exact absurd this (by decide)
  have h04 : b.1 0 ≠ 4 := fun h => by have := b.1.injective (h.trans h4.symm); exact absurd this (by decide)
  have h13 : b.1 1 ≠ 3 := fun h => by have := b.1.injective (h.trans h3.symm); exact absurd this (by decide)
  have h14 : b.1 1 ≠ 4 := fun h => by have := b.1.injective (h.trans h4.symm); exact absurd this (by decide)
  have h23 : b.1 2 ≠ 3 := fun h => by have := b.1.injective (h.trans h3.symm); exact absurd this (by decide)
  have h24 : b.1 2 ≠ 4 := fun h => by have := b.1.injective (h.trans h4.symm); exact absurd this (by decide)
  have h01 : b.1 0 ≠ b.1 1 := fun h => absurd (b.1.injective h) (by decide)
  have h02 : b.1 0 ≠ b.1 2 := fun h => absurd (b.1.injective h) (by decide)
  have h12 : b.1 1 ≠ b.1 2 := fun h => absurd (b.1.injective h) (by decide)
  have h0 : b.1 0 = 0 ∨ b.1 0 = 1 ∨ b.1 0 = 2 := by
    have := (b.1 0).isLt; omega
  have h1 : b.1 1 = 0 ∨ b.1 1 = 1 ∨ b.1 1 = 2 := by
    have := (b.1 1).isLt; omega
  have h2 : b.1 2 = 0 ∨ b.1 2 = 1 ∨ b.1 2 = 2 := by
    have := (b.1 2).isLt; omega
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals first
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | (refine ⟨0, Subtype.ext (perm_eq_of_vals b.1 (c3Elem ^ 0).1
        (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)
        (by rw [h3]; decide) (by rw [h4]; decide))⟩)
    | (refine ⟨1, Subtype.ext (perm_eq_of_vals b.1 (c3Elem ^ 1).1
        (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)
        (by rw [h3]; decide) (by rw [h4]; decide))⟩)
    | (refine ⟨2, Subtype.ext (perm_eq_of_vals b.1 (c3Elem ^ 2).1
        (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)
        (by rw [h3]; decide) (by rw [h4]; decide))⟩)
    | (have heq := perm_eq_of_vals b.1 (Equiv.swap (1 : Fin 5) 2)
        (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)
        (by rw [h3]; decide) (by rw [h4]; decide)
       rw [heq, Equiv.Perm.sign_swap (by decide)] at hs1; exact absurd hs1 (by decide))
    | (have heq := perm_eq_of_vals b.1 (Equiv.swap (0 : Fin 5) 1)
        (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)
        (by rw [h3]; decide) (by rw [h4]; decide)
       rw [heq, Equiv.Perm.sign_swap (by decide)] at hs1; exact absurd hs1 (by decide))
    | (have heq := perm_eq_of_vals b.1 (Equiv.swap (0 : Fin 5) 2)
        (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)
        (by rw [h3]; decide) (by rw [h4]; decide)
       rw [heq, Equiv.Perm.sign_swap (by decide)] at hs1; exact absurd hs1 (by decide))

private theorem enumA5_surjective : Function.Surjective enumA5 := by
  intro g
  let k : Fin 5 := g.1 4 - 4
  let a : A5 := (cycle5 ^ k.val)⁻¹ * g
  have ha4 : a.1 4 = 4 := by
    have hgk : g.1 4 = (cycle5 ^ k.val).1 4 := by
      rw [cycle5_pow_apply4]; simp [k]
    have hstep : (cycle5 ^ k.val * a).1 4 = (cycle5 ^ k.val).1 4 := by
      simp [a, hgk]
    exact (cycle5 ^ k.val).1.injective (by simpa [Subgroup.coe_mul, Equiv.Perm.mul_apply] using hstep)
  have ha3 : a.1⁻¹ 3 ≠ 4 := by
    intro h
    have := congrArg a.1 h
    simp [ha4] at this
  have hexj : ∃ j : Fin 4, (v4Elem j).1 3 = a.1⁻¹ 3 := by
    have hlt := (a.1⁻¹ 3).isLt
    have hcases : a.1⁻¹ 3 = 0 ∨ a.1⁻¹ 3 = 1 ∨ a.1⁻¹ 3 = 2 ∨ a.1⁻¹ 3 = 3 := by omega
    rcases hcases with h | h | h | h
    · exact ⟨3, by rw [h]; decide⟩
    · exact ⟨2, by rw [h]; decide⟩
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, by rw [h]; decide⟩
  obtain ⟨j, hj⟩ := hexj
  let b : A5 := a * v4Elem j
  have hv4fix : (v4Elem j).1 4 = 4 := by
    simpa [a4Elem] using a4Elem_fix4 0 j
  have hb4 : b.1 4 = 4 := by
    simp [b, Subgroup.coe_mul, Equiv.Perm.mul_apply, hv4fix, ha4]
  have hb3 : b.1 3 = 3 := by
    simp [b, Subgroup.coe_mul, Equiv.Perm.mul_apply, hj]
  obtain ⟨i, hi⟩ := fix34_mem_c3 b hb3 hb4
  have hv4sq : v4Elem j * v4Elem j = 1 := by
    fin_cases j <;> decide
  refine ⟨(k, i, j), ?_⟩
  change cycle5 ^ k.val * (c3Elem ^ i.val * v4Elem j) = g
  rw [← hi]
  dsimp [b, a]
  rw [mul_assoc, hv4sq, mul_one, mul_inv_cancel_left]

private theorem enumA5_bijective : Function.Bijective enumA5 :=
  ⟨enumA5_injective, enumA5_surjective⟩

private def signed5Fast (g : A5) : ℤ :=
  if g = 1 ∨ g ^ 5 ≠ 1 then 0
  else
    let a : Fin 5 := g.1 0
    let b : Fin 5 := g.1 a
    let c : Fin 5 := g.1 b
    let d : Fin 5 := g.1 c
    let inv : ℕ :=
      (if a > b then 1 else 0) + (if a > c then 1 else 0) + (if a > d then 1 else 0) +
      (if b > c then 1 else 0) + (if b > d then 1 else 0) + (if c > d then 1 else 0)
    if inv % 2 = 0 then 1 else -1

private theorem signed5Z_eq_enum (g : A5) :
    signed5Z g =
      if (∃ q : Fin 5 × Fin 3 × Fin 4, enumA5 q * cycle5 * (enumA5 q)⁻¹ = g) then 1
      else if (∃ q : Fin 5 × Fin 3 × Fin 4, enumA5 q * cycle5 ^ 2 * (enumA5 q)⁻¹ = g) then -1
      else 0 := by
  simp only [signed5Z, enumA5_bijective.2.exists]

private theorem signed5_enum_eq_fast :
    ∀ p : Fin 5 × Fin 3 × Fin 4,
      (if (∃ q : Fin 5 × Fin 3 × Fin 4,
          enumA5 q * cycle5 * (enumA5 q)⁻¹ = enumA5 p) then (1 : ℤ)
       else if (∃ q : Fin 5 × Fin 3 × Fin 4,
          enumA5 q * cycle5 ^ 2 * (enumA5 q)⁻¹ = enumA5 p) then -1
       else 0) = signed5Fast (enumA5 p) := by
  decide +kernel

private theorem signed5Z_eq_fast (g : A5) : signed5Z g = signed5Fast g := by
  obtain ⟨p, rfl⟩ := enumA5_bijective.surjective g
  rw [signed5Z_eq_enum]
  exact signed5_enum_eq_fast p

private theorem table_characters_enum :
    ∀ p : Fin 5 × Fin 3 × Fin 4,
      let g := enumA5 p
      let s := signed5Fast g
      let c3 := if g = 1 then (3 : Golden.O) else if g ^ 2 = 1 then -1
        else if g ^ 3 = 1 then 0 else if s = 1 then Golden.phi else Golden.phiConj
      let c3c := if g = 1 then (3 : Golden.O) else if g ^ 2 = 1 then -1
        else if g ^ 3 = 1 then 0 else if s = 1 then Golden.phiConj else Golden.phi
      c3 + c3c = (characterSumZ g : Golden.O) ∧
      c3 - c3c = Golden.sqrtFive * (s : Golden.O) := by
  decide +kernel

theorem table_characters :
    ∀ g : A5,
      chi3 g + chi3Conj g = (characterSumZ g : Golden.O) ∧
      chi3 g - chi3Conj g =
        Golden.sqrtFive * (signed5Z g : Golden.O) := by
  intro g
  obtain ⟨p, rfl⟩ := enumA5_bijective.surjective g
  simpa only [chi3, chi3Conj, signed5Z_eq_fast] using table_characters_enum p

theorem signed5_controls :
    signed5Z 1 = 0 ∧
    signed5Z cycle5 = 1 ∧
    signed5Z (cycle5 ^ 2) = -1 := by
  simp only [signed5Z_eq_fast]
  decide

private theorem table_cross_enum :
    ∀ p : Fin 5 × Fin 3 × Fin 4,
      (∑ q : Fin 5 × Fin 3 × Fin 4,
        characterSumZ (enumA5 q) * signed5Fast (enumA5 p * enumA5 q)) =
      20 * signed5Fast (enumA5 p) := by
  decide +kernel

theorem table_cross :
    ∀ g : A5,
      (∑ x : A5, characterSumZ x * signed5Z (g * x)) =
        20 * signed5Z g := by
  intro g
  obtain ⟨p, rfl⟩ := enumA5_bijective.surjective g
  simp only [signed5Z_eq_fast]
  rw [← Fintype.sum_bijective enumA5 enumA5_bijective _ _ (fun _ => rfl)]
  exact table_cross_enum p

noncomputable def crossCorrelation
    (w₁ w₂ : A5 → ℝ) (g : A5) : ℝ :=
  ∑ x : A5, w₁ x * w₂ (g * x)

noncomputable def deltaOne (x : A5) : ℝ :=
  if x = 1 then 1 else 0

theorem delta_crossCorrelation
    (w : A5 → ℝ) (g : A5) :
    crossCorrelation deltaOne w g = w g := by
  simp [crossCorrelation, deltaOne]

theorem central_signed_cross (g : A5) :
    crossCorrelation
        (fun x => (characterSumZ x : ℝ))
        (fun x => (signed5Z x : ℝ) / 20) g =
      (signed5Z g : ℝ) := by
  have h :
      (∑ x : A5,
        (characterSumZ x : ℝ) * (signed5Z (g * x) : ℝ)) =
        20 * (signed5Z g : ℝ) := by
    exact_mod_cast (table_cross g)
  change
    (∑ x : A5,
      (characterSumZ x : ℝ) * ((signed5Z (g * x) : ℝ) / 20)) =
      (signed5Z g : ℝ)
  calc
    (∑ x : A5,
        (characterSumZ x : ℝ) *
          ((signed5Z (g * x) : ℝ) / 20)) =
        (∑ x : A5,
          (characterSumZ x : ℝ) * (signed5Z (g * x) : ℝ)) / 20 := by
      simp [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = (signed5Z g : ℝ) := by
      rw [h]
      ring

theorem autocorrelation_at_one_nonnegative
    (w : A5 → ℝ) :
    0 ≤ crossCorrelation w w 1 := by
  simp only [crossCorrelation, one_mul]
  exact Finset.sum_nonneg
    (fun x hx => mul_self_nonneg (w x))

theorem no_autocorrelation_of_zero_identity
    (f : A5 → ℝ)
    (hidentity : f 1 = 0)
    (c : A5)
    (hc : f c ≠ 0) :
    ¬ ∃ w : A5 → ℝ,
        ∀ g : A5, crossCorrelation w w g = f g := by
  rintro ⟨w, hw⟩
  have hsum : (∑ x : A5, w x * w x) = 0 := by
    simpa [crossCorrelation, hidentity] using hw 1
  have hzero : ∀ x : A5, w x = 0 := by
    intro x
    have hle :
        w x * w x ≤ ∑ y : A5, w y * w y :=
      Finset.single_le_sum
        (fun y hy => mul_self_nonneg (w y))
        (Finset.mem_univ x)
    rw [hsum] at hle
    have hz : w x * w x = 0 :=
      le_antisymm hle (mul_self_nonneg (w x))
    exact (mul_eq_zero.mp hz).elim id id
  apply hc
  calc
    f c = crossCorrelation w w c := (hw c).symm
    _ = 0 := by simp [crossCorrelation, hzero]

theorem signed5_not_autocorrelation :
    ¬ ∃ w : A5 → ℝ,
        ∀ g : A5,
          crossCorrelation w w g = (signed5Z g : ℝ) := by
  apply no_autocorrelation_of_zero_identity
    (fun g => (signed5Z g : ℝ))
    (by rw [signed5_controls.1]; norm_num)
    cycle5
  rw [signed5_controls.2.1]
  norm_num

theorem scalar_semilinearity_forces_identity
    {E : Type*} [Field E]
    (σ : E ≃+* E) (π : E) (hπ : π ≠ 0)
    (h : ∀ a : E, π * a = σ a * π) :
    σ = RingEquiv.refl E := by
  ext a
  apply mul_left_cancel₀ hπ
  simpa [mul_comm] using (h a).symm

end GroupTheory

namespace SourceInterface

open NumberField IsDedekindDomain
open ArtinHolomorphy.ArtinLSeries

theorem identity_isFrobeniusAt
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsFrobeniusAt (K := K) (L := K)
      v (1 : K ≃ₐ[K] K) v.asIdeal := by
  classical
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  intro x
  rw [one_smul]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_pow, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

def baseTrivialRep
    (K : Type) [Field K] :
    Representation ℂ (K ≃ₐ[K] K) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

theorem baseTrivialRep_inertiaInvariants
    (K : Type) [Field K] [NumberField K]
    (Q : Ideal (𝓞 K)) :
    inertiaInvariants (baseTrivialRep K) Q = ⊤ := by
  ext x
  simp [inertiaInvariants, Representation.mem_invariants,
    baseTrivialRep, MonoidHom.comp_apply]

theorem baseTrivialRep_isEulerFactor
    (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsEulerFactor (baseTrivialRep K) v
      (fun z => 1 - z) := by
  classical
  refine ⟨v.asIdeal, v.isPrime, ?_,
    (1 : K ≃ₐ[K] K), identity_isFrobeniusAt v,
    (1 : Module.End ℂ
      (inertiaInvariants (baseTrivialRep K) v.asIdeal)), ?_, ?_⟩
  · ext x
    simp only [Ideal.mem_comap]
    apply iff_of_eq
    congr 1
  · intro x
    rfl
  · intro z
    have hdim :
        Module.finrank ℂ
          (inertiaInvariants (baseTrivialRep K) v.asIdeal) = 1 := by
      rw [baseTrivialRep_inertiaInvariants K v.asIdeal]
      simp
    have hscalar :
        (1 - z •
          (1 : Module.End ℂ
            (inertiaInvariants (baseTrivialRep K) v.asIdeal))) =
        (1 - z) •
          (1 : Module.End ℂ
            (inertiaInvariants (baseTrivialRep K) v.asIdeal)) := by
      ext y
      simp [sub_smul]
    rw [hscalar, LinearMap.det_smul, hdim]
    simp

noncomputable def rationalPrime11 :
    HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
    ⟨11, by decide⟩

theorem source_nonvacuity_control :
    IsEulerFactor (baseTrivialRep ℚ) rationalPrime11
      (fun z => 1 - z) ∧
    (1 : ℂ) ≠ 0 := by
  exact ⟨baseTrivialRep_isEulerFactor ℚ rationalPrime11,
    one_ne_zero⟩

theorem source_eulerFactor_at_zero
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K))
    {P : ℂ → ℂ}
    (h : IsEulerFactor ρ v P) :
    P 0 = 1 := by
  rcases h with ⟨Q, hQ, hv, σ, hF, A, hA, hP⟩
  simpa using hP 0

theorem source_zero_function_rejected
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ IsEulerFactor ρ v (fun _ => 0) := by
  intro h
  have hz := source_eulerFactor_at_zero ρ v h
  norm_num at hz

end SourceInterface

end Wave8Wall3

#print axioms Wave8Wall3.Cartier.source_fifth_power
#print axioms Wave8Wall3.Cartier.source_coefficient
#print axioms Wave8Wall3.Cartier.M_source
#print axioms Wave8Wall3.Cartier.M_U
#print axioms Wave8Wall3.Cartier.M_Up
#print axioms Wave8Wall3.Cartier.U_minor
#print axioms Wave8Wall3.Cartier.Up_minor
#print axioms Wave8Wall3.Cartier.generator_actions
#print axioms Wave8Wall3.Cartier.projected_negative_control

#print axioms Wave8Wall3.Golden.phi_relations
#print axioms Wave8Wall3.Golden.original_jet_certificate
#print axioms Wave8Wall3.Golden.mod11_separation
#print axioms Wave8Wall3.Golden.quartic_norm
#print axioms Wave8Wall3.Golden.quartic_difference
#print axioms Wave8Wall3.Golden.quartic_mod11
#print axioms Wave8Wall3.Golden.mod121_control

#print axioms Wave8Wall3.RationalWitness.rational_pair_product

#print axioms Wave8Wall3.GroupTheory.doubleSwap_controls
#print axioms Wave8Wall3.GroupTheory.unit3Hom_nontrivial
#print axioms Wave8Wall3.GroupTheory.false_residue_target
#print axioms Wave8Wall3.GroupTheory.cycle5_controls
#print axioms Wave8Wall3.GroupTheory.no_even_conjugator
#print axioms Wave8Wall3.GroupTheory.five_classes_distinct
#print axioms Wave8Wall3.GroupTheory.even_inverse_control
#print axioms Wave8Wall3.GroupTheory.A5_perfect
#print axioms Wave8Wall3.GroupTheory.A5_to_abelian_trivial
#print axioms Wave8Wall3.GroupTheory.table_characters
#print axioms Wave8Wall3.GroupTheory.signed5_controls
#print axioms Wave8Wall3.GroupTheory.table_cross
#print axioms Wave8Wall3.GroupTheory.delta_crossCorrelation
#print axioms Wave8Wall3.GroupTheory.central_signed_cross
#print axioms Wave8Wall3.GroupTheory.autocorrelation_at_one_nonnegative
#print axioms Wave8Wall3.GroupTheory.no_autocorrelation_of_zero_identity
#print axioms Wave8Wall3.GroupTheory.signed5_not_autocorrelation
#print axioms Wave8Wall3.GroupTheory.scalar_semilinearity_forces_identity

#print axioms Wave8Wall3.SourceInterface.identity_isFrobeniusAt
#print axioms Wave8Wall3.SourceInterface.baseTrivialRep_inertiaInvariants
#print axioms Wave8Wall3.SourceInterface.baseTrivialRep_isEulerFactor
#print axioms Wave8Wall3.SourceInterface.source_nonvacuity_control
#print axioms Wave8Wall3.SourceInterface.source_eulerFactor_at_zero
#print axioms Wave8Wall3.SourceInterface.source_zero_function_rejected
