import Pencil
import BoxResidueLevels

noncomputable section
namespace Seat54
open Polynomial Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

def Sparse (E : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Finset.range X → (∀ i ∈ S, i ∈ E) → (S.card : ℝ) < ε * X

theorem multiples {E : Set ℕ} (h : Sparse E) {q : ℕ} (hq : 0 < q) :
    ∃ᶠ n : ℕ in atTop, q ∣ n ∧ n ∉ E := by
  refine frequently_atTop.mpr fun B => ?_
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h (1/(q*2 : ℝ)) (by positivity))
  let M := A+B+1
  let g (i : ℕ) := q*(M+i)
  have hi : Function.Injective g := fun _ _ e => Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hq e)
  have hX : A ≤ q*(2*M) := le_trans (by unfold M; omega : A ≤ 2*M) (Nat.le_mul_of_pos_left _ hq)
  by_contra! hn
  have bad := hA _ hX ((Finset.range M).image g) (by
    intro n hmem
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hmem
    have := Finset.mem_range.mp hi'
    exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (by omega : M+i < 2*M) hq)) (by
      intro n hmem
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
      exact hn _ (le_trans (by unfold M; omega : B ≤ M+i) (Nat.le_mul_of_pos_left _ hq))
        (dvd_mul_right q _))
  rw [Finset.card_image_of_injective _ hi,Finset.card_range] at bad
  push_cast at bad
  exact (lt_irrefl (M : ℝ)) (bad.trans_eq (by field_simp))

abbrev Pair := ℚ[X] × ℚ[X]

def Hit (s t : ℝ) (f : BinaryPolynomial) (r e : ℕ) (P : Pair) (n : ℕ) : Prop :=
  ∃ z ∈ cone s t, value (liftRat f) z = (r : ℝ) + (n : ℝ)^e ∧
    P.1.eval (n : ℚ) = (z.1 : ℚ) ∧ P.2.eval (n : ℚ) = (z.2 : ℚ)

def Branches (s t : ℝ) (f : BinaryPolynomial) (r e : ℕ) (L : Finset Pair) : Prop :=
  ∃ E, Sparse E ∧ ∀ᶠ n : ℕ in atTop, n ∉ E → ∃ P ∈ L, Hit s t f r e P n

def ClearsAt (P : ℚ[X]) (q : ℕ) : Prop :=
  ∀ n : ℕ, q ∣ n → ∃ j : ℤ, P.eval (n : ℚ) = P.eval 0 + j

theorem clearOne (P : ℚ[X]) : ∃ q : ℕ, 0 < q ∧ ClearsAt P q := by
  obtain ⟨W,hW⟩ := X_dvd_iff.mpr
    (show (P - C (P.eval 0)).coeff 0 = 0 by simp [coeff_zero_eq_eval_zero])
  obtain ⟨q,hq,h⟩ := clear_values W
  refine ⟨q,hq,?_⟩
  rintro _ ⟨m,rfl⟩
  obtain ⟨i,hi⟩ := h (q*m)
  refine ⟨(m:ℤ)*i,?_⟩
  have he := congrArg (Polynomial.eval ((q*m:ℕ):ℚ)) hW
  rw [eval_sub,eval_C,eval_mul,eval_X,sub_eq_iff_eq_add] at he
  rw [he,Int.cast_mul,← hi]
  push_cast
  ring

theorem clearList (L : Finset Pair) :
    ∃ q : ℕ, 0 < q ∧ ∀ P ∈ L, ClearsAt P.1 q ∧ ClearsAt P.2 q := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert P L _ ih =>
    obtain ⟨a,ha,A⟩ := clearOne P.1
    obtain ⟨b,hb,B⟩ := clearOne P.2
    obtain ⟨c,hc,H⟩ := ih
    refine ⟨a*b*c,by positivity,?_⟩
    intro R hR
    rcases Finset.mem_insert.mp hR with rfl | h
    · exact ⟨fun n hn => A n (((dvd_mul_right a b).trans (dvd_mul_right _ c)).trans hn),
             fun n hn => B n (((dvd_mul_left b a).trans (dvd_mul_right _ c)).trans hn)⟩
    · exact ⟨fun n hn => (H R h).1 n ((dvd_mul_left _ _).trans hn),
             fun n hn => (H R h).2 n ((dvd_mul_left _ _).trans hn)⟩

theorem integralGrid {P : ℚ[X]} {q n : ℕ} (H : ClearsAt P q)
    (hd : q ∣ n) {z : ℤ} (hz : P.eval (n : ℚ) = z) :
    (∃ i : ℤ, P.eval 0 = i) ∧ ∀ m : ℕ, q ∣ m → ∃ j : ℤ, P.eval (m : ℚ) = j := by
  obtain ⟨k,hk⟩ := H n hd
  have hi : P.eval 0 = ((z-k:ℤ):ℚ) := by rw [Int.cast_sub,← hz,hk]; ring
  refine ⟨⟨_,hi⟩,fun m hm => ?_⟩
  obtain ⟨u,hu⟩ := H m hm
  exact ⟨z-k+u,by rw [hu,hi,Int.cast_add]⟩

theorem recurring {s t : ℝ} {f : BinaryPolynomial} {r e q : ℕ} {L : Finset Pair}
    (h : Branches s t f r e L) (hq : 0 < q) :
    ∃ P ∈ L, ∃ᶠ n : ℕ in atTop, q ∣ n ∧ Hit s t f r e P n := by
  obtain ⟨E,hE,hL⟩ := h
  have H : ∃ᶠ n : ℕ in atTop, ∃ P : ↥L, q ∣ n ∧ Hit s t f r e P.val n := by
    apply ((multiples hE hq).and_eventually hL).mono
    rintro n ⟨⟨hd,hn⟩,H⟩
    obtain ⟨P,hP,hp⟩ := H hn
    exact ⟨⟨P,hP⟩,hd,hp⟩
  obtain ⟨P,hP⟩ := frequently_exists.mp H
  exact ⟨P.val,P.property,hP⟩

theorem hitIdentity {s t : ℝ} {f : BinaryPolynomial} {r e : ℕ} {P : Pair}
    (h : ∃ᶠ n : ℕ in atTop, Hit s t f r e P n) :
    MvPolynomial.eval₂ C ![P.1,P.2] f = C (r:ℚ) + X^e := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨n,⟨z,_,hv,hx,hy⟩,hn⟩ :=
    (h.and_eventually (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x))).exists
  refine ⟨(n:ℚ),?_,hn⟩
  change Polynomial.eval _ _ = Polynomial.eval _ _
  rw [specialize,hx,hy,eval_add,eval_C,eval_pow,eval_X]
  rw [lifted_value] at hv
  change integerEvaluation f z = _
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact hv

end Seat54
end

noncomputable section
namespace Seat54
open Polynomial Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

def Saving (f : BinaryPolynomial) : Prop :=
  ∃ K δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ T, Levels f N T →
    (T.card : ℝ) ≤ K * N^(1-δ)

theorem clearBinary (f : BinaryPolynomial) :
    ∃ D : ℕ, 0 < D ∧ ∀ z, ∃ a : ℤ, (D:ℚ) * integerEvaluation f z = a := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den,a.den_pos,fun z => ⟨a.num,?_⟩⟩
    rw [integerEvaluation,evaluation,MvPolynomial.eval_C,mul_comm,
      ← eq_div_iff (by exact_mod_cast a.den_ne_zero),a.num_div_den]
  | add p q hp hq =>
    obtain ⟨D,hD,h⟩ := hp
    obtain ⟨E,hE,g⟩ := hq
    refine ⟨D*E,by positivity,fun z => ?_⟩
    obtain ⟨a,ha⟩ := h z
    obtain ⟨b,hb⟩ := g z
    refine ⟨E*a+D*b,?_⟩
    have hsum : integerEvaluation (p+q) z = integerEvaluation p z + integerEvaluation q z :=
      MvPolynomial.eval_add
    rw [hsum,Int.cast_add,Int.cast_mul,Int.cast_mul,← ha,← hb]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨D,hD,h⟩ := hp
    refine ⟨D,hD,fun z => ?_⟩
    obtain ⟨a,ha⟩ := h z
    refine ⟨a * ![z.1,z.2] i,?_⟩
    unfold integerEvaluation evaluation at *
    rw [MvPolynomial.eval_mul,← mul_assoc,ha,MvPolynomial.eval_X,Int.cast_mul]
    fin_cases i <;> rfl

theorem ofSaving {f : BinaryPolynomial} (h : Saving f) : ResidueLevels f := by
  obtain ⟨K,δ,hδ,H⟩ := h
  obtain ⟨D,hD,hd⟩ := clearBinary f
  let η := min δ (1/2)
  let C := max K 2
  have hc : 2 ≤ C := le_max_right _ _
  have he : 0 < η := lt_min hδ (by norm_num)
  have he' : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hc' : 0 < C := by linarith
  refine ⟨D,C,η,hD,hc',he,he',hd,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with N hN hn
  have hp : 0 < N := by linarith
  refine ⟨2,Set.univ,Nat.prime_two,?_,?_,?_⟩
  · norm_num only [Nat.cast_ofNat]
    exact hc.trans (le_mul_of_one_le_right hc'.le (Real.one_le_rpow hn (by linarith)))
  · intro T ht _
    refine (hN T ht).trans ?_
    rw [← Real.rpow_add hp]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hn
      (by linarith [show η ≤ δ from min_le_left _ _])) (by positivity) hc'.le
  · intro c _ T _ ht
    have h0 : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun r hr => (ht r hr).1 (Set.mem_univ r)
    rw [h0,Finset.card_empty,Nat.cast_zero]
    positivity

theorem toSaving {f : BinaryPolynomial} (h : ResidueLevels f) : Saving f := by
  classical
  obtain ⟨D,C,η,_,hc,he,_,_,h⟩ := h
  refine ⟨C+C^2,η/4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hn hN
  obtain ⟨p,bad,hp,hp',hb,hf⟩ := hn
  intro T ht
  have hn : 0 < N := by linarith
  let B := T.filter fun r => r ∈ bad
  let G := T.filter fun r => r ∉ bad
  have heq : (T.card : ℝ) = B.card + (G.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := T) (fun r => r ∈ bad)).symm
  have hB := hb B (fun r hr => ht r (Finset.mem_filter.mp hr).1)
    (fun _ hr => (Finset.mem_filter.mp hr).2)
  have hmap : (G : Set ℚ).MapsTo (residue D p) (Finset.range p) := by
    intro r _
    apply Finset.mem_range.mpr
    have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hx := Int.emod_lt_of_pos ((D * r.num : ℤ) / (r.den : ℤ)) hpos
    unfold residue
    omega
  have hG : (G.card : ℝ) ≤ C^2 * (N^(1-η)*N^(3*η/4)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
    calc
      _ ≤ ∑ _c ∈ Finset.range p, C*N^(3*η/4) := by
        refine Finset.sum_le_sum fun c hmem => hf c (Finset.mem_range.mp hmem) _
          (fun r hr => ht r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
          (fun _ hr => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2,
            (Finset.mem_filter.mp hr).2⟩)
      _ = p * (C*N^(3*η/4)) := by simp
      _ ≤ C*N^(1-η) * (C*N^(3*η/4)) := mul_le_mul_of_nonneg_right hp' (by positivity)
      _ = C^2 * (N^(1-η)*N^(3*η/4)) := by ring
  rw [heq]
  refine (add_le_add hB hG).trans_eq ?_
  rw [← add_mul,← Real.rpow_add hn,show 1-η+3*η/4 = 1-η/4 by ring]

theorem residueIff (f : BinaryPolynomial) : ResidueLevels f ↔ Saving f :=
  ⟨toSaving,ofSaving⟩

theorem translated (k : ℕ) : ResidueLevels GoodResidue.quartic ∧
    ResidueLevels (GoodResidue.escape k) := by
  have aligned (f : BinaryPolynomial) : GoodResidue.ResidueLevels f = ResidueLevels f := rfl
  rw [← aligned,← aligned]
  exact ⟨GoodResidue.quartic_levels,GoodResidue.escape_levels k⟩

def grid (x : ℝ) : Finset ℤ := Finset.Icc (-⌊x⌋₊:ℤ) (⌊x⌋₊:ℤ)

theorem gridBound {x : ℝ} (hx : 1 ≤ x) :
    ((grid x).card:ℝ) ≤ 3*x := by
  have e : (grid x).card = 2*⌊x⌋₊+1 := by unfold grid; rw [Int.card_Icc]; omega
  rw [e]
  push_cast
  linarith [Nat.floor_le (show 0 ≤ x by linarith)]

theorem gridMem {x : ℝ} {a : ℤ} (ha : |(a:ℝ)| ≤ x) : a ∈ grid x := by
  have h : a.natAbs ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs,Int.cast_abs]; exact ha)
  have h' : |a| ≤ (⌊x⌋₊:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  exact Finset.mem_Icc.mpr (abs_le.mp h')

theorem pullback (g h : BinaryPolynomial) : ResidueLevels (g^2+h^4) := by
  obtain ⟨D,hD,H⟩ := clearBinary g
  obtain ⟨E,hE,J⟩ := clearBinary h
  apply ofSaving
  refine ⟨9*D*E,1/4,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
  intro T ht
  let u := (D:ℝ)*N^(1/2:ℝ)
  let v := (E:ℝ)*N^(1/4:ℝ)
  have hn : 0 < N := by linarith
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD)
    (Real.one_le_rpow hN (by norm_num))
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hE)
    (Real.one_le_rpow hN (by norm_num))
  let F (z : ℤ × ℤ) := ((z.1:ℚ)/D)^2 + ((z.2:ℚ)/E)^4
  have sub : T ⊆ (grid u ×ˢ grid v).image F := by
    intro r hr
    obtain ⟨⟨z,rfl⟩,hz⟩ := ht r hr
    obtain ⟨a,ha⟩ := H z
    obtain ⟨b,hb⟩ := J z
    have hg : integerEvaluation (g^2+h^4) z =
        integerEvaluation g z ^ 2 + integerEvaluation h z ^ 4 := by
      simp [integerEvaluation,evaluation]
    rw [hg] at hz ⊢
    have hl := (abs_le.mp hz).2
    push_cast at hl
    have hg' : |(integerEvaluation g z:ℝ)| ≤ N^(1/2:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [sq_abs,← Real.rpow_mul_natCast hn.le]
      norm_num
      linarith [show (0:ℝ) ≤ (integerEvaluation h z:ℝ)^4 by positivity]
    have hh' : |(integerEvaluation h z:ℝ)| ≤ N^(1/4:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      rw [Even.pow_abs (by decide : Even 4),← Real.rpow_mul_natCast hn.le]
      norm_num
      linarith [sq_nonneg (integerEvaluation g z:ℝ)]
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨gridMem ?_,gridMem ?_⟩,?_⟩
    · have ha' := congrArg (Rat.cast : ℚ → ℝ) ha
      push_cast at ha'
      change |(a:ℝ)| ≤ _
      rw [← ha',abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hg' (by positivity)
    · have hb' := congrArg (Rat.cast : ℚ → ℝ) hb
      push_cast at hb'
      change |(b:ℝ)| ≤ _
      rw [← hb',abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hh' (by positivity)
    · change ((a:ℚ)/D)^2 + ((b:ℚ)/E)^4 = _
      rw [← ha,← hb,mul_div_cancel_left₀ _ (by positivity : (D:ℚ) ≠ 0),
        mul_div_cancel_left₀ _ (by positivity : (E:ℚ) ≠ 0)]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product] at bound
  apply (Nat.cast_le (α := ℝ) |>.mpr bound).trans
  rw [Nat.cast_mul]
  refine (mul_le_mul (gridBound hu) (gridBound hv) (by positivity) (by linarith)).trans_eq ?_
  unfold u v
  rw [show (1-1/4:ℝ) = 1/2+1/4 by ring,Real.rpow_add hn]
  ring

end Seat54
end
noncomputable section
namespace Seat54
open Polynomial Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

theorem extendHit {s t : ℝ} {f : BinaryPolynomial} {r e q : ℕ} {P : Pair}
    (hst : s < t) (c : ClearsAt P.1 q ∧ ClearsAt P.2 q)
    (h : ∃ᶠ n : ℕ in atTop, q ∣ n ∧ Hit s t f r e P n) :
    ∀ᶠ n : ℕ in atTop, q ∣ n → Hit s t f r e P n := by
  let A := P.1.map (algebraMap ℚ ℝ)
  let B := P.2.map (algebraMap ℚ ℝ)
  obtain ⟨N,hN⟩ := sector_tail A B hst
  have large : ∀ᶠ n : ℕ in atTop, N ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)
  obtain ⟨i,⟨hd,w,hw,_,hx,hy⟩,hi⟩ := (h.and_eventually large).exists
  have path : (A.eval (i:ℝ),B.eval (i:ℝ)) ∈ sector s t := by
    have a := real_eval P.1 i
    have b := real_eval P.2 i
    rw [hx] at a
    rw [hy] at b
    push_cast at a b
    rw [show A.eval (i:ℝ) = (w.1:ℝ) from a,show B.eval (i:ℝ) = (w.2:ℝ) from b]
    exact hw
  have ident := hitIdentity (h.mono fun _ hn => hn.2)
  filter_upwards [large] with n hn
  intro dn
  obtain ⟨x,ex⟩ := (integralGrid c.1 hd hx).2 n dn
  obtain ⟨y,ey⟩ := (integralGrid c.2 hd hy).2 n dn
  refine ⟨(x,y),?_,?_,ex,ey⟩
  · have a := real_eval P.1 n
    have b := real_eval P.2 n
    rw [ex] at a
    rw [ey] at b
    push_cast at a b
    have p := hN _ _ hi hn path
    rw [show A.eval (n:ℝ) = (x:ℝ) from a,show B.eval (n:ℝ) = (y:ℝ) from b] at p
    exact p
  · have he := congrArg (Polynomial.eval (n:ℚ)) ident
    rw [specialize,ex,ey,eval_add,eval_C,eval_pow,eval_X] at he
    rw [lifted_value,show integerEvaluation f (x,y) = (r:ℚ)+(n:ℚ)^e from he]
    push_cast
    rfl

theorem powerGrid {s t : ℝ} {f : BinaryPolynomial} {r e q k : ℕ} {L : Finset Pair}
    (hst : s < t) (hq : 0 < q) (hk : 0 < k)
    (cl : ∀ P ∈ L, ClearsAt P.1 q ∧ ClearsAt P.2 q) (h : Branches s t f r e L) :
    ∃ P ∈ L, PowerLift s t f r (q^(k*e)) e
      (P.1.comp (C ((q^k:ℕ):ℚ)*X)) (P.2.comp (C ((q^k:ℕ):ℚ)*X)) := by
  obtain ⟨P,hP,hf⟩ := recurring h hq
  have lim : Tendsto (fun n : ℕ => q^k*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n (by positivity)) tendsto_id
  refine ⟨P,hP,?_⟩
  filter_upwards [lim.eventually (extendHit hst (cl P hP) hf)] with n hn
  obtain ⟨z,hz,hv,hx,hy⟩ := hn ((dvd_pow_self q hk.ne').trans (dvd_mul_right _ _))
  refine ⟨z,hz,?_,?_,?_⟩
  · rw [hv,Nat.cast_mul,mul_pow,pow_mul,Nat.cast_pow]
    push_cast
    rfl
  · rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,hx]
  · rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,hy]

theorem commonStep {s t : ℝ} {f : BinaryPolynomial} {r a b : ℕ} {L R : Finset Pair}
    (hst : s < t) (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    (hl : Branches s t f r a L) (hr : Branches s t f r b R) : TwoCovers s t f := by
  classical
  obtain ⟨q,hq,h⟩ := clearList (L ∪ R)
  obtain ⟨P,_,hp⟩ := powerGrid hst hq (by omega : 0 < b)
    (fun P hP => h P (Finset.mem_union_left _ hP)) hl
  obtain ⟨Q,_,hu⟩ := powerGrid hst hq (by omega : 0 < a)
    (fun P hP => h P (Finset.mem_union_right _ hP)) hr
  rw [Nat.mul_comm b a] at hp
  exact ⟨r,q^(a*b),a,b,_,_,_,_,by positivity,ha,hb,hc,hp,hu⟩

theorem excludeArc {s t : ℝ} {f : BinaryPolynomial} {r a b : ℕ} {L R : Finset Pair}
    (hst : s < t) (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    (hl : Branches s t f r a L) (hr : Branches s t f r b R) :
    ¬ ArcPair s t (liftRat f) := fun h =>
  no_section hst h (descent_two_covers hst h (commonStep hst ha hb hc hl hr))

theorem wideExample (e : ℕ) : Branches 0 (2*Real.pi) (MvPolynomial.X 0) 0 e
    {(X^e,0)} := by
  refine ⟨∅,?_,Eventually.of_forall fun n _ => ?_⟩
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    intro S _ h
    have hs : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h x hx
    rw [hs,Finset.card_empty,Nat.cast_zero]
    positivity
  · refine ⟨(X^e,0),Finset.mem_singleton_self _,((n:ℤ)^e,0),?_,?_,?_,?_⟩
    · exact ⟨(n:ℝ)^e,0,by positivity,le_rfl,by positivity,by simp⟩
    · simp [value,liftRat]
    · simp
    · simp

end Seat54
end
noncomputable section
namespace Seat54
open Polynomial Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

-- A rational graph on the power parameter, including non-monic denominators.
theorem rationalTail (A B : ℚ[X]) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, B.eval (n:ℚ) ≠ 0 →
      A.eval (n:ℚ) = B.eval (n:ℚ) * z → (A / B).eval (n:ℚ) = z := by
  by_cases hb : B = 0
  · simp [hb]
  obtain ⟨d,hd,h⟩ := clear_values (A/B)
  have hn : Tendsto (Nat.cast : ℕ → ℚ) atTop (Bornology.cobounded ℚ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [← Rat.norm_cast_real,Rat.cast_natCast,Real.norm_eq_abs,Nat.abs_cast] using
      (show Tendsto (fun x : ℕ => ‖(x:ℝ)‖) atTop atTop by
        simpa only [Real.norm_eq_abs,Nat.abs_cast] using (tendsto_natCast_atTop_atTop (R := ℝ)))
  have sm := hn.eventually ((isLittleO_cobounded_of_degree_lt (degree_mod_lt A hb)).def
    (show 0 < 1 / (2*(d:ℝ)) by positivity))
  filter_upwards [sm] with n hn'
  intro z hnz hz
  obtain ⟨i,hi⟩ := h n
  have he := congrArg (Polynomial.eval (n:ℚ)) (EuclideanDomain.mod_add_div A B)
  rw [eval_add,eval_mul,hz] at he
  have eq : (d:ℚ) * (A % B).eval (n:ℚ) =
      B.eval (n:ℚ) * (((d:ℤ)*z-i:ℤ):ℚ) := by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← hi]
    linear_combination (d:ℚ) * he
  have small : ‖(((d:ℤ)*z-i:ℤ):ℚ)‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ (norm_nonneg (B.eval (n:ℚ)))
    rw [← norm_mul,← eq,norm_mul,mul_one]
    have hd' : ‖(d:ℚ)‖ = (d:ℝ) := by rw [← Rat.norm_cast_real,Rat.cast_natCast,
      Real.norm_eq_abs,Nat.abs_cast]
    rw [hd']
    apply (mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg d)).trans_lt
    rw [← mul_assoc,show (d:ℝ)*(1/(2*d)) = 1/2 by field_simp]
    linarith [norm_pos_iff.mpr hnz]
  have hz' : (d:ℤ)*z-i = 0 := by
    by_contra hne
    rw [← Rat.norm_cast_real,Rat.cast_intCast,Real.norm_eq_abs] at small
    exact (not_le.mpr small) (by exact_mod_cast Int.one_le_abs hne)
  apply mul_left_cancel₀ (by positivity : (d:ℚ) ≠ 0)
  rw [hi,← sub_eq_zero.mp hz',Int.cast_mul,Int.cast_natCast]

abbrev FractionPair := Pair × Pair

def graphAt (P : Pair) (n : ℕ) (z : ℤ) : Prop :=
  P.2.eval (n:ℚ) ≠ 0 ∧ P.1.eval (n:ℚ) = P.2.eval (n:ℚ) * z

def quotPair (R : FractionPair) : Pair := (R.1.1/R.1.2,R.2.1/R.2.2)

def RationalGraphs (s t : ℝ) (f : BinaryPolynomial) (r e : ℕ)
    (L : Finset FractionPair) : Prop :=
  ∃ E, Sparse E ∧ ∀ᶠ n : ℕ in atTop, n ∉ E →
    ∃ z ∈ cone s t, value (liftRat f) z = (r:ℝ)+(n:ℝ)^e ∧
      ∃ R ∈ L, graphAt R.1 n z.1 ∧ graphAt R.2 n z.2

theorem rationalBranches {s t : ℝ} {f : BinaryPolynomial} {r e : ℕ} {L : Finset FractionPair}
    (h : RationalGraphs s t f r e L) : Branches s t f r e (L.image quotPair) := by
  obtain ⟨E,he,H⟩ := h
  refine ⟨E,he,?_⟩
  have tail : ∀ᶠ n : ℕ in atTop, ∀ R ∈ L, ∀ z : Plane, graphAt R.1 n z.1 →
      graphAt R.2 n z.2 → (quotPair R).1.eval (n:ℚ) = z.1 ∧ (quotPair R).2.eval (n:ℚ) = z.2 := by
    refine (eventually_all_finset L).mpr fun R _ => ?_
    filter_upwards [rationalTail R.1.1 R.1.2,rationalTail R.2.1 R.2.2] with n h₁ h₂
    exact fun z hx hy => ⟨h₁ _ hx.1 hx.2,h₂ _ hy.1 hy.2⟩
  filter_upwards [tail,H] with n hn hN
  intro h'
  obtain ⟨z,hz,hv,R,hR,hx,hy⟩ := hN h'
  exact ⟨quotPair R,Finset.mem_image_of_mem _ hR,z,hz,hv,hn R hR z hx hy⟩

end Seat54
end
noncomputable section
namespace Seat54
open Polynomial Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

theorem denomBound (S : Finset ℤ) (H : ℝ) (hH : 0 < H)
    (width : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ H) :
    ∃ D : ℤ, D ≠ 0 ∧ (D:ℝ)^2 ≤ H^(S.card*(S.card-1)) ∧
      ∀ x ∈ S, (∏ y ∈ S.erase x, (x-y)) ∣ D := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨d,hd,hs,h⟩ := ih (fun x hx y hy => width x (Finset.mem_insert_of_mem hx)
      y (Finset.mem_insert_of_mem hy))
    let b := ∏ y ∈ S, (a-y)
    have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx =>
      sub_ne_zero.mpr (fun e => ha (e.symm ▸ hx))
    have hsize : |(b:ℝ)| ≤ H^S.card := by
      unfold b
      rw [Int.cast_prod,Finset.abs_prod,← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
      intro x hx
      rw [Int.cast_sub]
      exact width a (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)
    refine ⟨b*d,mul_ne_zero hb hd,?_,?_⟩
    · rw [Int.cast_mul,mul_pow,Finset.card_insert_of_notMem ha]
      have ht : (S.card+1)*(S.card+1-1) = S.card*2 + S.card*(S.card-1) := by
        cases S.card with
        | zero => rfl
        | succ n => simp only [Nat.add_sub_cancel]; ring
      rw [ht,pow_add,pow_mul]
      apply mul_le_mul _ hs (sq_nonneg _) (by positivity)
      exact (sq_abs (b:ℝ)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hsize 2)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Finset.erase_insert ha]
        exact dvd_mul_right _ _
      · have hne : a ≠ i := by rintro rfl; exact ha hi
        rw [Finset.erase_insert_of_ne hne,Finset.prod_insert
          (show a ∉ S.erase i from fun hh => ha (Finset.mem_erase.mp hh).2)]
        apply mul_dvd_mul _ (h i hi)
        rw [← neg_sub a i,neg_dvd]
        exact Finset.dvd_prod_of_mem (fun y => a-y) hi

theorem clearedCoeff {S : Finset ℤ} (P : ℝ[X]) (hp : P.degree < S.card)
    (hv : ∀ x ∈ S, ∃ z : ℤ, P.eval (x:ℝ) = z) {D : ℤ}
    (hd : ∀ x ∈ S, (∏ y ∈ S.erase x, (x-y)) ∣ D) :
    ∃ z : ℤ, (D:ℝ)*P.coeff (S.card-1) = z := by
  have hi : Set.InjOn (Int.cast : ℤ → ℝ) S := Int.cast_injective.injOn
  rw [Lagrange.coeff_eq_sum hi hp,Finset.mul_sum]
  have each (x : ℤ) (hx : x ∈ S) :
      ∃ a : ℤ, (D:ℝ) * (P.eval (x:ℝ) / ∏ y ∈ S.erase x, ((x:ℝ)-y)) = a := by
    obtain ⟨b,hb⟩ := hv x hx
    obtain ⟨c,hc⟩ := hd x hx
    have hn : (∏ y ∈ S.erase x, ((x:ℝ)-y)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy =>
      sub_ne_zero.mpr (Int.cast_injective.ne (Finset.mem_erase.mp hy).1.symm)
    refine ⟨c*b,?_⟩
    rw [hc,hb,Int.cast_mul,Int.cast_prod,Int.cast_mul]
    simp only [Int.cast_sub]
    field_simp
  choose! a ha using each
  exact ⟨∑ x ∈ S, a x,by rw [Int.cast_sum]; exact Finset.sum_congr rfl ha⟩

def Tower (F : ℕ → ℝ → ℝ) (k : ℕ) (T U : ℝ) : Prop :=
  ∀ j < k, ∀ x ∈ Set.Icc T U, HasDerivAt (F j) (F (j+1) x) x

theorem repeatedRolle {k : ℕ} {T U : ℝ} {F : ℕ → ℝ → ℝ} (h : Tower F k T U)
    {P : ℝ[X]} (hp : P.natDegree ≤ k)
    (x : Fin (k+1) → ℝ) (hx : StrictMono x)
    (hI : ∀ i, x i ∈ Set.Icc T U) (hv : ∀ i, F 0 (x i) = P.eval (x i)) :
    ∃ u ∈ Set.Icc T U, F k u = k.factorial * P.coeff k := by
  induction k generalizing P F with
  | zero =>
    refine ⟨x 0,hI 0,?_⟩
    rw [hv,Nat.factorial_zero,Nat.cast_one,one_mul]
    exact (congrArg (Polynomial.eval (x 0)) (eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero hp))).trans eval_C
  | succ k ih =>
    have step (i : Fin (k+1)) : ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ),
        F 1 y = (derivative P).eval y := by
      let G := fun t => F 0 t - P.eval t
      let G' := fun t => F 1 t - (derivative P).eval t
      have hg (t : ℝ) (ht : t ∈ Set.Icc (x i.castSucc) (x i.succ)) : HasDerivAt G (G' t) t :=
        (h 0 (by omega) t ⟨(hI _).1.trans ht.1,ht.2.trans (hI _).2⟩).sub (P.hasDerivAt t)
      obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero (f := G) (f' := G')
        (hx Fin.castSucc_lt_succ) (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
        (by simp only [G,hv,sub_self]) (fun t ht => hg t (Set.Ioo_subset_Icc_self ht))
      exact ⟨u,hu,sub_eq_zero.mp he⟩
    choose y hy hyv using step
    have hym : StrictMono y := fun i j hij =>
      (hy i).2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le)
    have hyi (i) : y i ∈ Set.Icc T U :=
      ⟨(hI _).1.trans (hy i).1.le,(hy i).2.le.trans (hI _).2⟩
    obtain ⟨u,hu,he⟩ := ih (F := fun j => F (j+1)) (P := derivative P)
      (fun j hj => h (j+1) (by omega))
      ((natDegree_derivative_le P).trans (by omega)) y hym hyi hyv
    refine ⟨u,hu,?_⟩
    rw [he,coeff_derivative,Nat.factorial_succ]
    push_cast
    ring

theorem shortSamples {k : ℕ} (hk : 0 < k) {T U C : ℝ} (ht : 0 < T) (hc : C^2 < T)
    {F : ℕ → ℝ → ℝ} (h : Tower F k T U)
    (bd : ∀ x ∈ Set.Icc T U, F k x ≠ 0 ∧ |F k x| ≤ C / T)
    (S : Finset ℤ) (hI : ∀ x ∈ S, (x:ℝ) ∈ Set.Icc T U)
    (hi : ∀ x ∈ S, ∃ z : ℤ, F 0 (x:ℝ) = z)
    (hw : ∀ x ∈ S, ∀ y ∈ S, |(x:ℝ)-y| ≤ T^(1/((k:ℝ)*(k+1)))) :
    S.card ≠ k+1 := by
  intro hcard
  let V := (Int.cast : ℤ → ℝ)
  let P := Lagrange.interpolate S V (fun x => F 0 (x:ℝ))
  have inj : Set.InjOn V S := Int.cast_injective.injOn
  have hp : P.degree < S.card := Lagrange.degree_interpolate_lt _ inj
  have hn : P.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    exact fun n hn => (degree_lt_iff_coeff_zero P _).mp hp n (by omega)
  have hev (x) (hx : x ∈ S) : P.eval (x:ℝ) = F 0 (x:ℝ) :=
    Lagrange.eval_interpolate_at_node _ inj hx
  let e := S.orderEmbOfFin hcard
  have he (i) : e i ∈ S := S.orderEmbOfFin_mem hcard i
  obtain ⟨u,hu,heq⟩ := repeatedRolle h hn (fun i => (e i:ℝ))
    (fun _ _ hlt => Int.cast_lt.mpr (e.strictMono hlt)) (fun i => hI _ (he i))
    (fun i => (hev _ (he i)).symm)
  obtain ⟨D,hd,hsize,hdiv⟩ := denomBound S _ (by positivity) hw
  obtain ⟨z,hz⟩ := clearedCoeff P hp (fun x hx => by rw [hev _ hx]; exact hi x hx) hdiv
  rw [hcard,Nat.add_sub_cancel] at hz hsize
  rw [← Real.rpow_mul_natCast ht.le] at hsize
  push_cast at hsize
  rw [show (1/((k:ℝ)*(k+1)))*((k+1)*k) = 1 by field_simp,Real.rpow_one] at hsize
  have hprod : (D:ℝ)*F k u = ((k.factorial:ℤ)*z:ℤ) := by
    rw [heq,Int.cast_mul,Int.cast_natCast,← hz]
    ring
  obtain ⟨hne,hb⟩ := bd u hu
  have hp' : (k.factorial:ℤ)*z ≠ 0 := by
    intro h0
    rw [h0,Int.cast_zero] at hprod
    exact mul_ne_zero (by exact_mod_cast hd : (D:ℝ) ≠ 0) hne hprod
  have low : 1 ≤ |(D:ℝ)*F k u| := by rw [hprod]; exact_mod_cast Int.one_le_abs hp'
  rw [abs_mul] at low
  have hlt : T ≤ |(D:ℝ)| * C := by
    have hh := low.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    rw [← mul_div_assoc,le_div_iff₀ ht,one_mul] at hh
    exact hh
  have hh := pow_le_pow_left₀ ht.le hlt 2
  rw [mul_pow,sq_abs] at hh
  exact (not_lt.mpr hh) ((mul_le_mul_of_nonneg_right hsize (sq_nonneg C)).trans_lt
    (by rw [sq T]; exact mul_lt_mul_of_pos_left hc ht))

end Seat54
end
noncomputable section
namespace Seat54
open Polynomial Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

def Rare (g : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (F : ℕ → ℝ → ℝ) (C : ℝ), 0 < k ∧ F 0 = g ∧
    ∀ᶠ T : ℝ in atTop, ∀ U : ℝ, Tower F k T U ∧
      ∀ x ∈ Set.Icc T U, F k x ≠ 0 ∧ |F k x| ≤ C/T

def integerTimes (g : ℝ → ℝ) : Set ℕ := {i | ∃ z : ℤ, g i = z}

theorem blockCount {k : ℕ} (hk : 0 < k) {T C : ℝ} (ht : 0 < T) (hc : C^2 < T)
    {X : ℕ} {F : ℕ → ℝ → ℝ} (h : Tower F k T X)
    (bd : ∀ x ∈ Set.Icc T (X:ℝ), F k x ≠ 0 ∧ |F k x| ≤ C/T)
    (S : Finset ℕ) (hs : S ⊆ Finset.range X) (hi : ∀ n ∈ S, n ∈ integerTimes (F 0)) :
    (S.card:ℝ) ≤ T+1 + ((X:ℝ)/T^(1/((k:ℝ)*(k+1)))+1)*k := by
  let H := T^(1/((k:ℝ)*(k+1)))
  have hH : 0 < H := by unfold H; positivity
  let A := S.filter fun n : ℕ => (n:ℝ) < T
  let B := S.filter fun n : ℕ => ¬ (n:ℝ) < T
  let g (n : ℕ) := ⌊(n:ℝ)/H⌋₊
  have e : A.card+B.card=S.card := Finset.card_filter_add_card_filter_not _
  have ha : (A.card:ℝ) ≤ T+1 := by
    have ha' : A ⊆ Finset.range (⌊T⌋₊+1) := by
      intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (Finset.mem_filter.mp hn).2.le))
    have le := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card ha')
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at le
    exact le.trans (add_le_add_left (Nat.floor_le ht.le) _)
  have map : Set.MapsTo g B (Finset.range (⌊(X:ℝ)/H⌋₊+1)) := by
    intro n hn
    have hlt := Finset.mem_range.mp (hs (Finset.mem_filter.mp hn).1)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) hH.le)))
  have fiber (i : ℕ) : (B.filter fun n => g n = i).card ≤ k := by
    by_contra! hlarge
    obtain ⟨R,hR⟩ := Finset.powersetCard_nonempty.mpr hlarge
    obtain ⟨sub,he⟩ := Finset.mem_powersetCard.mp hR
    have info (n) (hn : n ∈ R) :
        n ∈ S ∧ (n:ℝ) ∈ Set.Icc T (X:ℝ) ∧ i*H ≤ (n:ℝ) ∧ (n:ℝ) < (i+1:ℝ)*H := by
      obtain ⟨hb,eg⟩ := Finset.mem_filter.mp (sub hn)
      obtain ⟨hm,ht'⟩ := Finset.mem_filter.mp hb
      refine ⟨hm,⟨le_of_not_gt ht',Nat.cast_le.mpr (Finset.mem_range.mp (hs hm)).le⟩,?_,?_⟩
      · rw [← eg]
        exact (le_div_iff₀ hH).mp (Nat.floor_le (by positivity))
      · rw [← eg]
        exact (div_lt_iff₀ hH).mp (Nat.lt_floor_add_one _)
    apply shortSamples hk ht hc h bd (R.image (Nat.cast : ℕ → ℤ))
    · intro a ha'
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha'
      rw [Int.cast_natCast]
      exact (info n hn).2.1
    · intro a ha'
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha'
      rw [Int.cast_natCast]
      exact hi n (info n hn).1
    · intro a ha' b hb'
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hb'
      rw [Int.cast_natCast,Int.cast_natCast]
      change |(n:ℝ)-m| ≤ H
      obtain ⟨hl,hu⟩ := (info n hn).2.2
      obtain ⟨hl',hu'⟩ := (info m hm).2.2
      rw [abs_le]
      constructor <;> linarith
    · rw [Finset.card_image_of_injective _ Nat.cast_injective,he]
  have hb : B.card ≤ (⌊(X:ℝ)/H⌋₊+1)*k := by
    rw [Finset.card_eq_sum_card_fiberwise map]
    exact (Finset.sum_le_sum (fun i _ => fiber i)).trans_eq (by simp)
  rw [← e,Nat.cast_add]
  apply add_le_add ha
  apply (Nat.cast_le (α := ℝ) |>.mpr hb).trans
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (by positivity)) _) (by positivity)

theorem rareSparse {g : ℝ → ℝ} (h : Rare g) : Sparse (integerTimes g) := by
  obtain ⟨k,F,C,hk,rfl,h⟩ := h
  intro ε he
  let α := 1/((k:ℝ)*(k+1))
  have hp : 0 < α := by unfold α; positivity
  obtain ⟨T,⟨ht,ht'⟩,hT⟩ := ((h.and (eventually_gt_atTop (C^2))).and
    ((tendsto_rpow_atTop hp).eventually (eventually_gt_atTop (2*k/ε)))).exists
  have ht0 := (sq_nonneg _).trans_lt ht'
  have hrat : (k:ℝ)/T^α < ε/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < T^α)]
    linarith [(div_lt_iff₀ he).mp hT]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((T+1+k)/(ε/2)))] with X hx
  intro S hs hi
  apply (blockCount hk ht0 ht' (ht X).1 (ht X).2 S hs hi).trans_lt
  have h1 : T+1+k < (X:ℝ)*(ε/2) := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hx
  have h2 := mul_le_mul_of_nonneg_left hrat.le (Nat.cast_nonneg (α := ℝ) X)
  change T+1+((X:ℝ)/T^α+1)*k < _
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith

theorem sparseUnion {E G : Set ℕ} (h : Sparse E) (g : Sparse G) : Sparse (E ∪ G) := by
  classical
  intro ε he
  filter_upwards [h (ε/2) (by positivity),g (ε/2) (by positivity)] with X hX gX
  intro S hs hi
  have a := hX (S.filter fun n : ℕ => n ∈ E) ((Finset.filter_subset _ _).trans hs)
    (fun _ hn => (Finset.mem_filter.mp hn).2)
  have b := gX (S.filter fun n : ℕ => n ∉ E) ((Finset.filter_subset _ _).trans hs)
    (fun n hn => (hi n (Finset.mem_filter.mp hn).1).resolve_left (Finset.mem_filter.mp hn).2)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun n => n ∈ E),Nat.cast_add]
  linarith

theorem sparseFinite (G : Finset (ℝ → ℝ)) (hg : ∀ g ∈ G, Rare g) :
    Sparse {n | ∃ g ∈ G, n ∈ integerTimes g} := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    intro ε he
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    intro S _ hs
    have e : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using hs x hx
    rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  | @insert g G _ ih =>
    have he : {n | ∃ f ∈ insert g G, n ∈ integerTimes f} =
        integerTimes g ∪ {n | ∃ f ∈ G, n ∈ integerTimes f} := by ext; simp
    rw [he]
    exact sparseUnion (rareSparse (hg _ (Finset.mem_insert_self _ _)))
      (ih fun f hf => hg f (Finset.mem_insert_of_mem hf))

end Seat54
end
noncomputable section
namespace Seat54
open Polynomial Filter Row27
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open PolynomialValues.Arithmetic.Deduction.AnySector

def Cut (s t : ℝ) (f : BinaryPolynomial) (r e : ℕ) (H : BinaryPolynomial) : Prop :=
  H ≠ 0 ∧ ∃ E, Sparse E ∧ ∀ᶠ n : ℕ in atTop, n ∉ E →
    ∃ z ∈ cone s t, value (liftRat f) z = (r:ℝ)+(n:ℝ)^e ∧ integerEvaluation H z = 0

def Resolution (f : BinaryPolynomial) (r e : ℕ) (H : BinaryPolynomial) : Prop :=
  ∃ (L : Finset FractionPair) (G : Finset (ℝ → ℝ)), (∀ g ∈ G, Rare g) ∧
    ∀ᶠ n : ℕ in atTop, ∀ z : Plane, value (liftRat f) z = (r:ℝ)+(n:ℝ)^e →
      integerEvaluation H z = 0 →
      (∃ R ∈ L, graphAt R.1 n z.1 ∧ graphAt R.2 n z.2) ∨ (∃ g ∈ G, n ∈ integerTimes g)

theorem resolveCut {s t : ℝ} {f H : BinaryPolynomial} {r e : ℕ}
    (h : Cut s t f r e H) (d : Resolution f r e H) :
    ∃ L, Branches s t f r e L := by
  obtain ⟨_,E,he,hh⟩ := h
  obtain ⟨L,G,hG,hd⟩ := d
  refine ⟨_,rationalBranches (L := L) ⟨_,sparseUnion he (sparseFinite G hG),?_⟩⟩
  filter_upwards [hh,hd] with n hN hn
  intro hnot
  obtain ⟨z,hz,hv,hH⟩ := hN (fun a => hnot (Or.inl a))
  exact ⟨z,hz,hv,(hn z hv hH).resolve_right fun a => hnot (Or.inr a)⟩

-- An actual fixed curve with a nonconstant graph denominator.
theorem axisResolution (e : ℕ) :
    Resolution (MvPolynomial.X 0) 0 e (MvPolynomial.X 1) := by
  let R : FractionPair := ((X^e*(X+1),X+1),(0,1))
  refine ⟨{R},∅,by simp,Eventually.of_forall fun n z hv hh => Or.inl
    ⟨R,Finset.mem_singleton_self _,?_,?_⟩⟩
  · simp [value,liftRat] at hv
    have he : (z.1:ℚ) = (n:ℚ)^e := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact hv
    simp only [graphAt,R,eval_mul,eval_add,eval_X,eval_pow,eval_one,he]
    exact ⟨by positivity,mul_comm _ _⟩
  · simp [integerEvaluation,evaluation] at hh
    simp [R,graphAt,hh]

theorem axisCut (e : ℕ) : Cut 0 (2*Real.pi) (MvPolynomial.X 0) 0 e (MvPolynomial.X 1) := by
  obtain ⟨E,hE,_⟩ := wideExample e
  refine ⟨MvPolynomial.X_ne_zero _,E,hE,Eventually.of_forall fun n _ =>
    ⟨((n:ℤ)^e,0),?_,?_,?_⟩⟩
  · exact ⟨(n:ℝ)^e,0,by positivity,le_rfl,by positivity,by simp⟩
  · simp [value,liftRat]
  · simp [integerEvaluation,evaluation]

theorem axisCovers : TwoCovers 0 (2*Real.pi) (MvPolynomial.X 0) := by
  obtain ⟨L,hl⟩ := resolveCut (axisCut 2) (axisResolution 2)
  obtain ⟨R,hr⟩ := resolveCut (axisCut 3) (axisResolution 3)
  exact commonStep (by positivity) (by decide) (by decide) (by decide) hl hr

def ResolvePlane : Prop :=
  ∀ (f H : BinaryPolynomial) (r e : ℕ), 1 < e → H ≠ 0 → Resolution f r e H

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial

def Incidence (s t : ℝ) (f : BinaryPolynomial) (r e : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (X : Scheme.{0}) (π : X ⟶ sp K) (_ : Smooth π) (_ : IsProper π) (_ : IsIntegral X)
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (ε : ℝ) (_ : 0 < ε)
    (h B : AlgPt π → ℝ) (_ : Weil (logCanonicalBundle π D) h) (_ : Weil A B)
    (a b : ℝ) (_ : 0 < a) (P : ℕ → Plane → AlgPt π) (E : Set ℕ), Sparse E ∧
      (∀ᶠ n : ℕ in atTop, n ∉ E → ∀ z ∈ cone s t,
        Row27.value (liftRat f) z = (r:ℝ)+(n:ℝ)^e →
          ∃ F : FieldOfDefinition (P n z), Module.finrank K F.F ≤ 1 ∧
            a * Real.log n - b ≤ h (P n z) -
              (normalizedLogDiscriminant F.F + count M D.support F.desc + ε * B (P n z))) ∧
      ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → (D.support : Set X) ⊆ Z →
        ∃ H : BinaryPolynomial, H ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, n ∉ E → ∀ z ∈ cone s t,
          Row27.value (liftRat f) z = (r:ℝ)+(n:ℝ)^e →
            supp (P n z).val ∈ Z → integerEvaluation H z = 0

theorem captureCut {s t : ℝ} {f : BinaryPolynomial} {r e : ℕ}
    (cap : Capture) (model : Incidence s t f r e) (pair : ArcPair s t (liftRat f)) :
    ∃ H, Cut s t f r e H := by
  obtain ⟨K,_,_,X,π,_,_,_,D,hD,A,hA,hbig,M,ε,hε,h,B,hh,hB,a,b,ha,P,E,hE,exc,pull⟩ := model
  obtain ⟨Z,hZ,hpr,hsub,hcap⟩ := cap (K := K) X π D hD A hA hbig M ε hε
  obtain ⟨H,hH,hpull⟩ := pull Z hZ hpr hsub
  let u := fun (N : ℝ) (x : AlgPt π) => ∃ n : ℕ, N = n ∧ n ∉ E ∧
    ∃ z ∈ cone s t, Row27.value (liftRat f) z = (r:ℝ)+(n:ℝ)^e ∧ x = P n z
  have tr : ∀ᶠ N : ℝ in atTop, ∀ x, u N x →
      ∃ F : FieldOfDefinition x, Module.finrank K F.F ≤ 1 ∧ a * Real.log N - b ≤ h x -
        (normalizedLogDiscriminant F.F + count M D.support F.desc + ε * B x) := by
    obtain ⟨n₀,h₀⟩ := eventually_atTop.mp exc
    filter_upwards [eventually_ge_atTop (n₀:ℝ)] with N hN
    rintro _ ⟨n,rfl,hn,z,hz,hv,rfl⟩
    exact h₀ n (Nat.cast_le.mp hN) hn z hz hv
  have hc := hcap h B hh hB u a b ha tr
  refine ⟨H,hH,E,hE,?_⟩
  filter_upwards [hpull,tendsto_natCast_atTop_atTop.eventually hc] with n hN hn
  intro he
  have hr : (r:ℝ)+(n:ℝ)^e ∈ Set.range (Nat.cast : ℕ → ℝ) :=
    ⟨r+n^e,by push_cast; rfl⟩
  obtain ⟨z,hz,hv⟩ := pair.2.2 hr
  exact ⟨z,hz,hv,hN he z hz hv (hn (P n z) ⟨n,rfl,he,z,hz,hv,rfl⟩)⟩

end

def Geometry : Prop :=
  ∀ (s t : ℝ) (f : BinaryPolynomial), s < t → 2 < f.totalDegree →
    (∀ z : Plane, ∃ a : ℤ, value (liftRat f) z = (a:ℝ)) →
    ¬BddBelow (Set.range (integerEvaluation f)) →
    ¬SingleParameter (cone s t) (value (liftRat f)) → ArcPair s t (liftRat f) →
    ∃ r a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ Incidence s t f r a ∧ Incidence s t f r b

theorem coverArrow (geo : Geometry) (res : ResolvePlane) : CoverArithmetic := by
  intro cap s t f hst hd hi hu hs h
  obtain ⟨r,a,b,ha,hb,hc,ma,mb⟩ := geo s t f hst hd hi hu hs h
  obtain ⟨H,hH⟩ := captureCut cap ma h
  obtain ⟨J,hJ⟩ := captureCut cap mb h
  obtain ⟨L,hl⟩ := resolveCut hH (res f H r a ha hH.1)
  obtain ⟨R,hr⟩ := resolveCut hJ (res f J r b hb hJ.1)
  exact commonStep hst ha hb hc hl hr

def RemainingCounts : Prop :=
  Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬ SingleParameter Set.univ (value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ ParityLevels f → Saving f

theorem countArrow (rem : RemainingCounts) : PencilArithmetic := by
  classical
  intro cap f hf hs
  by_cases p : ParityLevels f
  · exact Or.inl p
  right
  by_cases h : ∀ g h : BinaryPolynomial, f ≠ g^2+h^4
  · exact ofSaving (rem cap f hf hs h p)
  push Not at h
  obtain ⟨g,h,rfl⟩ := h
  exact pullback g h

theorem conditionalStatement (tv : TVSpec) (geo : Geometry) (res : ResolvePlane)
    (cnt : RemainingCounts) : PolynomialValues.Statement :=
  fromSpec tv (countArrow cnt) (coverArrow geo res)

end Seat54
end
