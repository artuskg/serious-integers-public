import R27Area58
import R27Model58
import R27Classification58

noncomputable section
namespace Faces59
open Filter Row27 Seat54 Area58 Shears57
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {f : BinaryPolynomial} {G : Lattice} {a b : ℝ}

/-- Rational polynomial substitution in the inverse direction. -/
def pull (P U V : BinaryPolynomial) : BinaryPolynomial :=
  MvPolynomial.eval₂ MvPolynomial.C ![U,V] P

def readAt (P : BinaryPolynomial) (x y : ℝ) :=
  MvPolynomial.eval ![x,y] (liftRat P)

theorem pull_read (P U V : BinaryPolynomial) (x y : ℝ) :
    readAt (pull P U V) x y = readAt P (readAt U x y) (readAt V x y) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [pull,readAt,liftRat]
  | add P Q hp hq =>
    simp only [pull,readAt,liftRat,MvPolynomial.eval₂_add,map_add] at *
    rw [hp,hq]
  | mul_X P i hp =>
    simp only [pull,readAt,liftRat,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,
      map_mul,MvPolynomial.map_X,MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases i <;> rfl

def Represents (f : BinaryPolynomial) (G : Lattice) (P : BinaryPolynomial) : Prop :=
  ∀ z, readAt P (G.p z).1 (G.p z).2 = level f z

theorem swap_read {P : BinaryPolynomial} (h : Represents f G P) :
    Represents f G.swap (pull P (MvPolynomial.X 1) (MvPolynomial.X 0)) := by
  intro z
  rw [pull_read]
  simpa [readAt,liftRat,Lattice.swap] using h z

theorem move_read {P : BinaryPolynomial} (h : Represents f G P) (c : ℚ) (n : ℕ) :
    Represents f (G.move c n)
      (pull P (MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 ^ n)
        (MvPolynomial.X 1)) := by
  intro z
  rw [pull_read]
  simpa [readAt,liftRat,Lattice.move,shear] using h z

theorem reached (f : BinaryPolynomial) (hg : reach G) : ∃ P, Represents f G P := by
  have hs : Represents f start f := fun z => lifted_value f z
  refine hg (fun W => ∃ P, Represents f W P) ⟨_,hs⟩ ⟨_,swap_read hs⟩ ?_
  rintro W ⟨P,hp⟩ c n b d
  unfold step
  split
  · exact ⟨_,swap_read (move_read hp c n)⟩
  exact ⟨_,move_read hp c n⟩

section Rows
open Polynomial

theorem degrees (P : RealForm) :
    ∃ n : ℕ, ∀ v : ℝ, (MvPolynomial.eval₂ C ![X,C v] P).natDegree ≤ n := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun v => by simp⟩
  | add P Q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨max m n,fun v => ?_⟩
    rw [MvPolynomial.eval₂_add]
    exact (natDegree_add_le _ _).trans (max_le_max (hm v) (hn v))
  | mul_X P i hp =>
    obtain ⟨n,hn⟩ := hp
    refine ⟨n+1,fun v => ?_⟩
    rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact natDegree_mul_le.trans (Nat.add_le_add (hn v) (by fin_cases i <;> simp))

/-- A common arithmetic progression through the actual anchor. -/
theorem anchored (hg : reach G) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    {D : ℕ} (cl : Split55.Clears f D) :
    ∃ (n : ℕ) (p : ℝ → ℝ[X]), (∀ v, (p v).natDegree ≤ n) ∧
      (∀ z, (p (G.p z).2).eval (G.p z).1 = level f z) ∧
      ∀ z (i : ℤ), let u := (p (G.p z).2).eval ((G.p z).1 + G.L * (i:ℝ));
                    0 ≤ u ∧ ∃ t : ℤ, D*u = (t:ℝ) := by
  obtain ⟨P,hP⟩ := reached f hg
  obtain ⟨n,hn⟩ := degrees (liftRat P)
  let p := fun v : ℝ => MvPolynomial.eval₂ C ![X,C v] (liftRat P)
  have ev (z) : (p (G.p z).2).eval (G.p z).1 = level f z := by
    unfold p
    rw [specialize,eval_X,eval_C]
    exact hP z
  refine ⟨n,p,hn,ev,?_⟩
  intro z i
  obtain ⟨w,hw⟩ := (G.mesh _ (Set.mem_range_self z)).2.2 i 0
  simp only [Int.cast_zero,mul_zero,add_zero] at hw
  have u := ev w
  rw [hw] at u
  obtain ⟨t,ht⟩ := cl.2 w
  dsimp only
  rw [u,level]
  exact ⟨by exact_mod_cast hf w,t,by exact_mod_cast ht⟩

theorem diffIntegral (F : ℝ → ℝ) {D : ℝ}
    (hd : ∀ i : ℤ, ∃ t : ℤ, D * F i = (t:ℝ)) (k : ℕ) (i : ℤ) :
    ∃ t : ℤ, D * (fwdDiff 1)^[k] F i = (t:ℝ) := by
  induction k generalizing i with
  | zero => exact hd i
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih (i+1)
    obtain ⟨s,hs⟩ := ih i
    refine ⟨t-s,?_⟩
    rw [Function.iterate_succ_apply',fwdDiff,mul_sub,Int.cast_sub,← ht,← hs,
      Int.cast_add,Int.cast_one]

theorem diffBound (F : ℝ → ℝ) (k : ℕ) (u N : ℝ)
    (hb : ∀ i : ℕ, i ≤ k → |F (u + i)| ≤ N) :
    |(fwdDiff 1)^[k] F u| ≤ 2^k*N := by
  induction k generalizing u with
  | zero => simpa using hb 0 le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',fwdDiff]
    have a := ih (u+1) (fun i hi => by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℝ)] using
        hb (i+1) (Nat.succ_le_succ hi))
    have b := ih u (fun i hi => hb i (Nat.le_succ_of_le hi))
    exact (abs_sub _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem diffTop (p : ℝ[X]) (u : ℝ) :
    (fwdDiff 1)^[p.natDegree] p.eval u =
      p.leadingCoeff * (p.natDegree.factorial:ℝ) := by
  have e := congrFun p.fwdDiff_iter_degree_eq_factorial u
  simpa only [Pi.smul_apply,Pi.natCast_apply,smul_eq_mul] using e

theorem degreeTwo (p : ℝ[X]) (hp : p.natDegree ≠ 0)
    (nn : ∀ i : ℤ, 0 ≤ p.eval (i:ℝ)) : 2 ≤ p.natDegree := by
  by_contra bad
  have one : p.natDegree = 1 := by omega
  have nz : p ≠ 0 := fun h => hp (by simp [h])
  have e := eq_X_add_C_of_degree_eq_one (show p.degree = 1 by
    rw [degree_eq_natDegree nz,one]; rfl)
  have lin (i : ℤ) : 0 ≤ p.leadingCoeff * (i:ℝ) + p.coeff 0 := by
    have h := nn i
    rw [e,eval_add,eval_mul,eval_C,eval_X,eval_C] at h
    exact h
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr nz) with h|h
  · obtain ⟨i,hi⟩ := exists_int_gt (-(p.coeff 0) / p.leadingCoeff)
    linarith [(div_lt_iff_of_neg h).mp hi,lin i]
  obtain ⟨i,hi⟩ := exists_int_lt (-(p.coeff 0) / p.leadingCoeff)
  linarith [(lt_div_iff₀ h).mp hi,lin i]

theorem dilation (p : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    (p.comp (C t * X)).natDegree = p.natDegree ∧
    (p.comp (C t * X)).leadingCoeff = p.leadingCoeff * t ^ p.natDegree := by
  have d : (C t * X).natDegree = 1 := by rw [natDegree_C_mul ht.ne',natDegree_X]
  rw [natDegree_comp,d,mul_one,leadingCoeff_comp (by omega),leadingCoeff_mul,
    leadingCoeff_C,leadingCoeff_X,mul_one]
  exact ⟨rfl,rfl⟩

/-- The denominator of the leading coefficient at the row anchor divides
    D * k! in block coordinates, even at a specialization of smaller degree. -/
theorem leadingMesh (q : ℝ[X]) {D : ℝ}
    (grid : ∀ i : ℤ, ∃ t : ℤ, D*q.eval (i:ℝ) = (t:ℝ)) :
    ∃ t : ℤ, D*(q.leadingCoeff * (q.natDegree.factorial:ℝ)) = (t:ℝ) := by
  simpa only [diffTop] using diffIntegral q.eval grid q.natDegree 0

theorem escapeBlock (q : ℝ[X]) {D N t : ℝ} (hd : 0 < D) (ht : 1 ≤ t)
    (nn : ∀ i : ℤ, 0 ≤ q.eval (i:ℝ))
    (grid : ∀ i : ℤ, ∃ r : ℤ, D*q.eval (i:ℝ) = (r:ℝ))
    (pos : q.natDegree ≠ 0) (big : D*(2^q.natDegree*N) < t^2) :
    ∃ i : ℕ, i ≤ q.natDegree ∧ N < |q.eval (t*i)| := by
  have two := degreeTwo q pos nn
  have nz : q ≠ 0 := fun h => pos (by simp [h])
  have quant := Cusp56.quantum hd (leadingMesh q grid)
    (mul_ne_zero (leadingCoeff_ne_zero.mpr nz) (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))
  let p := q.comp (C t * X)
  obtain ⟨d,e⟩ := dilation q (show 0 < t by linarith)
  by_contra! h
  have upper := diffBound p.eval p.natDegree 0 N (by
    intro i hi
    simpa [p] using h i (hi.trans_eq d))
  rw [diffTop] at upper
  unfold p at upper
  rw [d,e,mul_right_comm,abs_mul,abs_pow,abs_of_pos (show 0 < t by linarith)] at upper
  have low := (mul_le_mul quant (pow_le_pow_right₀ ht two) (sq_nonneg t)
    (abs_nonneg _)).trans upper
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd,mul_comm _ D] at low
  exact big.not_ge low

theorem rowEscape (p : ℝ[X]) {D N t L : ℝ} (hd : 0 < D) (hl : 0 < L)
    (ht : 1 ≤ t) (u : ℝ)
    (lattice : ∀ i : ℤ, 0 ≤ p.eval (u+L*i) ∧ ∃ r : ℤ, D*p.eval (u+L*i) = (r:ℝ))
    (pos : p.natDegree ≠ 0) (big : D*(2^p.natDegree*N) < t^2) :
    ∃ d : ℝ, |d| ≤ L*p.natDegree*t ∧ N < |p.eval (u+d)| := by
  let q := p.comp (C u + C L * X)
  have deg : q.natDegree = p.natDegree := by
    unfold q
    rw [natDegree_comp,add_comm,natDegree_add_C,natDegree_C_mul hl.ne',natDegree_X,mul_one]
  have grid (i : ℤ) : 0 ≤ q.eval (i:ℝ) ∧ ∃ r : ℤ, D*q.eval (i:ℝ) = (r:ℝ) := by
    simpa [q] using lattice i
  obtain ⟨i,hi,h⟩ := escapeBlock q hd ht (fun i => (grid i).1) (fun i => (grid i).2)
    (by rwa [deg]) (by rwa [deg])
  refine ⟨L*(t*i),?_,by simpa [q] using h⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ L*(t*i)),mul_comm t,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hi.trans_eq deg)) hl.le) (by linarith)

/-- The whole range b < 1/2 is terminal. Only a strict gap is used. -/
theorem shortRows (hg : reach G) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (hb : 0 ≤ b) (small : b < 1/2) (a : ℝ) :
    ∃ e, 0 < e ∧ Fan f G a b (near G a b e) := by
  obtain ⟨D,hd,cl⟩ := clearBinary f
  obtain ⟨n,p,deg,ev,grid⟩ := anchored hg hf (D := D) ⟨hd,cl⟩
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have lp : (0:ℝ) < G.L := by exact_mod_cast G.hl
  let e := (1/2-b)/4
  let r := 1/2+2*e
  let s := 1/2+e
  let y := b+e
  have he : 0 < e := by unfold e; linarith
  have sr : s < r := by unfold s r; linarith
  have sx : 1 < s*(2:ℝ) := by unfold s; linarith
  refine ⟨e,he,Fan.rows (n := n) (y := y) (r := r) (by unfold y; linarith)
    (by unfold y e; linarith) (by unfold r y e; linarith) ?_⟩
  filter_upwards [raisePower sr ((G.L:ℝ)*n),raisePower sx ((D:ℝ)*2^n),
    eventually_gt_atTop 1] with N le big hn
  have np : 0 < N := by linarith
  let t := N^s
  have ht : 1 ≤ t := Real.one_le_rpow hn.le (by unfold s; linarith)
  rw [Real.rpow_one,show s*2 = s*((2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast np.le] at big
  let E : Set XY := {q | |q.2| ≤ N^y ∧ |(p q.2).eval q.1| ≤ N ∧
    ∃ d : ℝ, |d| ≤ N^r ∧ N < |(p q.2).eval (q.1+d)|}
  refine ⟨E,⟨fun q h => h.1,fun v => ⟨p v,deg v,fun _ h => h.2⟩⟩,?_⟩
  intro z hz hv
  have byrow : |(G.p z).2| ≤ N^y := by
    change dist (exps G N z) (a,b) < e at hz
    rw [Prod.dist_eq,max_lt_iff] at hz
    have aux : dist (expo N (G.p z).2) b < e := hz.2
    rw [Real.dist_eq,abs_lt] at aux
    have h := (expoBounds (x := (G.p z).2) hn y).2.mp (by unfold y; linarith)
    linarith
  refine ⟨byrow,?_⟩
  by_cases zero : (p (G.p z).2).natDegree = 0
  · right
    intro w _ hw
    apply Rat.cast_injective (α := ℝ)
    change level f w = level f z
    rw [← ev,← ev z,hw,eq_C_of_natDegree_eq_zero zero,eval_C,eval_C]
  left
  refine ⟨byrow,by rw [ev]; linarith,?_⟩
  have high : (D:ℝ)*(2^(p (G.p z).2).natDegree*N) < t^2 := by
    rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (deg _)) dp.le) np.le) big
  obtain ⟨d,h1,h2⟩ := rowEscape _ dp lp ht _ (grid z) zero high
  exact ⟨d,h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (deg _)) lp.le) (by positivity : 0 ≤ t)).trans le.le),h2⟩

end Rows

abbrev Point := ℝ × Plane
abbrev Ulim := Ultrafilter Point
abbrev scale (p : Point) : ℝ := p.1
abbrev xAt (G : Lattice) (p : Point) := (G.p p.2).1
abbrev yAt (G : Lattice) (p : Point) := (G.p p.2).2
abbrev valAt (f : BinaryPolynomial) (p : Point) := level f p.2
abbrev Here (U : Ulim) (R : Region) := ∀ᶠ p in (U : Filter Point), R p.1 p.2

theorem weaken {R S : Region} (h : Fan f G a b S)
    (sub : ∀ X z, R X z → S X z) : Fan f G a b R :=
  Fan.localize (P := 1) one_ne_zero (d := 1) one_pos
    (Eventually.of_forall fun X z _ _ _ => sub X z) h

/-- A point in the compactification by ultrafilters, used only to obtain a
    finite join. A branch may use any one fixed cut and any fixed loss. -/
structure Focus (f : BinaryPolynomial) (G : Lattice) (a b : ℝ) (U : Ulim) : Prop where
  top : Tendsto scale (U : Filter Point) atTop
  nearAll : ∀ e, 0 < e → Here U (near G a b e)
  size : ∀ᶠ p in (U : Filter Point), |valAt f p| ≤ scale p/2
  high : ∀ d : ℝ, 0 < d → ∀ᶠ p in (U : Filter Point), scale p^(1-d) ≤ |valAt f p|
  off : ∀ P, P ≠ 0 → ∀ᶠ p in (U : Filter Point), away P p.2

theorem compactFan
    (solve : ∀ U : Ulim, Focus f G a b U → ∃ R, Fan f G a b R ∧ Here U R) :
    ∃ e, 0 < e ∧ Fan f G a b (near G a b e) := by
  by_contra! fail
  let ok := fun s : Set Point => ∃ e : ℝ, 0 < e ∧
    Fan f G a b (fun X z => near G a b e X z ∧ (X,z) ∉ s)
  let L : Filter Point := {
    sets := {s | ok s}
    univ_sets := ⟨1,one_pos,weaken Fan.empty fun _ _ h => h.2 (Set.mem_univ _)⟩
    sets_of_superset := by
      rintro _ _ ⟨e,he,F⟩ sub
      exact ⟨e,he,weaken F fun _ _ h => ⟨h.1,fun k => h.2 (sub k)⟩⟩
    inter_sets := by
      rintro s t ⟨e,he,A⟩ ⟨d,hd,B⟩
      refine ⟨min e d,lt_min he hd,weaken (Fan.join A B) ?_⟩
      intro X z h
      by_cases hz : (X,z) ∈ s
      · exact Or.inr ⟨lt_of_lt_of_le h.1 (min_le_right _ _),fun ht => h.2 ⟨hz,ht⟩⟩
      exact Or.inl ⟨lt_of_lt_of_le h.1 (min_le_left _ _),hz⟩ }
  have : NeBot L := by
    constructor
    intro he
    have bad : ok ∅ := empty_mem_iff_bot.mpr he
    obtain ⟨e,h,F⟩ := bad
    exact fail e h (weaken F fun _ _ u => ⟨u,Set.notMem_empty _⟩)
  let U := Ultrafilter.of L
  have mem (s : Set Point) (h : ok s) : s ∈ (U : Filter Point) := Ultrafilter.of_le L h
  have loc (P : BinaryPolynomial) (hp : P ≠ 0) (d : ℝ) (hd : 0 < d)
      (s : Set Point) (sub : ∀ᶠ X : ℝ in atTop, ∀ z, |level f z| ≤ X/2 →
        away P z → X^(1-d) ≤ |level f z| → (X,z) ∈ s) : s ∈ (U : Filter Point) := by
    refine mem s ⟨1,one_pos,Fan.localize hp hd ?_ Fan.empty⟩
    filter_upwards [sub] with X hx
    exact fun z hv ho hl h => h.2 (hx z hv ho hl)
  have foc : Focus f G a b U := by
    constructor
    · rw [tendsto_atTop]
      intro Z
      apply loc 1 one_ne_zero 1 one_pos
      filter_upwards [eventually_ge_atTop Z] with X hx
      exact fun _ _ _ _ => hx
    · exact fun e he => mem _ ⟨e,he,weaken Fan.empty fun _ _ h => h.2 h.1⟩
    · exact loc 1 one_ne_zero 1 one_pos _ (Eventually.of_forall fun _ _ h _ _ => h)
    · exact fun d hd => loc 1 one_ne_zero d hd _ (Eventually.of_forall fun _ _ _ _ h => h)
    · exact fun P hp => loc P hp 1 one_pos _ (Eventually.of_forall fun _ _ _ h _ => h)
  obtain ⟨R,hR,u⟩ := solve U foc
  have notR : ∀ᶠ p in (U : Filter Point), ¬R p.1 p.2 :=
    mem _ ⟨1,one_pos,weaken hR fun _ _ h => not_not.mp h.2⟩
  obtain ⟨_,h,k⟩ := (u.and notR).exists
  exact k h

section Expansion
abbrev Mono := Fin 2 →₀ ℕ
def idx (q : Mono) : Idx := (q 0,q 1)
theorem idx_inj : Function.Injective idx := by
  intro q r h
  have e := Prod.mk.inj h
  ext i
  fin_cases i
  · exact e.1
  exact e.2

/-- All coefficients, with all nonzero lower terms retained. -/
structure Expansion (f : BinaryPolynomial) (G : Lattice) where
  S : Finset Idx
  c : Idx → ℚ
  nz : ∀ q ∈ S, c q ≠ 0
  eqn : ∀ z, poly S (fun i => c i) (G.p z).1 (G.p z).2 = level f z

theorem expansion (f : BinaryPolynomial) (hg : reach G) : Nonempty (Expansion f G) := by
  obtain ⟨P,hp⟩ := reached f hg
  let c := fun i => P.coeff (Function.invFun idx i)
  have cc (q : Mono) : c (idx q) = P.coeff q := by
    unfold c
    rw [Function.leftInverse_invFun idx_inj q]
  refine ⟨P.support.image idx,c,?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    rw [cc]
    exact MvPolynomial.mem_support_iff.mp hq
  intro z
  rw [← hp z,readAt,liftRat,MvPolynomial.eval_map,MvPolynomial.eval₂_eq,poly,
    Finset.sum_image idx_inj.injOn]
  apply Finset.sum_congr rfl
  intro q _
  have pr := Finsupp.prod_fintype q (fun i k => (![ (G.p z).1,(G.p z).2] i)^k)
    (fun _ => pow_zero _)
  rw [Fin.prod_univ_two] at pr
  rw [term,cc]
  unfold Finsupp.prod at pr
  rw [pr]
  simp [idx,mul_assoc]
end Expansion


open Topology
abbrev Tail (U : Ulim) := Tendsto scale (U : Filter Point) atTop
structure Rate (U : Ulim) (g : Point → ℝ) (a : ℝ) : Prop where
  nz : ∀ᶠ p in (U : Filter Point), g p ≠ 0
  lim : Tendsto (fun p => Real.log (g p) / Real.log (scale p)) (U : Filter Point) (𝓝 a)

def Below (U : Ulim) (g : Point → ℝ) (a : ℝ) : Prop :=
  ∃ d : ℝ, d < a ∧ ∀ᶠ p in (U : Filter Point), |g p| ≤ scale p ^ d

variable {U : Ulim} {g h : Point → ℝ}
theorem Tail.one (T : Tail U) : ∀ᶠ p in (U : Filter Point), 1 < scale p :=
  T.eventually (eventually_gt_atTop 1)
theorem Tail.pos (T : Tail U) : ∀ᶠ p in (U : Filter Point), 0 < scale p :=
  T.eventually (eventually_gt_atTop 0)
theorem Tail.pow (T : Tail U) (a : ℝ) : Rate U (fun p => scale p ^ a) a := by
  refine ⟨T.pos.mono fun _ hp => (Real.rpow_pos_of_pos hp _).ne',?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [T.one] with p hp
  rw [Real.log_rpow (by linarith : 0 < scale p),mul_div_cancel_right₀ _ (Real.log_pos hp).ne']

theorem Rate.const (T : Tail U) {c : ℝ} (hc : c ≠ 0) : Rate U (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc,(Real.tendsto_log_atTop.comp T).const_div_atTop _⟩

theorem Rate.mul (A : Rate U g a) (B : Rate U h b) : Rate U (fun p => g p*h p) (a+b) := by
  refine ⟨(A.nz.and B.nz).mono fun _ u => mul_ne_zero u.1 u.2,(A.lim.add B.lim).congr' ?_⟩
  filter_upwards [A.nz,B.nz] with p hp hq
  rw [Real.log_mul hp hq,add_div]

theorem Rate.div (A : Rate U g a) (B : Rate U h b) : Rate U (fun p => g p/h p) (a-b) := by
  refine ⟨(A.nz.and B.nz).mono fun _ u => div_ne_zero u.1 u.2,(A.lim.sub B.lim).congr' ?_⟩
  filter_upwards [A.nz,B.nz] with p hp hq
  rw [Real.log_div hp hq,sub_div]

theorem Rate.pow (A : Rate U g a) (n : ℕ) : Rate U (fun p => g p ^ n) (n*a) := by
  refine ⟨A.nz.mono fun _ h => pow_ne_zero n h,(A.lim.const_mul (n:ℝ)).congr' ?_⟩
  exact Eventually.of_forall fun p => by simp only [Real.log_pow,mul_div_assoc]

theorem Rate.realPow (A : Rate U g a) (r : ℝ) :
    Rate U (fun p => |g p|^r) (r*a) := by
  refine ⟨A.nz.mono fun _ h => (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne',
    (A.lim.const_mul r).congr' ?_⟩
  filter_upwards [A.nz] with p hp
  rw [Real.log_rpow (abs_pos.mpr hp),Real.log_abs,mul_div_assoc]

theorem Rate.low (A : Rate U g a) (T : Tail U) (lt : b < a) :
    ∀ᶠ p in (U : Filter Point), scale p ^ b < |g p| := by
  filter_upwards [T.one,A.nz,(tendsto_order.mp A.lim).1 _ lt] with p hp hn h
  have p0 : 0 < scale p := by linarith
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos p0 _) (abs_pos.mpr hn),
    Real.log_abs,Real.log_rpow p0]
  exact (lt_div_iff₀ (Real.log_pos hp)).mp h

theorem Rate.up (A : Rate U g a) (T : Tail U) (lt : a < b) :
    ∀ᶠ p in (U : Filter Point), |g p| < scale p ^ b := by
  filter_upwards [T.one,A.nz,(tendsto_order.mp A.lim).2 _ lt] with p hp hn h
  have p0 : 0 < scale p := by linarith
  rw [← Real.log_lt_log_iff (abs_pos.mpr hn) (Real.rpow_pos_of_pos p0 _),
    Real.log_abs,Real.log_rpow p0]
  exact (div_lt_iff₀ (Real.log_pos hp)).mp h

theorem Rate.below (A : Rate U g a) (T : Tail U) (lt : a < b) : Below U g b := by
  obtain ⟨c,hc,hd⟩ := exists_between lt
  exact ⟨c,hd,(A.up T hc).mono fun _ h => h.le⟩

theorem Below.impossible (H : Below U g a) (T : Tail U) (A : Rate U g a) : False := by
  obtain ⟨d,hd,h⟩ := H
  obtain ⟨_,l,u⟩ := ((A.low T hd).and h).exists
  exact l.not_ge u

theorem Below.congr (H : Below U g a) (eq : ∀ᶠ p in (U : Filter Point), g p = h p) :
    Below U h a := by
  obtain ⟨d,hd,bound⟩ := H
  exact ⟨d,hd,(bound.and eq).mono fun _ e => e.2 ▸ e.1⟩

theorem Below.combine (A : Below U g a) (B : Below U h a) (T : Tail U)
    {k : Point → ℝ} (tri : ∀ p, |k p| ≤ |g p| + |h p|) : Below U k a := by
  obtain ⟨d,hd,H⟩ := A
  obtain ⟨e,he,K⟩ := B
  obtain ⟨s,hs,ha⟩ := exists_between (max_lt hd he)
  refine ⟨s,ha,?_⟩
  filter_upwards [T.one,H,K,T.eventually (raisePower hs 2)] with p hp h₁ h₂ h₃
  have x := h₁.trans (Real.rpow_le_rpow_of_exponent_le hp.le (le_max_left d e))
  have y := h₂.trans (Real.rpow_le_rpow_of_exponent_le hp.le (le_max_right d e))
  exact (tri p).trans (by linarith)

theorem belowSum {ι : Type} (I : Finset ι) (v : ι → Point → ℝ) (T : Tail U)
    (hs : ∀ i ∈ I, Below U (v i) a) : Below U (fun p => ∑ i ∈ I, v i p) a := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨a-1,by linarith,T.pos.mono fun _ hp => by simp; positivity⟩
  | @insert i I hi ih =>
    apply (hs i (Finset.mem_insert_self _ _)).combine
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))) T
    intro p
    rw [Finset.sum_insert hi]
    exact abs_add_le _ _

theorem Below.vanish (A : Below U g 0) (T : Tail U) : Tendsto g (U : Filter Point) (𝓝 0) := by
  obtain ⟨d,hd,h⟩ := A
  have lim : Tendsto (fun p => scale p ^ d) (U : Filter Point) (𝓝 0) := by
    simpa only [neg_neg,Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hd)).comp T
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => abs_nonneg _) h)

theorem readRate (T : Tail U) (ha : 0 < a)
    (nearby : ∀ e : ℝ, 0 < e → ∀ᶠ p in (U : Filter Point), dist (expo (scale p) (g p)) a < e) :
    Rate U g a := by
  have H : Tendsto (fun p => expo (scale p) (g p)) (U : Filter Point) (𝓝 a) :=
    Metric.tendsto_nhds.mpr nearby
  have d : ∀ᶠ p in (U : Filter Point), 1 ≤ |g p| := by
    filter_upwards [T.one,(tendsto_order.mp H).1 (a/2) (by linarith),
      T.eventually ((tendsto_rpow_atTop (show 0 < a/2 by linarith)).eventually
        (eventually_ge_atTop 2))] with p hp h l
    have eq := (expoBounds (x := g p) hp (a/2)).2
    have k := lt_of_not_ge (mt eq.mpr h.not_ge)
    linarith
  refine ⟨d.mono fun _ h => abs_pos.mp (by linarith),?_⟩
  have B := (Real.tendsto_log_atTop.comp T).const_div_atTop (Real.log 2)
  have J := H.sub B
  rw [sub_zero] at J
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' J H
  · filter_upwards [T.one,d] with p hp h
    change expo (scale p) (g p) - Real.log 2 / Real.log (scale p) ≤ _
    unfold expo
    rw [← sub_div,← Real.log_abs (g p)]
    apply div_le_div_of_nonneg_right _ (Real.log_pos hp).le
    rw [sub_le_iff_le_add,← Real.log_mul (by linarith : |g p| ≠ 0) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  filter_upwards [T.one,d] with p hp h
  unfold expo
  rw [← Real.log_abs (g p)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
    (Real.log_pos hp).le

theorem Focus.rates (F : Focus f G a b U) (ha : 0 < a) (hb : 0 < b) :
    Rate U (xAt G) a ∧ Rate U (yAt G) b := by
  constructor
  · apply readRate F.top ha
    intro e he
    filter_upwards [F.nearAll e he] with p hp
    rw [near,Prod.dist_eq,max_lt_iff] at hp
    exact hp.1
  apply readRate F.top hb
  intro e he
  filter_upwards [F.nearAll e he] with p hp
  rw [near,Prod.dist_eq,max_lt_iff] at hp
  exact hp.2


theorem finiteLimit (v : Point → ℝ) (U : Ulim) :
    Tendsto (fun p => |v p|) (U : Filter Point) atTop ∨
    ∃ z : ℝ, Tendsto v (U : Filter Point) (𝓝 z) := by
  by_cases bnd : ∃ M : ℝ, ∀ᶠ p in (U : Filter Point), |v p| ≤ M
  · obtain ⟨M,hM⟩ := bnd
    have mem : (↑(Ultrafilter.map v U) : Filter ℝ) ≤ 𝓟 (Set.Icc (-M) M) := by
      rw [Ultrafilter.coe_map,le_principal_iff]
      exact hM.mono fun _ h => abs_le.mp h
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ mem
    rw [Ultrafilter.coe_map] at hz
    exact Or.inr ⟨z,hz⟩
  left
  apply tendsto_atTop.mpr
  intro M
  exact (Ultrafilter.eventually_or.mp (Eventually.of_forall
    (fun p => le_total M |v p|))).resolve_right (fun h => bnd ⟨M,h⟩)

theorem Below.times (A : Below U g a) (B : Rate U h b) (T : Tail U) :
    Below U (fun p => g p*h p) (a+b) := by
  obtain ⟨d,hd,hg⟩ := A
  let r := b+(a-d)/2
  refine ⟨d+r,by unfold r; linarith,?_⟩
  filter_upwards [T.pos,hg,B.up T (show b < r by unfold r; linarith)] with p hp x y
  rw [abs_mul,Real.rpow_add hp]
  exact mul_le_mul x y.le (abs_nonneg _) (by positivity)

theorem Below.powerRoot (A : Below U g 0) (T : Tail U) {m : ℕ} (hm : 0 < m)
    (eq : ∀ᶠ p in (U : Filter Point), g p = h p ^ m) : Below U h 0 := by
  obtain ⟨d,hd,H⟩ := A
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨d/m,div_neg_of_neg_of_pos hd mp,?_⟩
  filter_upwards [H,T.pos,eq] with p hp hx he
  rw [he,abs_pow] at hp
  by_contra! bad
  have u := pow_lt_pow_left₀ bad (by positivity) hm.ne'
  rw [← Real.rpow_mul_natCast hx.le,div_mul_cancel₀ _ mp.ne'] at u
  exact u.not_ge hp

theorem rateAtUnit (T : Tail U) {c : ℝ} (hc : c ≠ 0)
    (H : Tendsto g (U : Filter Point) (𝓝 c)) : Rate U g 0 :=
  ⟨H.eventually_ne hc,(H.log hc).div_atTop (Real.tendsto_log_atTop.comp T)⟩

open Polynomial in
theorem rootRate (T : Tail U) (A : Rate U g 0) (P : ℝ[X]) (hp : P ≠ 0)
    (small : Below U (fun p => P.eval (g p)) 0) :
    ∃ α : ℝ, α ≠ 0 ∧ P.eval α = 0 ∧ Tendsto g (U : Filter Point) (𝓝 α) ∧
      Below U (fun p => g p-α) 0 := by
  have van := small.vanish T
  have deg : 0 < P.natDegree := by
    by_contra! bad
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero bad)
    have u : Tendsto (fun p => P.eval (g p)) (U : Filter Point) (𝓝 (P.coeff 0)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun p => (congrArg
        (Polynomial.eval (g p)) e |>.trans (by rw [eval_C])).symm)
    exact hp (e.trans (by rw [tendsto_nhds_unique u van,map_zero]))
  rcases finiteLimit g U with unb|⟨α,hα⟩
  · have high : Tendsto (fun p => ‖P.eval (g p)‖) (U : Filter Point) atTop :=
      P.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp deg) (by simpa using unb)
    obtain ⟨_,l,r⟩ := ((high.eventually (eventually_gt_atTop 1)).and
      ((tendsto_order.mp van.norm).2 1 (by simp))).exists
    exact (l.not_ge r.le).elim
  have root : P.eval α = 0 := tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp hα) van
  have mult := (rootMultiplicity_pos hp).mpr (show P.IsRoot α from root)
  obtain ⟨Q,hQ,unit⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp α
  have nz : Q.eval α ≠ 0 := fun h => unit (dvd_iff_isRoot.mpr h)
  have B := rateAtUnit T (inv_ne_zero nz)
    ((Q.continuous.continuousAt.tendsto.comp hα).inv₀ nz)
  have prod := small.times B T
  rw [zero_add] at prod
  have close : Below U (fun p => g p-α) 0 := by
    apply prod.powerRoot T mult
    filter_upwards [B.nz] with p h
    have nn : Q.eval (g p) ≠ 0 := by simpa using h
    change P.eval (g p) * (Q.eval (g p))⁻¹ = _
    conv_lhs => rw [hQ,eval_mul,eval_pow,eval_sub,eval_X,eval_C,mul_inv_cancel_right₀ nn]
  refine ⟨α,?_,root,hα,close⟩
  intro bad
  subst α
  exact (close.congr (Eventually.of_forall fun _ => sub_zero _)).impossible T A


section Edges

/-- The full support and a distinguished maximum. -/
structure Edge (a b : ℝ) where
  S : Finset Idx
  c : Idx → ℝ
  nz : ∀ i ∈ S, c i ≠ 0
  p : Idx
  mem : p ∈ S
  mx : ∀ i ∈ S, wt a b i ≤ wt a b p

variable (E : Edge a b)
def Edge.w := wt a b E.p
def Edge.face := E.S.filter (fun i => wt a b i = E.w)
def Edge.rest := E.S.filter (fun i => ¬wt a b i = E.w)
def Edge.P (σ : ℝ) : Polynomial ℝ :=
  ∑ i ∈ E.face, Polynomial.C (E.c i * σ^i.2) * Polynomial.X^i.1
def Edge.jet (z σ : ℝ) (k : ℕ) :=
  ∑ i ∈ E.face, term E.c z σ i * (i.1:ℝ)^k

theorem Edge.pmem : E.p ∈ E.face := Finset.mem_filter.mpr ⟨E.mem,rfl⟩
theorem Edge.column (hb : 0 < b) : ∀ q ∈ E.face, ∀ r ∈ E.face, q.1 = r.1 → q = r := by
  intro q hq r hr h
  have e := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm
  unfold wt at e
  rw [h] at e
  exact Prod.ext h (by exact_mod_cast mul_right_cancel₀ hb.ne' (add_left_cancel e))

theorem Edge.nonzero (hb : 0 < b) {σ : ℝ} (hs : σ ≠ 0) : E.P σ ≠ 0 := by
  intro bad
  have e := congrArg (fun P : Polynomial ℝ => P.coeff E.p.1) bad
  simp only [Edge.P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at e
  rw [Finset.sum_eq_single_of_mem E.p E.pmem] at e
  · simp only [↓reduceIte] at e
    exact (mul_ne_zero (E.nz _ E.mem) (pow_ne_zero _ hs)) e
  intro q hq ne
  have hn : E.p.1 ≠ q.1 := fun eq => ne (E.column hb q hq _ E.pmem eq.symm)
  simp [hn]

theorem Edge.evaluate (z σ : ℝ) : (E.P σ).eval z = poly E.face E.c z σ := by
  rw [Edge.P,Polynomial.eval_finsetSum,poly]
  apply Finset.sum_congr rfl
  intro q _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,term]
  ring

theorem Edge.split (x y : ℝ) :
    poly E.S E.c x y = poly E.face E.c x y + poly E.rest E.c x y :=
  (Finset.sum_filter_add_sum_filter_not E.S (fun i => wt a b i = E.w) (term E.c x y)).symm

def unitScale (b y : ℝ) := |y| ^ b⁻¹
def ratioAt (a b x y : ℝ) := x / unitScale b y ^ a

theorem scaleRate (B : Rate U h b) (hb : 0 < b) (r : ℝ) :
    Rate U (fun p => unitScale b (h p) ^ r) r := by
  have H := B.realPow b⁻¹
  rw [inv_mul_cancel₀ hb.ne'] at H
  have J := H.realPow r
  rw [mul_one] at J
  simpa only [unitScale,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using J

theorem scaleId {y : ℝ} (hb : 0 < b) : unitScale b y ^ b = |y| :=
  Real.rpow_inv_rpow (abs_nonneg _) hb.ne'

theorem Edge.scaleTerm (q : Idx) (x y σ : ℝ) (hy : y ≠ 0) (hb : 0 < b)
    (sgn : y = σ*|y|) :
    term E.c x y q = term E.c (ratioAt a b x y) σ q * unitScale b y ^ wt a b q := by
  let t := unitScale b y
  have tp : 0 < t := Real.rpow_pos_of_pos (abs_pos.mpr hy) _
  have u : y = σ * t^b := by rw [show t ^ b = |y| from scaleId hb]; exact sgn
  change term E.c x y q = term E.c (x/t^a) σ q * t ^ wt a b q
  unfold term wt
  rw [Real.rpow_add tp,mul_comm (q.1:ℝ),mul_comm (q.2:ℝ),
    Real.rpow_mul_natCast tp.le,Real.rpow_mul_natCast tp.le,div_pow]
  conv_lhs => rw [u,mul_pow]
  have ne : t^a ≠ 0 := (Real.rpow_pos_of_pos tp _).ne'
  field_simp

theorem Edge.scaleFace (x y σ : ℝ) (hy : y ≠ 0) (hb : 0 < b) (sgn : y = σ*|y|) :
    poly E.face E.c x y = (E.P σ).eval (ratioAt a b x y) * unitScale b y ^ E.w := by
  rw [E.evaluate,poly,poly,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by
    rw [E.scaleTerm i x y σ hy hb sgn,(Finset.mem_filter.mp hi).2]

theorem monomialRate (T : Tail U) (A : Rate U g a) (B : Rate U h b)
    (c : Idx → ℝ) {q : Idx} (hn : c q ≠ 0) :
    Rate U (fun p => term c (g p) (h p) q) (wt a b q) := by
  simpa only [term,wt,zero_add] using ((Rate.const T hn).mul (A.pow q.1)).mul (B.pow q.2)

theorem Edge.lowerTerms (T : Tail U) (A : Rate U g a) (B : Rate U h b) :
    Below U (fun p => poly E.rest E.c (g p) (h p)) E.w := by
  apply belowSum E.rest (fun i p => term E.c (g p) (h p) i) T
  intro i hi
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
  exact (monomialRate T A B _ (E.nz i h1)).below T (lt_of_le_of_ne (E.mx i h1) h2)

structure Root (U : Ulim) (g h : Point → ℝ) (E : Edge a b) where
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  side : ∀ᶠ p in (U : Filter Point), h p = σ * |h p|
  α : ℝ
  nz : α ≠ 0
  root : (E.P σ).eval α = 0
  lim : Tendsto (fun p => ratioAt a b (g p) (h p)) (U : Filter Point) (𝓝 α)
  close : Below U (fun p => ratioAt a b (g p) (h p)-α) 0

theorem Edge.extract (T : Tail U) (A : Rate U g a) (B : Rate U h b) (hb : 0 < b)
    (hw : 1 < E.w)
    (sz : ∀ᶠ p in (U : Filter Point), |poly E.S E.c (g p) (h p)| ≤ scale p) :
    Nonempty (Root U g h E) := by
  have sign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ p in (U : Filter Point), h p = σ * |h p| := by
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall
      (fun p => le_total 0 (h p)) : ∀ᶠ p in (U : Filter Point), _) with H|H
    · exact ⟨1,Or.inl rfl,H.mono fun _ hp => by rw [one_mul,abs_of_nonneg hp]⟩
    exact ⟨-1,Or.inr rfl,H.mono fun _ hp => by rw [neg_one_mul,abs_of_nonpos hp,neg_neg]⟩
  obtain ⟨σ,sg,hs⟩ := sign
  have sn : σ ≠ 0 := by rcases sg with rfl|rfl <;> norm_num
  have total : Below U (fun p => poly E.S E.c (g p) (h p)) E.w :=
    ⟨1,hw,sz.mono fun _ u => by rw [Real.rpow_one]; exact u⟩
  have top : Below U (fun p => poly E.face E.c (g p) (h p)) E.w := by
    apply total.combine (E.lowerTerms T A B) T
    intro p
    simpa only [E.split,add_sub_cancel_right] using
      abs_sub (poly E.S E.c (g p) (h p)) (poly E.rest E.c (g p) (h p))
  have norm := top.times (scaleRate B hb (-E.w)) T
  rw [add_neg_cancel] at norm
  let v := fun p => ratioAt a b (g p) (h p)
  have vr : Rate U v 0 := by simpa only [v,ratioAt,sub_self] using A.div (scaleRate B hb a)
  have small : Below U (fun p => (E.P σ).eval (v p)) 0 := by
    apply norm.congr
    filter_upwards [hs,B.nz] with p s n
    have tp : 0 < unitScale b (h p) := Real.rpow_pos_of_pos (abs_pos.mpr n) _
    rw [E.scaleFace _ _ _ n hb s,Real.rpow_neg tp.le,mul_inv_cancel_right₀
      (Real.rpow_pos_of_pos tp _).ne']
  obtain ⟨α,nz,rt,lim,cl⟩ := rootRate T vr _ (E.nonzero hb sn) small
  exact ⟨σ,sg,hs,α,nz,rt,lim,cl⟩

variable {E}
theorem Root.order (R : Root U g h E) (hb : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ k < E.face.card ∧ E.jet R.α R.σ k ≠ 0 ∧
      ∀ j < k, E.jet R.α R.σ j = 0 := by
  have sn : R.σ ≠ 0 := by rcases R.sign with e|e <;> rw [e] <;> norm_num
  have nz : term E.c R.α R.σ E.p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (E.nz _ E.mem) (pow_ne_zero _ R.nz)) (pow_ne_zero _ sn)
  have some : ∃ k, k < E.face.card ∧ E.jet R.α R.σ k ≠ 0 :=
    moment (term E.c R.α R.σ) E.pmem nz (E.column hb)
  obtain ⟨hk,ne⟩ := Nat.find_spec some
  refine ⟨Nat.find some,?_,hk,ne,?_⟩
  · by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at ne
    apply ne
    simpa [Edge.jet,poly] using (E.evaluate R.α R.σ).symm.trans R.root
  intro j hj
  by_contra e
  exact (Nat.find_min some hj) ⟨hj.trans hk,e⟩

theorem Root.shearFan (R : Root U (xAt G) (yAt G) E) (F : Focus f G a b U)
    (ha : 0 < a) (hb : 0 < b) {n : ℕ} (rat : a = n*b) {c : ℚ} (eq : R.α = c * R.σ^n) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  have B := (F.rates ha hb).2
  have H := R.close.times (scaleRate B hb a) F.top
  rw [zero_add] at H
  have K : Below U (xAt (G.move c n)) a := by
    apply H.congr
    filter_upwards [R.side,B.nz] with p side nz
    have tp : 0 < unitScale b (yAt G p) := Real.rpow_pos_of_pos (abs_pos.mpr nz) _
    change (xAt G p / unitScale b (yAt G p)^a - R.α) * unitScale b (yAt G p)^a =
      xAt G p - c*(yAt G p)^n
    have idn : unitScale b (yAt G p)^a = |yAt G p|^n := by
      rw [rat,mul_comm (n:ℝ),Real.rpow_mul_natCast tp.le,scaleId hb]
    rw [sub_mul,div_mul_cancel₀ _ (Real.rpow_pos_of_pos tp _).ne',eq,idn,
      mul_assoc,← mul_pow,← side]
  have plus := (Rate.const F.top (one_ne_zero : (1:ℝ) ≠ 0)).below F.top ha
  have J : Below U (fun p => 1+|xAt (G.move c n) p|) a := by
    apply plus.combine K F.top
    intro p
    simp [abs_of_nonneg (by positivity : 0 ≤ 1+|xAt (G.move c n) p|)]
  obtain ⟨d,hd,h⟩ := J
  let S : Region := fun X z => 1+|((G.move c n).p z).1| ≤ X^d
  exact ⟨S,Fan.shear c n d hb rat hd (Eventually.of_forall fun _ _ h => h),
    h.mono fun _ u => (le_abs_self _).trans u⟩

end Edges


section Euler

def geom (s : ℝ) (i : ℕ) := ∑ l ∈ Finset.range i, (1+s)^l

theorem geom_step (s : ℝ) (i : ℕ) : geom s i * s = (1+s)^i - 1 := by
  simpa [geom] using geom_sum_mul (1+s) i

theorem geom_zero (i : ℕ) : geom 0 i = i := by simp [geom]

theorem geom_limit {ι : Type} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l (𝓝 0)) (i : ℕ) :
    Tendsto (fun t => geom (s t) i) l (𝓝 (i:ℝ)) := by
  rw [← geom_zero]
  exact (show Continuous (fun x => geom x i) by unfold geom; fun_prop).continuousAt.tendsto.comp hs

variable (E : Edge a b)
def Edge.euler (x y s : ℝ) (k : ℕ) :=
  ∑ q ∈ E.S, term E.c x y q * geom s q.1 ^ k

/-- All k differences use the zero column. The second indices just
    distinguish k copies. Terms outside the face remain in the sum. -/
theorem Edge.diff {s N : ℝ} (x y : ℝ) (k : ℕ)
    (hs : 0 < s) (ht : s ≤ 1) (hn : 0 ≤ N)
    (h : ∀ i ≤ k, |poly E.S E.c (x*(1+s)^i) y| ≤ N) :
    |E.euler x y s k * s^k| ≤ cost 0 ^ k * N := by
  let J := (Finset.range k).image (fun n => ((0:ℕ),n))
  have card : J.card = k := by
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun n : ℕ => ((0:ℕ),n))
      from fun _ _ e => (Prod.mk.inj e).2),Finset.card_range]
  have zero : ∀ q ∈ J, q.1 ≤ 0 := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact le_rfl
  have H := differ (S := E.S) (term E.c x y) zero hs ht hn (by
    intro i hi
    rw [← polyShift]
    exact h i (hi.trans_eq card))
  have eq : ∀ q : Idx, (∏ r ∈ J, gap s q r) = geom s q.1 ^ k * s^k := by
    intro q
    rw [← mul_pow,geom_step,← card,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro r hr
    rw [gap,Nat.eq_zero_of_le_zero (zero r hr),pow_zero]
  simp only [eq,card,← mul_assoc,← Finset.sum_mul] at H
  exact H

abbrev localFilter (U : Ulim) := (U : Filter Point) ×ˢ 𝓝 ((1,1) : XY)
abbrev Pair := Point × XY
def shiftX (g : Point → ℝ) (p : Pair) := g p.1 * p.2.1
def shiftY (h : Point → ℝ) (p : Pair) := h p.1 * p.2.2

theorem Edge.component (T : Tail U) (A : Rate U g a) (B : Rate U h b) (hb : 0 < b)
    (R : Root U g h E) {i : Idx} (hi : i ∈ E.S) :
    Tendsto (fun p : Pair => term E.c (shiftX g p) (shiftY h p) i /
      unitScale b (h p.1)^E.w) (localFilter U)
      (𝓝 (if wt a b i = E.w then term E.c R.α R.σ i else 0)) := by
  let v := fun p => term E.c (g p) (h p) i / unitScale b (h p)^E.w
  have cen : Tendsto v (U : Filter Point)
      (𝓝 (if wt a b i = E.w then term E.c R.α R.σ i else 0)) := by
    split
    next eq =>
      apply (((R.lim.pow i.1).const_mul (E.c i)).mul_const (R.σ^i.2)).congr'
      filter_upwards [B.nz,R.side] with p hp hq
      unfold v
      have t : 0 < unitScale b (h p) := Real.rpow_pos_of_pos (abs_pos.mpr hp) _
      rw [E.scaleTerm i _ _ _ hp hb hq,eq,mul_div_cancel_right₀ _
        (Real.rpow_pos_of_pos t _).ne']
      rfl
    next ne =>
      exact (((monomialRate T A B _ (E.nz i hi)).div (scaleRate B hb E.w)).below T
        (sub_neg.mpr (lt_of_le_of_ne (E.mx i hi) ne))).vanish T
  have m : Tendsto (fun p : Pair => p.2) (localFilter U) (𝓝 ((1,1) : XY)) := tendsto_snd
  have muls := ((cen.comp (show Tendsto Prod.fst (localFilter U) (U : Filter Point)
    from tendsto_fst)).mul (m.fst_nhds.pow i.1)).mul (m.snd_nhds.pow i.2)
  simp only [one_pow,mul_one] at muls
  apply muls.congr'
  exact Eventually.of_forall fun p => by
    simp only [v,Function.comp_apply,shiftX,shiftY,term,mul_pow]
    ring

theorem Edge.euler_limit (T : Tail U) (A : Rate U g a) (B : Rate U h b) (hb : 0 < b)
    (R : Root U g h E) (k : ℕ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun p : Pair => E.euler (shiftX g p) (shiftY h p) (scale p.1^(-d)) k /
      unitScale b (h p.1)^E.w) (localFilter U) (𝓝 (E.jet R.α R.σ k)) := by
  have lean : Tendsto (fun p : Pair => scale p.1^(-d)) (localFilter U) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd).comp (T.comp tendsto_fst)
  have J := tendsto_finsetSum E.S fun i hi =>
    (E.component T A B hb R hi).mul ((geom_limit lean i.1).pow k)
  simp only [ite_mul,zero_mul,← Finset.sum_filter] at J
  apply J.congr'
  exact Eventually.of_forall fun p => by
    simp only [Edge.euler,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem Tail.rate (T : Tail U) : Rate U scale 1 := by simpa using T.pow 1

theorem Edge.breaks (T : Tail U) (A : Rate U g a) (B : Rate U h b) (hb : 0 < b)
    (R : Root U g h E) {k : ℕ} (nz : E.jet R.α R.σ k ≠ 0) {d : ℝ} (hd : 0 < d)
    (win : 1 + k*d < E.w) :
    ∀ᶠ p : Pair in localFilter U, ∃ i : ℕ, i ≤ k ∧
      scale p.1 < |poly E.S E.c (shiftX g p * (1+scale p.1^(-d))^i) (shiftY h p)| := by
  have costp := zero_lt_one.trans_le (cost_one 0)
  have H := (((Rate.const T (pow_pos costp k).ne').mul T.rate).div
    (((T.pow (-d)).pow k).mul (scaleRate B hb E.w)))
  have small := (H.below T (show 0+1-(k*(-d)+E.w) < 0 by linarith)).vanish T
  have comp := (small.comp (show Tendsto Prod.fst (localFilter U) (U : Filter Point)
    from tendsto_fst)).eventually_lt (E.euler_limit T A B hb R k hd).abs (abs_pos.mpr nz)
  filter_upwards [comp,tendsto_fst.eventually T.one,tendsto_fst.eventually B.nz] with p u hx hy
  have np : 0 < scale p.1 := by linarith
  have tp : 0 < unitScale b (h p.1) := Real.rpow_pos_of_pos (abs_pos.mpr hy) _
  let s := scale p.1 ^ (-d)
  have hs : 0 < s := Real.rpow_pos_of_pos np _
  have ht : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (neg_nonpos.mpr hd.le)
  by_contra! bad
  have j := E.diff _ _ k hs ht np.le bad
  have tv := Real.rpow_pos_of_pos tp E.w
  rw [abs_mul,abs_of_pos (pow_pos hs k)] at j
  change cost 0 ^ k * scale p.1 / (s^k * unitScale b (h p.1)^E.w) <
    |E.euler (shiftX g p) (shiftY h p) s k / unitScale b (h p.1)^E.w| at u
  rw [abs_div,abs_of_pos tv,← div_div,div_lt_div_iff_of_pos_right tv,
    div_lt_iff₀ (pow_pos hs k)] at u
  exact u.not_ge j

end Euler


section Zones
variable (E : Edge a b)

def Edge.zone (N r y : ℝ) : Set XY := {p |
  |p.2| ≤ N^y ∧ |poly E.S E.c p.1 p.2| ≤ N ∧
    ∃ d : ℝ, |d| ≤ N^r ∧ N < |poly E.S E.c (p.1+d) p.2|}

theorem Edge.slice (N r y : ℝ) :
    Slice (E.zone N r y) (E.S.sup Prod.fst) (N^r) (N^y) N := by
  refine ⟨fun _ h => h.1,fun v => ?_⟩
  obtain ⟨P,deg,ev⟩ := rowPolynomial (S := E.S) (j := E.S.sup Prod.fst)
    (fun q hq => Finset.le_sup (f := Prod.fst) hq) E.c v
  refine ⟨P,deg,fun u hu => ?_⟩
  simp only [ev]
  exact hu.2

theorem Edge.zone_limit (T : Tail U) (A : Rate U g a) (B : Rate U h b) (hb : 0 < b)
    (R : Root U g h E) {k : ℕ} (nz : E.jet R.α R.σ k ≠ 0)
    {d r y : ℝ} (hd : 0 < d) (win : 1+k*d < E.w) (hr : a-d < r) (hy : b < y) :
    ∀ᶠ p : Pair in localFilter U,
      |poly E.S E.c (shiftX g p) (shiftY h p)| ≤ scale p.1 →
        (shiftX g p,shiftY h p) ∈ E.zone (scale p.1) r y := by
  have m : Tendsto (fun p : Pair => p.2) (localFilter U) (𝓝 ((1,1) : XY)) := tendsto_snd
  have l : ∀ᶠ p : Pair in localFilter U, |p.2.1| < 2 := m.fst_nhds.abs.eventually_lt_const (by norm_num)
  have q : ∀ᶠ p : Pair in localFilter U, |p.2.2| < 2 := m.snd_nhds.abs.eventually_lt_const (by norm_num)
  have cp := zero_lt_one.trans_le (cost_one k)
  have x := ((A.mul (Rate.const T (show (2:ℝ)*cost k ≠ 0 by positivity))).mul
    (T.pow (-d))).up T (show a+0+ -d < r by linarith)
  have v := (B.mul (Rate.const T (show (2:ℝ) ≠ 0 by norm_num))).up T (by linarith : b+0 < y)
  filter_upwards [E.breaks T A B hb R nz hd win,l,q,tendsto_fst.eventually x,
    tendsto_fst.eventually v,tendsto_fst.eventually T.one] with p br l' q' x' v' hn
  intro hv
  obtain ⟨i,hi,escape⟩ := br
  let s := scale p.1 ^ (-d)
  have np : 0 < scale p.1 := by linarith
  have sp : 0 < s := Real.rpow_pos_of_pos np _
  have sl : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn.le (by linarith)
  obtain ⟨lo,_,up⟩ := powerBounds sp sl hi
  refine ⟨?_,hv,shiftX g p * ((1+s)^i-1),?_,?_⟩
  · change |h p.1 * p.2.2| ≤ _
    rw [abs_mul]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at v'
    exact (mul_le_mul_of_nonneg_left q'.le (abs_nonneg _)).trans v'.le
  · change |g p.1 * p.2.1 * ((1+s)^i-1)| ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr lo)]
    change |g p.1 * (2 * cost k) * s| < _ at x'
    rw [abs_mul,abs_mul,abs_of_pos sp,abs_of_pos (by positivity : 0 < 2 * cost k)] at x'
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left l'.le (abs_nonneg _)) up
      (sub_nonneg.mpr lo) (by positivity)) ?_
    linarith only [x']
  change scale p.1 < |poly _ _ (shiftX g p + shiftX g p * ((1+s)^i-1)) _|
  rw [show shiftX g p + shiftX g p * ((1+s)^i-1) = shiftX g p*(1+s)^i by ring]
  exact escape

def Edge.rect (N u v : ℝ) (V : Set XY) : Set XY :=
  {q | |poly E.S E.c q.1 q.2| ≤ N ∧ ∃ l ∈ V, q = (u*l.1,v*l.2)}

theorem Edge.uniform (T : Tail U) (A : Rate U g a) (B : Rate U h b) (hb : 0 < b)
    (R : Root U g h E) {k : ℕ} (nz : E.jet R.α R.σ k ≠ 0)
    {d r y : ℝ} (hd : 0 < d) (win : 1+k*d < E.w) (hr : a-d < r) (hy : b < y) :
    ∃ V ∈ 𝓝 ((1,1) : XY), ∀ᶠ p in (U : Filter Point),
      E.rect (scale p) (g p) (h p) V ⊆ E.zone (scale p) r y := by
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp (E.zone_limit T A B hb R nz hd win hr hy)
  refine ⟨{q | Q q},hQ,?_⟩
  filter_upwards [hP] with p hp
  rintro _ ⟨low,l,hl,rfl⟩
  exact h hp hl low

def Edge.Evaluates (f : BinaryPolynomial) (G : Lattice) : Prop :=
  ∀ z, poly E.S E.c (G.p z).1 (G.p z).2 = level f z

/-- The entire geometric requirement here is a differential patch inside
    a fixed relative neighbourhood. No escape, width or area bound. -/
def Edge.Frames (f : BinaryPolynomial) (g h : Point → ℝ) (U : Ulim) : Prop :=
  ∀ V ∈ 𝓝 ((1,1) : XY), ∃ (s : Surface f) (F : LogFrame s) (c : ℝ), 0 < c ∧
    ∀ᶠ p in (U : Filter Point),
      Nonempty (Patch (weight F p.2) c (E.rect (scale p) (g p) (h p) V))

theorem slack {k : ℕ} {w L : ℝ} (hk : 0 < k) (hw : 1 < w)
    (win : 1+k*(a+b-L) < w) (hy : b < 1 ∨ L = 0) :
    ∃ d r y : ℝ, 0 < d ∧ 1+k*d < w ∧ a-d < r ∧ b < y ∧ r+y < L ∧ (L = 1 → y < 1) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have eq : max 0 (a+b-L) < (w-1)/k := by
    rw [lt_div_iff₀ kp,max_mul_of_nonneg _ _ kp.le,max_lt_iff]
    constructor <;> linarith
  obtain ⟨d,lo,hi⟩ := exists_between eq
  rw [max_lt_iff] at lo
  rw [lt_div_iff₀ kp] at hi
  obtain ⟨y,by',yl⟩ := exists_between (show b < min (L-(a-d)) (if L = 1 then 1 else b+1) by
    rw [lt_min_iff]
    split <;> rcases hy with h|h <;> constructor <;> linarith)
  rw [lt_min_iff] at yl
  obtain ⟨r,rl,rh⟩ := exists_between (show a-d < L-y by linarith [yl.1])
  exact ⟨d,r,y,lo.1,by linarith,rl,by',by linarith,fun e => by simpa [e] using yl.2⟩

theorem Edge.gridFan (F : Focus f G a b U) (ev : E.Evaluates f G)
    (ha : 0 < a) (hb : 0 < b) (hy : b < 1) (hw : 1 < E.w)
    (R : Root U (xAt G) (yAt G) E) {k : ℕ} (hk : 0 < k) (nz : E.jet R.α R.σ k ≠ 0)
    (win : 1 + k*(a+b-1) < E.w) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  obtain ⟨d,r,y,hd,hw',hr,hy',gap,yl⟩ := slack hk hw win (Or.inl hy)
  obtain ⟨A,B⟩ := F.rates ha hb
  obtain ⟨V,hV,good⟩ := E.uniform F.top A B hb R nz hd hw' hr hy'
  let S : Region := fun N z => G.p z ∈ E.zone N r y
  refine ⟨S,Fan.rows (n := E.S.sup Prod.fst) (hb.trans hy').le (yl rfl) gap ?_,?_⟩
  · exact Eventually.of_forall fun N =>
      ⟨_,E.slice N r y,fun z h _ => ⟨h.1,Or.inl h⟩⟩
  filter_upwards [good,F.size,Tail.pos F.top] with p u size pos
  apply u
  exact ⟨by rw [ev]; exact size.trans (by linarith), (1,1),mem_of_mem_nhds hV,by simp [xAt,yAt]⟩

theorem Edge.areaFan {a₀ b₀ : ℝ} {G₀ : Lattice} (T : Tail U) (A : Rate U g a)
    (B : Rate U h b) (hb : 0 < b) (hw : 1 < E.w) (R : Root U g h E)
    {k : ℕ} (hk : 0 < k) (nz : E.jet R.α R.σ k ≠ 0)
    (win : 1+k*(a+b) < E.w) (frame : E.Frames f g h U) :
    ∃ S, Fan f G₀ a₀ b₀ S ∧ Here U S := by
  obtain ⟨d,r,y,hd,hw',hr,hy',gap,_⟩ := slack (a := a) (b := b) (L := 0) hk hw
    (by simpa using win) (Or.inr rfl)
  obtain ⟨V,hV,good⟩ := E.uniform T A B hb R nz hd hw' hr hy'
  obtain ⟨s,F,c,hc,chart⟩ := frame V hV
  let S : Region := fun N z => Nonempty (Patch (weight F z) c (E.zone N r y))
  refine ⟨S,Fan.narrow (n := E.S.sup Prod.fst) F hc gap
    (Eventually.of_forall fun N _ h _ => ⟨_,E.slice N r y,h⟩),?_⟩
  filter_upwards [good,chart] with p h P
  obtain ⟨q⟩ := P
  exact ⟨{q with inside := fun x hx => h (q.inside hx)}⟩

end Zones


section Leading
variable (E : Edge a b)

def snap (u L z : ℝ) (v : ℝ) := u + L*(⌊(z*v-u)/L⌋:ℝ)

theorem snap_limit (u L z : ℝ) (hl : 0 < L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => snap u L z (t^r)/t^r) atTop (𝓝 z) := by
  have low := tendsto_const_nhds (x := z) |>.sub ((tendsto_rpow_atTop hr).const_div_atTop L)
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one ((z*t^r-u)/L))
    rw [le_div_iff₀ (by positivity : 0 < t^r),sub_mul,div_mul_cancel₀ _ (by positivity)]
    unfold snap
    linarith
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h := (le_div_iff₀ hl).mp (Int.floor_le ((z*t^r-u)/L))
  rw [div_le_iff₀ (by positivity : 0 < t^r)]
  unfold snap
  linarith

theorem Edge.leadingLimit {x y : ℝ → ℝ} {z σ : ℝ}
    (hx : Tendsto (fun t => x t/t^a) atTop (𝓝 z))
    (hy : Tendsto (fun t => y t/t^b) atTop (𝓝 σ)) :
    Tendsto (fun t => poly E.S E.c (x t) (y t) / t^E.w) atTop (𝓝 ((E.P σ).eval z)) := by
  rw [E.evaluate,poly,Edge.face,Finset.sum_filter]
  simp only [poly,Finset.sum_div]
  apply tendsto_finsetSum
  intro q hq
  have lim : Tendsto (fun t : ℝ => t ^ (wt a b q - E.w)) atTop
      (𝓝 (if wt a b q = E.w then (1:ℝ) else 0)) := by
    split
    next e => simp [e]
    next ne =>
      simpa only [neg_sub,Edge.w] using tendsto_rpow_neg_atTop
        (sub_pos.mpr (lt_of_le_of_ne (E.mx q hq) ne))
  have J := ((((hx.pow q.1).const_mul (E.c q)).mul (hy.pow q.2)).mul lim)
  simp only [mul_ite,mul_one,mul_zero] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.rpow_sub ht,wt,Real.rpow_add ht,mul_comm (q.1:ℝ),mul_comm (q.2:ℝ),
    Real.rpow_mul_natCast ht.le,Real.rpow_mul_natCast ht.le,term,div_pow,div_pow]
  have ua := (Real.rpow_pos_of_pos ht a).ne'
  have ub := (Real.rpow_pos_of_pos ht b).ne'
  have uw := (Real.rpow_pos_of_pos ht E.w).ne'
  field_simp

theorem Edge.positive (hf : ∀ z, 0 ≤ integerEvaluation f z) (ev : E.Evaluates f G)
    (ha : 0 < a) (hb : 0 < b) (z σ : ℝ) : 0 ≤ (E.P σ).eval z := by
  let p := G.p (0,0)
  have hl : (0:ℝ) < G.L := by exact_mod_cast G.hl
  have lim := E.leadingLimit (snap_limit p.1 G.L z hl ha) (snap_limit p.2 G.L σ hl hb)
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨w,hw⟩ := (G.mesh p (Set.mem_range_self (0,0))).2.2
    ⌊(z*t^a-p.1)/G.L⌋ ⌊(σ*t^b-p.2)/G.L⌋
  have e := ev w
  rw [hw] at e
  apply div_nonneg _ (by positivity)
  unfold snap
  rw [e,level]
  exact_mod_cast hf w

open Polynomial
theorem eulerMono {K : Type} [Field K] (c : K) (i : ℕ) :
    X * derivative (C c * X^i) = C (c*i) * X^i := by
  rw [derivative_C_mul,derivative_X_pow,map_mul]
  cases i with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem Edge.first (z σ : ℝ) :
    z * (derivative (E.P σ)).eval z = E.jet z σ 1 := by
  have eq : X * derivative (E.P σ) =
      ∑ i ∈ E.face, C (E.c i * σ^i.2 * (i.1:ℝ)) * X^i.1 := by
    rw [Edge.P,derivative_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => eulerMono _ _
  have H := congrArg (Polynomial.eval z) eq
  rw [eval_mul,eval_X,eval_finsetSum] at H
  rw [H,Edge.jet]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,term,pow_one]
  ring

theorem Edge.double (hf : ∀ z, 0 ≤ integerEvaluation f z) (ev : E.Evaluates f G)
    (ha : 0 < a) (hb : 0 < b) (R : Root U g h E) {k : ℕ} (hk : 0 < k)
    (ne : E.jet R.α R.σ k ≠ 0) : 2 ≤ k := by
  have H : IsLocalMin (fun z => (E.P R.σ).eval z) R.α :=
    Eventually.of_forall fun z => R.root.trans_le (E.positive hf ev ha hb z R.σ)
  by_contra bad
  have e := H.hasDerivAt_eq_zero ((E.P R.σ).hasDerivAt R.α)
  apply ne
  rw [show k = 1 by omega,← E.first,e,mul_zero]

theorem minimumPower (α : ℝ) (ha : α ≠ 0) (Q : ℕ → ℚ[X])
    (step : ∀ i, Q (i+1) = X * derivative (Q i)) (k : ℕ)
    (van : ∀ j < k, aeval α (Q j) = 0) :
    minpoly ℚ α ^ k ∣ Q 0 := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    by_cases kk : k = 0
    · subst k
      rw [zero_add,pow_one]
      exact minpoly.dvd ℚ α (van 0 one_pos)
    by_cases zero : Q 0 = 0
    · rw [zero]; exact dvd_zero _
    have int : IsIntegral ℚ α := IsAlgebraic.isIntegral
      (show IsAlgebraic ℚ α from ⟨Q 0,zero,van 0 (Nat.succ_pos _)⟩)
    let m := minpoly ℚ α
    have mp : 0 < m.natDegree := minpoly.natDegree_pos int
    have mn : m ≠ 0 := minpoly.ne_zero int
    have dn : aeval α (derivative m) ≠ 0 := by
      intro h
      have nz : derivative m ≠ 0 := mt derivative_eq_zero.mp mp.ne'
      exact (natDegree_derivative_lt mp.ne').not_ge
        (natDegree_le_of_dvd (minpoly.dvd ℚ α h) nz)
    obtain ⟨q,hq⟩ := ih Q step (fun j hj => van j (by omega))
    have H : m^k ∣ X * derivative (Q 0) := by
      rw [← step]
      exact ih (fun j => Q (j+1)) (fun j => step (j+1))
        (fun j hj => van (j+1) (by omega))
    have eq : X * derivative (Q 0) = m^(k-1) *
        (X * C (k:ℚ) * derivative m * q + X * m * derivative q) := by
      change Q 0 = m^k*q at hq
      rw [hq,derivative_mul,derivative_pow]
      have e : m^k = m^(k-1)*m := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [e]
      ring
    rw [eq,show m^k = m^(k-1)*m by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at H
    obtain ⟨u,hu⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ mn)).mp H
    have e := congrArg (aeval α) hu
    have em : aeval α m = 0 := minpoly.aeval ℚ α
    have v : aeval α q = 0 := by simpa [em,ha,kk,dn] using e
    obtain ⟨r,hr⟩ := minpoly.dvd ℚ α v
    rw [hq,hr,pow_succ,← mul_assoc]
    exact dvd_mul_right _ _

def Edge.RationalCoeffs := ∀ i ∈ E.S, ∃ q : ℚ, E.c i = q

theorem Edge.ratJets (rat : E.RationalCoeffs) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    ∃ Q : ℕ → ℚ[X], (∀ i, Q (i+1) = X * derivative (Q i)) ∧
      (∀ z : ℝ, ∀ j, aeval z (Q j) = E.jet z σ j) ∧
      (Q 0).natDegree ≤ E.face.sup Prod.fst := by
  choose! c hc using rat
  obtain ⟨s,es⟩ : ∃ s : ℚ, (s:ℝ) = σ := by
    rcases hs with rfl|rfl
    · exact ⟨1,by norm_num⟩
    exact ⟨-1,by norm_num⟩
  let Q := fun j : ℕ => ∑ i ∈ E.face, C (c i * s^i.2 * (i.1:ℚ)^j) * X^i.1
  refine ⟨Q,?_,?_,?_⟩
  · intro i
    unfold Q
    rw [derivative_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [eulerMono,pow_succ]
    simp only [mul_assoc]
  · intro z j
    unfold Q
    rw [_root_.map_sum,Edge.jet]
    apply Finset.sum_congr rfl
    intro q hq
    rw [map_mul,map_pow,aeval_C,aeval_X,term,hc q (Finset.mem_filter.mp hq).1]
    change ((c q * s^q.2 * (q.1:ℚ)^j : ℚ):ℝ) * z^q.1 = _
    push_cast
    rw [es]
    ring
  exact natDegree_sum_le_of_forall_le _ _ fun q hq =>
    (natDegree_C_mul_X_pow_le _ _).trans (Finset.le_sup (f := Prod.fst) hq)

theorem Edge.irrBound (rat : E.RationalCoeffs) (R : Root U g h E)
    (irr : ∀ q : ℚ, R.α ≠ (q:ℝ)) {k : ℕ} (ne : E.jet R.α R.σ k ≠ 0)
    (van : ∀ j < k, E.jet R.α R.σ j = 0) (hk : 0 < k) :
    2*k ≤ E.face.sup Prod.fst := by
  obtain ⟨Q,step,evals,deg⟩ := E.ratJets rat _ R.sign
  have nz : Q 0 ≠ 0 := by
    intro zero
    have all (j : ℕ) : Q j = 0 := by
      induction j with
      | zero => exact zero
      | succ j ih => rw [step,ih,map_zero,mul_zero]
    exact ne (by rw [← evals,all,map_zero])
  have z : ∀ j < k, aeval R.α (Q j) = 0 := fun j hj => (evals _ _).trans (van j hj)
  have int := IsAlgebraic.isIntegral (show IsAlgebraic ℚ R.α from ⟨Q 0,nz,z 0 hk⟩)
  have large : 2 ≤ (minpoly ℚ R.α).natDegree := by
    have h := minpoly.natDegree_pos int
    by_contra bad
    obtain ⟨r,hr⟩ := minpoly.natDegree_eq_one_iff.mp
      (show (minpoly ℚ R.α).natDegree = 1 by omega)
    exact irr r hr.symm
  have bound := natDegree_le_of_dvd (minimumPower R.α R.nz Q step k z) nz
  rw [natDegree_pow] at bound
  exact (Nat.mul_comm 2 k).le.trans ((Nat.mul_le_mul_left k large).trans (bound.trans deg))
end Leading


section Arithmetic
variable (E : Edge a b)
theorem Edge.span (ha : 0 < a) (hb : 0 < b) :
    (E.face.sup Prod.fst : ℕ)*a ≤ E.w ∧ (E.face.sup Prod.snd : ℕ)*b ≤ E.w := by
  have h : E.face.Nonempty := ⟨_,E.pmem⟩
  obtain ⟨u,hu,eu⟩ := E.face.exists_mem_eq_sup h Prod.fst
  obtain ⟨v,hv,ev⟩ := E.face.exists_mem_eq_sup h Prod.snd
  rw [eu,ev]
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (u.2:ℝ)*b))
    (Finset.mem_filter.mp hu).2.le,le_trans (le_add_of_nonneg_left
    (by positivity : 0 ≤ (v.1:ℝ)*a)) (Finset.mem_filter.mp hv).2.le⟩

theorem Edge.spans {k : ℕ} (card : k < E.face.card) (hb : 0 < b) (ord : b ≤ a)
    (frac : ¬ ∃ n : ℕ, a = n*b) :
    2*(k:ℝ)*a ≤ E.w ∧ 3*(k:ℝ)*b ≤ E.w := by
  have strict : b < a := lt_of_le_of_ne ord (fun e => frac ⟨1,by simpa using e.symm⟩)
  have gap (i j : Idx) (hi : i ∈ E.face) (hj : j ∈ E.face) (lt : i.1 < j.1) :
      i.1+2 ≤ j.1 ∧ j.2+3 ≤ i.2 := by
    have W := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    unfold wt at W
    have one : (i.1:ℝ)+1 ≤ j.1 := by exact_mod_cast lt
    have col : j.2 < i.2 := by
      by_contra! no
      have e : (i.2:ℝ) ≤ j.2 := by exact_mod_cast no
      nlinarith [mul_le_mul_of_nonneg_right one (hb.le.trans ord),
        mul_le_mul_of_nonneg_right e hb.le]
    have left : i.1+2 ≤ j.1 := by
      by_contra bad
      apply frac
      refine ⟨i.2-j.2,?_⟩
      rw [Nat.cast_sub col.le]
      rw [show j.1 = i.1+1 by omega,Nat.cast_add,Nat.cast_one] at W
      linarith
    refine ⟨left,?_⟩
    by_contra bad
    have two : (i.1:ℝ)+2 ≤ j.1 := by exact_mod_cast left
    have le : (i.2:ℝ) ≤ j.2+2 := by exact_mod_cast (show i.2 ≤ j.2+2 by omega)
    nlinarith [mul_le_mul_of_nonneg_right two (hb.le.trans ord),mul_le_mul_of_nonneg_right le hb.le]
  have space : Spaced E.face := by
    intro i hi j hj le u
    rcases le.eq_or_lt with e|e
    · exact E.column hb _ hi _ hj e
    have := (gap i j hi hj e).1
    omega
  have pack := packing (j := E.face.sup Prod.fst) space
    (fun _ h => Finset.le_sup (f := Prod.fst) h) E.pmem
  have c := Finset.card_erase_add_one E.pmem
  have pack' : E.face.card ≤ (Finset.range (E.face.sup Prod.snd / 3 + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Idx => i.2/3)
    · intro i hi
      have e : i.2 ≤ E.face.sup Prod.snd := Finset.le_sup (f := Prod.snd) hi
      exact Finset.mem_range.mpr (show i.2/3 < E.face.sup Prod.snd / 3 + 1 by omega)
    intro i hi j hj e
    change i.2/3 = j.2/3 at e
    rcases lt_trichotomy i.1 j.1 with lt|eq|gt
    · have := (gap i j hi hj lt).2
      omega
    · exact E.column hb _ hi _ hj eq
    have := (gap j i hj hi gt).2
    omega
  rw [Finset.card_range] at pack'
  obtain ⟨u,v⟩ := E.span (hb.trans_le ord) hb
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show 2*k ≤ E.face.sup Prod.fst by omega)) (hb.le.trans ord)) u,
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show 3*k ≤ E.face.sup Prod.snd by omega)) hb.le) v⟩

theorem Edge.noOdd (hf : ∀ z, 0 ≤ integerEvaluation f z) (ev : E.Evaluates f G)
    (hb : 0 < b) (same : a = b) (k : ℕ) : E.w ≠ (2*(k:ℝ)+1)*b := by
  intro bad
  have odd (i : Idx) (hi : i ∈ E.face) : Odd (i.1+i.2) := by
    have e := (Finset.mem_filter.mp hi).2
    rw [wt,bad] at e
    conv_lhs at e => rw [same,← add_mul]
    have h : i.1+i.2 = 2*k+1 := by exact_mod_cast mul_right_cancel₀ hb.ne' e
    exact ⟨k,h⟩
  apply E.nonzero hb (σ := 1) one_ne_zero
  apply Polynomial.funext
  intro x
  have eq : (E.P (-1)).eval (-x) = -(E.P 1).eval x := by
    rw [E.evaluate,E.evaluate,poly,poly,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have e := (odd i hi).neg_one_pow (α := ℝ)
    rw [pow_add] at e
    rw [term,term,neg_pow x,one_pow]
    linear_combination E.c i * x^i.1 * e
  rw [Polynomial.eval_zero]
  have ha : 0 < a := by linarith
  linarith [E.positive hf ev ha hb x 1,E.positive hf ev ha hb (-x) (-1)]

/-- Exact boundary of both strict gains. -/
theorem Edge.boundary (hf : ∀ z, 0 ≤ integerEvaluation f z) (ev : E.Evaluates f G)
    (rat : E.RationalCoeffs) (hb : 0 < b) (ord : b ≤ a) (R : Root U g h E)
    {k : ℕ} (hk : 0 < k) (card : k < E.face.card)
    (ne : E.jet R.α R.σ k ≠ 0) (van : ∀ j < k, E.jet R.α R.σ j = 0)
    (stay : ¬ ∃ (n : ℕ) (c : ℚ), a = n*b ∧ R.α = c * R.σ^n)
    (grid : b < 1 → E.w ≤ 1 + k*(a+b-1))
    (area : E.w ≤ 1+k*(a+b)) :
    (a = 3/2 ∧ b = 1 ∧ k = 2 ∧ E.w = 6) ∨
    (a = b ∧ 1 ≤ b ∧ E.w = 2*k*b ∧ (∀ q : ℚ, R.α ≠ (q:ℝ)) ∧ 2 ≤ k) := by
  have ha := hb.trans_le ord
  have two := E.double hf ev ha hb R hk ne
  have kp : (2:ℝ) ≤ k := by exact_mod_cast two
  have live (u : 2*(k:ℝ)*a ≤ E.w) : 1 ≤ b := by
    by_contra! h
    nlinarith [grid h,mul_nonneg (by positivity : 0 ≤ (k:ℝ)) (sub_nonneg.mpr ord)]
  by_cases integer : ∃ n : ℕ, a = n*b
  · obtain ⟨n,hn⟩ := integer
    have irr : ∀ q : ℚ, R.α ≠ (q:ℝ) := by
      intro q e
      apply stay
      rcases R.sign with pos|neg
      · exact ⟨n,q,hn,by rw [pos,one_pow,mul_one,e]⟩
      refine ⟨n,q*(-1)^n,hn,?_⟩
      rw [neg,e]
      push_cast
      rw [mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
    have bd := E.irrBound rat R irr ne van hk
    have u : 2*(k:ℝ)*a ≤ E.w := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast bd : 2*(k:ℝ) ≤ (E.face.sup Prod.fst:ℕ)) ha.le).trans (E.span ha hb).1
    have bl := live u
    have eq : a = b := by
      by_contra bad
      have nn : 2 ≤ n := by
        by_contra no
        have low : n = 0 ∨ n = 1 := by omega
        rcases low with e|e
        · rw [e] at hn; norm_num at hn; linarith
        exact bad (by simpa [e] using hn)
      have hi : (2:ℝ) ≤ n := by exact_mod_cast nn
      have diff : 1 ≤ a-b := by nlinarith
      nlinarith [mul_le_mul kp diff (by norm_num) (by positivity)]
    have sharp : E.w = 2*k*b := by
      have w : E.w = ((E.p.1:ℝ)+E.p.2)*b := by
        rw [Edge.w,wt,add_mul]
        exact congrArg (fun t => E.p.1*t + E.p.2*b) eq
      rcases lt_trichotomy (E.p.1+E.p.2) (2*k+1) with low|odd|high
      · have le : (E.p.1:ℝ)+E.p.2 ≤ 2*k := by exact_mod_cast
          (show E.p.1+E.p.2 ≤ 2*k by omega)
        nlinarith [mul_le_mul_of_nonneg_right le hb.le,congrArg (fun t => 2*(k:ℝ)*t) eq]
      · exact (E.noOdd hf ev hb eq k (w.trans (by
          rw [show (E.p.1:ℝ)+E.p.2 = 2*k+1 by exact_mod_cast odd]))).elim
      have le : 2*(k:ℝ)+2 ≤ (E.p.1:ℝ)+E.p.2 := by exact_mod_cast
        (show 2*k+2 ≤ E.p.1+E.p.2 by omega)
      nlinarith [mul_le_mul_of_nonneg_right le hb.le,congrArg (fun t => (k:ℝ)*t) eq]
    exact Or.inr ⟨eq,bl,sharp,irr,two⟩
  obtain ⟨u,v⟩ := E.spans card hb ord integer
  have bl := live u
  have high : E.w ≤ 6 := by linarith
  have low : 2 ≤ (k:ℝ)*b := by nlinarith
  have eqb : b = 1 := by nlinarith
  have eqk : k = 2 := by exact_mod_cast (show (k:ℝ) = 2 by nlinarith)
  rw [eqk] at u area
  norm_num at u area
  exact Or.inl ⟨by linarith,eqb,eqk,by linarith⟩
end Arithmetic


section Conics
open MvPolynomial

theorem coordinates (hg : reach G) :
    ∃ P Q : BinaryPolynomial, ∀ z, G.p z = (level P z,level Q z) := by
  let prop := fun G : Lattice => ∃ P Q : BinaryPolynomial, ∀ z, G.p z = (level P z,level Q z)
  have sw (W : Lattice) (h : prop W) : prop W.swap := by
    obtain ⟨P,Q,e⟩ := h
    exact ⟨Q,P,fun z => by simp [Lattice.swap,e]⟩
  have ini : prop start := ⟨X 0,X 1,fun z => by simp [start,level,integerEvaluation,evaluation]⟩
  refine hg prop ini (sw _ ini) ?_
  rintro W ⟨P,Q,e⟩ c n t d
  have h : prop (W.move c n) := by
    refine ⟨P-C c*Q^n,Q,fun z => ?_⟩
    simp [Lattice.move,shear,e,level,integerEvaluation,evaluation]
  unfold step
  split
  · exact sw _ h
  exact h

theorem idOnPlane {P Q : BinaryPolynomial} (h : ∀ z, level P z = level Q z) : P = Q := by
  apply map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply cone_ext (s := 0) (t := 1) zero_lt_one
  intro z _
  change value (liftRat P) z = value (liftRat Q) z
  rw [lifted_value,lifted_value]
  exact h z

theorem singleSquare (P : BinaryPolynomial) {A : ℝ} (ha : A ≠ 0) (B C : ℝ)
    (h : ∀ z, level f z = A * level P z ^ 2 + B * level P z + C) :
    SingleParameter Set.univ (value (liftRat f)) := by
  obtain ⟨d,hd,cl⟩ := clearBinary P
  apply Cusp56.quadraticSingle ha (by exact_mod_cast hd : (0:ℝ)<d) _ (level P) (b := B) (h := C)
  · intro z
    rw [lifted_value]
    exact h z
  intro z
  obtain ⟨t,ht⟩ := cl z
  exact ⟨t,by unfold level; exact_mod_cast ht⟩

theorem bothTails (A B C : ℝ) (h : ∀ i : ℤ, 0 ≤ A*(i:ℝ)^2+B*i+C) :
    0 ≤ A ∧ (A = 0 → B = 0) := by
  constructor
  · by_contra! bad
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (C/(-A)))
    rw [max_lt_iff] at hn
    have u := (div_lt_iff₀ (neg_pos.mpr bad)).mp hn.2
    have j := h (n:ℤ)
    have k := h (-(n:ℤ))
    push_cast at j k
    nlinarith [mul_nonpos_of_nonpos_of_nonneg bad.le
      (show 0 ≤ (n:ℝ)^2-n by nlinarith [hn.1])]
  intro ha
  have u (i : ℤ) : 0 ≤ B*i+C := by simpa [ha] using h i
  by_contra bad
  rcases lt_or_gt_of_ne bad with b|b
  · obtain ⟨i,hi⟩ := exists_int_gt (-C/B)
    linarith [(div_lt_iff_of_neg b).mp hi,u i]
  obtain ⟨i,hi⟩ := exists_int_lt (-C/B)
  linarith [(lt_div_iff₀ b).mp hi,u i]

theorem quadTails {A B C x L : ℝ} (hl : 0 < L)
    (h : ∀ i : ℤ, 0 ≤ A*(x+L*i)^2+B*(x+L*i)+C) :
    0 ≤ A ∧ (A = 0 → B = 0) := by
  have j := bothTails (A*L^2) ((2*A*x+B)*L) (A*x^2+B*x+C) (fun i => by
    convert h i using 1
    ring)
  refine ⟨nonneg_of_mul_nonneg_left j.1 (by positivity : 0 < L^2),fun ha => ?_⟩
  have e := j.2 (by rw [ha,zero_mul])
  simpa [ha,hl.ne'] using e

def six (A B C D H J : ℚ) (x y : ℝ) :=
  (A:ℝ)*x^2+B*x*y+C*y^2+D*x+H*y+J

theorem Expansion.sixTerms (M : Expansion f G) (low : ∀ i ∈ M.S, i.1+i.2 ≤ 2) :
    ∃ A B C D H J : ℚ, ∀ z, level f z = six A B C D H J (G.p z).1 (G.p z).2 := by
  let I : Finset Idx := {(2,0),(1,1),(0,2),(1,0),(0,1),(0,0)}
  let c := fun i => if i ∈ M.S then M.c i else 0
  have sub : M.S ⊆ I := by
    rintro ⟨x,y⟩ h
    have l : x+y ≤ 2 := low _ h
    simp [I]
    omega
  refine ⟨c (2,0),c (1,1),c (0,2),c (1,0),c (0,1),c (0,0),fun z => ?_⟩
  have eq : level f z = poly I (fun i => c i) (G.p z).1 (G.p z).2 := by
    rw [← M.eqn,poly,poly]
    apply Eq.trans _ (Finset.sum_subset sub (f := term (fun i => (c i:ℝ))
      (G.p z).1 (G.p z).2) (by intro i _ h; simp [term,c,h]))
    exact Finset.sum_congr rfl fun i hi => by simp [term,c,hi]
  rw [eq]
  simp [poly,I,term,six,Finset.sum_insert]
  ring

theorem noConic (hg : reach G) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (value (liftRat f))) (np : ¬ParityLevels f)
    (A B C₀ D H J : ℚ) (eq : ∀ z, level f z = six A B C₀ D H J (G.p z).1 (G.p z).2) :
    False := by
  obtain ⟨P,Q,rep⟩ := coordinates hg
  have lp : 0 < (G.L:ℝ) := by exact_mod_cast G.hl
  let o : Plane := (0,0)
  let x := (G.p o).1
  let y := (G.p o).2
  have along (z : Plane) (i j : ℤ) :
      0 ≤ six A B C₀ D H J ((G.p z).1+G.L*i) ((G.p z).2+G.L*j) := by
    obtain ⟨w,hw⟩ := (G.mesh _ (Set.mem_range_self z)).2.2 i j
    have nn : 0 ≤ level f w := by unfold level; exact_mod_cast hf w
    rw [eq,hw] at nn
    exact nn
  have row (z : Plane) := quadTails (A := (A:ℝ)) (B := B*(G.p z).2 + D)
    (C := C₀*(G.p z).2^2 + H*(G.p z).2 + J) (x := (G.p z).1) lp (fun i => by
      have l := along z i 0
      simp only [Int.cast_zero,mul_zero,add_zero,six] at l
      linarith)
  by_cases zero : A = 0
  · have vertical (z : Plane) : level f z = C₀*(G.p z).2^2+H*(G.p z).2+J := by
      have h := (row z).2 (by simp [zero])
      rw [eq,six,zero,Rat.cast_zero]
      linear_combination (G.p z).1 * h
    by_cases cz : C₀ = 0
    · have hz := (quadTails (A := (C₀:ℝ)) (B := H) (C := J) (x := y) lp (fun i => by
        obtain ⟨w,hw⟩ := (G.mesh _ (Set.mem_range_self o)).2.2 0 i
        have nn : 0 ≤ level f w := by unfold level; exact_mod_cast hf w
        rw [vertical,hw] at nn
        exact nn)).2 (by simp [cz])
      apply (R27Classification58.regular ns).1 J
      exact idOnPlane fun z => by
        rw [vertical]
        simp [cz,hz,level,integerEvaluation,evaluation]
    apply ns
    exact singleSquare Q (by exact_mod_cast cz : (C₀:ℝ) ≠ 0) H J fun z => by rw [vertical,rep]
  have az : (A:ℝ) ≠ 0 := by exact_mod_cast zero
  have ap := lt_of_le_of_ne (row o).1 az.symm
  let p := B/(2*A)
  let q := D/(2*A)
  let d := C₀-A*p^2
  let e := H-2*A*p*q
  let j := J-A*q^2
  have decomp (u v : ℝ) :
      six A B C₀ D H J u v = A*(u+p*v+q)^2 + d*v^2+e*v+j := by
    unfold six d e j p q
    push_cast
    field_simp
    ring
  let L := (G.L:ℝ)*p.den
  have lp' : 0 < L := mul_pos lp (by exact_mod_cast p.den_pos)
  have test := quadTails (A := (d:ℝ)) (B := e) (C := (j:ℝ) + A*(x+p*y+q)^2)
    (x := y) lp' (fun i => by
      have h := along o (-p.num*i) (p.den*i)
      rw [decomp] at h
      push_cast at h
      have line : (G.p o).1+G.L*(-(p.num:ℝ)*i) + p*((G.p o).2 + G.L*(p.den*(i:ℝ))) + q =
          x+p*y+q := by
        rw [← clearCoeff p]
        unfold x y
        ring
      rw [line] at h
      unfold L y
      linarith)
  let W := P + MvPolynomial.C p * Q + MvPolynomial.C q
  have ew (z) : level W z = level P z+p*level Q z+q := by
    simp [W,level,integerEvaluation,evaluation]
  have form (z) : level f z = A*level W z^2+d*level Q z^2+e*level Q z+j := by
    rw [eq,rep,decomp,ew]
  by_cases dz : d = 0
  · have ez := test.2 (by simp [dz])
    exact ns (singleSquare W az 0 j fun z => by rw [form]; simp [dz,ez])
  let v := e/(2*d)
  let β := j-d*v^2
  have dp : (0:ℚ) < d := lt_of_le_of_ne (by exact_mod_cast test.1) (Ne.symm dz)
  have pos : (0:ℚ) < A := by exact_mod_cast ap
  refine R27Classification58.noTwist np (β := β) (t := 0) (n := d/A) (U := W)
    (V := Q+MvPolynomial.C v) zero ?_ ?_
  · intro r hr
    nlinarith [div_pos dp pos,sq_nonneg r]
  apply idOnPlane
  intro z
  rw [form]
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast dz
  simp only [R27Classification58.quadratic,level,integerEvaluation,evaluation,map_add,
    map_mul,map_pow,eval_C,β,v]
  push_cast
  field_simp
  ring

theorem highEdge (hg : reach G) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (value (liftRat f))) (np : ¬ParityLevels f)
    (hb : 1/2 ≤ b) (ord : b ≤ a) :
    ∃ E : Edge a b, E.Evaluates f G ∧ E.RationalCoeffs ∧ 1 < E.w := by
  obtain ⟨M⟩ := expansion f hg
  have large : ∃ i ∈ M.S, 2 < i.1+i.2 := by
    by_contra! low
    obtain ⟨A,B,C,D,H,J,eq⟩ := M.sixTerms low
    exact noConic hg hf ns np A B C D H J eq
  obtain ⟨i,hi,e⟩ := large
  obtain ⟨p,hp,mx⟩ := M.S.exists_max_image (wt a b) ⟨i,hi⟩
  let E : Edge a b := ⟨M.S,fun i => M.c i,fun i h => by exact_mod_cast M.nz i h,p,hp,mx⟩
  refine ⟨E,M.eqn,fun q _ => ⟨M.c q,rfl⟩,lt_of_lt_of_le ?_ (mx i hi)⟩
  have l : (2:ℝ) < (i.1:ℝ)+i.2 := by exact_mod_cast e
  unfold wt
  nlinarith [mul_le_mul_of_nonneg_left ord (Nat.cast_nonneg i.1 : (0:ℝ) ≤ i.1)]
end Conics


section Bounded
open Split55 R27Classification58

theorem radiusFormula (z : Plane) :
    logRadius z = Real.log (max 1 ((z.1:ℝ)^2+(z.2:ℝ)^2)) := by
  rw [logRadius,lifted_value]
  simp [radius,integerEvaluation,evaluation,abs_of_nonneg (by positivity :
    0 ≤ (z.1:ℝ)^2+(z.2:ℝ)^2)]

theorem noSmallWitness (g : BinaryPolynomial) (j : ℕ) {n : ℕ} (low : n ≤ 1) :
    n ∉ boundedLevels g j := by
  rintro ⟨z,_,h⟩
  have nn : 0 ≤ logRadius z := Real.log_nonneg (le_max_left _ _)
  have eq : Real.log (n:ℝ) = 0 := by interval_cases n <;> simp
  rw [eq,mul_zero] at h
  exact h.not_ge nn

/-- One loss for every D and j. We can even keep the original threshold:
    the image n/D lies in [0,N] when 0 ≤ n ≤ N and D ≥ 1. -/
theorem scaledUniform (sv : Saving f) :
    ∃ K u : ℝ, 0 ≤ K ∧ 0 ≤ u ∧ u < 1 ∧ ∀ᶠ N : ℝ in atTop,
      ∀ D : ℕ, Clears f D → ∀ T : Finset ℕ,
      (∀ n ∈ T, n ∈ attained (scaledForm D f) ∧ (n:ℝ) ≤ N) →
      (T.card:ℝ) ≤ K*N^u := by
  obtain ⟨K,δ,hδ,tail⟩ := sv
  refine ⟨|K|,max 0 (1-δ),abs_nonneg _,le_max_left _ _,max_lt one_pos (by linarith),?_⟩
  filter_upwards [tail,eventually_ge_atTop 1] with N h hn
  intro D cl T ht
  have dp := cl.1
  have dn : (D:ℚ) ≠ 0 := by positivity
  have dl : 1 ≤ (D:ℝ) := by exact_mod_cast dp
  let lift := fun n : ℕ => (n:ℚ)/D
  have inj : Function.Injective lift := fun _ _ e =>
    Nat.cast_injective ((div_left_inj' dn).mp e)
  have hits : Levels f N (T.image lift) := by
    intro q hq
    obtain ⟨n,hi,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨z,hz⟩,limit⟩ := ht n hi
    rw [scaleEval] at hz
    refine ⟨⟨z,(eq_div_iff dn).mpr (by rwa [mul_comm])⟩,?_⟩
    unfold lift
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/D)]
    exact (div_le_self (Nat.cast_nonneg n) dl).trans limit
  have count := h _ hits
  rw [Finset.card_image_of_injective _ inj] at count
  exact count.trans (mul_le_mul (le_abs_self K)
    (Real.rpow_le_rpow_of_exponent_le hn (le_max_right _ _)) (by positivity) (abs_nonneg _))

theorem boundedWitness (sv : Saving f) {D : ℕ} (cl : Clears f D) (j : ℕ) :
    Thin (boundedLevels (scaledForm D f) j) := by
  obtain ⟨K,u,hK,hu,hlt,tail⟩ := scaledUniform sv
  refine ⟨K,u,hK,hu,hlt,?_⟩
  filter_upwards [tail] with N h
  intro T ht
  refine h D cl T fun n hi => ?_
  obtain ⟨⟨z,hz,_⟩,le⟩ := ht n hi
  exact ⟨⟨z,hz⟩,le⟩
end Bounded


section Residues
open Cusp56
variable {E : Edge a b}

theorem Rate.large (A : Rate U g a) (T : Tail U) (ha : 0 < a) :
    Tendsto (fun p => |g p|) (U : Filter Point) atTop := by
  obtain ⟨u,hu,lt⟩ := exists_between ha
  exact tendsto_atTop_mono' _ ((A.low T lt).mono fun _ x => x.le) ((tendsto_rpow_atTop hu).comp T)

def meshScale (N : ℝ) := ⌈N^((1:ℝ)/64)⌉₊

theorem meshBounds (C D : ℝ) :
    ∀ᶠ N : ℝ in atTop, let m := (meshScale N:ℝ)
      4*C*D ≤ m ∧ N ≤ m^64 ∧ m^57 ≤ 2^57*N^((57:ℝ)/64) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/64)).eventually (eventually_ge_atTop (4*C*D))]
    with N hn h
  let u := N^((1:ℝ)/64)
  have n : 0 ≤ N := by linarith
  have up : 1 ≤ u := Real.one_le_rpow hn (by norm_num)
  have un : 0 ≤ u := by linarith
  have lo : u ≤ (meshScale N:ℝ) := Nat.le_ceil _
  have hi : (meshScale N:ℝ) ≤ 2*u := by
    unfold meshScale
    change (⌈u⌉₊:ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one un]
  have eq (j : ℕ) : u^j = N^((j:ℝ)/64) := by
    unfold u
    rw [← Real.rpow_mul_natCast n]
    congr 1
    ring
  have e : u^64 = N := by rw [eq]; norm_num
  refine ⟨h.trans lo,e.symm.trans_le (pow_le_pow_left₀ un lo _),?_⟩
  have f : u^57 = N^((57:ℝ)/64) := by simpa using eq 57
  rw [← f,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hi _

theorem meshRate (T : Tail U) :
    Rate U (fun p => (meshScale (scale p):ℝ)) (1/64) := by
  let u := fun p => scale p ^ ((1:ℝ)/64)
  have L := T.pow ((1:ℝ)/64)
  have J := (Rate.const T (show (2:ℝ) ≠ 0 by norm_num)).mul L
  rw [zero_add] at J
  have h : ∀ᶠ p in (U : Filter Point), 0 < u p ∧ u p ≤ meshScale (scale p) ∧
      (meshScale (scale p):ℝ) ≤ 2*u p := by
    filter_upwards [T.one] with p hp
    have h1 : 1 ≤ u p := Real.one_le_rpow hp.le (by norm_num)
    have h2 : 0 < u p := by linarith
    exact ⟨h2,Nat.le_ceil _,by
      change (⌈u p⌉₊:ℝ) ≤ _
      linarith [Nat.ceil_lt_add_one h2.le]⟩
  refine ⟨h.mono fun _ e => (e.1.trans_le e.2.1).ne',
    tendsto_of_tendsto_of_tendsto_of_le_of_le' L.lim J.lim ?_ ?_⟩
  · filter_upwards [T.one,h] with p hp u
    exact div_le_div_of_nonneg_right (Real.log_le_log u.1 u.2.1) (Real.log_pos hp).le
  filter_upwards [T.one,h] with p hp u
  exact div_le_div_of_nonneg_right (Real.log_le_log (u.1.trans_le u.2.1) u.2.2)
    (Real.log_pos hp).le

theorem Rate.compare (T : Tail U) (A : Rate U g a) (B : Rate U h b) (lt : a < b) :
    ∀ᶠ p in (U : Filter Point), |g p| < |h p| := by
  obtain ⟨d,l,r⟩ := exists_between lt
  exact ((A.up T l).and (B.low T r)).mono fun _ e => e.1.trans e.2

/-- The analytic remainder needed at a nonzero double cusp. It has no
    lattice mesh, integer sample, scale m, interval or counting input. -/
structure CuspGerm (E : Edge a b) (σ α : ℝ) where
  C : ℝ
  δ : ℝ
  hc : 1 ≤ C
  hd : 0 < δ
  root : Bool → ℝ → ℂ
  vel : Bool → ℝ → ℝ
  acc : Bool → ℝ → ℝ
  factor : ∀ᶠ Y : ℝ in atTop, ∀ x : ℝ, |ratioAt a b x Y - α| < δ →
    Y^6 * ‖((x/Cusp56.height Y : ℝ):ℂ) - root false Y‖ * ‖((x/Cusp56.height Y : ℝ):ℂ) - root true Y‖ ≤
      C^2 * |poly E.S E.c x (σ*Y)|
  curve : ∀ᶠ Y : ℝ in atTop, ∀ i,
    HasDerivAt (fun t => Cusp56.height t*(root i t).re) (vel i Y) Y ∧
    HasDerivAt (vel i) (acc i Y) Y ∧
    1/(C*Real.sqrt Y) ≤ |acc i Y| ∧ |acc i Y| ≤ C/Real.sqrt Y

set_option maxRecDepth 6000 in
theorem cuspFan (F : Focus f G a b U) (ev : E.Evaluates f G) (B : Rate U (yAt G) b)
    (be : b = 1) (R : Root U (xAt G) (yAt G) E) (J : CuspGerm E R.σ R.α) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  let S : Region := fun N z =>
    let m := (meshScale N:ℝ)
    let v := |(G.p z).2|
    (G.p z).2 = R.σ*v ∧ 0 < v ∧ m^62 ≤ v ∧ m^190 ≤ v^3 ∧ v ≤ m^65 ∧
      |ratioAt a b (G.p z).1 v - R.α| < J.δ
  have hd : 1 ≤ (G.D:ℝ) := by exact_mod_cast G.hd
  have hc := J.hc
  have cp : 0 < J.C := by linarith
  refine ⟨S,Fan.cusp ⟨G.D,J.C,0,0,(fun p x => poly E.S E.c x (R.σ*p)),J.root,hd,hc,?_⟩,?_⟩
  · have top : Tendsto (fun N : ℝ => (meshScale N:ℝ)^62) atTop atTop := by
      have small := (tendsto_rpow_atTop (show 0 < (1:ℝ)/64 by norm_num))
      have large : Tendsto (fun N => (meshScale N:ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun N => Nat.le_ceil _) small
      exact (tendsto_pow_atTop (by decide : (62:ℕ) ≠ 0)).comp large
    obtain ⟨Z,hz⟩ := eventually_atTop.mp (J.curve.and J.factor)
    filter_upwards [meshBounds J.C G.D,top.eventually (eventually_ge_atTop Z)]
      with N hn hZ
    let m := (meshScale N:ℝ)
    have ml : 1 ≤ m := by
      have h₀ : 4*J.C*G.D ≤ m := hn.1
      nlinarith [one_le_mul_of_one_le_of_one_le hc hd]
    have mp : 0 < m := by linarith
    refine ⟨meshScale N,m^62,m^65,hn.1,hn.2.1,hn.2.2,?_,?_⟩
    · intro i
      refine ⟨J.vel i,J.acc i,?_⟩
      intro t ht
      obtain ⟨h1,h2,h3,h4⟩ := (hz t (hZ.trans ht.1)).1 i
      have tp : 0 < t := lt_of_lt_of_le (by positivity : 0 < m^62) ht.1
      have sl : m^31 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by
        rw [← pow_mul]; exact ht.1)
      have su : Real.sqrt t ≤ m^33 := Real.sqrt_le_iff.mpr
        ⟨by positivity,ht.2.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ ml (by decide))⟩
      exact ⟨h1,h2,le_trans (by gcongr) h3,h4.trans (by gcongr)⟩
    intro z hs _
    obtain ⟨side,pos,l,pow,u,near⟩ := hs
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩ := G.mesh _ (Set.mem_range_self z)
    have val : poly E.S E.c (G.p z).1 (R.σ*|(G.p z).2|) = level f z := by
      rw [← side,ev]
    exact ⟨|(G.p z).2|,(G.p z).1,⟨l,u⟩,pos,pow,u,
      ⟨|j|,by rw [sub_zero,Int.cast_abs,← hj,abs_mul,abs_of_nonneg (Nat.cast_nonneg G.D : (0:ℝ) ≤ G.D)]⟩,
      ⟨i,by rwa [sub_zero]⟩,val,by rw [← val]; exact (hz _ (hZ.trans l)).2 _ near⟩
  have M := meshRate F.top
  have t := (tendsto_order.mp (R.lim.sub (tendsto_const_nhds (x := R.α))).abs).2 J.δ
    (by simpa using J.hd)
  filter_upwards [R.side,B.nz,
    Rate.compare F.top (M.pow 62) B (by rw [be]; norm_num),
    Rate.compare F.top (M.pow 190) (B.pow 3) (by rw [be]; norm_num),
    Rate.compare F.top B (M.pow 65) (by rw [be]; norm_num),t] with p side nz l r u close
  simp only [abs_pow,Nat.abs_cast] at l r u
  exact ⟨side,abs_pos.mpr nz,l.le,r.le,u.le,by
    simpa only [ratioAt,unitScale,abs_abs,yAt,xAt] using close⟩

end Residues


section Lines
variable {j : ℕ} {E : Edge a b}

def first (B : PairData) (G : Lattice) (p : Point) := B.u G p.2
def second (B : PairData) (G : Lattice) (p : Point) := B.v G p.2
def offset (B : PairData) (r : ℝ) : PairData := {B with r := r}

/-- The two large resolved functions are v and u*v. This geometric input
    has no lattice scale, strip exponent, coefficient ratio or level sample.
    Absolute errors relative to the centres allow either sign. -/
def ProductPatches (f : BinaryPolynomial) (G : Lattice) : Prop :=
  ∀ (B : PairData) (S : Finset Idx) (c : Idx → ℝ), B.t = 0 → IsAlgebraic ℚ B.r →
    (∀ z, poly S c (B.u G z) (B.v G z) = level f z) →
    ∃ (s : Surface f) (F : LogFrame s) (κ Z : ℝ), 0 < κ ∧
      ∀ N : ℝ, Z ≤ N → ∀ z, |level f z| ≤ N/2 → Z ≤ |B.v G z| → Z ≤ |B.u G z*B.v G z| →
        Nonempty (Patch (weight F z) κ {p | |p.2-B.v G z| ≤ |B.v G z|/2 ∧
          |p.1*p.2-B.u G z*B.v G z| ≤ |B.u G z*B.v G z|/2 ∧ |poly S c p.1 p.2| ≤ N})

theorem halfError {v V : ℝ} (h : |v-V| ≤ |V|/2) : |V| ≤ 2*|v| ∧ |v| ≤ 2*|V| := by
  have lo := abs_sub_abs_le_abs_sub V v
  rw [abs_sub_comm V v] at lo
  have hi := abs_sub_abs_le_abs_sub v V
  constructor <;> linarith [abs_nonneg V]

theorem productBand (data : ProductPatches f G) (B : Translated f G)
    (zero : B.t = 0) (alg : IsAlgebraic ℚ B.r) :
    ∃ (s : Surface f) (F : LogFrame s) (c : ℝ), 0 < c ∧ modelBand B F c := by
  obtain ⟨s,F,c,Z,hc,h⟩ := data B.toPairData B.S B.a zero alg B.identity
  refine ⟨s,F,c,hc,?_⟩
  filter_upwards [eventually_ge_atTop Z,
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/8)).eventually
      (eventually_ge_atTop (max 1 Z))] with N hn hm
  intro z strip low high
  obtain ⟨_,_,small⟩ := strip
  have u : |B.u G z| ≤ 1 := by nlinarith [B.hk,abs_nonneg (B.u G z)]
  have large : Z ≤ |B.u G z * B.v G z| := by
    have m1 := (max_le_iff.mp hm).1
    have m2 := (max_le_iff.mp hm).2
    linarith [le_self_pow₀ m1 (by decide : (7:ℕ) ≠ 0)]
  have vl : Z ≤ |B.v G z| := by
    rw [abs_mul] at large
    exact large.trans (mul_le_of_le_one_left (abs_nonneg _) u)
  obtain ⟨q⟩ := h N hn z low vl large
  refine ⟨{q with inside := ?_}⟩
  intro p hp
  obtain ⟨x,y,w⟩ := q.inside hp
  exact ⟨(halfError x).1,(halfError x).2,(halfError y).1,(halfError y).2,w⟩

structure ChartData (f : BinaryPolynomial) (G : Lattice) : Prop where
  plane : ∀ {a b U} (E : Edge a b), E.Evaluates f G → Focus f G a b U →
    0 < b → b ≤ a → E.Frames f (xAt G) (yAt G) U
  conjugate : ∀ {a b d U} (B : PairData) (E : Edge d b),
    (∀ z, poly E.S E.c (B.u G z) (B.v G z) = level f z) →
    Focus f G a b U → 1 ≤ b → Rate U (second B G) b →
    (0 < d ∧ Rate U (first B G) d ∨ Tendsto (first B G) (U : Filter Point) (𝓝 1)) →
    E.Frames f (first B G) (second B G) U
  product : ProductPatches f G

/-- Polynomial identities in the two conjugate coordinates. The last
    implication concerns only a quartic with a repeated leading row. -/
structure LineForm (f : BinaryPolynomial) (G : Lattice) (j : ℕ) (B : PairData) where
  S : Finset Idx
  c : Idx → ℝ
  nz : ∀ i ∈ S, c i ≠ 0
  top : (j,j) ∈ S
  deg : ∀ i ∈ S, i.1+i.2 ≤ 2*j
  symmDeg : S.sup Prod.fst = S.sup Prod.snd
  ev : ∀ z, poly S c (B.u G z) (B.v G z) = level f z

structure LineLift (f : BinaryPolynomial) (G : Lattice) (j : ℕ) (c : ℝ) where
  B : PairData
  slope : B.c = c
  origin : B.r = 0
  other : B.t = 0
  rows : ∀ r, LineForm f G j (offset B r)
  unchanged : ∀ r s, (rows r).S.sup Prod.snd = (rows s).S.sup Prod.snd
  defined : ∀ r, let L := rows r
    L.S.sup Prod.snd = j →
    (∑ i ∈ L.S.filter (fun i => i.2 = j), L.c i) = 0 → IsAlgebraic ℚ (r+1)
  quartic : j = 2 → ∀ r, let L := rows r
    L.S.sup Prod.snd = 2 →
    (∀ k < 2, (∑ i ∈ L.S.filter (fun i => i.2 = 2), L.c i * (i.1:ℝ)^k) = 0) →
      Nonempty (Quartic f G)

theorem lineRates (F : Focus f G a b U) (B : Rate U (yAt G) b)
    (hb : 1 ≤ b) (same : a = b) (R : Root U (xAt G) (yAt G) E)
    (L : LineLift f G j (R.α * R.σ)) :
    Below U (first L.B G) b ∧ Rate U (second L.B G) b := by
  have bp : 0 < b := by linarith
  have H := R.close.times (scaleRate B bp a) F.top
  rw [zero_add] at H
  have s : R.σ * R.σ = 1 := by rcases R.sign with e|e <;> rw [e] <;> norm_num
  have K : Below U (first L.B G) a := by
    apply H.congr
    filter_upwards [B.nz,R.side] with p hn hs
    have t : 0 < unitScale b (yAt G p) := Real.rpow_pos_of_pos (abs_pos.mpr hn) _
    have e : unitScale b (yAt G p)^a = |yAt G p| := by rw [same,scaleId bp]
    have signed : R.σ*yAt G p = |yAt G p| := by
      calc
        _ = R.σ*(R.σ*|yAt G p|) := congrArg (R.σ * ·) hs
        _ = _ := by rw [← mul_assoc,s,one_mul]
    change (xAt G p / unitScale b (yAt G p)^a - R.α) * unitScale b (yAt G p)^a =
      xAt G p - L.B.c*yAt G p - L.B.r
    rw [sub_mul,div_mul_cancel₀ _ (Real.rpow_pos_of_pos t _).ne',e,L.slope,L.origin,
      sub_zero,mul_assoc,signed]
  have K' : Below U (first L.B G) b := same ▸ K
  have H' := K'.times (B.realPow (-1)) F.top
  rw [show b + -1*b = 0 by ring] at H'
  have J := H'.vanish F.top
  let v := fun p => second L.B G p / |yAt G p|
  have n := mul_ne_zero (sub_ne_zero.mpr L.B.ne)
    (show R.σ ≠ 0 by rcases R.sign with e|e <;> rw [e] <;> norm_num)
  have lim : Tendsto v (U : Filter Point) (𝓝 ((L.B.c-L.B.c')*R.σ)) := by
    have lim := J.add_const ((L.B.c-L.B.c')*R.σ)
    rw [zero_add] at lim
    apply lim.congr'
    filter_upwards [B.nz,R.side] with p hn hs
    change (xAt G p-L.B.c*yAt G p-L.B.r)*|yAt G p|^(-(1:ℝ)) + _ =
      (xAt G p-L.B.c'*yAt G p-L.B.t) / |yAt G p|
    rw [L.origin,L.other,Real.rpow_neg (abs_nonneg _),Real.rpow_one]
    have nz := (abs_pos.mpr hn).ne'
    field_simp
    linear_combination (L.B.c'-L.B.c)*hs
  have P := (rateAtUnit F.top n lim).mul (B.realPow 1)
  rw [zero_add,one_mul] at P
  have eq : ∀ᶠ p in (U : Filter Point), v p * |yAt G p|^(1:ℝ) = second L.B G p := by
    filter_upwards [B.nz] with p hp
    unfold v; rw [Real.rpow_one,div_mul_cancel₀ _ (abs_pos.mpr hp).ne']
  refine ⟨K',⟨(P.nz.and eq).mono fun _ e => e.2 ▸ e.1,P.lim.congr' ?_⟩⟩
  exact eq.mono fun _ h => by simp only [h]

theorem growingRate (T : Tail U) (small : Below U g b)
    (large : Tendsto (fun p => |g p|) (U : Filter Point) atTop) :
    ∃ d, 0 ≤ d ∧ d < b ∧ Rate U g d := by
  obtain ⟨c,hc,k⟩ := small
  let v := fun p => Real.log (g p) / Real.log (scale p)
  have pos := large.eventually (eventually_gt_atTop 1)
  have bounded : ∀ᶠ p in (U : Filter Point), v p ∈ Set.Icc 0 c := by
    filter_upwards [T.one,pos,k] with p h hx hu
    have xp : 0 < scale p := by linarith
    unfold v
    rw [← Real.log_abs]
    refine ⟨div_nonneg (Real.log_nonneg hx.le) (Real.log_pos h).le,
      (div_le_iff₀ (Real.log_pos h)).mpr ?_⟩
    rw [← Real.log_rpow xp]
    exact Real.log_le_log (by linarith) hu
  have u : (↑(Ultrafilter.map v U) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 c) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact bounded
  obtain ⟨d,hd,lim⟩ := isCompact_Icc.ultrafilter_le_nhds _ u
  rw [Ultrafilter.coe_map] at lim
  exact ⟨d,hd.1,hd.2.trans_lt hc,
    pos.mono fun _ h => abs_pos.mp (zero_lt_one.trans h),lim⟩

variable {P : PairData}
theorem LineForm.maxEdge (L : LineForm f G j P) (d b : ℝ) :
    ∃ E : Edge d b, E.S = L.S ∧ E.c = L.c := by
  obtain ⟨p,hp,m⟩ := L.S.exists_max_image (wt d b) ⟨_,L.top⟩
  exact ⟨⟨L.S,L.c,L.nz,p,hp,m⟩,rfl,rfl⟩

theorem lineRoot {d : ℝ} {W : Edge d b} (F : Focus f G a b U) (hb : 1 ≤ b)
    (A : Rate U (first P G) d) (B : Rate U (second P G) b) (hw : 1 < W.w)
    (ev : ∀ z, poly W.S W.c (P.u G z) (P.v G z) = level f z) :
    Nonempty (Root U (first P G) (second P G) W) := by
  apply W.extract F.top A B (by linarith) hw
  filter_upwards [F.size,Tail.pos F.top] with p h hp
  rw [first,second,ev]
  exact h.trans (by linarith)

theorem positiveLine (F : Focus f G a b U) (frames : ChartData f G)
    (hb : 1 ≤ b) (hj : 2 ≤ j) (L : LineForm f G j P)
    (A : Below U (first P G) b) (B : Rate U (second P G) b)
    (unb : Tendsto (fun p => |first P G p|) (U : Filter Point) atTop) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  obtain ⟨d,hd,lt,V⟩ := growingRate F.top A unb
  obtain ⟨W,s,c⟩ := L.maxEdge d b
  have ev : ∀ z, poly W.S W.c (P.u G z) (P.v G z) = level f z := by rw [s,c]; exact L.ev
  have low : (j:ℝ)*(d+b) ≤ W.w := by
    rw [mul_add]
    exact W.mx (j,j) (by rw [s]; exact L.top)
  have jp : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hw : 1 < W.w := by nlinarith
  obtain ⟨R⟩ := lineRoot F hb V B hw ev
  have dp : 0 < d := by
    by_contra! bad
    have eq : d = 0 := le_antisymm bad hd
    have lim : Tendsto (first P G) (U : Filter Point) (𝓝 R.α) := by
      apply R.lim.congr'
      exact Eventually.of_forall fun _ => by simp [ratioAt,eq]
    exact not_tendsto_atTop_of_tendsto_nhds lim.abs unb
  obtain ⟨k,hk,card,ne,_⟩ := R.order (by linarith)
  have box (i) (hi : i ∈ W.face) : i.1 ≤ j := by
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hi
    have deg := L.deg i (by rwa [← s])
    have le : (i.1:ℝ)+i.2 ≤ 2*j := by exact_mod_cast deg
    unfold wt at eq
    by_contra! fail
    have gt : (j:ℝ) < i.1 := by exact_mod_cast fail
    nlinarith [mul_pos (sub_pos.mpr gt) (sub_pos.mpr lt),
      mul_le_mul_of_nonneg_right le (by linarith : 0 ≤ b)]
  have space : Spaced W.face := by
    intro i hi q hq le succ
    rcases le.eq_or_lt with e|e
    · exact W.column (by linarith) i hi q hq e
    have eq := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hq).2.symm
    rw [wt,wt,show q.1 = i.1+1 by omega,Nat.cast_add,Nat.cast_one] at eq
    exfalso
    rcases le_or_gt i.2 q.2 with l|l
    · have v : (i.2:ℝ) ≤ q.2 := by exact_mod_cast l
      nlinarith
    have v : (q.2:ℝ)+1 ≤ i.2 := by exact_mod_cast l
    nlinarith
  have h₁ := packing space box W.pmem
  have h₂ := Finset.card_erase_add_one W.pmem
  have dk : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
  apply W.areaFan F.top V B (by linarith) hw R hk ne _
    (frames.conjugate P W ev F hb B (Or.inl ⟨dp,V⟩))
  nlinarith [mul_le_mul_of_nonneg_right dk (by linarith : 0 ≤ d+b)]
end Lines


section BoundedLines
variable {j : ℕ} {c : ℝ} {P : PairData}

theorem LineForm.ratio (L : LineForm f G j P) : ∃ K, 1 ≤ K ∧ Ratio L.S L.c j K := by
  have E : ∀ᶠ K : ℝ in atTop, ∀ i ∈ L.S, ∀ q ∈ L.S,
      budget j L.S.card * |L.c i| ≤ K * |L.c q| := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun q hq => ?_
    have nz := abs_pos.mpr (L.nz _ hq)
    filter_upwards [eventually_ge_atTop (budget j L.S.card * |L.c i| / |L.c q|)] with K hK
    exact (div_le_iff₀ nz).mp hK
  exact ((eventually_ge_atTop 1).and E).exists

theorem normFan (T : Tail U) (P : PairData) (G : Lattice) (a b : ℝ)
    (A : Below U (first P G) 0) (B : Rate U (second P G) 1) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  obtain ⟨d,hd,good⟩ := A.times B T
  have u : max 0 d < 1 := max_lt one_pos (by linarith)
  let S : Region := fun N z =>
    1 ≤ |P.v G z| ∧ |P.v G z| ≤ N^((2:ℝ)) ∧ |P.u G z * P.v G z| ≤ N^(max 0 d)
  refine ⟨S,Fan.norm P (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _) u
    (Eventually.of_forall fun _ _ h => h),?_⟩
  filter_upwards [T.one,good,B.up T (by norm_num : (1:ℝ) < 2),
    (B.large T one_pos).eventually (eventually_ge_atTop 1)] with p hp h k l
  exact ⟨l,k.le,h.trans (Real.rpow_le_rpow_of_exponent_le hp.le (le_max_right _ _))⟩

theorem negFan (T : Tail U) (F : ChartData f G) (a : ℝ) (L : LineForm f G j P)
    (zero : P.t = 0) (alg : IsAlgebraic ℚ P.r)
    (deg : 3 ≤ j) (box : L.S.sup Prod.fst ≤ j)
    (A : Below U (first P G) 0) (B : Rate U (second P G) b) (hb : 1 ≤ b) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  obtain ⟨K,hk,ratio⟩ := L.ratio
  let Y : Translated f G := ⟨P,L.S,L.c,j,K,b+1,by linarith,L.top,deg,
    Finset.sup_le_iff.mp box,L.nz,ratio,hk,L.ev⟩
  obtain ⟨s,frame,c,hc,chart⟩ := productBand F.product Y zero alg
  have van := ((A.vanish T).abs.const_mul (4*K))
  rw [abs_zero,mul_zero] at van
  refine ⟨strip Y,Fan.negative Y frame hc chart,?_⟩
  filter_upwards [(B.large T (by linarith)).eventually (eventually_ge_atTop 1),
    B.up T (show b < b+1 by linarith),van.eventually_lt_const one_pos] with p h k l
  exact ⟨h,k.le,l⟩

theorem topRow {W : Edge 0 b} (hb : 0 < b) :
    W.w = (W.S.sup Prod.snd:ℕ)*b ∧
    W.face = W.S.filter (fun i => i.2 = W.S.sup Prod.snd) := by
  have hi : W.S.sup Prod.snd = W.p.2 := by
    apply le_antisymm _ (Finset.le_sup W.mem)
    apply Finset.sup_le
    intro q hq
    have e := W.mx q hq
    simp only [wt,mul_zero,zero_add] at e
    exact_mod_cast (mul_le_mul_iff_of_pos_right hb).mp e
  have eq : W.w = (W.S.sup Prod.snd:ℕ)*b := by simp [Edge.w,wt,hi]
  refine ⟨eq,?_⟩
  unfold Edge.face
  apply Finset.filter_congr
  intro q _
  rw [wt,eq,mul_zero,zero_add,mul_left_inj' hb.ne',Nat.cast_inj]

theorem boundedLine (F : Focus f G a b U) (frames : ChartData f G) (hb : 1 ≤ b)
    (hj : 2 ≤ j) (L : LineLift f G j c) (B : Rate U (second L.B G) b)
    {r : ℝ} (lim : Tendsto (first L.B G) (U : Filter Point) (𝓝 r)) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  let P := offset L.B (r-1)
  let M := L.rows (r-1)
  have lim' : Tendsto (first P G) (U : Filter Point) (𝓝 1) := by
    have v := lim.sub_const (r-1)
    rw [sub_sub_cancel] at v
    apply v.congr'
    exact Eventually.of_forall fun p => by simp [first,PairData.u,P,offset,L.origin]
  have A := rateAtUnit F.top one_ne_zero lim'
  obtain ⟨W,s,e⟩ := M.maxEdge 0 b
  have ev : ∀ z, poly W.S W.c (P.u G z) (P.v G z) = level f z := by rw [s,e]; exact M.ev
  have bp : 0 < b := by linarith
  let t := M.S.sup Prod.snd
  have jt : j ≤ t := Finset.le_sup (f := Prod.snd) M.top
  obtain ⟨weight,face⟩ := topRow (W := W) bp
  rw [s] at weight face
  change W.w = (t:ℝ)*b at weight
  have tr : (2:ℝ) ≤ t := by exact_mod_cast hj.trans jt
  have hw : 1 < W.w := by nlinarith
  obtain ⟨R⟩ := lineRoot (P := P) F hb A B hw ev
  have alpha : R.α = 1 := tendsto_nhds_unique
    (show Tendsto (first P G) (U : Filter Point) (𝓝 R.α) by simpa [ratioAt] using R.lim) lim'
  have small : Below U (first (offset L.B r) G) 0 := by
    apply R.close.congr
    exact Eventually.of_forall fun p => by
      simp only [ratioAt,Real.rpow_zero,div_one,alpha,first,PairData.u,P,offset]
      ring
  obtain ⟨k,hk,card,ne,van⟩ := R.order bp
  have count : W.face.card ≤ (Finset.range (2*j-t+1)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro i hi
      rw [face] at hi
      obtain ⟨mem,row⟩ := Finset.mem_filter.mp hi
      have dg := M.deg _ mem
      change i.2 = t at row
      exact Finset.mem_range.mpr (show i.1 < 2*j-t+1 by omega)
    exact fun i hi q hq eq => W.column bp _ hi _ hq eq
  rw [Finset.card_range] at count
  by_cases win : 1+k*((0:ℝ)+b) < W.w
  · exact W.areaFan F.top A (show Rate U (second P G) b from B) bp hw R hk ne win
      (frames.conjugate P W ev F hb B (Or.inr lim'))
  have le : k ≤ t := by omega
  rcases le.eq_or_lt with eq|lt
  · have all : t = j := by omega
    by_cases q : j = 2
    · have tt : t = 2 := all.trans q
      have vv : ∀ l < 2, (∑ i ∈ M.S.filter (fun i => i.2 = 2), M.c i * (i.1:ℝ)^l) = 0 := by
        intro l hl
        have z := van l (by omega)
        have sq : R.σ^2 = 1 := by rcases R.sign with u|u <;> rw [u] <;> norm_num
        rw [Edge.jet,face,e] at z
        change (∑ i ∈ M.S.filter (fun i => i.2 = t), term M.c R.α R.σ i * (i.1:ℝ)^l) = 0 at z
        rw [tt] at z
        refine Eq.trans (Finset.sum_congr rfl ?_) z
        intro i hi
        rw [term,alpha,one_pow,mul_one,(Finset.mem_filter.mp hi).2,sq,mul_one]
      obtain ⟨quart⟩ := L.quartic q (r-1) tt vv
      exact ⟨fun _ _ => True,Fan.quadratic quart,Eventually.of_forall fun _ => trivial⟩
    have box : (L.rows r).S.sup Prod.fst ≤ j := by
      rw [(L.rows r).symmDeg,L.unchanged r (r-1)]
      exact all.le
    have alg : IsAlgebraic ℚ r := by
      have z := van 0 hk
      rw [Edge.jet,face,e] at z
      change (∑ i ∈ M.S.filter (fun i => i.2 = t), term M.c R.α R.σ i * (i.1:ℝ)^0) = 0 at z
      rw [all] at z
      have v : (∑ i ∈ M.S.filter (fun i => i.2 = j), M.c i) = 0 := by
        have hn : R.σ ≠ 0 := by rcases R.sign with u|u <;> rw [u] <;> norm_num
        apply mul_right_cancel₀ (pow_ne_zero j hn)
        rw [zero_mul,Finset.sum_mul]
        refine Eq.trans (Finset.sum_congr rfl ?_) z
        intro i hi
        rw [term,alpha,one_pow,mul_one,(Finset.mem_filter.mp hi).2,pow_zero,mul_one]
      simpa using L.defined (r-1) all v
    exact negFan F.top frames a (L.rows r) L.other alg (by omega) box small B hb
  have step : (k:ℝ)+1 ≤ t := by exact_mod_cast lt
  have be : b = 1 := by
    push Not at win
    nlinarith [mul_le_mul_of_nonneg_right step bp.le]
  exact normFan F.top (offset L.B r) G a b small (by
    have J : Rate U (second (offset L.B r) G) b := B
    rwa [be] at J)

theorem conjugateFan (F : Focus f G a b U) (frames : ChartData f G) (hb : 1 ≤ b)
    (hj : 2 ≤ j) (L : LineLift f G j c) (A : Below U (first L.B G) b)
    (B : Rate U (second L.B G) b) : ∃ S, Fan f G a b S ∧ Here U S := by
  rcases finiteLimit (first L.B G) U with big|⟨r,lim⟩
  · have eq : offset L.B 0 = L.B := by
      conv_lhs => rw [← L.origin]
      rfl
    have M : LineForm f G j L.B := eq ▸ L.rows 0
    exact positiveLine F frames hb hj M A B big
  exact boundedLine F frames hb hj L B lim
end BoundedLines


section Exact
open Polynomial

def Pure (E : Edge a b) (σ α : ℝ) (j : ℕ) : Prop :=
  (minpoly ℚ α).natDegree = 2 ∧ Irreducible (minpoly ℚ α) ∧
  ∃ c : ℚ, c ≠ 0 ∧ E.P σ =
    ((minpoly ℚ α)^j * C c).map (algebraMap ℚ ℝ)

theorem pureEdge {E : Edge a b} {σ α : ℝ} {j : ℕ}
    (rat : E.RationalCoeffs) (same : a = b) (hb : 1 ≤ b)
    (wt' : E.w = 2*j*b) (hj : 2 ≤ j) (sg : σ = 1 ∨ σ = -1)
    (irr : ∀ r : ℚ, α ≠ (r:ℝ)) (van : ∀ i < j, E.jet α σ i = 0)
    (_ne : E.jet α σ j ≠ 0) : Pure E σ α j := by
  obtain ⟨Q,step,evals,deg⟩ := E.ratJets rat σ sg
  have ev : (Q 0).map (algebraMap ℚ ℝ) = E.P σ := by
    apply Polynomial.funext
    intro z
    rw [eval_map,← aeval_def,evals,E.evaluate]
    simp [Edge.jet,poly]
  have nz : Q 0 ≠ 0 := by
    intro z
    have z' := E.nonzero (show 0 < b by linarith)
      (show σ ≠ 0 by rcases sg with rfl|rfl <;> norm_num)
    exact z' (by rw [← ev,z,Polynomial.map_zero])
  have v : ∀ i < j, aeval α (Q i) = 0 := fun i hi => (evals _ i).trans (van i hi)
  have alg : IsIntegral ℚ α := IsAlgebraic.isIntegral
    (show IsAlgebraic ℚ α from ⟨Q 0,nz,v 0 (by omega)⟩)
  have lower : 2 ≤ (minpoly ℚ α).natDegree := by
    have h := minpoly.natDegree_pos alg
    by_contra bad
    obtain ⟨r,hr⟩ := minpoly.natDegree_eq_one_iff.mp
      (show (minpoly ℚ α).natDegree = 1 by omega)
    exact irr r hr.symm
  have span := (E.span (by linarith) (by linarith)).1
  have e : (E.face.sup Prod.fst:ℕ)*b = (E.face.sup Prod.fst:ℕ)*a :=
    congrArg (fun x : ℝ => (E.face.sup Prod.fst:ℕ)*x) same.symm
  have up : E.face.sup Prod.fst ≤ 2*j := by
    have h := (mul_le_mul_iff_of_pos_right (by linarith : 0 < b)).mp
      (e.trans_le (span.trans_eq wt'))
    exact_mod_cast h
  obtain ⟨q,hq⟩ := minimumPower α (by simpa using irr 0) Q step j v
  have qn : q ≠ 0 := fun h => nz (by rw [hq,h,mul_zero])
  have bd := deg.trans up
  rw [hq,natDegree_mul (pow_ne_zero _ (minpoly.ne_zero alg)) qn,natDegree_pow] at bd
  have h : (minpoly ℚ α).natDegree = 2 := by
    by_contra no
    have := Nat.mul_le_mul_left j (show 3 ≤ (minpoly ℚ α).natDegree by omega)
    omega
  rw [h] at bd
  have cq := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  refine ⟨h,minpoly.irreducible alg,q.coeff 0,?_,?_⟩
  · intro z
    exact qn (cq.trans (by rw [z,map_zero]))
  rw [← ev,hq,← cq]
end Exact

section Assembly
open OAI.NumberTheory.Vojta

/-- Only two individual analytic or algebraic implications remain.
    Neither ranges over samples, losses, regions, filters or fan trees. -/
def DoubleCusp : Prop := ∀ {a b : ℝ} (E : Edge a b) (σ α : ℝ),
  a = 3/2 → b = 1 → E.w = 6 → (σ = 1 ∨ σ = -1) → α ≠ 0 →
  (E.P σ).eval α = 0 → E.jet α σ 1 = 0 → E.jet α σ 2 ≠ 0 →
  Nonempty (CuspGerm E σ α)

def QuadraticChange : Prop := ∀ {f : BinaryPolynomial} {G : Lattice} {a b : ℝ}
    (E : Edge a b) (σ α : ℝ) (j : ℕ),
  reach G → E.Evaluates f G → E.RationalCoeffs → a = b → 1 ≤ b → E.w = 2*j*b →
  2 ≤ j → (σ = 1 ∨ σ = -1) → (∀ r : ℚ, α ≠ (r:ℝ)) →
  (∀ i < j, E.jet α σ i = 0) → E.jet α σ j ≠ 0 →
  Pure E σ α j → Nonempty (LineLift f G j (α*σ))

theorem atEdge (F : Focus f G a b U) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (hb : 0 < b) (ord : b ≤ a) (E : Edge a b)
    (ev : E.Evaluates f G) (rat : E.RationalCoeffs) (hw : 1 < E.w)
    (hard : 1 ≤ b → reach G ∧ ChartData f G ∧ DoubleCusp ∧ QuadraticChange) :
    ∃ S, Fan f G a b S ∧ Here U S := by
  have ha := hb.trans_le ord
  obtain ⟨A,B⟩ := F.rates ha hb
  obtain ⟨R⟩ := E.extract F.top A B hb hw (by
    filter_upwards [F.size,Tail.pos F.top] with p h hp
    rw [xAt,yAt,ev]
    exact h.trans (by linarith))
  obtain ⟨k,hk,card,ne,van⟩ := R.order hb
  by_cases cont : ∃ (n : ℕ) (c : ℚ), a = n*b ∧ R.α = c*R.σ^n
  · obtain ⟨n,c,ratio,eq⟩ := cont
    exact R.shearFan F ha hb ratio eq
  by_cases grid : b < 1 ∧ 1+k*(a+b-1) < E.w
  · exact E.gridFan F ev ha hb grid.1 hw R hk ne grid.2
  have ng : b < 1 → E.w ≤ 1+k*(a+b-1) :=
    fun h => le_of_not_gt fun contra => grid ⟨h,contra⟩
  by_cases area : 1+k*(a+b) < E.w
  · have hi : 1 ≤ b := by
      by_contra! bad
      linarith [ng bad,show (0:ℝ)<k by exact_mod_cast hk]
    exact E.areaFan F.top A B hb hw R hk ne area ((hard hi).2.1.plane E ev F hb ord)
  rcases E.boundary hf ev rat hb ord R hk card ne van cont ng (le_of_not_gt area) with
    ⟨ax,by',kk,wt⟩|⟨same,hi,wt,irr,two⟩
  · subst k
    obtain ⟨J⟩ := (hard by'.ge).2.2.1 E R.σ R.α ax by' wt R.sign R.nz R.root
      (van 1 (by decide)) ne
    exact cuspFan F ev B by' R J
  obtain ⟨hg,charts,_,pair⟩ := hard hi
  obtain ⟨L⟩ := pair E R.σ R.α k hg ev rat same hi wt two R.sign irr van ne
    (pureEdge rat same hi wt two R.sign irr van ne)
  obtain ⟨u,v⟩ := lineRates F B hi same R L
  exact conjugateFan F charts hi two L u v

/-- This range uses neither geometry nor exceptional analytic inputs. -/
theorem belowOne (hg : reach G) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (value (liftRat f))) (np : ¬ParityLevels f)
    (hb : 0 ≤ b) (ord : b ≤ a) (small : b < 1) :
    ∃ e, 0 < e ∧ Fan f G a b (near G a b e) := by
  rcases lt_or_ge b (1/2) with low|big
  · exact shortRows hg hf hb low a
  obtain ⟨E,ev,rat,hw⟩ := highEdge hg hf ns np big ord
  exact compactFan fun _ F => atEdge F hf (by linarith) ord E ev rat hw
    (fun h => (small.not_ge h).elim)

theorem localFaces (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (value (liftRat f))) (np : ¬ParityLevels f)
    (charts : ∀ G, reach G → ChartData f G)
    (cusp : DoubleCusp) (lines : QuadraticChange) : LocalFaces f := by
  intro G hg a b hb ord _
  rcases lt_or_ge b 1 with low|big
  · exact belowOne hg hf ns np hb ord low
  obtain ⟨E,ev,rat,hw⟩ := highEdge hg hf ns np (by linarith : 1/2 ≤ b) ord
  exact compactFan fun _ F => atEdge F hf (by linarith) ord E ev rat hw
    (fun _ => ⟨hg,charts G hg,cusp,lines⟩)

def Geometry : Prop :=
  Capture → ∀ f : BinaryPolynomial, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (value (liftRat f)) →
    (∀ g h : BinaryPolynomial, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬Split55.BoxesOnly f → ¬Split55.Mixed f →
      ∃ B : Area58.Base f, (∀ h : Big B.π (logCanonicalBundle B.π B.Δ),
        Coordinates (f := f) ⟨B,h⟩ ∧ (∀ G, reach G → ChartData f G)) ∧
        (¬Big B.π (logCanonicalBundle B.π B.Δ) → Saving f)

theorem residual (geo : Geometry) (cusp : DoubleCusp) (lines : QuadraticChange) :
    Residual := by
  intro cap f hf ns ng np nb nm
  obtain ⟨B,yes,no⟩ := geo cap f hf ns ng np nb nm
  exact ⟨B,fun h => ⟨(yes h).1,localFaces hf ns np (yes h).2 cusp lines⟩,no⟩

theorem counts (geo : Geometry) (cusp : DoubleCusp) (lines : QuadraticChange) :
    RemainingCounts :=
  Split55.reducedCounts (Area58.openCounts (residual geo cusp lines))

theorem boundedFromCounts (res : RemainingCounts) (cap : Capture)
    (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (value (liftRat f)))
    (ng : ∀ g h : BinaryPolynomial, f ≠ g^2+h^4) (np : ¬ParityLevels f)
    {D : ℕ} (cl : Split55.Clears f D) (j : ℕ) :
    Split55.Thin (R27Classification58.boundedLevels (Split55.scaledForm D f) j) :=
  boundedWitness (res cap f hf ns ng np) cl j

/-- The sole application to the archived conjunction. -/
theorem application (tv : TVSpec) (build : Seat58.Construction) (geo : Geometry)
    (cusp : DoubleCusp) (lines : QuadraticChange) : PolynomialValues.Statement :=
  Seat58.assembled tv build (Split55.reducedCounts
    (Area58.openCounts (residual geo cusp lines)))

end Assembly

end Faces59
