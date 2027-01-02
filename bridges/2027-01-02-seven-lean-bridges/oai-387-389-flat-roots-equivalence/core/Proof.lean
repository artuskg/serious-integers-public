import Frozen

-- A full box already has a sparse presentation, with all rows retained.
private def rows {X I : Type} [Finite I]
    (A : OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Format X I) :
    OAI.NumberTheory.Langlands.Tensor.Format X I where
  eqAt := A.agrees
  equiv := A.equivalence
  sep := A.sep
  finite := A.finite_support.subset (by
    rintro x ⟨a,b,h⟩ e
    exact h (e a b))

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open OAI.NumberTheory.Langlands.Tensor
open Filter

private theorem rowsFull {X : Type} (b : Box X) : (rows b.fmt).IsFull := by
  intro x a b'
  obtain ⟨c, h, k⟩ := b.fmt.exists_mix {x} a b'
  exact ⟨c, h x rfl, fun y hy => k y hy⟩

private theorem asGates {X : Type} [Finite X] [Nonempty X] {b c : Box X}
    {k : Ker b c ℚ} {S : Gate ℚ} (h : k.In S) :
    ∃ g : Gates (rows b.fmt) (rows c.fmt) ℚ,
      (∀ x j i, g x j i ∈ S) ∧ ∀ u, g.apply u = k.act u := by
  let := Fintype.ofFinite X
  obtain ⟨f,hf,rfl⟩ := h.factor
  let g : Gates (rows b.fmt) (rows c.fmt) ℚ :=
    { val := fun x j i => f x (b.coord x i) (c.coord x j)
      respects := fun _ _ _ _ _ hj hi =>
        congrArg₂ _ (Box.coord_eq.mpr hi) (Box.coord_eq.mpr hj) }
  refine ⟨g,fun _ _ _ => hf ..,fun u => ?_⟩
  funext j
  let := Fintype.ofFinite b.I
  simp only [Gates.apply, Gates.coeff, Ker.act_apply, finsum_eq_sum_of_fintype,
    finprod_eq_prod_of_fintype, Ker.ofFactors_val]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

-- Multiply the torus error by the inverse dyadic scale. Its lattice
-- component pays the denominator cost, the remainder the archimedean one.
private theorem dyadicError {a v z : ℚ} {d : ℝ}
    (hi : IsIntegral ℤ ((2:ℚ)^⌊d⌋ * a - v - z))
    (hz : Modular.Arch z (2*d-1)) :
    Modular.Error (a - (2:ℚ)^(-⌊d⌋) * v) d := by
  let w := (2:ℚ)^⌊d⌋ * a - v - z
  have e : (2:ℚ)^⌊d⌋ * 2^(-⌊d⌋) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0), add_neg_cancel, zpow_zero]
  refine ⟨(2:ℚ)^(-⌊d⌋) * w, ?_, ?_⟩
  · rw [Modular.Denom, ← mul_assoc, e, one_mul]
    exact hi
  · rw [show a - (2:ℚ)^(-⌊d⌋) * v - 2^(-⌊d⌋) * w = 2^(-⌊d⌋) * z by
          dsimp [w]
          linear_combination -a * e]
    apply ((Modular.arch_two_zpow (-⌊d⌋)).mul hz).mono
    rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one d]

private theorem suppliesSoft {X : Type} [Finite X] [Nonempty X]
    {x t : Ten X ℚ} (h : x.Supplies t) :
    Modular.SoftRate (rows t.fmt) t.val (rows x.fmt) x.val := by
  intro c hc ε hε
  have hc' : 1 < (2:ℝ)^(ε/2) := Real.one_lt_rpow (by norm_num) (half_pos hε)
  filter_upwards [h.2 _ hc' ((2:ℝ)^(-2*c-1)) (by positivity),
    Gates.eventually_boolean X ℚ (c := 0) le_rfl (half_pos hε),
    eventually_ge_atTop 1] with n hn hd hn1
  let d : ℝ := -c*n
  obtain ⟨J,_,f,hJ,hf,z,hz,hs⟩ := hn n le_rfl ((2:ℚ)^⌊d⌋)
  have hj : Modular.Fits J (ε/2*n) := by
    rw [Modular.fits_iff, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact hJ
  have hRank : Modular.Rank (rows (t^n).fmt) (∑ i, f i) (rows (x^n).fmt)
      (x^n).val (ε*n) := by
    rw [show ε*n = ε/2*n + ε/2*n by ring]
    refine Modular.Rank.sum_const (fun i => ?_) hj
    obtain ⟨k,r,hk,he⟩ := hf i
    obtain ⟨g,hg,eg⟩ := asGates hk
    rw [he, ← eg]
    apply Modular.Rank.smul
    have hb : g.Bounded (0 * (n:ℝ)) := by
      rw [zero_mul]
      intro y a b
      rcases (show g y a b = 0 ∨ g y a b = 1 ∨ g y a b = -1 from hg y a b) with e|e|e
      · rw [e]; exact .zero
      · rw [e]; exact .one
      · rw [e]; exact Modular.Bits.one.neg
    obtain ⟨I,_,G,w,hi,hG,hw⟩ := hd g hb
    exact ⟨I,inferInstance,G,w,hi,hG,hw _⟩
  refine ⟨_, hRank.smul ((2:ℚ)^(-⌊d⌋)), fun i => dyadicError (z := z i) (hz i) ?_⟩
  intro σ
  apply (hs i σ).trans
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Modular.two_pow_mono
  dsimp [d]
  have : (1:ℝ) ≤ n := by exact_mod_cast hn1
  nlinarith

private theorem suppliesMod {X : Type} [Finite X] [Nonempty X]
    {x t : Ten X ℚ} (h : x.Supplies t) :
    Modular (Test.mk (rows t.fmt) t.val) (Test.mk (rows x.fmt) x.val) := by
  obtain ⟨d,hd,_,hint⟩ := Modular.clear x.val
  apply ((Modular.Equi.refl _).modular (Modular.Equi.scale (rows x.fmt) x.val hd)).mpr
  apply Modular.Relation.modular _ (rowsFull _) (rowsFull _)
  apply Modular.SoftRate.relation _ hint
  intro c hc ε hε
  filter_upwards [suppliesSoft h c hc ε hε] with n hn
  change Modular.SoftRank _ _ (rows x.fmt |>.pow n) (tpow (d • x.val) n) _ _
  rw [tpow_smul]
  obtain ⟨v,⟨I,_,g,z,hI,hg,e⟩,hv⟩ := hn
  refine ⟨v, ⟨I,inferInstance,g,fun i => z i / d^n,hI,hg,?_⟩,hv⟩
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  rw [Gates.apply_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero n hd)]

private noncomputable def weigh {X : Type} (p : Price X ℚ) (t : Ten X ℚ) :=
  p.eval (rows t.fmt) t.val

private theorem weighPush {X Y : Type} (p : Price X ℚ) (f : Y → X) (t : Ten Y ℚ) :
    weigh (p.along f) t = weigh p (t.push f) := by
  unfold weigh
  rw [Price.along_eval]
  rfl

-- A single retraction handles both tensors, even with no active sites.
private theorem weighMono {X : Type} [Nonempty X] {p : Price X ℚ}
    (hp : p.Respects Modular) {x t : Ten X ℚ} (h : t ≤ x ∨ x.Supplies t) :
    weigh p t ≤ weigh p x := by
  classical
  let o := Classical.arbitrary X
  let s := insert o (t.support ∪ x.support)
  let r (a : X) : s := if h : a ∈ s then ⟨a,h⟩ else ⟨o,Finset.mem_insert_self ..⟩
  let f : s → X := Subtype.val
  have hne : Nonempty (↥s) := ⟨r o⟩
  have eq (u : Ten X ℚ) (hu : u.support ⊆ s) :
      weigh (p.along f) (u.push r) = weigh p u := by
    rw [weighPush, Ten.push_push, u.push_congr (g := id), Ten.push_id]
    intro a ha
    simp [f,r,hu ha]
  rw [← eq t (by unfold s; intro a ha; simp [ha]),
      ← eq x (by unfold s; intro a ha; simp [ha])]
  have hm : Modular (Test.mk (rows (t.push r).fmt) (t.push r).val)
      (Test.mk (rows (x.push r).fmt) (x.push r).val) := by
    rcases h with h|h
    · obtain ⟨k,ek⟩ := Ten.le_def _ _ |>.mp (Ten.push_le h r)
      obtain ⟨g,_,eg⟩ := asGates (k := k) (S := ⊤) (fun _ _ => trivial)
      apply Modular.of_restricts
      rw [← ek, ← eg]
      exact g.restricts (rowsFull _) _
    · exact suppliesMod (h.push r)
  exact hp f hm

private theorem wirePrice {X : Type} (p : Price X ℚ) (x y : X) :
    (weigh p (Ten.wire ℚ x y Bool)).unbotD 0 / Real.log 2 = p.gap .trivial x y := by
  classical
  have hs : ({x,y} : Finset X).Nonempty := ⟨x, by simp⟩
  rw [Price.gap_def, Price.width, dite_eq_left hs, Tariff.side_trivial, sub_zero]
  congr 2
  symm
  apply p.eval_pad (fun i : Bool => (i,i))
  · intro z i j
    change ((x = z → i = j) ∧ (y = z → i = j)) ↔ (z ∈ ({x,y} : Finset X) → i = j)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    grind
  · intro i
    simp [Ten.wire_val]
  · rintro ⟨i,j⟩ h
    rw [Ten.wire_val, ite_eq_right]
    exact fun e => h ⟨i,Prod.ext rfl e⟩

private theorem chargeZero {a : ℚ} :
    Tariff.trivial.charge a = LogVal.trivial ℚ a := by
  by_cases h : a = 0
  · subst a; simp [LogVal.trivial]
  rw [Tariff.charge_trivial h, LogVal.trivial_of_ne h]

private theorem converse : Frozen.Converse := by
  classical
  intro h n
  obtain ⟨p,hp,hm⟩ := h n
  let X := EuclideanSpace ℝ (Fin n)
  let F : TF X ℚ :=
    { toFun := weigh p
      logVal := LogVal.trivial ℚ
      ne_bot_iff := by
        intro t
        exact not_congr hp.bot_iff
      scalar := by
        intro a
        change p.eval (rows (Box.unit X).fmt) (fun _ : Unit => a) = _
        rw [Subsingleton.elim (α := Format X Unit) (rows (Box.unit X).fmt) Format.triv, hp.scalar, chargeZero]
      mul := fun t u => hp.prod (rows t.fmt) (rows u.fmt) t.val u.val
      act_le := fun k _ u => weighMono hm (.inl ⟨k,rfl⟩)
      add_bound := by
        intro s
        let s' := insert (0:X) s
        refine ⟨p.width .trivial s' * Real.log 2, fun b hb u v => ?_⟩
        have ha : (rows b.fmt).On s' := by
          intro z hz
          exact hb z (fun e => hz (Finset.mem_insert_of_mem e))
        have H := hp.sum_le s' (Finset.insert_nonempty _ _) ha ![u,v]
        rw [Tariff.side_trivial,mul_zero,add_zero] at H
        have bound := soft_le (hp.width_nonneg s')
          (f := fun i => p.eval (rows b.fmt) (![u,v] i))
          (a := max (weigh p (b.tensor u)) (weigh p (b.tensor v)))
          (fun i => by fin_cases i; exact le_max_left ..; exact le_max_right ..)
        simpa [weigh,finsum_eq_sum_of_fintype,Fin.sum_univ_two,Pi.add_def] using H.trans bound }
  exact ⟨F,⟨rfl,fun hxt => weighMono hm (.inr hxt)⟩,
    funext fun x => funext fun y => (wirePrice p x y).trans (hp.gap_eq x y)⟩

-- The reverse conversion. Gates put the target first in their matrices.
private noncomputable def asKer {X : Type} [Finite X] {b c : Box X}
    (g : Gates (rows b.fmt) (rows c.fmt) ℚ) : Ker b c ℚ where
  val i j := g.coeff j i
  sep := by
    let := Fintype.ofFinite X
    simp only [Gates.coeff,finprod_eq_prod_of_fintype]
    exact OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Format.Sep.prod
      (F := b.fmt.prod c.fmt) (u := fun x (z : b.I × c.I) => g x z.2 z.1) fun x _ =>
        OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Format.Local.sep (F := b.fmt.prod c.fmt) (p := x)
          fun _ _ e => g.respects e.2 e.1

private theorem kerAct {X : Type} [Finite X] {b c : Box X}
    (g : Gates (rows b.fmt) (rows c.fmt) ℚ) (t : b.I → ℚ) :
    (asKer g).act t = g.apply t := by
  let := Fintype.ofFinite b.I
  funext j
  rw [Ker.act_apply, Gates.apply, finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem kerDigital {X : Type} [Finite X] {b c : Box X}
    {g : Gates (rows b.fmt) (rows c.fmt) ℚ} (hg : g.Boolean) :
    (asKer g).Digital := by
  let := Fintype.ofFinite X
  intro i j
  change (∏ᶠ x, g x j i) ∈ Gate.digital ℚ
  rw [finprod_eq_prod_of_fintype]
  apply Gate.prod
  intro x _
  rcases hg x j i with e|e <;> rw [e] <;> simp

private theorem errorTorus {I : Type} {v : I → ℚ} {a : ℝ} (ha : a ≤ 0)
    (h : ∀ i, Modular.Error (v i) a) : Lift.Torus ((2:ℝ)^a) v := by
  unfold Modular.Error at h
  choose u hu hv using h
  exact ⟨v-u, by rw [sub_sub_cancel]; exact fun i =>
    Modular.denom_zero_cost.mp ((hu i).mono ha),hv⟩

private theorem rankCombo {X : Type} [Finite X] {x t : Ten X ℚ}
    {v : t.I → ℚ} {r d : ℝ} (hd : d ≤ 0) {s : ℚ}
    (hr : Modular.Rank (rows t.fmt) v (rows x.fmt) x.val r)
    (he : ∀ i, Modular.Error ((s • t.val - v) i) d) :
    Lift.Combo (Lift.Term x t.toBox) ((2:ℝ)^r) ((2:ℝ)^d) (s • t.val) := by
  obtain ⟨I,_,g,z,hi,hg,rfl⟩ := hr
  refine ⟨I,inferInstance,fun i => z i • (g i).apply x.val,
    Modular.fits_iff.mp hi,fun i => ?_,errorTorus hd he⟩
  exact ⟨asKer (g i),z i,kerDigital (hg i),by rw [kerAct]⟩

-- Rounding a free scalar at cost D leaves two errors. Both fit at
-- d - 1, so the sum fits at d, uniformly over the scalar.
private theorem roundRank {X : Type} [Finite X] {x t : Ten X ℚ}
    {r a b D M d : ℝ}
    (hr : Modular.SoftRank (rows t.fmt) t.val (rows x.fmt) x.val a r)
    (ht : ∀ i, Modular.Bits (t.val i) b)
    (red : ∀ s : ℚ, ∃ y, Modular.Bits y (M+D) ∧ Modular.Error (s-y) (-D))
    (hd : d ≤ 0) (h₁ : -D+b ≤ d-1) (h₂ : M+D+a ≤ d-1) :
    Lift.Approx x t ((2:ℝ)^r) ((2:ℝ)^d) := by
  obtain ⟨v,hv,he⟩ := hr
  intro s
  obtain ⟨y,hy,hsy⟩ := red s
  apply rankCombo hd (hv.smul y)
  intro i
  change Modular.Error (s * t.val i - y * v i) _
  rw [show s * t.val i - y * v i = (s-y)*t.val i + y*(t.val i-v i) by ring]
  exact (((hsy.mul (ht i)).mono h₁).add ((hy.mul_error (he i)).mono h₂)).mono
    (by linarith)

-- A nonzero demand entry can be normalized to one. Zero supply
-- would approximate one to half a unit modulo the even integers.
private theorem noErrorOne : ¬ Modular.Error (1:ℚ) (-1) := by
  rintro ⟨y,hd,ha⟩
  obtain ⟨k,hk⟩ := (Modular.denom_rat _ _).mp hd
  norm_num at hk
  have hr := (Modular.arch_rat _ _).mp ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_one] at hr
  push_cast at hr
  have he : (k:ℝ) = 1 / 2 * (y:ℝ) := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) hk
  rcases le_or_gt k 0 with h|h
  · have : (k:ℝ) ≤ 0 := by exact_mod_cast h
    linarith [(abs_le.mp hr).2]
  · have : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [(abs_le.mp hr).1]

private theorem nonzeroSupply {X : Type} [Finite X] [Nonempty X] {x t : Ten X ℚ}
    (h : Modular (Test.mk (rows t.fmt) t.val) (Test.mk (rows x.fmt) x.val))
    (ht : t.NZ) : x.NZ := by
  obtain ⟨i,hi⟩ := t.nz_iff.mp ht
  let v := (t.val i)⁻¹ • t.val
  have e : v i = 1 := inv_mul_cancel₀ hi
  have h' := ((Modular.Equi.scale (rows t.fmt) t.val (inv_ne_zero hi)).modular
    (.refl _)).mp h
  have hsoft : Modular.SoftRate (rows t.fmt) v (rows x.fmt) x.val :=
    (Modular.relation h').soft
  obtain ⟨n,⟨_,⟨I,_,g,z,_,_,rfl⟩,hv⟩,hn⟩ :=
    ((hsoft 1 one_pos 1 one_pos).and (eventually_ge_atTop 1)).exists
  intro hx
  have hx' : tpow x.val n = 0 := by
    change (x^n).val = 0
    by_contra hne
    exact ((Ten.pow_nz x n).mp hne (by omega)) hx
  have he := hv (fun _ => i)
  have ho : tpow v n (fun _ => i) = 1 := by simp [tpow,tpi,e]
  have gz (j : I) : (g j).apply 0 = 0 := by
    funext a
    simp [Gates.apply]
  rw [hx',ho] at he
  simp only [gz,smul_zero,Finset.sum_const_zero,Pi.zero_apply,sub_zero] at he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact noErrorOne (he.mono (by linarith))

-- Short powers fit exactly. Longer powers have a uniform exponential
-- lower bound on their precision in terms of the outer index N.
private theorem uniformRank {X : Type} [Finite X] {x t : Ten X ℚ}
    (hnz : t.NZ → x.NZ)
    (h : Modular.SoftRate (rows t.fmt) t.val (rows x.fmt) x.val)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N,
      Modular.SoftRank (rows (t^n).fmt) (t^n).val (rows (x^n).fmt) (x^n).val
        (-C*N) (ε*N) := by
  obtain ⟨p,hp,hf⟩ := Modular.exists_fits t.I
  let c := C*(p+1)/ε
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h c hc ε hε)
  filter_upwards [Modular.slack hε (p*m)] with N hN n hn
  by_cases hs : p*n ≤ ε*N
  · apply Modular.Rank.soft
    by_cases ht : (t^n).NZ
    · have hx : (x^n).NZ :=
        (x.pow_nz n).mpr fun ne => hnz ((t.pow_nz n).mp ht ne)
      exact Modular.Rank.any hx ((hf.pow n).mono hs)
    · have e : (t^n).val = 0 := not_not.mp ht
      rw [e]
      exact Modular.Rank.zero
  have hmn : m ≤ n := by
    by_contra! hlt
    have he := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ m by exact_mod_cast hlt.le) hp
    linarith
  have hcn : C*N ≤ c*n := by
    unfold c
    rw [div_mul_eq_mul_div,le_div_iff₀ hε]
    have hnt : (0:ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) hC.le]
  exact (hm n hmn).mono (by linarith)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hε.le)

private theorem integralSupply {X : Type} [Finite X] [Nonempty X] {x t : Ten X ℚ}
    (ht : ∀ i, IsIntegral ℤ (t.val i))
    (h : Modular (Test.mk (rows t.fmt) t.val) (Test.mk (rows x.fmt) x.val)) :
    x.Supplies t := by
  have hnz := nonzeroSupply h
  refine ⟨hnz, ?_⟩
  intro c hc e he
  obtain ⟨a,ha,ha'⟩ := Modular.exists_cost e⁻¹
  obtain ⟨b,hb,hb'⟩ := Modular.exists_bits t.val ht
  obtain ⟨M,hM,red⟩ := Modular.exists_reduce ℚ
  let ε := Real.logb 2 c
  have hε : 0 < ε := Real.logb_pos (by norm_num) hc
  let D := b+a+1
  have hD : 0 < D := by unfold D; positivity
  let C := M+2*D
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [uniformRank hnz (Modular.relation h).soft hε hC,
    eventually_ge_atTop 1] with N hN h1 n hn
  have h1' : (1:ℝ) ≤ N := by exact_mod_cast h1
  have ht' : ∀ i, Modular.Bits ((t^n).val i) (b*n) := Modular.bits_tpow hb' n
  have h₁ : -(D*N)+b*n ≤ -a*N-1 := by
    have hb'' := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ N by exact_mod_cast hn) hb
    dsimp [D]
    linarith
  have h₂ : M+D*N+ -C*N ≤ -a*N-1 := by
    dsimp [C,D]
    nlinarith [mul_le_mul_of_nonneg_left h1' hM]
  apply (roundRank (hN n hn) ht' (red (D*N) (by positivity))
    (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity)) h₁ h₂).mono
  · rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    have heq : (2:ℝ)^ε = c := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    rw [heq]
  · rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact pow_le_pow_left₀ (by positivity) (inv_le_comm₀ (by positivity) he |>.mpr ha') _

private noncomputable def placed {X : Type} (t : Ten X ℚ) : Test X ℚ :=
  Test.mk (rows t.fmt) t.val

private theorem placedMono {X : Type} [Finite X] [Nonempty X] {F : TF X ℚ}
    (hf : F.Modular) {x t : Ten X ℚ} (h : Modular (placed t) (placed x)) :
    F t ≤ F x := by
  obtain ⟨d,hd,_,hint⟩ := Modular.clear t.val
  have e := ((Modular.Equi.scale (rows t.fmt) t.val hd).modular (.refl (placed x))).mp h
  have h' := hf.mono (integralSupply (t := d • t) (x := x) hint e)
  rwa [F.apply_smul, hf.triv, LogVal.trivial_of_ne hd, zero_add] at h'

-- Extend by zero to the rectangle of keys. Retaining the specified site
-- set (which need not be the whole space) matters for the direct-sum law.
private theorem padBox {X α : Type} [Finite α] {s : Finset X} {A : Format X α}
    (ha : A.On s) (t : α → ℚ) :
    ∃ v : Ten X ℚ, v.On s ∧ ∃ f, Pads A t (rows v.fmt) v.val f := by
  let f := A.code (Subtype.val : s → X)
  let b := Box.legs (Subtype.val : s → X) (fun x => A.Key x.val)
  refine ⟨b.tensor (pad f t),?_,f,Pads.pad t f ?_⟩
  · intro x hx a a' j he
    exact (hx (he ▸ j.property)).elim
  · intro x i j
    change (∀ k : s, k.val = x → A.key k.val i = A.key k.val j) ↔ A.eqAt x i j
    exact (Format.legs_eqAt _ _ _ _).symm.trans (ha.encodes_code x i j)

private theorem represent {X : Type} (z : Test X ℚ) : ∃ t : Ten X ℚ, placed t = z := by
  induction z using Test.ind with
  | h A u =>
    obtain ⟨t,_,f,hf⟩ := padBox A.on_support u
    exact ⟨t,(Test.pad f hf).symm⟩

private theorem placedRes {X : Type} [Finite X] [Nonempty X] {x t : Ten X ℚ}
    (h : Test.Restricts .trivial (placed x) (placed t)) : t ≤ x := by
  unfold placed at h
  obtain ⟨g,hg⟩ := h.gates
  exact ⟨asKer g, (kerAct g _).trans hg⟩

-- The arbitrary choice of rectangle disappears by restrictions both ways.
private theorem obtainPrice {X : Type} [Finite X] [Nonempty X] {F : TF X ℚ}
    (hf : F.Triv) : ∃ p : Price X ℚ, ∀ t, weigh p t = F t := by
  choose r hr using (represent (X := X))
  refine ⟨fun z => F (r z), fun t => ?_⟩
  change F (r (placed t)) = F t
  apply le_antisymm
  · apply hf.monotone
    apply placedRes
    rw [hr]
    exact .refl _
  · apply hf.monotone
    apply placedRes
    rw [hr]
    exact .refl _

private theorem respectPrice {X : Type} {F : TF X ℚ} {p : Price X ℚ}
    (hf : F.Modular) (hw : ∀ t, weigh p t = F t) : p.Respects Modular := by
  intro Y _ _ f t x h
  obtain ⟨v,rfl⟩ := represent t
  obtain ⟨u,rfl⟩ := represent x
  change weigh (p.along f) v ≤ weigh (p.along f) u
  rw [weighPush,weighPush,hw,hw]
  exact placedMono (hf.pull f) h

private theorem botPrice {X α : Type} [Finite α] {F : TF X ℚ} {p : Price X ℚ}
    (hw : ∀ t, weigh p t = F t) {A : Format X α} {t : α → ℚ} :
    p.eval A t = ⊥ ↔ t = 0 := by
  obtain ⟨v,f,h⟩ := (padBox A.on_support t).imp fun _ e => e.2
  rw [Price.eval,Test.pad f h]
  change weigh p v = ⊥ ↔ _
  rw [hw,F.eq_bot_iff,Ten.NZ,not_not]
  exact Test.mk_eq_zero.symm.trans ((congrArg (· = (0 : Test X ℚ)) (Test.pad f h).symm).to_iff.trans
    Test.mk_eq_zero)

private theorem priceProd {X α β : Type} [Finite α] [Finite β]
    {F : TF X ℚ} {p : Price X ℚ} (hw : ∀ t, weigh p t = F t)
    (A : Format X α) (B : Format X β) (t : α → ℚ) (u : β → ℚ) :
    p.eval (A.prod B) (fun i => t i.1 * u i.2) = p.eval A t + p.eval B u := by
  obtain ⟨v,hv⟩ := represent (Test.mk A t)
  obtain ⟨w,hw'⟩ := represent (Test.mk B u)
  change p (Test.mk (A.prod B) (outer t u)) = p (Test.mk A t) + p (Test.mk B u)
  rw [← Test.mk_mul,← hv,← hw']
  unfold placed
  rw [Test.mk_mul]
  change weigh p (v*w) = weigh p v + weigh p w
  rw [hw,hw,hw,F.mul]

private theorem priceMatrix {X : Type} [Finite X] [Nonempty X]
    {p : Price X ℚ} (hp : p.Respects Modular)
    (hb : ∀ {α} [Finite α] {A : Format X α} {t}, p.eval A t = ⊥ ↔ t = 0) :
    p.MatrixLaw .trivial := by
  constructor
  intro α β _ _ x M γ _ C t
  by_cases hm : M = 0
  · have e : act M t = 0 := by funext i; simp [act,hm]
    rw [hb.mpr e]
    exact bot_le
  rw [Tariff.op_trivial hm,add_zero]
  exact hp.le (Modular.of_restricts (Test.Restricts.step x C t M (Tariff.op_trivial_le M)))

private theorem priceSingle {X α : Type} [Finite α] {F : TF X ℚ} {p : Price X ℚ}
    (hf : F.Triv) (hw : ∀ t, weigh p t = F t) (x : X) (t : α → ℚ) :
    p.eval (.single x) t = Tariff.trivial.vec t := by
  by_cases ht : t = 0
  · rw [(botPrice hw).mpr ht,ht,Tariff.vec_zero]
  rw [Tariff.vec_trivial ht]
  let b := Box.leg x α
  have e : (Format.single x : Format X α) = rows b.fmt := by
    apply Format.ext
    intro y a c
    rw [Format.single_eqAt]
    change (y = x → a = c) ↔ (x = y → a = c)
    rw [eq_comm (a := y)]
  rw [e]
  change weigh p (b.tensor t) = 0
  rw [hw]
  apply le_antisymm _ (hf.nonneg (t := b.tensor t) ht)
  rw [← F.apply_one]
  apply hf.monotone
  let k : Ker (Box.unit X) b ℚ :=
    { val := fun _ i => t i
      sep := OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Format.Local.sep (p := x)
        fun _ _ h => congrArg t (h.2 rfl) }
  refine ⟨k, ?_⟩
  funext i
  change (∑ᶠ _ : Unit, (1:ℚ) * t i) = t i
  simp [finsum_eq_sum_of_fintype]

private theorem softLse {I : Type} [Finite I] (w : ℝ) (f : I → WithBot ℝ) :
    lse w f = soft w f := by
  by_cases hw : 0 < w
  · have conv (u : WithBot ℝ) : mass w u = (wbExpScaled w hw u : ℝ) := by
      cases u with
      | bot =>
        rw [mass,coe_mul_bot (inv_ne_zero hw.ne')]
        rfl
      | coe y =>
        rw [mass,← WithBot.coe_mul]
        rfl
    apply (strictMono_mass hw).injective
    rw [conv,wbExpScaled_lse hw,mass_soft hw]
    let := Fintype.ofFinite I
    simp only [finsum_eq_sum_of_fintype,NNReal.coe_sum,conv]
  · have hn := le_of_not_gt hw
    exact le_antisymm ((lse_nonpos_le hn _ _).mpr (le_soft _ _))
      ((soft_le_nonpos hn).mpr (le_lse _ _))

private theorem widthPrice {X : Type} {p : Price X ℚ} {F : TF X ℚ}
    (hw : ∀ t, weigh p t = F t) {s : Finset X} (hs : s.Nonempty) :
    p.width .trivial s = F.width s := by
  classical
  rw [Price.width,dite_eq_left hs,Tariff.side_trivial,sub_zero,TF.width,TF.real,← hw]
  congr 2
  apply p.eval_pad (fun a : Bool => fun _ : s => a)
  · intro x i j
    change (∀ k : s, k.val = x → i = j) ↔ (x ∈ s → i = j)
    exact ⟨fun h hx => h ⟨x,hx⟩ rfl,fun h k e => h (e ▸ k.property)⟩
  · intro i
    exact ite_eq_left ⟨i,rfl⟩
  · intro a h
    exact ite_eq_right fun ⟨i,e⟩ => h ⟨i,e.symm⟩

-- The off-block rows and the extra rows within each block all vanish.
-- Embedding the original disjoint union thus only pads the test.
private theorem stackPad {X I : Type} [Finite I] {α : I → Type} [∀ i, Finite (α i)]
    (s : Finset X) (hs : s.Nonempty) (A : ∀ i, Format X (α i))
    (ha : ∀ i, (A i).On s) (t : ∀ i, α i → ℚ)
    {v : I → Ten X ℚ} {u : Ten X ℚ} (hu : Ten.IsStack s v u)
    {f : ∀ i, α i → (v i).I} (hf : ∀ i, Pads (A i) (t i) (rows (v i).fmt) (v i).val (f i)) :
    Test.mk (Format.direct s hs A ha) (fun z => t z.1 z.2) = placed u := by
  obtain ⟨B,hB⟩ := hu
  let g (z : Σ i, α i) := B.emb z.1 (f z.1 z.2)
  apply Test.pad g
  constructor
  · rintro x ⟨i,a⟩ ⟨j,b⟩
    change u.fmt.agrees x (B.emb i (f i a)) (B.emb j (f j b)) ↔ _
    by_cases hx : x ∈ s
    · by_cases he : i = j
      · subst j
        rw [Format.direct_eqAt_same,(B.emb i).agrees_iff]
        exact (hf i).fmt ..
      · exact iff_of_false (fun h => he (B.disjoint hx h))
          (fun h => he (Format.direct_eqAt_tag _ _ _ _ _ _ _ hx h))
    · exact iff_of_true (B.on x hx _ _) (Format.on_direct _ _ _ _ hx _ _)
  · rintro ⟨i,a⟩
    dsimp only [g]
    rw [hB,B.stack_apply]
    exact (hf i).coeff _
  · intro j hj
    rw [hB]
    by_cases he : j ∈ Set.range B.index
    · obtain ⟨⟨i,k⟩,rfl⟩ := he
      rw [B.stack_index]
      apply (hf i).zero
      rintro ⟨a,rfl⟩
      exact hj ⟨⟨i,a⟩,rfl⟩
    · exact B.stack_of_not_mem _ he

private theorem priceDirect {X I : Type} [Finite I] {α : I → Type} [∀ i, Finite (α i)]
    {p : Price X ℚ} {F : TF X ℚ} (hw : ∀ t, weigh p t = F t)
    (s : Finset X) (hs : s.Nonempty) (A : ∀ i, Format X (α i))
    (ha : ∀ i, (A i).On s) (t : ∀ i, α i → ℚ) :
    p.eval (Format.direct s hs A ha) (fun z => t z.1 z.2) =
      soft (p.width .trivial s) (fun i => p.eval (A i) (t i)) := by
  choose v hv f hf using fun i => padBox (ha i) (t i)
  have eq (i : I) : p.eval (A i) (t i) = F (v i) :=
    (congrArg p (Test.pad _ (hf i))).trans (hw (v i))
  rw [Price.eval, stackPad s hs A ha t (Ten.isStack_dsum hs v hv) hf, widthPrice hw hs]
  change weigh p (Ten.dsum s v) = _
  simp_rw [hw,F.dsum hs v hv,softLse,eq]

private theorem finitePrice {X : Type} [Finite X] [Nonempty X] {F : TF X ℚ}
    (hf : F.Modular) : Comparisons.Realizes (Modular (K := ℚ)) F.dist := by
  obtain ⟨p,hw⟩ := obtainPrice hf.triv
  have hp := respectPrice hf hw
  have wk : p.WeakLaw .trivial := by
    refine ⟨priceMatrix hp (fun {_} _ {_} {_} => botPrice hw),
      fun {_} _ {_} {_} => botPrice hw, priceProd hw, ?_, priceSingle hf.triv hw, ?_, ?_⟩
    · intro a
      change weigh p (Ten.scalar a) = _
      rw [hw,F.scalar,hf.triv,chargeZero]
    · intro I α _ _ s hs A ha t
      rw [Tariff.side_trivial,add_zero]
      exact priceDirect hw s hs A ha t
    · intro I α _ _ s hs A ha t
      rw [Tariff.side_trivial,mul_zero,add_zero, ← priceDirect hw s hs (fun _ : I => A)
        (fun _ => ha) t, Price.eval, Price.eval, ← Test.mk_branches]
      exact hp.le (Modular.of_restricts (Test.Restricts.discard rfl _ A _))
  refine ⟨p,wk.law_of_nonarch rfl,hp,fun x y => ?_⟩
  rw [← wirePrice,hw]
  rfl

theorem frozenCore : Frozen.Statement := by
  intro h n
  obtain ⟨F,hf,hd⟩ := h n
  apply (Comparisons.realizes_dist_iff _ _).mp
  apply Comparisons.realizes_of_finite
  intro s _
  have h' := finitePrice (hf.pull (Subtype.val : s → EuclideanSpace ℝ (Fin n)))
  have eq : (F.pull (Subtype.val : s → EuclideanSpace ℝ (Fin n))).dist =
      fun x y : s => dist x.val y.val := by
    funext x y
    rw [TF.pull_dist,hd]
  rwa [eq] at h'
