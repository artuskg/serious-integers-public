import R31RootMoment76Freeze

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31RootMoment76
open OAI.NumberTheory.EffectiveVojta
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Power)
open R31Successors57 hiding Request
open MvPolynomial IntermediateField
open scoped ComplexConjugate

open R31Roots72 R31Roots72.Seed
open R31Image68 R31Histories70
variable {d : Datum}

theorem torsionNorm {u : ℂ} {T : ℕ} (ht : 0 < T) (hu : u^T = 1) : ‖u‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg u) zero_le_one ht.ne').mp
  rw [← norm_pow,hu,norm_one,one_pow]

/-- The coding and injectivity calculation up to cast_read follows T72 Seed.born.
Here the conjugate identity is kept before differencing and before dropping coefficients. -/
theorem liveMirror (hl : live d = true) (k : ℕ)
    (manyRows : alone (seedState d k).1.2.1 = false)
    {K : Type} [Field K] [NumberField K] {α : K} {σ : K →+* ℂ}
    (input : InputData σ α (ask (seedState d k))) :
    Freeze.Mirror (period56 d) k (MvPolynomial.map σ (readP α (ask (seedState d k)).2.2.2.1.1)) := by
  let q := ask (seedState d k)
  let S := Encode.dom (obtainTicket d).1
  let n := (obtainTicket d).1.length
  let u := findBasis d
  let raw := (chart d k).2
  let grd := R31Successors57.translate S raw u.1
  let w := matrix u.2.2 n u.1
  obtain ⟨z,β,Q,hr⟩ := extracted hl
  obtain ⟨b,hb,hp⟩ := live_pivot hl hr
  let g := lifted (phaseUnit hr b hb) u
  let τ := fun i => phases β b i / imageWord z g (w i)
  let p := fun i => Polynomial.C (τ i ^ k) * Q i
  obtain ⟨hf,ha,_,ht,hi,rows,_⟩ := chart_spec hl hr b hb hp k
  let D := dominantIndices β
  obtain ⟨e,he⟩ := conjugate hr.1
  have mem (i) (h : i ∈ D) : i.val ∈ S :=
    List.mem_toFinset.mp (by rw [show S.toFinset = _ from R31Roots57.selected_indices hr]
                             exact Finset.mem_image_of_mem _ h)
  have hS : S.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr (mem b hb)⟩
  let E := fun i : Fin n => expo (letters grd u.1 i.val)
  have at0 (i : Fin n) : E i 0 = 0 := by
    unfold E
    rw [expo_apply,List.count_eq_zero]
    exact noZero _ _ _
  have axis (i) (h : i ∈ D) (j : Fin u.1) :
      (E i (j.val+1) : ℤ) = w i j - bottom S raw j.val := by
    obtain ⟨a,ha',hw,_,_⟩ := rows i
    have old : atAxis raw i.val j.val = w i j := by
      rw [atAxis,show line raw i.val = a from line_get ha',hw]
      simp [R31Finite57.coord,w,n,u]
    have sh : atAxis grd i.val j.val = shifted S raw i.val j.val := by
      unfold grd
      rw [atAxis,R31Successors57.translate,line_spec (mem i h)]
      simp [R31Finite57.coord]
    have nonneg := (lowest S raw j.val hS).1 _ (mem i h)
    unfold E
    rw [expo_apply,count_letters,ite_eq_left j.isLt,sh,Int.natCast_natAbs,
      abs_of_nonneg nonneg,shifted,old,sub_eq_add_neg]
  have inj : Set.InjOn E ↑D := by
    intro i h j hj eq
    have z' : w i = w j := by
      funext l
      have a := axis i h l
      rw [eq,axis j hj] at a
      exact (sub_left_inj.mp a).symm
    exact hi h hj (congrArg (imageWord z g) z')
  let U := E b + E (e b)
  have opp (i) (h : i ∈ D) : E i + E (e i) = U := by
    have same := mirror (d := d) b hb e he g hf w ht i h
    ext j
    cases j with
    | zero => simp [U,at0]
    | succ j =>
      by_cases hj : j < u.1
      · let l : Fin u.1 := ⟨j,hj⟩
        have m : w i l + w (e i) l = w b l + w (e b) l := congrFun same l
        have x := axis i h l
        have y := axis (e i) (he i h).1 l
        have a := axis b hb l
        have r := axis (e b) (he b hb).1 l
        change E i (l.val+1) + E (e i) (l.val+1) = E b (l.val+1) + E (e b) (l.val+1)
        omega
      simp [U,E,expo_apply,count_letters,hj]
  have un : U ≠ 0 := by
    intro zero
    have all0 (i) (h : i ∈ D) : E i = 0 := by
      ext j
      have a : E i j + E (e i) j = 0 := DFunLike.congr_fun ((opp i h).trans zero) j
      exact Nat.eq_zero_of_add_eq_zero_right a
    have many' := R31Walk57.many hS manyRows
    rw [show S.toFinset = _ from R31Roots57.selected_indices hr,Finset.card_image_of_injective _
      Fin.val_injective] at many'
    obtain ⟨i,h,j,hj,ne⟩ := Finset.one_lt_card.mp many'
    exact ne (inj h hj ((all0 i h).trans (all0 j hj).symm))
  have val (i) (h : i ∈ D) :
      readP z (termsAt (fieldQ q) grd u.1 i.val) =
        Polynomial.eval₂RingHom C (X 0) (p i) * R31Atlas59.mon (letters grd u.1 i.val) := by
    obtain ⟨a,ha',_,len,words⟩ := rows i
    have l : (line grd i.val).2 = a.2 :=
      (line_translate S raw u.1 _ (mem i h)).trans (congrArg Prod.snd (line_get ha'))
    apply actual_row hr.2.2.1
    · rw [l,len]
      apply Polynomial.natDegree_mul_le.trans_lt
      rw [Polynomial.natDegree_C,zero_add]
      exact (Finset.single_le_sum (f := fun i => (Q i).natDegree+1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (sampled hr.1).2.2.2.2.1
    rw [l,len]
    exact words
  have exactCode : q.2.2.2.1.1 = encodeGrid (fieldQ q) S grd u.1 := by
    change encodeGrid (fieldQ q) S (R31Successors57.translate S raw (chart d k).1.length)
      (chart d k).1.length = _
    rw [ha.1]
  have zz : σ α = z := (input.isolated.2.2 z hr.2.2.1.2.1).symm
  change Freeze.Mirror (period56 d) k (MvPolynomial.map σ (readP α q.2.2.2.1.1))
  rw [cast_read,zz,exactCode,read_grid,show S.toFinset = _ from R31Roots57.selected_indices hr,
    Finset.sum_image Fin.val_injective.injOn]
  let phaseU := τ b * τ (e b)
  have root : phaseU ^ period56 d = 1 := by unfold phaseU; rw [mul_pow,ht,ht,mul_one]
  have cyclic (i) (h : i ∈ D) : τ i * τ (e i) = phaseU := by
    have prod (j l) : imageWord z g (w j + w l) =
        imageWord z g (w j) * imageWord z g (w l) := by
      have nz (v) : R31Relations57.place z (g v : ℚ⟮z⟯) ≠ 0 :=
        (map_ne_zero (R31Relations57.place z)).mpr (g v).ne_zero
      simp only [imageWord,map_word,Pi.add_apply,zpow_add₀ (nz _),Finset.prod_mul_distrib]
    have norm : ‖β i‖ = ‖β b‖ :=
      (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp hb).2.symm
    change i ∈ dominantIndices β at h
    unfold phaseU τ
    rw [div_mul_div_comm,div_mul_div_comm (phases β b b),← prod,← prod,
      mirror (d := d) b hb e he g hf w ht i h]
    simp only [phases,ite_eq_left h,ite_eq_left hb,ite_eq_left (he i h).1,
      ite_eq_left (he b hb).1,div_mul_div_comm,(he i h).2.1,(he b hb).2.1,norm]
  let V := ∑ i ∈ D, readP z (termsAt (fieldQ q) grd u.1 i.val)
  have formula (a : ℕ) :
      slice a V = ∑ i ∈ D, monomial (E i) ((p i).eval (a:ℂ)) := by
    unfold V
    rw [map_sum]
    exact Finset.sum_congr rfl fun i h => by rw [val i h,Seed.project]
  have coeff (i) (h : i ∈ D) (a : ℕ) :
      (slice a V).coeff (E i) = (p i).eval (a:ℂ) := by
    rw [formula,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem i h]
    · simp
    intro j hj ne
    rw [MvPolynomial.coeff_monomial,ite_eq_right (show E j ≠ E i from fun eq => ne (inj hj h eq))]
  refine ⟨U,phaseU,un,root,torsionNorm (period_pos d) root,?_⟩
  rintro v ⟨a,hit⟩
  obtain ⟨i,hi,rfl,_⟩ := (supportLaw D E _ inj _ (formula a) v).mp (mem_support_iff.mpr hit)
  refine ⟨E (e i),opp i hi,fun n => ?_⟩
  change (slice n V).coeff _ = phaseU ^ k * conj ((slice n V).coeff _)
  rw [coeff _ (he i hi).1,coeff _ hi]
  have norm : ‖τ i‖ = 1 := torsionNorm (period_pos d) (ht i)
  have partner : τ (e i) = phaseU * conj (τ i) := by
    rw [← cyclic i hi,mul_comm (τ i),mul_assoc,Complex.mul_conj',norm]
    simp
  simp only [p,Polynomial.eval_mul,Polynomial.eval_C,(he i hi).2.2]
  simp only [map_mul,map_pow,partner,
    mul_pow,mul_assoc]

def base {K : Type} [Field K] (m : ℕ) (a : Fin 5 → K) (b : K) : RingP K :=
  C (a 0) * (X 0 - C b)^m + C (a 1) * ((X 0 - C b)^m * X 1 * X 2) +
    C (a 2) * X 1 + C (a 3) * X 2

def Y : Power := Finsupp.single 1 1
def Z : Power := Finsupp.single 2 1

theorem sliceCoeffs (m : ℕ) (a : Fin 5 → ℂ) (b : ℂ) (n : ℕ) (v : Power) :
    (slice n (base m a b)).coeff v =
      (if 0 = v then a 0 * ((n:ℂ)-b)^m else 0) +
      (if Y+Z = v then a 1 * ((n:ℂ)-b)^m else 0) +
      (if Y = v then a 2 else 0) + (if Z = v then a 3 else 0) := by
  have e : slice n (base m a b) =
      monomial 0 (a 0 * ((n:ℂ)-b)^m) + monomial (Y+Z) (a 1 * ((n:ℂ)-b)^m) +
      monomial Y (a 2) + monomial Z (a 3) := by
    have A (w : Power) (x : ℂ) : monomial w x = C x * monomial w 1 := by
      rw [C_apply,monomial_mul_monomial,zero_add,mul_one]
    have prod : (X 1 * X 2 : RingP ℂ) = monomial (Y+Z) 1 := by
      simp [Y,Z,X,monomial_mul_monomial]
    rw [A (Y+Z),A Y,A Z,← prod,← C_apply]
    rw [show monomial Y 1 = (X 1 : RingP ℂ) from rfl,show monomial Z 1 = (X 2 : RingP ℂ) from rfl]
    simp [slice,base]
    ring
  rw [e]
  simp only [R31Faces66.cadd,MvPolynomial.coeff_monomial]

theorem balanced {T k m : ℕ} (hm : 0 < m) {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0)
    {b : ℂ} (hb : b ≠ 0) (h : Freeze.Mirror T k (base m a b)) :
    Freeze.Balanced T k a b := by
  obtain ⟨D,u,_,hu,nu,law⟩ := h
  have yn : Y ≠ 0 := by simp [Y]
  have zn : Z ≠ 0 := by simp [Z]
  have yz : Y ≠ Z := by
    intro e
    have test := DFunLike.congr_fun e 1
    norm_num [Y,Z,Finsupp.single_apply] at test
  have far (w : Power) : Y+Z+w ≠ 0 ∧ Y+Z+w ≠ Y ∧ Y+Z+w ≠ Z := by
    repeat' apply And.intro
    all_goals
      intro e
      have t := congrArg Finsupp.degree e
      simp only [Y,Z,map_add,map_zero,Finsupp.degree_single] at t
      omega
  have en : Y+Z ≠ 0 := by simpa using (far 0).1
  have ey : Y+Z ≠ Y := by simpa using (far 0).2.1
  have ez : Y+Z ≠ Z := by simpa using (far 0).2.2
  let c := fun n => slice n (base m a b)
  have c0 (n : ℕ) : (c n).coeff 0 = a 0 * ((n:ℂ)-b)^m := by
    rw [show c n = _ from rfl,sliceCoeffs]; simp [en,yn,zn]
  have c1 (n : ℕ) : (c n).coeff (Y+Z) = a 1 * ((n:ℂ)-b)^m := by
    simp [c,sliceCoeffs,en.symm,ey.symm,ez.symm]
  have c2 (n : ℕ) : (c n).coeff Y = a 2 := by simp [c,sliceCoeffs,yn.symm,ey,yz.symm]
  have c3 (n : ℕ) : (c n).coeff Z = a 3 := by simp [c,sliceCoeffs,zn.symm,ez,yz]
  have nz0 : (c 0).coeff 0 ≠ 0 := by rw [c0]; simp [ha,hb]
  have nz1 : (c 0).coeff (Y+Z) ≠ 0 := by rw [c1]; simp [ha,hb]
  obtain ⟨v,hv,r⟩ := law 0 ⟨0,nz0⟩
  obtain ⟨w,hw,_⟩ := law (Y+Z) ⟨0,nz1⟩
  rw [zero_add] at hv
  have uv : u ≠ 0 := fun z => by simp [z] at nu
  have nv : (c 0).coeff v ≠ 0 :=
    (r 0).symm ▸ mul_ne_zero (pow_ne_zero k uv) ((map_ne_zero (starRingEnd ℂ)).mpr nz0)
  have ev : Y + Z = v := by
    by_contra bad
    obtain ⟨s,t,j⟩ := far w
    rw [hw,← hv] at s t j
    apply nv
    simp [c,sliceCoeffs,bad,s.symm,t.symm,j.symm]
  have eq (n : ℕ) : a 1 * ((n:ℂ)-b)^m = u^k * (conj (a 0) * ((n:ℂ)-conj b)^m) := by
    rw [← c1,ev]
    rw [show (c n).coeff v = u^k * conj ((c n).coeff 0) from r n,c0]
    simp
  let P := Polynomial.C (a 1) * (Polynomial.X - Polynomial.C b)^m -
    Polynomial.C (u^k * conj (a 0)) * (Polynomial.X - Polynomial.C (conj b))^m
  have zero : P = 0 := by
    by_contra ne
    apply Set.infinite_univ (α := ℕ)
    apply ((P.rootSet_finite ℂ).preimage Nat.cast_injective.injOn).subset
    intro n _
    apply (Polynomial.mem_rootSet_of_ne ne).mpr
    simp [P,eq n,mul_assoc]
  have real : conj b = b := by
    have test := congrArg (Polynomial.eval (conj b)) zero
    simp [P,zero_pow hm.ne',ha,hm.ne'] at test
    exact sub_eq_zero.mp test
  obtain ⟨j,hj,rj⟩ := law Y ⟨0,by change (c 0).coeff Y ≠ 0; rw [c2]; exact ha _⟩
  rw [← hv,← ev] at hj
  have st := eq 0
  rw [real,← mul_assoc] at st
  refine ⟨real,u,hu,nu,mul_right_cancel₀ (by simp [hb]) st,?_⟩
  rw [← c3 0,← add_left_cancel hj,show a 2 = (c 0).coeff Y from (c2 0).symm]
  exact rj 0

section Rectangle

variable {K : Type} [Field K] {q : R31Query57.Request} {α : K} {σ : K →+* ℂ}
  {m : ℕ} {a : Fin 5 → K} {b : K}

theorem extractBase [NumberField K] (input : InputData σ α q) (hd : dimQ q = 4)
    (eq : R31Atlas59.readP α (graphP q) = rectangle m a b) :
    a 4 = 1 ∧ R31Atlas59.readP α q.2.2.2.1.1 = base m a b := by
  obtain ⟨_,r,_,_,_,_,_,_,_,dim,_,_,_,_,der,_⟩ := input.basis
  rw [eq,show r+1 = 3 by omega] at der
  have t : C (a 4) = (1 : RingP K) := by
    simpa [rectangle,pderiv_mul,Derivation.leibniz_pow] using der
  refine ⟨by simpa using congrArg (MvPolynomial.eval (0 : ℕ → K)) t,?_⟩
  rw [graphP,shiftP,read_append,read_atom,hd,rectangle,t,one_mul] at eq
  exact add_right_cancel eq

theorem liveBalance {k : ℕ} {f : Solver} (hl : live d = true)
    (req : Required f (seedState d k)) :
    let o := observed req
    letI := o.fld
    let q := ask (seedState d k)
    dimQ q = 4 → ∀ (m : ℕ) (a : Fin 5 → o.K) (b : o.K),
      0 < m → (∀ i, a i ≠ 0) → b ≠ 0 → R31Atlas59.readP o.α (graphP q) = rectangle m a b →
        a 4 = 1 ∧ Freeze.Balanced (period56 d) k (o.σ ∘ a) (o.σ b) := by
  intro o
  let := o.fld
  let := o.nf
  intro q hd m a b hm ha hb eq
  obtain ⟨last,form⟩ := extractBase o.input hd eq
  have r := liveMirror hl k req.2.1 o.input
  rw [form,show MvPolynomial.map o.σ (base m a b) =
    base m (o.σ ∘ a) (o.σ b) by simp [base]] at r
  exact ⟨last,balanced hm (fun i => (map_ne_zero o.σ).mpr (ha i)) ((map_ne_zero o.σ).mpr hb) r⟩

/-- On an affine line all factors of degree at most one have constant slope.
The direction can be tested at a different parallel line for each factor. -/
theorem affineLine (v w : ℕ → K) (p : RingP K) (hp : p.totalDegree ≤ 1) (t : K) :
    MvPolynomial.eval (v + t • w) p =
      MvPolynomial.eval v p + t * (MvPolynomial.eval w p - MvPolynomial.eval 0 p) := by
  rw [p.as_sum,map_sum,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases zero : e = 0
  · simp [zero,monomial_zero']
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr zero
  have lt : Finsupp.single i 1 ≤ e :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have deg : Finsupp.degree e ≤ 1 := (le_totalDegree he).trans hp
  obtain ⟨s,eq⟩ := exists_add_of_le lt
  rw [eq,map_add,Finsupp.degree_single] at deg
  rw [eq,(Finsupp.degree_eq_zero_iff s).mp (by omega),add_zero,← C_mul_X_eq_monomial]
  simp
  ring

theorem parallel (u v w : ℕ → K) (L : List (RingP K)) (hp : ∀ p ∈ L, p.totalDegree ≤ 1)
    (unit : ∀ t : K, MvPolynomial.eval (u + t • w) L.prod ≠ 0) :
    MvPolynomial.eval (v+w) L.prod = MvPolynomial.eval v L.prod := by
  rw [map_list_prod,map_list_prod]
  apply congrArg List.prod
  apply List.map_inj_left.mpr
  intro p h
  let slope := MvPolynomial.eval w p - MvPolynomial.eval 0 p
  have van : slope = 0 := by
    by_contra nz
    let t := -MvPolynomial.eval u p / slope
    apply unit t
    rw [map_list_prod]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨p,h,(affineLine u w p (hp p h) t).trans (by
      change _ + (-MvPolynomial.eval u p / slope)*slope = 0
      rw [div_mul_cancel₀ _ nz,add_neg_cancel])⟩
  have e := affineLine v w p (hp p h) 1
  rw [one_smul,show MvPolynomial.eval w p - MvPolynomial.eval 0 p = 0 from van,mul_zero,add_zero] at e
  exact e

/-- No restriction on the shift or determinant. The line x=b has constant
nonzero value, but the parallel difference at x=b+1 is -a₁ a₂ a₃. -/
theorem noLines (hm : 0 < m) (ha : ∀ i, a i ≠ 0) (b : K) :
    ¬ ∃ L : List (RingP K), base m a b = L.prod ∧ ∀ p ∈ L, p.totalDegree ≤ 1 := by
  rintro ⟨L,eq,small⟩
  let u : ℕ → K := fun i => if i = 0 then b else if i = 1 then 1 else 0
  let v : ℕ → K := fun i => if i = 0 then b+1 else 0
  let w : ℕ → K := fun i => if i = 1 then a 3 else if i = 2 then -a 2 else 0
  have e := parallel u v w L small (fun t => by
    rw [← eq]
    convert ha 2 using 1
    simp [base,u,w,zero_pow hm.ne']
    ring)
  rw [← eq] at e
  simp [base,v,w] at e
  apply mul_ne_zero (mul_ne_zero (ha 1) (ha 3)) (ha 2)
  linear_combination -e

theorem notSplit [NumberField K] (input : InputData σ α q) (hd : dimQ q = 4)
    (hm : 0 < m) (ha : ∀ i, a i ≠ 0) (eq : R31Atlas59.readP α (graphP q) = rectangle m a b) :
    ¬ R31Centres67.Arrangement α q := by
  rintro ⟨L,e,small⟩
  exact noLines hm ha b ⟨L,(extractBase input hd eq).2.symm.trans e,fun p h => (small p h).1⟩

/-- The two factors meet at (y,z)=(-A/a₂,-A/a₃). -/
theorem factorFace (det : a 0*a 1*(-b)^(2*m) = a 2*a 3) (y z : K) :
    let A := a 0*(-b)^m
    A * (A + a 1*(-b)^m*y*z + a 2*y + a 3*z) =
      (A + a 2*y) * (A + a 3*z) := by
  intro A
  rw [two_mul,pow_add] at det
  unfold A
  linear_combination y*z*det

/-- Three affine charts of the blow-up of (x,t,A+a₂y). Here U is the
first factor, Z the second and H the coefficient of x after clearing by A. -/
def localGraph (A H x t U Z : K) := U*Z+x*H+A*t

theorem threeCharts (A H x t U Z : K) :
    localGraph A H x (x*t) (x*U) Z = x*(U*Z+H+A*t) ∧
    localGraph A H (t*x) t (t*U) Z = t*(U*Z+x*H+A) ∧
    localGraph A H (U*x) (U*t) U Z = U*(Z+x*H+A*t) := by
  unfold localGraph
  constructor
  · ring
  constructor <;> ring

theorem divideX {R : Type} [CommRing R] (x b : R) (m : ℕ) : ∃ h : R, (x-b)^m = (-b)^m + x*h := by
  induction m with
  | zero => exact ⟨0,by ring⟩
  | succ m ih =>
    obtain ⟨h,e⟩ := ih
    refine ⟨(-b)^m+h*(x-b),?_⟩
    rw [pow_succ,e,pow_succ]
    ring

theorem localEquation (det : a 0*a 1*(-b)^(2*m) = a 2*a 3)
    (x y z t : K) :
    let A := a 0*(-b)^m
    ∃ H, A*((a 0+a 1*y*z)*(x-b)^m+a 2*y+a 3*z+t) =
      localGraph A H x t (A+a 2*y) (A+a 3*z) := by
  intro A
  obtain ⟨h,e⟩ := divideX x b m
  refine ⟨A*(a 0+a 1*y*z)*h,?_⟩
  rw [e,localGraph,← factorFace det]
  unfold A
  ring

end Rectangle

section Fan
open R31Newton67 (Lat axis mono down chi chi_nz chi_sub chi_axis chi_smul pull pull_chi basis_sum)
open R31Fan67 (Iso Dual)
open R31Roots72.Apply (Failure Expansion Admissible)
open scoped Classical

variable {K F : Type} [Field K] [Field F] {l r n : ℕ} {G : Fin r → Lat l}
  {B : Fin n → Lat l} {w : Fin n} {p : Fin l}

def OnCone (N : Iso l) (u : Dual l) := ∀ g, 0 ≤ N g → 0 ≤ u g

def coords (N : Iso l) (u : Dual l) (x : Fin l → F) (i : Fin l) :=
  if u (N.symm (axis i)) = 0 then pull x N.symm i else 0

def ReadsFace (N : Iso l) (u : Dual l) (x : Fin l → F) (ρ : Small K l →+* F) :=
  ∀ g, 0 ≤ N g → ρ (monZ K (N g)) = if u g = 0 then chi x g else 0

theorem dualSum (N : Iso l) (u : Dual l) (g : Lat l) :
    u g = ∑ i, N g i * u (N.symm (axis i)) := by
  have h := congrArg (fun a => u (N.symm a)) (basis_sum (N g))
  simpa only [map_sum,map_smul,smul_eq_mul,LinearEquiv.symm_apply_apply] using h.symm

theorem onCone (N : Iso l) (u : Dual l) (s : ∀ i, 0 ≤ u (N.symm (axis i))) :
    OnCone N u := by
  intro g h
  rw [dualSum N u]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (s i)

theorem reads (N : Iso l) (u : Dual l) (x : Fin l → F) (nx : ∀ i, x i ≠ 0)
    (ok : OnCone N u) (ρ : Small K l →+* F)
    (ev : ∀ i, ρ (X i) = coords N u x i) : ReadsFace N u x ρ := by
  intro g h
  rw [evalZ ρ h,funext ev]
  have pos (i) : 0 ≤ u (N.symm (axis i)) :=
    ok _ (by rw [LinearEquiv.apply_symm_apply]; exact axisNN i)
  have eq : u g = 0 ↔ ∀ i : Fin l, N g i * u (N.symm (axis i)) = 0 := by
    rw [dualSum N u,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h i) (pos i))]
    simp
  split
  · rename_i z
    rw [← LinearEquiv.symm_apply_apply N g,← pull_chi nx]
    simp only [LinearEquiv.apply_symm_apply]
    apply Finset.prod_congr rfl
    intro i _
    unfold coords
    split
    · rfl
    rename_i hit
    rw [(mul_eq_zero.mp (eq.mp z i)).resolve_right hit,zpow_zero,zpow_zero]
  rename_i ne
  obtain ⟨i,hi⟩ := not_forall.mp (mt eq.mpr ne)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [coords,ite_eq_right (right_ne_zero_of_mul hi),zero_zpow _ (left_ne_zero_of_mul hi)]

/-- Replace each zero by one for the torus character. The sum of the
corresponding rows of N records exactly which original monomials survive. -/
theorem extractWeight (N : Iso l) (ρ : Small K l →+* F) :
    ∃ (u : Dual l) (x : Fin l → F), (∀ i, x i ≠ 0) ∧ OnCone N u ∧ ReadsFace N u x ρ := by
  let s := fun i : Fin l => if ρ (X i) = 0 then (1:ℤ) else 0
  let L : Dual l := {
    toFun := fun g => ∑ i, g i * s i
    map_add' := fun g h => by simp [add_mul,Finset.sum_add_distrib]
    map_smul' := fun c g => by simp [Finset.mul_sum,mul_assoc] }
  let u := L.comp N.toLinearMap
  have step (i) : u (N.symm (axis i)) = s i := by
    change L (N (N.symm (axis i))) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [L,R31Newton67.axis,Pi.single_apply,ite_mul]
  have ok := onCone N u (fun i => by rw [step]; unfold s; split <;> decide)
  let y := fun i : Fin l => if ρ (X i) = 0 then (1:F) else ρ (X i)
  have ny : ∀ i, y i ≠ 0 := by intro i; by_cases h : ρ (X i) = 0 <;> simp [y,h]
  let x := pull y N
  have nx : ∀ i, x i ≠ 0 := fun _ => chi_nz ny _
  refine ⟨u,x,nx,ok,reads N u x nx ok ρ ?_⟩
  intro i
  rw [coords,step,pull,show x = pull y N from rfl,pull_chi ny,
    LinearEquiv.apply_symm_apply,chi_axis]
  by_cases h : ρ (X i) = 0 <;> simp [s,y,h]

/-- A minimizing row forces every chart over it to support the same weight.
The strictly positive mass on the selected vertex is essential. -/
theorem compatible (V : View p G B w) (u : Dual l) (lo : ∀ i, u (B w) ≤ u (B i)) :
    OnCone V.N u := by
  have eq : (∑ i, (V.u i : ℤ) * (u (B i) - u (B w))) = 0 := by
    rw [show (∑ i, (V.u i : ℤ) * (u (B i) - u (B w))) =
        (∑ i, (V.u i : ℤ) * u (B i)) - (∑ i, (V.u i : ℤ))*u (B w) by
          simp [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]]
    have t := congrArg u V.convex
    simp only [map_sum,map_smul,smul_eq_mul] at t
    rw [t,← Nat.cast_sum,V.mass,sub_self]
  have hot := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (Int.natCast_nonneg (V.u i)) (sub_nonneg.mpr (lo i)))).mp eq
      V.vertex (Finset.mem_univ _)
  have atv := sub_eq_zero.mp ((mul_eq_zero.mp hot).resolve_left (by exact_mod_cast V.hot.ne'))
  apply onCone
  intro i
  rw [← V.step,LinearEquiv.symm_apply_apply,map_sub,atv]
  exact sub_nonneg.mpr (lo _)

def termAt (G : Fin r → Lat l) (a : Fin r → K) (u : Dual l) (φ : K →+* F)
    (x : Fin l → F) (h : ℤ) (i : Fin r) :=
  if u (G i) = h then φ (a i) * chi x (G i) else 0

def Critical (p : Fin l) (G : Fin r → Lat l) (a : Fin r → K) (b : K) (u : Dual l)
    (φ : K →+* F) (x : Fin l → F) (h : ℤ) : Prop :=
  let t := termAt G a u φ x h
  (∑ i, t i) = 0 ∧ ∀ j, (j = p → ¬ (u (axis p) = 0 ∧ x p = -φ b)) →
    (∑ i, (G i j : F) * t i) = 0

def Vanish (V : View p G B w) (a : Fin r → K) (b : K) (ρ : Small K l →+* F) :=
  (∑ i, V.terms a ρ i) = 0 ∧ ∀ j, (j = p → ρ (V.bin b) ≠ 0) →
    (∑ i, (G i j : F) * V.terms a ρ i) = 0

variable {u : Dual l} {x : Fin l → F} {ρ : Small K l →+* F}

theorem binIff (V : View p G B w) (b : K) (hb : b ≠ 0) (nx : ∀ i, x i ≠ 0)
    (hv : ReadsFace V.N u x ρ) :
    ρ (V.bin b) = 0 ↔ u (axis p) = 0 ∧ x p = -ρ (C b) := by
  have nb : ρ (C b) ≠ 0 := (map_ne_zero (ρ.comp C)).mpr hb
  rw [View.bin]
  split
  · rename_i pos
    rw [map_add,hv _ pos,chi_axis]
    by_cases h : u (axis p) = 0
    · rw [ite_eq_left h,and_iff_right h,add_eq_zero_iff_eq_neg]
    simp [h,nb]
  rename_i neg
  have inv : chi x (-R31Newton67.axis p) * x p = 1 := by
    rw [← chi_axis x p,← R31Newton67.chi_add nx,neg_add_cancel]
    simp [chi]
  rw [map_add,map_one,map_mul,hv _ (V.sign.resolve_left neg),map_neg]
  simp only [neg_eq_zero]
  by_cases h : u (axis p) = 0
  · rw [ite_eq_left h,and_iff_right h,← mul_left_inj' (nx p),add_mul,
      one_mul,mul_assoc,inv,mul_one,zero_mul,add_eq_zero_iff_eq_neg]
  simp [h]

theorem criticalIff (V : View p G B w) (a : Fin r → K) (b : K) (hb : b ≠ 0)
    (nx : ∀ i, x i ≠ 0) (hv : ReadsFace V.N u x ρ) :
    Critical p G a b u (ρ.comp C) x (u (G V.lead)) ↔ Vanish V a b ρ := by
  let t := termAt G a u (ρ.comp C) x (u (G V.lead))
  have scale (i) : V.terms a ρ i = t i / chi x (G V.lead) := by
    rw [View.terms,map_mul,hv _ (V.face i),map_sub,chi_sub nx]
    simp only [sub_eq_zero]
    by_cases e : u (G i) = u (G V.lead) <;> simp [t,termAt,e,mul_div_assoc]
  have test : ρ (V.bin b) ≠ 0 ↔ ¬ (u (axis p) = 0 ∧ x p = -(ρ.comp C) b) :=
    not_congr (binIff V b hb nx hv)
  change ((∑ i, t i) = 0 ∧ _) ↔ _
  simp only [Vanish,scale,test,← mul_div_assoc,← Finset.sum_div,div_eq_zero_iff,
    chi_nz nx,or_false,t]

theorem minimumLead (V : View p G B w) (ok : OnCone V.N u) (i) :
    u (G V.lead) ≤ u (G i) := by
  have h := ok _ (V.face i)
  rwa [map_sub,sub_nonneg] at h

/-- The residue field, character and minimum are fixed before choosing any
row system. Only evaluation in the new chart varies with the view. -/
def Block (p : Fin l) (G : Fin r → Lat l) (a : Fin r → K) (b : K) :=
  ∃ (F : Type) (_ : Field F) (φ : K →+* F) (u : Dual l) (x : Fin l → F) (h : ℤ),
    (∀ i, x i ≠ 0) ∧ (∃ i, u (G i) = h) ∧ (∀ i, h ≤ u (G i)) ∧
      Critical p G a b u φ x h

theorem toBlock (a : Fin r → K) (b : K) (hb : b ≠ 0)
    (no : ¬ R31Roots72.Transverse p G a b) : Block p G a b := by
  unfold R31Roots72.Transverse View.Test at no
  push Not at no
  obtain ⟨n,B,w,V,F,fld,ρ,hz,hm⟩ := no
  obtain ⟨u,x,nx,ok,hv⟩ := extractWeight V.N ρ
  exact ⟨F,fld,ρ.comp C,u,x,u (G V.lead),nx,⟨V.lead,rfl⟩,minimumLead V ok,
    (criticalIff V a b hb nx hv).mpr ⟨hz,hm⟩⟩

theorem allRows {a : Fin r → K} {b : K} (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0)
    (bad : Block p G a b) (B : Fin n → Lat l) (ad : Admissible p G B) :
    ∃ w, ∀ V : View p G B w, Failure V a b := by
  obtain ⟨F,fld,φ,u,x,h,nx,⟨i,hi⟩,lo,crit⟩ := bad
  obtain ⟨j,_⟩ := ad.2.1
  obtain ⟨w,_,minB⟩ := Finset.exists_min_image Finset.univ (fun v => u (B v))
    ⟨j,Finset.mem_univ _⟩
  refine ⟨w,fun V => ?_⟩
  have ok := compatible V u (fun z => minB z (Finset.mem_univ z))
  have le := minimumLead V ok i
  rw [hi] at le
  have eq := le.antisymm (lo V.lead)
  let ρ := eval₂Hom φ (coords V.N u x)
  have hv : ReadsFace V.N u x ρ := reads _ _ _ nx ok ρ (fun j => by simp [ρ])
  have co : ρ.comp C = φ := by ext c; simp [ρ]
  refine ⟨F,fld,ρ,V.leadTerm a ha ρ,(criticalIff V a b hb nx hv).mp ?_⟩
  rwa [eq,co]

theorem rowIff {a : Fin r → K} {b : K} (hb : b ≠ 0) (ha : ∀ i, a i ≠ 0)
    (B : Fin n → Lat l) (ad : Admissible p G B) :
    (∀ w, ∃ V : View p G B w, V.Test a b) ↔ R31Roots72.Transverse p G a b := by
  constructor
  · intro good
    by_contra no
    obtain ⟨w,miss⟩ := allRows hb ha (toBlock a b hb no) B ad
    obtain ⟨V,test⟩ := good w
    exact (R31Roots72.Apply.failure_iff V a ha b).mp (miss V) test
  intro ht w
  obtain ⟨V⟩ := ad.2.2 w
  exact ⟨V,ht V⟩

/-- The same algebraic witness works for every admissible tuple for this
expansion, with no assumption that resolution fails. -/
def Strong {f : Solver} {s : State} (req : Required f s) :=
  let o := observed req
  letI := o.fld
  let q := ask s
  ∀ (p : Fin (dimQ q)) (b : o.K), b ≠ 0 →
    ∀ (r : ℕ) (_ : Fin r) (G : Fin r → Lat (dimQ q)) (a : Fin r → o.K) (m : ℕ),
      Expansion (R31Atlas59.readP o.α (graphP q)) p b G a m →
        Block p G a b ∧
        ∀ (n : ℕ) (B : Fin n → Lat (dimQ q)), Admissible p G B →
          ∃ w, ∀ V : View p G B w, Failure V a b

theorem blocked {f : Solver} {s : State} (req : Required f s) (no : ¬ R31Roots72.Display req) :
    Strong req := by
  let o := observed req
  let := o.fld
  intro p b hb r i G a m exp
  have n : ¬ R31Roots72.Transverse p G a b :=
    fun t => no ⟨r,i,p,b,G,a,m,hb,exp.2.2.1,exp.2.2.2.1,exp.2.2.2.2,t⟩
  have bad := toBlock a b hb n
  exact ⟨bad,fun _ B => allRows hb exp.2.1 bad B⟩

theorem obstruction {f : Solver} {s : State} (req : Required f s) (h : Strong req) :
    R31Roots72.Apply.Obstruction req := by
  let o := observed req
  let := o.fld
  let := o.nf
  intro p b hb
  obtain ⟨r,i,G,a,m,exp⟩ := R31Roots72.Apply.expand o.input p b
  obtain ⟨n,B,ok,hit,views⟩ := organize p G i
  exact ⟨r,i,G,a,m,exp,⟨n,B,ok,hit,views⟩,(h p b hb r i G a m exp).2⟩

theorem blockRejects {a : Fin r → K} {b : K} (hb : b ≠ 0) (bad : Block p G a b) :
    ¬ R31Roots72.Transverse p G a b := by
  intro ht
  obtain ⟨F,fld,φ,u,x,h,nx,⟨i,hi⟩,lo,crit⟩ := bad
  obtain ⟨n,B,_,⟨j,_⟩,views⟩ := organize p G i
  obtain ⟨w,_,minB⟩ := Finset.exists_min_image Finset.univ (fun v => u (B v))
    ⟨j,Finset.mem_univ _⟩
  obtain ⟨V⟩ := views w
  have ok := compatible V u (fun z => minB z (Finset.mem_univ z))
  have le := minimumLead V ok i
  rw [hi] at le
  have eq := le.antisymm (lo V.lead)
  let ρ := eval₂Hom φ (coords V.N u x)
  have hv : ReadsFace V.N u x ρ := reads _ _ _ nx ok ρ (fun j => by simp [ρ])
  have co : ρ.comp C = φ := by ext c; simp [ρ]
  have miss := (criticalIff V a b hb nx hv).mp (by rwa [eq,co])
  obtain ⟨j,hj,nz⟩ := ht V F ρ miss.1
  exact nz (miss.2 j hj)

/-- A homogenizing parameter picks a face even in displays with zero
coefficients or repeated entries. Retain the coefficient as a polynomial. -/
def curve (p : Fin l) (c : K) (e : Fin l → ℕ) : RingP K →+* Polynomial (Small K l) :=
  eval₂Hom (Polynomial.C.comp C) fun i =>
    if h : i < l then
      Polynomial.C (X (⟨i,h⟩ : Fin l)) * Polynomial.X ^ e ⟨i,h⟩ +
        if (⟨i,h⟩ : Fin l) = p then Polynomial.C (C c) else 0
    else 0

def index (e : Fin l → ℕ) (g : Lat l) := ∑ i, e i * down g i

theorem graded (e : Fin l → ℕ) (p : Fin l) (c : K) (G : Fin r → Lat l)
    (a : Fin r → K) (j : ℕ) :
    (curve p c e (form p c G a)).coeff j =
      ∑ i, if j = index e (G i) then C (a i) * monZ K (G i) else 0 := by
  have val (i) : curve p c e (dx p c i) = Polynomial.C (X i) * Polynomial.X ^ e i := by
    by_cases hi : i = p <;> simp [dx,hi,curve]
  have term (i : Fin r) : curve p c e (C (a i) * mono (dx p c) (down (G i))) =
      Polynomial.C (C (a i) * monZ K (G i)) * Polynomial.X ^ index e (G i) := by
    rw [map_mul,show curve p c e (C (a i)) = Polynomial.C (C (a i)) by simp [curve],
      R31Newton67.map_mono]
    simp only [mono,val,mul_pow,Finset.prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum,
      index,monZ,map_mul,map_prod,map_pow,mul_assoc]
  rw [R31Roots72.form,map_sum,Polynomial.finsetSum_coeff]
  simp only [term,Polynomial.coeff_C_mul_X_pow]

def slope (e : Fin l → ℕ) (s : ℤ) : Dual l where
  toFun g := s * ∑ i, (e i:ℤ)*g i
  map_add' g h := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp [Finset.mul_sum,mul_left_comm]

theorem slopeIndex (e : Fin l → ℕ) (s : ℤ) {g : Lat l} (h : 0 ≤ g) :
    slope e s g = s * index e g := by
  simp [slope,index,R31Newton67.down,Nat.cast_sum,Int.toNat_of_nonneg (h _)]

def D (K : Type) [Field K] {l : ℕ} (j : Fin l) :=
  logN K (LinearEquiv.refl ℤ (Lat l)) j

theorem dX (j i : Fin l) :
    D K j (X i) = if i = j then X i else 0 := by
  unfold D logN
  rw [mkDerivation_X]
  by_cases h : i = j <;> simp [R31Newton67.axis,h,Ne.symm]

theorem dC (j : Fin l) (c : K) : D K j (C c) = 0 := by
  rw [← algebraMap_eq]
  exact Derivation.map_algebraMap _ _

def Hidden (p : Fin l) (x : Fin l → K) (P : Small K l) :=
  MvPolynomial.eval x P = 0 ∧ ∀ j, j ≠ p → MvPolynomial.eval x (D K j P) = 0

theorem hiddenZero (p : Fin l) (x : Fin l → K) : Hidden p x 0 :=
  ⟨map_zero _,fun _ _ => by rw [map_zero,map_zero]⟩

theorem obstructionAt {a : Fin r → K} {c : K} (g : RingP K) (e : Fin l → ℕ)
    (s : ℤ) (ns : s ≠ 0) (z : ℕ) {x : Fin l → K} (nx : ∀ i, x i ≠ 0)
    (ep : e p = 0) (ec : x p = -c)
    (nz : (curve p c e g).coeff z ≠ 0)
    (silent : ∀ j : ℕ, s * (j:ℤ) ≤ s * z → Hidden p x ((curve p c e g).coeff j))
    (hg : ∀ i, 0 ≤ G i) (eq : g = form p c G a) :
    Block p G a c := by
  subst g
  let u := slope e s
  have hit : ∃ i, z = index e (G i) := by
    by_contra! h
    apply nz
    simp [graded,h]
  obtain ⟨i,hi⟩ := hit
  obtain ⟨w,_,lo⟩ := Finset.exists_min_image Finset.univ (fun i => u (G i))
    ⟨i,Finset.mem_univ _⟩
  let k := index e (G w)
  have val (i) : u (G i) = s * index e (G i) := slopeIndex e s (hg i)
  have le : s * (k:ℤ) ≤ s * z := by unfold k; rw [hi,← val,← val]; exact lo _ (Finset.mem_univ _)
  refine ⟨K,inferInstance,RingHom.id K,u,x,u (G w),nx,⟨w,rfl⟩,fun i => lo i (Finset.mem_univ _),?_⟩
  have up : u (axis p) = 0 := by simp [u,slope,R31Newton67.axis,Pi.single_apply,mul_ite,ep]
  have same (i) : u (G i) = u (G w) ↔ k = index e (G i) := by
    rw [val,val,mul_right_inj' ns,Int.natCast_inj,eq_comm]
  let E := MvPolynomial.eval x
  let P := fun i => if k = index e (G i) then C (a i) * monZ K (G i) else 0
  have ev (i) : E (P i) = termAt G a u (RingHom.id K) x (u (G w)) i := by
    simp only [termAt,same,P]
    split
    · rw [map_mul,evalZ E (hg i)]
      simp [E]
    exact map_zero _
  have der (j : Fin l) (i) : E (D K j (P i)) = (G i j : K) * E (P i) := by
    have law : D K j (monZ K (G i)) = (G i j : Small K l) * monZ K (G i) :=
      logLaw (LinearEquiv.refl ℤ (Lat l)) j (g := G i) (hg i)
    unfold P
    split
    · rw [Derivation.leibniz,dC,law]
      simp only [smul_eq_mul,map_mul,map_intCast,mul_zero,add_zero]
      ring
    simp
  have v := silent k le
  rw [graded] at v
  change Hidden p x (∑ i, P i) at v
  constructor
  · have t : E (∑ i, P i) = 0 := v.1
    simpa only [map_sum,ev] using t
  intro j hj
  have ne : j ≠ p := fun he => hj he ⟨up,ec⟩
  have t : E (D K j (∑ i, P i)) = 0 := v.2 j ne
  simpa only [map_sum,der,ev] using t

section Four
variable {m : ℕ} {a : Fin 5 → K} {b : K}

theorem crossLow {p : Fin 4} {x : Fin 4 → K} {R T : Small K 4}
    (det : a 0*a 1*(-b)^(2*m) = a 2*a 3) (ha : ∀ i, a i ≠ 0)
    (y : x 1 = -(a 0*(-b)^m)/a 2) (z : x 2 = -(a 0*(-b)^m)/a 3)
    (hr : MvPolynomial.eval x R = (-b)^m) (ht : MvPolynomial.eval x T = 0)
    (flat : ∀ j, j ≠ p → D K j R = 0 ∧ D K j T = 0) :
    Hidden p x (C (a 0)*R + C (a 1)*(R*X 1*X 2) + C (a 2)*X 1 + C (a 3)*X 2 + C (a 4)*T) := by
  rw [two_mul,pow_add] at det
  have u : a 1*(-b)^m*x 2 = -a 2 := by
    rw [z,← mul_div_assoc]
    apply (div_eq_iff (ha 3)).mpr
    linear_combination -det
  have v : a 1*(-b)^m*x 1 = -a 3 := by
    rw [y,← mul_div_assoc]
    apply (div_eq_iff (ha 2)).mpr
    linear_combination -det
  have r : a 2*x 1 = -(a 0*(-b)^m) := by rw [y,mul_div_cancel₀ _ (ha 2)]
  constructor
  · simp only [map_add,map_mul,eval_C,eval_X,hr,ht]
    linear_combination x 2*v + r
  intro j hj
  obtain ⟨dr,dt⟩ := flat j hj
  simp only [map_add,Derivation.leibniz,dC,dt,dr,smul_eq_mul,map_mul,
    mul_zero,zero_add,add_zero,eval_C,eval_X,hr]
  linear_combination MvPolynomial.eval x (D K j (X 1))*u + MvPolynomial.eval x (D K j (X 2))*v

theorem lowX {c : K} (hc : c ≠ 0) (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0)
    (det : a 0*a 1*(-b)^(2*m) = a 2*a 3)
    {G : Fin r → Lat 4} {v : Fin r → K} (hg : ∀ i, 0 ≤ G i)
    (eq : rectangle m a b = R31Roots72.form 0 c G v) : Block 0 G v c := by
  let A := a 0*(-b)^m
  have na : A ≠ 0 := mul_ne_zero (ha _) (pow_ne_zero _ (neg_ne_zero.mpr hb))
  let x : Fin 4 → K := ![-c,-A/a 2,-A/a 3,1]
  have nx : ∀ i, x i ≠ 0 := by intro i; fin_cases i <;> simp [x,hc,ha,na]
  let e : Fin 4 → ℕ := ![0,0,0,1]
  let R : Small K 4 := (X 0+C c-C b)^m
  have head : (curve 0 c e (rectangle m a b)).coeff 0 =
      C (a 0)*R + C (a 1)*(R*X 1*X 2) + C (a 2)*X 1 + C (a 3)*X 2 + C (a 4)*0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    norm_num [curve,rectangle,e,R]
  refine obstructionAt _ e 1 one_ne_zero 0 nx rfl rfl ?_ ?_ hg eq
  · rw [head]
    intro h
    have bad := congrArg (MvPolynomial.eval (![-c,0,0,0] : Fin 4 → K)) h
    simp [R,ha,hb] at bad
  intro j le
  rw [show j = 0 by omega,head]
  apply crossLow det ha rfl rfl (by simp [R,x]) (map_zero _)
  intro j hj
  simp [R,Derivation.leibniz_pow,dX,Ne.symm hj]

theorem lowT {c : K} (hc : c ≠ 0) (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0)
    (det : a 0*a 1*(-b)^(2*m) = a 2*a 3)
    {G : Fin r → Lat 4} {v : Fin r → K} (hg : ∀ i, 0 ≤ G i)
    (eq : rectangle m a b = R31Roots72.form 3 c G v) : Block 3 G v c := by
  let A := a 0*(-b)^m
  have na : A ≠ 0 := mul_ne_zero (ha _) (pow_ne_zero _ (neg_ne_zero.mpr hb))
  let x : Fin 4 → K := ![1,-A/a 2,-A/a 3,-c]
  have nx : ∀ i, x i ≠ 0 := by intro i; fin_cases i <;> simp [x,hc,ha,na]
  let e : Fin 4 → ℕ := ![1,0,0,0]
  let R : Small K 4 := (-C b)^m
  have head : (curve 3 c e (rectangle m a b)).coeff 0 =
      C (a 0)*R + C (a 1)*(R*X 1*X 2) + C (a 2)*X 1 + C (a 3)*X 2 +
      C (a 4)*(X 3+C c) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    norm_num [curve,rectangle,e,R]
  refine obstructionAt _ e 1 one_ne_zero 0 nx rfl rfl ?_ ?_ hg eq
  · rw [head]
    intro h
    have bad := congrArg (MvPolynomial.eval (![0,0,0,-c] : Fin 4 → K)) h
    simp [R,ha,hb] at bad
  intro j le
  rw [show j = 0 by omega,head]
  apply crossLow det ha rfl rfl (by simp [R]) (by simp [x])
  intro j hj
  simp [R,Derivation.leibniz_pow,dX,Ne.symm hj]

theorem topPower {A : Type} [CommRing A] (v w : A) (m j : ℕ) (h : m ≤ j) :
    ((Polynomial.C v * Polynomial.X - Polynomial.C w)^m).coeff j =
      if j = m then v^m else 0 := by
  induction m generalizing j with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ,mul_sub,← mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,ih _ (by omega),ih _ (by omega)]
      by_cases e : j = m
      · subst j; simp [pow_succ]
      simp [e,show j+1 ≠ m by omega]

def topPoly {A : Type} [CommRing A] (m : ℕ) (v w f g s t : A) :=
  let R := (Polynomial.C v * Polynomial.X - Polynomial.C w)^m
  Polynomial.C f * R + Polynomial.C g * (R*Polynomial.X) +
    Polynomial.C s * Polynomial.X + Polynomial.C t

theorem topCoeff {A : Type} [CommRing A] (hm : 0 < m) (v w f g s t : A)
    (j : ℕ) (h : m+1 ≤ j) :
    (topPoly m v w f g s t).coeff j = if j = m+1 then g*v^m else 0 := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [topPoly,Polynomial.coeff_add,Polynomial.coeff_mul_X,Polynomial.coeff_C_mul,
      Polynomial.coeff_C,topPower v w m j (by omega),topPower v w m (j+1) (by omega)]
    by_cases e : j = m <;> simp [e,show j+1 ≠ m by omega,show j ≠ 0 by omega,hm.ne']

/-- At infinity the surviving product contains the translated variable plus c.
Its only nonzero first derivative is precisely the inadmissible one. -/
theorem highBlock {c : K} {p i : Fin 4} (hc : c ≠ 0) (hm : 0 < m) (ha : ∀ j, a j ≠ 0)
    (e : Fin 4 → ℕ) (ep : e p = 0) (S T : Small K 4)
    (top : curve p c e (rectangle m a b) =
      topPoly m (X 0) (C b) (C (a 0)) (C (a 1)*X i*(X p+C c)) S T)
    {G : Fin r → Lat 4} {v : Fin r → K} (hg : ∀ j, 0 ≤ G j)
    (eq : rectangle m a b = R31Roots72.form p c G v) : Block p G v c := by
  let x : Fin 4 → K := fun j => if j = p then -c else 1
  have nx : ∀ j, x j ≠ 0 := by intro j; unfold x; split <;> simp [hc]
  refine obstructionAt _ e (-1) (by decide) (m+1) nx ep (by simp [x]) ?_ ?_ hg eq
  · rw [top,topCoeff hm _ _ _ _ _ _ _ le_rfl,ite_eq_left rfl]
    have nc : (X p + C c : Small K 4) ≠ 0 := by
      intro h
      have t := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) h
      simp [hc] at t
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp [ha]) (X_ne_zero _)) nc)
      (pow_ne_zero _ (X_ne_zero _))
  intro j le
  rw [top,topCoeff hm _ _ _ _ _ _ j (by omega)]
  split
  · have hit : MvPolynomial.eval x (X p+C c) = 0 := by simp [x]
    constructor
    · rw [map_mul,map_mul,hit,mul_zero,zero_mul]
    intro l hl
    have flat : D K l (X p+C c) = 0 := by rw [map_add,dX,ite_eq_right (Ne.symm hl),dC,add_zero]
    rw [Derivation.leibniz,Derivation.leibniz _ _ (X p+C c),flat]
    simp only [smul_eq_mul,map_add,map_mul,hit,map_zero,mul_zero,zero_mul,add_zero]
  exact hiddenZero _ _

theorem anyShift {c : K} {p : Fin 4} (hc : c ≠ 0) (hm : 0 < m)
    (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0) (det : a 0*a 1*(-b)^(2*m) = a 2*a 3)
    {G : Fin r → Lat 4} {v : Fin r → K} (hg : ∀ i, 0 ≤ G i)
    (eq : rectangle m a b = R31Roots72.form p c G v) : Block p G v c := by
  fin_cases p
  · exact lowX hc ha hb det hg eq
  · refine highBlock (i := 2) hc hm ha ![1,0,1,0] rfl (C (a 3)*X 2)
      (C (a 2)*(X 1+C c)+C (a 4)*X 3) ?_ hg eq
    norm_num [curve,rectangle,topPoly]
    ring
  · refine highBlock (i := 1) hc hm ha ![1,1,0,0] rfl (C (a 2)*X 1)
      (C (a 3)*(X 2+C c)+C (a 4)*X 3) ?_ hg eq
    norm_num [curve,rectangle,topPoly]
    ring
  exact lowT hc ha hb det hg eq

theorem noShift {c : K} {p : Fin 4} (hc : c ≠ 0) (hm : 0 < m)
    (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0) (det : a 0*a 1*(-b)^(2*m) = a 2*a 3)
    {G : Fin r → Lat 4} {v : Fin r → K} (hg : ∀ i, 0 ≤ G i)
    (eq : rectangle m a b = R31Roots72.form p c G v) :
    ¬ R31Roots72.Transverse p G v c := blockRejects hc (anyShift hc hm ha hb det hg eq)

theorem determinantIff [CharZero K] (hm : 0 < m) (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0) :
    R31Roots72.Transverse 0 (rectExp m) a b ↔ a 0*a 1*(-b)^(2*m) ≠ a 2*a 3 := by
  refine ⟨fun ht det => noShift hb hm ha hb det ?_ (rectForm m a b) ht,rectTest m hm a ha b⟩
  have h : 0 ≤ (m:ℤ) • R31Newton67.axis (0:Fin 4) := smul_nonneg (Int.natCast_nonneg m) (axisNN _)
  intro i
  fin_cases i
  · exact h
  · exact add_nonneg (add_nonneg h (axisNN _)) (axisNN _)
  all_goals exact axisNN _

/-- Test every allowed display in the actual (possibly transported) dimension.
This implication does not ask for injectivity or even nonzero displayed entries. -/
theorem rejectsDisplay {f : Solver} {s : State} (req : Required f s) :
    let o := observed req
    letI := o.fld
    let q := ask s
    dimQ q = 4 → ∀ (m : ℕ) (a : Fin 5 → o.K) (b : o.K),
      0 < m → (∀ i, a i ≠ 0) → b ≠ 0 → a 0*a 1*(-b)^(2*m) = a 2*a 3 →
      R31Atlas59.readP o.α (graphP q) = rectangle m a b → ¬ R31Roots72.Display req := by
  intro o
  let := o.fld
  intro q hd m a b hm ha hb det graph
  have general (l : ℕ) (hl : l = 4) (r : ℕ) (p : Fin l) (c : o.K)
      (G : Fin r → Lat l) (v : Fin r → o.K) (hc : c ≠ 0)
      (hg : ∀ i, 0 ≤ G i) (eq : rectangle m a b = R31Roots72.form p c G v) :
      ¬ R31Roots72.Transverse p G v c := by
    subst l
    exact noShift hc hm ha hb det hg eq
  rintro ⟨r,_,p,c,G,v,_,hc,hg,_,eq,test⟩
  exact general _ hd r p c G v hc hg (graph.symm.trans eq) test

theorem faceObstruction {f : Solver} {s : State} (req : Required f s) :
    let o := observed req
    letI := o.fld
    let q := ask s
    dimQ q = 4 → ∀ (m : ℕ) (a : Fin 5 → o.K) (b : o.K),
      0 < m → (∀ i, a i ≠ 0) → b ≠ 0 → a 0*a 1*(-b)^(2*m) = a 2*a 3 →
      R31Atlas59.readP o.α (graphP q) = rectangle m a b →
        ¬ R31Centres67.Split req ∧ ¬ R31Roots72.Display req ∧ Strong req ∧
          R31Roots72.Apply.Obstruction req := by
  intro o
  let := o.fld
  let := o.nf
  intro q hd m a b hm ha hb det graph
  have no := rejectsDisplay req hd m a b hm ha hb det graph
  have h := blocked req no
  exact ⟨notSplit o.input hd hm ha graph,no,h,obstruction req h⟩
end Four
end Fan

section Local
open R31Resolve71 (Adapted addBranch)
open R31Model69 (DerivAt)
open scoped Classical
variable {K F : Type} [Field K] [Field F] {m : ℕ}

/-- Normalize x_old = -b x, a₂ y = A(U-1), a₃ z = A(Z-1), t_old = A t.
All these changes are invertible over the coefficient field. -/
def delta {R : Type} [CommRing R] (x : R) : ℕ → R
  | 0 => 0
  | j+1 => 1+(1+x)*delta x j

def slopeH {R : Type} [CommRing R] (m : ℕ) (x U Z : R) :=
  delta x m * (1+(U-1)*(Z-1))

theorem deltaEq {R : Type} [CommRing R] (x : R) (m : ℕ) :
    (1+x)^m = 1+x*delta x m := by
  induction m with
  | zero => simp [delta]
  | succ m ih => rw [pow_succ,ih,delta]; ring

theorem normalForm {a : Fin 5 → K} {b : K} (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0)
    (det : a 0*a 1*(-b)^(2*m) = a 2*a 3) (last : a 4 = 1)
    (x U Z t : Small K 4) :
    let A := a 0*(-b)^m
    let L : ℕ → Small K 4 := fun i => if h : i < 4 then
      ![C (-b)*x,C (A/a 2)*(U-1),C (A/a 3)*(Z-1),C A*t] ⟨i,h⟩ else 0
    A ≠ 0 ∧ aeval L (rectangle m a b) =
      C A*(U*Z+x*slopeH m x U Z+t) := by
  intro A L
  refine ⟨mul_ne_zero (ha 0) (pow_ne_zero _ (neg_ne_zero.mpr hb)),?_⟩
  have det' : a 0*(-b)^m * (a 1*(-b)^m) = a 2*a 3 := by
    rw [two_mul,pow_add] at det
    linear_combination det
  have prod : a 1*(-b)^m*(A/a 2)*(A/a 3) = A := by
    field_simp [ha 2,ha 3]
    unfold A
    linear_combination (a 0*(-b)^m)*det'
  have eq : (C (-b)*x-C b)^m = C ((-b)^m)*(1+x)^m := by
    rw [map_pow,← mul_pow,map_neg]
    congr 1
    ring
  have mul (i : Fin 5) : (C (a i) : Small K 4) * C (A/a i) = C A := by
    rw [← map_mul,mul_div_cancel₀ _ (ha i)]
  have p := congrArg (C : K → Small K 4) prod
  simp only [map_mul] at p
  have e : (C (a 0) : Small K 4) * C ((-b)^m) = C A := (map_mul C _ _).symm
  simp only [rectangle,map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X,last,map_one,one_mul]
  change C (a 0)*(C (-b)*x-C b)^m + C (a 1)*((C (-b)*x-C b)^m*(C (A/a 2)*(U-1))*
    (C (A/a 3)*(Z-1))) + C (a 2)*(C (A/a 2)*(U-1)) + C (a 3)*(C (A/a 3)*(Z-1)) + C A*t = _
  rw [eq,← mul_assoc,e,← mul_assoc (C (a 2)),mul,← mul_assoc (C (a 3)),mul,deltaEq,slopeH]
  linear_combination (1+x*delta x m)*(U-1)*(Z-1)*p

variable (ρ : Small K 4 →+* F)

theorem valueH {x U Z : Small K 4} (hx : ρ x = 0) (hu : ρ U = 0) (hz : ρ Z = 0) :
    ρ (slopeH m x U Z) = (m:F)*2 := by
  have e (n) : ρ (delta x n) = (n:F) := by
    induction n with
    | zero => simp [delta]
    | succ n ih => simp [delta,hx,ih,add_comm]
  simp only [slopeH,map_mul,map_add,map_one,map_sub,e,hu,hz]
  ring

theorem flatH {x U Z : Small K 4} (j : Fin 4)
    (hx : ρ (pderiv j x) = 0) (hu : ρ (pderiv j U) = 0) (hz : ρ (pderiv j Z) = 0) :
    ρ (pderiv j (slopeH m x U Z)) = 0 := by
  have e (n) : ρ (pderiv j (delta x n)) = 0 := by
    induction n with
    | zero => simp [delta]
    | succ n ih => simp [delta,hx,ih]
  simp [slopeH,e,hu,hz]

def marked (K : Type) [Field K] (I : Finset (Fin 4)) : Set (Small K 4) :=
  insert (X 2-1) {p | ∃ i ∈ I, X i = p}

/-- Keep also the original z=0 component, even away from the intersection. -/
theorem frame (I : Finset (Fin 4)) (out : 2 ∉ I) (P : Small K 4)
    (step : ρ P = 0 → ∃ j : Fin 4, (j ∈ I → ρ (X j) ≠ 0) ∧
      (j = 2 → ρ (X 2) ≠ 1) ∧ ρ (pderiv j P) ≠ 0) :
    Adapted K 4 ρ (insert P (marked K I)) := by
  let S := {p : Small K 4 | ∃ i ∈ I, X i = p}
  have axes : Adapted K 4 ρ S := by
    refine ⟨X,I.filter fun i => ρ (X i) = 0,affineParameters
      (AlgEquiv.refl (R := K) (A₁ := Small K 4)) ρ,?_⟩
    intro f
    constructor
    · rintro ⟨⟨i,h,rfl⟩,z⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨h,z⟩,rfl⟩
    rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,(Finset.mem_filter.mp h).1,rfl⟩,(Finset.mem_filter.mp h).2⟩
  have der (j : Fin 4) : DerivAt (K := K) ρ (fun a => ρ (pderiv j a)) :=
    ⟨fun a => by simp,fun a b => by simp,fun a b => by simp⟩
  have marks : Adapted K 4 ρ (marked K I) := by
    apply addBranch axes _ (der 2)
    · rintro _ ⟨i,h,rfl⟩ _
      have ne : i ≠ 2 := fun eq => out (eq ▸ h)
      simp [ne]
    intro _
    simp
  by_cases zero : ρ P = 0
  · obtain ⟨j,hj,ok,nz⟩ := step zero
    apply addBranch marks _ (der j) _ (fun _ => nz)
    rintro f (rfl|⟨i,h,rfl⟩) z
    · have ne : 2 ≠ j := fun eq => ok eq.symm (sub_eq_zero.mp (by simpa only [map_sub,map_one] using z))
      simp [ne]
    have ne : i ≠ j := fun e => hj (e ▸ h) (e ▸ z)
    simp [ne]
  obtain ⟨x,J,hx,cover⟩ := marks
  refine ⟨x,J,hx,fun f => ?_⟩
  rw [← cover]
  exact ⟨fun ⟨m,v⟩ => ⟨(Set.mem_insert_iff.mp m).resolve_left (fun e => zero (e ▸ v)),v⟩,
    fun h => ⟨.inr h.1,h.2⟩⟩


def sx (K : Type) [Field K] (m : ℕ) : Small K 4 :=
  X 1*X 2 + slopeH m (X 0) (X 0*X 1) (X 2) + X 3
def st (K : Type) [Field K] (m : ℕ) : Small K 4 :=
  X 1*X 2 + X 0*slopeH m (X 3*X 0) (X 3*X 1) (X 2) + 1
def su (K : Type) [Field K] (m : ℕ) : Small K 4 :=
  X 2 + X 0*slopeH m (X 1*X 0) (X 1) (X 2) + X 3

theorem markProducts (K : Type) [Field K] (m : ℕ) :
    let P := fun x U Z t : Small K 4 =>
      x*(U-1)*(Z-1)*t*(U*Z+x*slopeH m x U Z+t)
    P (X 0) (X 0*X 1) (X 2) (X 0*X 3) =
      X 0^3*X 3*(X 0*X 1-1)*(X 2-1)*sx K m ∧
    P (X 3*X 0) (X 3*X 1) (X 2) (X 3) =
      X 3^3*X 0*(X 3*X 1-1)*(X 2-1)*st K m ∧
    P (X 1*X 0) (X 1) (X 2) (X 1*X 3) =
      X 1^3*X 0*X 3*(X 1-1)*(X 2-1)*su K m := by
  simp only [sx,st,su]
  constructor
  · ring
  constructor <;> ring

theorem centreUnit [CharZero K] (hm : 0 < m) {x U Z : Small K 4}
    (hx : ρ x = 0) (hu : ρ U = 0) (hz : ρ Z = 0) :
    ρ (slopeH m x U Z) ≠ 0 := by
  rw [valueH ρ hx hu hz]
  have nz : ((m:K)*2) ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') two_ne_zero
  simpa only [map_mul,map_natCast,map_ofNat] using (map_ne_zero (ρ.comp C)).mpr nz

theorem xFrame [CharZero K] (hm : 0 < m) (hx : ρ (X 0) = 0) :
    Adapted K 4 ρ (insert (sx K m) (marked K {0,3})) := by
  let H : Small K 4 := slopeH m (X 0) (X 0*X 1) (X 2)
  apply frame ρ _ (by decide)
  intro h
  change ρ (X 1*X 2+H+X 3) = 0 at h
  by_cases z : ρ (X 2) = 0
  · have n : ρ H ≠ 0 := centreUnit ρ hm hx (by simp [hx]) z
    have t : ρ (X 3) ≠ 0 := by intro ht; simp [ht,z,n] at h
    have flat : ρ (pderiv 3 H) = 0 := flatH ρ 3 (by simp) (by simp) (by simp)
    refine ⟨3,fun _ => t,by simp,?_⟩
    change ρ (pderiv 3 (X 1*X 2+H+X 3)) ≠ 0
    simp [flat]
  have flat : ρ (pderiv 1 H) = 0 := flatH ρ 1 (by simp) (by simp [hx]) (by simp)
  refine ⟨1,by simp,by simp,?_⟩
  change ρ (pderiv 1 (X 1*X 2+H+X 3)) ≠ 0
  simp [flat,z]

theorem tFrame [CharZero K] (hm : 0 < m) (ht : ρ (X 3) = 0) :
    Adapted K 4 ρ (insert (st K m) (marked K {0,3})) := by
  let H : Small K 4 := slopeH m (X 3*X 0) (X 3*X 1) (X 2)
  apply frame ρ _ (by decide)
  intro h
  change ρ (X 1*X 2+X 0*H+1) = 0 at h
  by_cases z : ρ (X 2) = 0
  · have n : ρ H ≠ 0 := centreUnit ρ hm (by simp [ht]) (by simp [ht]) z
    have x : ρ (X 0) ≠ 0 := by intro hx; simp [hx,z] at h
    have flat : ρ (pderiv 0 H) = 0 := flatH ρ 0 (by simp [ht]) (by simp) (by simp)
    refine ⟨0,fun _ => x,by simp,?_⟩
    change ρ (pderiv 0 (X 1*X 2+X 0*H+1)) ≠ 0
    simp [flat,n]
  have flat : ρ (pderiv 1 H) = 0 := flatH ρ 1 (by simp) (by simp [ht]) (by simp)
  refine ⟨1,by simp,by simp,?_⟩
  change ρ (pderiv 1 (X 1*X 2+X 0*H+1)) ≠ 0
  simp [flat,z]

theorem uFrame [CharZero K] (hm : 0 < m) (hu : ρ (X 1) = 0) :
    Adapted K 4 ρ (insert (su K m) (marked K {0,1,3})) := by
  let H : Small K 4 := slopeH m (X 1*X 0) (X 1) (X 2)
  apply frame ρ _ (by decide)
  intro h
  change ρ (X 2+X 0*H+X 3) = 0 at h
  by_cases t : ρ (X 3) = 0
  · by_cases x : ρ (X 0) = 0
    · have z : ρ (X 2) = 0 := by simpa [x,t] using h
      refine ⟨2,by simp,by simp [z],?_⟩
      change ρ (pderiv 2 (X 2+X 0*H+X 3)) ≠ 0
      simp [x]
    have n : ρ H ≠ 0 := by
      intro zero
      have z : ρ (X 2) = 0 := by simpa [zero,t] using h
      exact centreUnit ρ hm (x := X 1*X 0) (by simp [hu]) hu z zero
    have flat : ρ (pderiv 0 H) = 0 := flatH ρ 0 (by simp [hu]) (by simp) (by simp)
    refine ⟨0,fun _ => x,by simp,?_⟩
    change ρ (pderiv 0 (X 2+X 0*H+X 3)) ≠ 0
    simp [flat,n]
  have flat : ρ (pderiv 3 H) = 0 := flatH ρ 3 (by simp) (by simp) (by simp)
  refine ⟨3,fun _ => t,by simp,?_⟩
  change ρ (pderiv 3 (X 2+X 0*H+X 3)) ≠ 0
  simp [flat]

theorem exceptional [CharZero K] (hm : 0 < m) :
    (ρ (X 0) = 0 → Adapted K 4 ρ (insert (sx K m) (marked K {0,3}))) ∧
    (ρ (X 3) = 0 → Adapted K 4 ρ (insert (st K m) (marked K {0,3}))) ∧
    (ρ (X 1) = 0 → Adapted K 4 ρ (insert (su K m) (marked K {0,1,3}))) :=
  ⟨xFrame ρ hm,tFrame ρ hm,uFrame ρ hm⟩
end Local

section Live

variable {f : Solver} {s : State} {k : ℕ}

/-- Determinant equality cannot be evaded by switching the rectangle
presentation, the distinguished coordinate, the shift or the expansion. -/
theorem classify (req : Required f s) :
    let o := observed req
    letI := o.fld
    let q := ask s
    dimQ q = 4 → ∀ (m : ℕ) (a : Fin 5 → o.K) (b : o.K),
      0 < m → (∀ i, a i ≠ 0) → b ≠ 0 →
      R31Atlas59.readP o.α (graphP q) = rectangle m a b →
        ¬ R31Centres67.Split req ∧
        ((a 0*a 1*(-b)^(2*m) ≠ a 2*a 3) ↔ R31Roots72.RectCase req) ∧
        (R31Roots72.RectCase req ↔ R31Roots72.Display req) ∧
        (a 0*a 1*(-b)^(2*m) = a 2*a 3 → Strong req ∧ R31Roots72.Apply.Obstruction req) := by
  intro o
  let := o.fld
  let := o.nf
  intro q hd m a b hm ha hb graph
  have fromDet (ne : a 0*a 1*(-b)^(2*m) ≠ a 2*a 3) :
      R31Roots72.RectCase req := ⟨hd,m,a,b,hm,ha,hb,ne,graph⟩
  have showRect : R31Roots72.RectCase req → R31Roots72.Display req := by
    rintro ⟨_,j,v,c,hj,hv,hc,n,eg⟩
    have exp (l : ℕ) (hl : l = 4) :
        ∃ (r : ℕ) (_ : Fin r) (p : Fin l) (b : o.K)
          (G : Fin r → R31Newton67.Lat l) (a : Fin r → o.K) (m : ℕ),
          b ≠ 0 ∧ (∀ i, 0 ≤ G i) ∧ (∀ i, ∑ z, G i z ≤ (m:ℤ)) ∧
          R31Atlas59.readP o.α (graphP q) = R31Roots72.form p b G a ∧
          R31Roots72.Transverse p G a b := by
      subst l
      have pos : 0 ≤ (j:ℤ) • R31Newton67.axis (0:Fin 4) :=
        smul_nonneg (Int.natCast_nonneg j) (axisNN _)
      refine ⟨5,0,0,c,rectExp j,v,j+2,hc,?_,?_,eg.trans (rectForm j v c),rectTest j hj v hv c n⟩
      · intro i
        fin_cases i
        · exact pos
        · exact add_nonneg (add_nonneg pos (axisNN _)) (axisNN _)
        all_goals exact axisNN _
      intro i
      fin_cases i <;> simp [rectExp,Finset.sum_add_distrib,← Finset.mul_sum,degreeAxis] <;> omega
    exact exp _ hd
  have back (h : R31Roots72.Display req) : a 0*a 1*(-b)^(2*m) ≠ a 2*a 3 :=
    fun det => rejectsDisplay req hd m a b hm ha hb det graph h
  exact ⟨notSplit o.input hd hm ha graph,⟨fromDet,fun r => back (showRect r)⟩,
    ⟨showRect,fun h => fromDet (back h)⟩,fun det =>
      (faceObstruction req hd m a b hm ha hb det graph).2.2⟩

def Incompatible (d : Datum) (k : ℕ) (req : Required f (seedState d k)) :=
  let o := observed req
  letI := o.fld
  let q := ask (seedState d k)
  dimQ q = 4 ∧ ∃ (m : ℕ) (a : Fin 5 → o.K) (b : o.K),
    0 < m ∧ (∀ i, a i ≠ 0) ∧ b ≠ 0 ∧ a 0*a 1*(-b)^(2*m) = a 2*a 3 ∧
      R31Atlas59.readP o.α (graphP q) = rectangle m a b ∧
      ¬ Freeze.Balanced (period56 d) k (o.σ ∘ a) (o.σ b)

/-- This is an exclusion on live roots. It uses neither a failed execution
nor a hypothesis asserting that a resolution exists. -/
theorem excludeLive (hl : live d = true) (req : Required f (seedState d k)) :
    ¬ Incompatible d k req := by
  rintro ⟨hd,m,a,b,hm,ha,hb,_,eq,bad⟩
  exact bad (liveBalance hl req hd m a b hm ha hb eq).2

/-- An explicit reflected equality family rejected at every allowed phase.
All coefficients below belong to the observed field. -/
theorem excludeSkew (hl : live d = true) (req : Required f (seedState d k))
    (hd : dimQ (ask (seedState d k)) = 4) :
    let o := observed req
    letI := o.fld
    ∀ m : ℕ, 0 < m →
      R31Atlas59.readP o.α (graphP (ask (seedState d k))) ≠ rectangle m (Freeze.skew o.K) 1 := by
  intro o
  let := o.fld
  let := o.nf
  intro m hm eq
  apply excludeLive hl req
  have det : Freeze.skew o.K 0 * Freeze.skew o.K 1 * (-(1:o.K))^(2*m) =
      Freeze.skew o.K 2 * Freeze.skew o.K 3 := by
    rw [pow_mul]; norm_num [Freeze.skew]
  refine ⟨hd,m,Freeze.skew o.K,1,hm,?_,one_ne_zero,det,eq,?_⟩
  · intro i; fin_cases i <;> norm_num [Freeze.skew]
  have eg : o.σ ∘ Freeze.skew o.K = Freeze.skew ℂ := by
    ext i; fin_cases i <;> norm_num [Freeze.skew,map_ofNat]
  rw [eg,map_one]
  exact Freeze.near.2.2.2.2.2.2 _ _

/-- One common mirror for the whole base and simultaneous restrictions
on every rectangle presentation of this same request. -/
def Restrictions (d : Datum) (k : ℕ) (req : Required f (seedState d k)) :=
  let o := observed req
  letI := o.fld
  let q := ask (seedState d k)
  Freeze.Mirror (period56 d) k (MvPolynomial.map o.σ (R31Atlas59.readP o.α q.2.2.2.1.1)) ∧
  ¬ Incompatible d k req ∧
  (dimQ q = 4 → ∀ (m : ℕ) (a : Fin 5 → o.K) (b : o.K),
    0 < m → (∀ i, a i ≠ 0) → b ≠ 0 →
    R31Atlas59.readP o.α (graphP q) = rectangle m a b →
      a 4 = 1 ∧ a 0*a 1*(-b)^(2*m) = a 2*a 3 ∧ Freeze.Balanced (period56 d) k (o.σ ∘ a) (o.σ b))

theorem restrictLive (hl : live d = true) (req : Required f (seedState d k))
    (nr : ¬ R31Roots72.RectCase req) : Restrictions d k req := by
  let o := observed req
  let := o.fld
  let := o.nf
  refine ⟨liveMirror hl k req.2.1 o.input,excludeLive hl req,?_⟩
  intro hd m a b hm ha hb eq
  obtain ⟨last,bal⟩ := liveBalance hl req hd m a b hm ha hb eq
  exact ⟨last,Classical.byContradiction (fun ne => nr ⟨hd,m,a,b,hm,ha,hb,ne,eq⟩),bal⟩

end Live

section Face
open R31Faces66 (Singular Dep wt)

variable {K : Type} [Field K] {m : ℕ} {a : Fin 5 → K} {b : K}

theorem absent (p : RingP K) {i : ℕ} {v : Power} (h : v i = 0) :
    (X i*p).coeff v = 0 := by
  rw [p.as_sum,Finset.mul_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  have ne : Finsupp.single i 1 + e ≠ v := by
    intro eq
    have t := DFunLike.congr_fun eq i
    simp [h] at t
  rw [X,monomial_mul_monomial,MvPolynomial.coeff_monomial,ite_eq_right ne]

/-- A weight-zero face in the *untranslated*, collected graph. -/
theorem lowCoefficients (v : Power) (hx : v 0 = 0) (ht : v 3 = 0) :
    (rectangle m a b).coeff v =
      (if 0 = v then a 0*(-b)^m else 0) + (if Y+Z = v then a 1*(-b)^m else 0) +
      (if Y = v then a 2 else 0) + (if Z = v then a 3 else 0) := by
  obtain ⟨h,eq⟩ := divideX (X 0 : RingP K) (C b) m
  let P := monomial 0 (a 0*(-b)^m) + monomial (Y+Z) (a 1*(-b)^m) +
    monomial Y (a 2) + monomial Z (a 3)
  have form : rectangle m a b =
      P + X 0*(h*(C (a 0)+C (a 1)*X 1*X 2)) + X 3*C (a 4) := by
    have A (w : Power) (x : K) : monomial w x = C x * monomial w 1 := by
      rw [C_apply,monomial_mul_monomial,zero_add,mul_one]
    have prod : (X 1 * X 2 : RingP K) = monomial (Y+Z) 1 := by
      simp [Y,Z,X,monomial_mul_monomial]
    unfold P rectangle
    rw [A (Y+Z),A Y,A Z,← prod,← C_apply,show monomial Y 1 = (X 1 : RingP K) from rfl,
      show monomial Z 1 = (X 2 : RingP K) from rfl,eq]
    simp only [map_mul,map_pow,map_neg]
    ring
  rw [form,R31Faces66.cadd,R31Faces66.cadd,absent _ hx,absent _ ht,add_zero,add_zero]
  simp only [P,R31Faces66.cadd,MvPolynomial.coeff_monomial]

theorem singularFace (ha : ∀ i, a i ≠ 0) (hb : b ≠ 0)
    (det : a 0*a 1*(-b)^(2*m) = a 2*a 3) : Singular (rectangle m a b) := by
  let A := a 0*(-b)^m
  let B := a 1*(-b)^m
  have na : A ≠ 0 := mul_ne_zero (ha _) (pow_ne_zero _ (neg_ne_zero.mpr hb))
  have nb : B ≠ 0 := mul_ne_zero (ha _) (pow_ne_zero _ (neg_ne_zero.mpr hb))
  have eq : A*B = a 2*a 3 := by
    rw [two_mul,pow_add] at det
    unfold A B
    linear_combination det
  let S : Finset Power := {0,Y,Z,Y+Z}
  let w : ℕ → ℤ := fun i => if i = 0 ∨ i = 3 then 1 else 0
  have nonneg (v : Power) (i : ℕ) (_ : i ∈ v.support) : 0 ≤ (v i:ℤ) * w i := by
    unfold w
    split <;> simp
  have low (v) (h : v ∈ S) : wt w v = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    have plus : wt w (Y+Z) = wt w Y + wt w Z :=
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])
    rcases h with rfl|rfl|rfl|rfl
    · simp [wt]
    · simp [wt,Y,w]
    · simp [wt,Z,w]
    rw [plus]; simp [wt,Y,Z,w]
  have yn : Y ≠ 0 := by simp [Y]
  have zn : Z ≠ 0 := by simp [Z]
  have yz : Y ≠ Z := by
    intro e
    have t := DFunLike.congr_fun e 1
    norm_num [Y,Z,Finsupp.single_apply] at t
  have en : Y+Z ≠ 0 := by
    intro e
    have t := DFunLike.congr_fun e 1
    norm_num [Y,Z,Finsupp.single_apply] at t
  have ey : Y+Z ≠ Y := by simp [zn]
  have ez : Y+Z ≠ Z := by simp [yn]
  let g := rectangle m a b
  have c0 : g.coeff 0 = A := by rw [lowCoefficients _ rfl rfl]; simp [A,en,yn,zn]
  have c1 : g.coeff (Y+Z) = B := by
    rw [lowCoefficients _ (by simp [Y,Z]) (by simp [Y,Z])]; simp [B,en.symm,ey.symm,ez.symm]
  have c2 : g.coeff Y = a 2 := by
    rw [lowCoefficients _ (by simp [Y]) (by simp [Y])];simp [yn.symm,ey,yz.symm]
  have c3 : g.coeff Z = a 3 := by
    rw [lowCoefficients _ (by simp [Z]) (by simp [Z])];simp [zn.symm,ez,yz]
  let x : ℕ → K := fun i => if i = 1 then -A/a 2 else if i = 2 then -A/a 3 else 1
  have nx (i) : x i ≠ 0 := by unfold x; split_ifs <;> simp [na,ha]
  refine ⟨w,0,S,⟨0,by simp [S]⟩,?_,?_,low,K,inferInstance,RingHom.id K,x,nx,?_⟩
  · intro v h
    change v ∈ g.support
    rw [mem_support_iff]
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [c0,c1,c2,c3,na,nb,ha]
  · intro v h
    refine ⟨Finset.sum_nonneg (nonneg v),fun hz => ?_⟩
    have zero (i) (hi : i = 0 ∨ i = 3) : v i = 0 := by
      by_contra ne
      have test := (Finset.sum_eq_zero_iff_of_nonneg (nonneg v)).mp hz i
        (Finsupp.mem_support_iff.mpr ne)
      simp [w,hi,ne] at test
    by_contra no
    apply mem_support_iff.mp h
    rw [lowCoefficients _ (zero 0 (.inl rfl)) (zero 3 (.inr rfl))]
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at no
    simp [Ne.symm no.1,Ne.symm no.2.1,Ne.symm no.2.2.1,Ne.symm no.2.2.2]
  let t := fun e : Power => (RingHom.id K) (g.coeff e) * e.prod (fun i n => x i ^ n)
  have sum (f : Power → K) : ∑ e ∈ S, f e = f 0 + (f Y + (f Z + f (Y+Z))) := by
    simp [S,yn.symm,zn.symm,en.symm,yz,ey.symm,ez.symm]
  have t0 : t 0 = A := by simp [t,c0]
  have t2 : t Y = -A := by rw [show t Y = a 2*(-A/a 2) by unfold t; rw [c2]; simp [Y,x],mul_div_cancel₀ _ (ha 2)]
  have t3 : t Z = -A := by rw [show t Z = a 3*(-A/a 3) by unfold t; rw [c3]; simp [Z,x],mul_div_cancel₀ _ (ha 3)]
  have t1 : t (Y+Z) = A := by
    have step : t (Y+Z) = B*((-A/a 2)*(-A/a 3)) := by
      unfold t
      rw [c1,Finsupp.prod_add_index' (by simp) (by intros; simp [pow_add])]
      simp [Y,Z,x]
    rw [step,div_mul_div_comm,← mul_div_assoc,neg_mul_neg]
    apply (div_eq_iff (mul_ne_zero (ha 2) (ha 3))).mpr
    linear_combination A*eq
  change Dep S t
  constructor
  · rw [sum,t0,t2,t3,t1]; ring
  intro i
  rw [sum,t0,t2,t3,t1,Finsupp.add_apply,Finsupp.zero_apply,Nat.cast_add,Nat.cast_zero]
  ring
end Face

/-- The discarded family really has a singular collected face. It passes
the old reflection screen and every coordinate shift is obstructed. -/
theorem skewFamily (m : ℕ) (hm : 0 < m) :
    let a := Freeze.skew ℂ
    let g := rectangle m a 1
    Seed.Paired g ∧ R31Faces66.Singular g ∧
    (¬ ∃ L : List (RingP ℂ), base m a 1 = L.prod ∧ ∀ p ∈ L, p.totalDegree ≤ 1) ∧
    (∀ T k, ¬ Freeze.Balanced T k a 1) ∧
    ∀ (p : Fin 4) (c : ℂ), c ≠ 0 → ∀ (r : ℕ) (G : Fin r → R31Newton67.Lat 4) (v : Fin r → ℂ),
      (∀ i, 0 ≤ G i) → g = R31Roots72.form p c G v → Block p G v c ∧
        ¬ R31Roots72.Transverse p G v c := by
  intro a g
  have ha : ∀ i, a i ≠ 0 := by intro i; fin_cases i <;> norm_num [a,Freeze.skew]
  have det : a 0*a 1*(-(1:ℂ))^(2*m) = a 2*a 3 := by rw [pow_mul]; norm_num [a,Freeze.skew]
  refine ⟨Seed.rectanglePaired m a ha 1,singularFace ha one_ne_zero det,noLines hm ha 1,
    Freeze.near.2.2.2.2.2.2,?_⟩
  intro p c hc r G v nn eq
  have bad := anyShift hc hm ha one_ne_zero det nn eq
  exact ⟨bad,blockRejects hc bad⟩
end R31RootMoment76
end
