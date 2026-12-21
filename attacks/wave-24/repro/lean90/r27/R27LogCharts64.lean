import R27Orbits63

/-! Simultaneous logarithmic charts on the frozen counting interface.
The construction uses only the actual weight of the given surface. -/
noncomputable section
namespace LogCharts64
open Count62 Row27 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

def Minors (W : Plane → ℝ) (L : Family) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Plane, ∀ P, member L P → ∀ Q, member L Q →
    |ev z (jac P Q)| * W z ≤ C * bracket (ev z P) * bracket (ev z Q)

private def row (z : Plane) (P : Pol) : Dir :=
  (ev z (dx P) / bracket (ev z P), ev z (dy P) / bracket (ev z P))

private def det (a b : Dir) := a.1*b.2 - a.2*b.1
private def dot (a b : Dir) := a.1*b.1 + a.2*b.2

private theorem normDet (z : Plane) (P Q : Pol) :
    det (row z P) (row z Q) = ev z (jac P Q) / (bracket (ev z P) * bracket (ev z Q)) := by
  simp only [det,row,jac,map_sub,map_mul,div_mul_div_comm,sub_div]

private theorem normDot (z : Plane) (P : Pol) (v : Dir) :
    dot (row z P) v = Count62.slope P z v / bracket (ev z P) := by
  simp only [dot,row,Count62.slope,add_div,div_mul_eq_mul_div]

/-- Use one extremal row. In the rank-deficient case only the second
column needs rescaling. Neither step divides by a small minor. -/
private theorem pivot (A : Finset Dir) (W C : ℝ) (hw : 0 < W) (hc : 1 ≤ C)
    (bound : ∀ a ∈ A, ∀ b ∈ A, |det a b| * W ≤ C) :
    ∃ d e : Dir, det d e = W ∧ ∀ a ∈ A, |dot a d| ≤ C ∧ |dot a e| ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl|h
  · exact ⟨(1,0),(0,W),by simp [det]⟩
  obtain ⟨p,hp,hm⟩ := A.exists_max_image (fun a => |a.1|) h
  by_cases hn : p.1 = 0
  · obtain ⟨q,_,hq⟩ := A.exists_max_image (fun a => |a.2|) h
    let M := max 1 |q.2|
    have pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨(W*M,0),(0,1/M),?_,fun a ha => ?_⟩
    · simp only [det,zero_mul,sub_zero]
      field_simp
    have hz : a.1 = 0 := abs_nonpos_iff.mp ((hm a ha).trans (by simp [hn]))
    simp only [dot,hz,zero_mul,mul_zero,add_zero,zero_add,abs_zero,mul_one_div,
      abs_div,abs_of_pos pos]
    exact ⟨zero_le_one.trans hc,((div_le_one pos).mpr ((hq a ha).trans (le_max_right _ _))).trans hc⟩
  refine ⟨(1/p.1,0),(-p.2*W,p.1*W),?_,fun a ha => ⟨?_,?_⟩⟩
  · simp only [det,zero_mul,sub_zero]
    field_simp
  · simp only [dot,mul_zero,add_zero,mul_one_div,abs_div]
    exact ((div_le_one (abs_pos.mpr hn)).mpr (hm a ha)).trans hc
  · rw [show dot a (-p.2*W,p.1*W) = det p a * W by unfold dot det; dsimp; ring,
      abs_mul,abs_of_pos hw]
    exact bound p hp a ha

private theorem directions {S : Surface} {L : Family} {C : ℝ} (hc : 1 ≤ C) (z : Plane)
    (bound : ∀ P, member L P → ∀ Q, member L Q →
      |ev z (jac P Q)| * S.omega.W z ≤ C * bracket (ev z P) * bracket (ev z Q)) :
    ∃ d e : Dir, det d e = S.omega.W z ∧
      ∀ P, member L P → ∀ v, v = d ∨ v = e → |Count62.slope P z v| ≤ C * bracket (ev z P) := by
  let A := (L.map Prod.fst ++ L.map Prod.snd).toFinset.image (row z)
  have mem (a : Dir) : a ∈ A ↔ ∃ P, member L P ∧ row z P = a := by
    simp only [A,Finset.mem_image,List.mem_toFinset,List.mem_append,member]
  have bd : ∀ a ∈ A, ∀ b ∈ A, |det a b| * S.omega.W z ≤ C := by
    intro a ha b hb
    obtain ⟨P,hP,rfl⟩ := (mem a).mp ha
    obtain ⟨Q,hQ,rfl⟩ := (mem b).mp hb
    have pos := mul_pos (bracketPos (ev z P)) (bracketPos (ev z Q))
    rw [normDet,abs_div,abs_of_pos pos,div_mul_eq_mul_div,div_le_iff₀ pos,← mul_assoc]
    exact bound _ hP _ hQ
  obtain ⟨d,e,eq,h⟩ := pivot A _ _ (Real.exp_pos _) hc bd
  refine ⟨d,e,eq,fun P hp v hv => ?_⟩
  have ht : |dot (row z P) v| ≤ C := by
    have hu := h (row z P) ((mem _).mpr ⟨P,hp,rfl⟩)
    rcases hv with rfl|rfl
    · exact hu.1
    exact hu.2
  rwa [normDot,abs_div,abs_of_pos (bracketPos _),div_le_iff₀ (bracketPos _)] at ht

/-- A closed parameter box including the limiting scale. The exponents have
discrete topology. The index for the scale is available even for an empty list. -/
def Lifts (W : Plane → ℝ) (L : Family) (C : ℝ) (N : ℕ) : Prop :=
  ∀ z : Plane, ∃ (d e : Dir) (s : ℝ), |s| ≤ C ∧ W z = |d.1*e.2-d.2*e.1| * s ∧
    ∀ P, member L P → ∀ v, v = d ∨ v = e →
      ∃ (c a b : ℝ) (m n : ℕ), |c| ≤ C ∧ |a| ≤ C ∧ |b| ≤ C ∧
        m ≤ N ∧ n ≤ N ∧ Germ P z v c a b m n

theorem compactify {S : Surface} {L : Family} {C : ℝ} {N : ℕ}
    (h : Lifts S.omega.W L C N) : Nonempty (LogCharts S L) := by
  let B := {r : ℝ // r ∈ Set.Icc (-C) C}
  let I := B × B × B × Fin (N+1) × Fin (N+1)
  refine ⟨⟨I,⟨fun i => i.1.val,by dsimp only [I,B]; fun_prop⟩,⟨fun i => i.1.val,by dsimp only [I,B]; fun_prop⟩,
    ⟨fun i => i.2.1.val,by dsimp only [I,B]; fun_prop⟩,⟨fun i => i.2.2.1.val,by dsimp only [I,B]; fun_prop⟩,
    ⟨fun i => i.2.2.2.1.val,by dsimp only [I,B]; fun_prop⟩,⟨fun i => i.2.2.2.2.val,by dsimp only [I,B]; fun_prop⟩,?_⟩⟩
  intro z
  obtain ⟨d,e,s,hs,eq,hg⟩ := h z
  let u : B := ⟨s,abs_le.mp hs⟩
  refine ⟨d,e,(u,u,u,0,0),eq,fun P hp v hv => ?_⟩
  obtain ⟨c,a,b,m,n,hc,ha,hb,hm,hn,g⟩ := hg P hp v hv
  exact ⟨(⟨c,abs_le.mp hc⟩,⟨a,abs_le.mp ha⟩,⟨b,abs_le.mp hb⟩,
    ⟨m,Nat.lt_succ_of_le hm⟩,⟨n,Nat.lt_succ_of_le hn⟩),g⟩

private theorem boundedGerm {P : Pol} {z : Plane} {v : Dir} {C : ℝ} (hc : 1 ≤ C)
    (h : |Count62.slope P z v| ≤ C * bracket (ev z P)) :
    ∃ (c a b : ℝ) (m n : ℕ), |c| ≤ C ∧ |a| ≤ C ∧ |b| ≤ C ∧
      m ≤ 1 ∧ n ≤ 1 ∧ Germ P z v c a b m n := by
  have h0 : |(0:ℝ)| ≤ C := by rw [abs_zero]; exact zero_le_one.trans hc
  rcases le_or_gt |ev z P| 1 with hP|hP
  · rw [bracket,max_eq_left hP,mul_one] at h
    exact ⟨_,0,0,0,0,h,h0,h0,by decide,by decide,Or.inl (alongDeriv P z v)⟩
  rw [bracket,max_eq_right hP.le] at h
  let f := along P z v
  have hne : f 0 ≠ 0 := by
    rw [show f 0 = ev z P from alongZero _ _ _]
    exact abs_pos.mp (zero_lt_one.trans hP)
  have hd : HasDerivAt f (Count62.slope P z v) 0 := alongDeriv P z v
  refine ⟨0,-Count62.slope P z v / ev z P,0,1,0,h0,?_,h0,le_rfl,by decide,Or.inr
    ⟨fun _ => 1,fun t => (f t)⁻¹,fun _ => 1,?_,?_,?_,?_⟩⟩
  · rwa [abs_div,abs_neg,div_le_iff₀ (zero_lt_one.trans hP)]
  · simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  · convert hd.inv hne using 1
    rw [← alongZero P z v]
    change (f 0)⁻¹ * (-Count62.slope P z v / f 0) = _
    field_simp
  · simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  · filter_upwards [hd.continuousAt.eventually_ne hne] with t ht
    simpa only [pow_one,pow_zero,one_mul,mul_one] using mul_inv_cancel₀ ht

theorem ofMinors {S : Surface} {L : Family} (h : Minors S.omega.W L) :
    Nonempty (LogCharts S L) := by
  obtain ⟨C,hc,bound⟩ := h
  apply compactify (C := C) (N := 1)
  intro z
  obtain ⟨d,e,eq,h⟩ := directions (S := S) hc z (bound z)
  refine ⟨d,e,1,by rwa [abs_one],?_,fun P hp v hv => boundedGerm hc (h _ hp v hv)⟩
  change S.omega.W z = |det d e| * 1
  rw [eq,mul_one,abs_of_pos (show 0 < S.omega.W z from Real.exp_pos _)]

theorem criterion (S : Surface) (L : Family) :
    Nonempty (LogCharts S L) ↔ Minors S.omega.W L := by
  refine ⟨?_,ofMinors⟩
  rintro ⟨A⟩
  let U := L.map Prod.fst ++ L.map Prod.snd
  let V := U.flatMap fun p => U.map fun q => (p,q)
  have mem (P : Pol) : P ∈ U ↔ member L P := List.mem_append
  have all (P Q : Pol) (hp : member L P) (hq : member L Q) : (P,Q) ∈ V :=
    List.mem_flatMap.mpr ⟨P,(mem P).mpr hp,List.mem_map.mpr ⟨Q,(mem Q).mpr hq,rfl⟩⟩
  have sub (P : Pol) (hp : member V P) : member L P := by
    rcases hp with hp|hp
    · obtain ⟨p,hh,rfl⟩ := List.mem_map.mp hp
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hh
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
      exact (mem a).mp ha
    obtain ⟨p,hh,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hh
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact (mem b).mp hb
  let A' : LogCharts S V := { A with
    lift := fun z => by
      obtain ⟨d,e,i,w,g⟩ := A.lift z
      exact ⟨d,e,i,w,fun P hp => g P (sub P hp)⟩ }
  obtain ⟨C,hc,hw⟩ := wedge A'
  exact ⟨C,hc,fun z P hp Q hq => hw z (P,Q) (all P Q hp hq)⟩

theorem rankOne (S : Surface) (L : Family)
    (h : ∀ P, member L P → ∀ Q, member L Q → jac P Q = 0) : Nonempty (LogCharts S L) := by
  refine ofMinors ⟨1,le_rfl,fun z P hp Q hq => ?_⟩
  rw [h P hp Q hq,map_zero,abs_zero,zero_mul,one_mul]
  exact mul_nonneg (bracketPos _).le (bracketPos _).le

theorem repeats (S : Surface) (P : Pol) : Nonempty (LogCharts S [(P,P),(P,P)]) := by
  apply rankOne
  simp [member,jac,mul_comm]

theorem empty (S : Surface) : Nonempty (LogCharts S []) := by
  apply rankOne
  simp [member]

section Crossing
/-! On a two-axis chart the fields below pull (P,0) and (0,Q) back
through the actual derivative of (P,Q). S=1/P and T=1/Q vanish at
infinity. They are common to every monomial in the list. -/

private theorem inverseAxis {P : Pol} {z : Plane} {v : Dir} {a : ℝ}
    (hp : ev z P ≠ 0) (h : Count62.slope P z v = -(ev z P * a)) :
    HasDerivAt (fun t => (along P z v t)⁻¹) ((along P z v 0)⁻¹ * a) 0 := by
  have hn : along P z v 0 ≠ 0 := by rwa [alongZero]
  convert (alongDeriv P z v).inv hn using 1
  rw [h,alongZero]
  field_simp

theorem crossingGerm (P Q : Pol) (m n : ℕ) (z : Plane) (v : Dir) (a b : ℝ)
    (hp : ev z P ≠ 0) (hq : ev z Q ≠ 0)
    (dp : Count62.slope P z v = -(ev z P * a)) (dq : Count62.slope Q z v = -(ev z Q * b)) :
    Germ (P^m * Q^n) z v 0 a b m n := by
  have ep : along P z v 0 ≠ 0 := by rwa [alongZero]
  have eq : along Q z v 0 ≠ 0 := by rwa [alongZero]
  refine Or.inr ⟨fun _ => 1,fun t => (along P z v t)⁻¹,fun t => (along Q z v t)⁻¹,
    by simpa using hasDerivAt_const (0:ℝ) (1:ℝ),inverseAxis hp dp,inverseAxis hq dq,?_⟩
  filter_upwards [(alongDeriv P z v).continuousAt.eventually_ne ep,
    (alongDeriv Q z v).continuousAt.eventually_ne eq] with t ht hu
  have e : along (P^m * Q^n) z v t = along P z v t ^ m * along Q z v t ^ n := by
    simp only [along,map_mul,map_pow]
  rw [e,one_mul,inv_pow,inv_pow,mul_mul_mul_comm,
    mul_inv_cancel₀ (pow_ne_zero _ ht),mul_inv_cancel₀ (pow_ne_zero _ hu),one_mul]

private theorem boundedPowers (P Q : Pol) (U : List Pol)
    (h : ∀ R ∈ U, ∃ m n : ℕ, R = P^m * Q^n) :
    ∃ N : ℕ, ∀ R ∈ U, ∃ m n : ℕ, m ≤ N ∧ n ≤ N ∧ R = P^m * Q^n := by
  induction U with
  | nil => exact ⟨0,by simp⟩
  | cons R U ih =>
    obtain ⟨m,n,hr⟩ := h R (List.mem_cons_self ..)
    obtain ⟨N,hu⟩ := ih fun T ht => h T (List.mem_cons_of_mem _ ht)
    refine ⟨m+n+N,fun T ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨m,n,by omega,by omega,hr⟩
    obtain ⟨i,j,hi,hj,e⟩ := hu T ht
    exact ⟨i,j,by omega,by omega,e⟩

theorem axisLifts (P Q : Pol) (L : Family) (hj : jac P Q = 1)
    (hn : ∀ z, ev z P ≠ 0 ∧ ev z Q ≠ 0)
    (powers : ∀ R, member L R → ∃ m n : ℕ, R = P^m * Q^n) :
    ∃ N : ℕ, ∀ (W : Plane → ℝ) (C : ℝ), 1 ≤ C →
      (∀ z, |W z| ≤ |ev z P * ev z Q| * C) → Lifts W L C N := by
  obtain ⟨N,hnm⟩ := boundedPowers P Q (L.map Prod.fst ++ L.map Prod.snd)
    (fun R h => powers R (List.mem_append.mp h))
  refine ⟨N,fun W C hc hw z => ?_⟩
  obtain ⟨hp,hq⟩ := hn z
  have hd : ev z (dx P)*ev z (dy Q)-ev z (dy P)*ev z (dx Q) = 1 := by
    simpa only [jac,map_sub,map_mul,map_one] using congrArg (ev z) hj
  let d : Dir := (ev z P * ev z (dy Q),-ev z P * ev z (dx Q))
  let e : Dir := (-ev z Q * ev z (dy P),ev z Q * ev z (dx P))
  have eq : d.1*e.2-d.2*e.1 = ev z P * ev z Q := by
    dsimp only [d,e]
    linear_combination ev z P * ev z Q * hd
  have pos := abs_pos.mpr (mul_ne_zero hp hq)
  refine ⟨d,e,W z / |ev z P * ev z Q|,?_,?_,fun R hr v hv => ?_⟩
  · rw [abs_div,abs_abs,div_le_iff₀ pos,mul_comm C]
    exact hw z
  · rw [eq,mul_div_cancel₀ _ pos.ne']
  obtain ⟨m,n,hm,hn',rfl⟩ := hnm R (List.mem_append.mpr hr)
  have h0 : |(0:ℝ)| ≤ C := by rw [abs_zero]; exact zero_le_one.trans hc
  have h1 : |(-1:ℝ)| ≤ C := by rwa [abs_neg,abs_one]
  rcases hv with rfl|rfl
  · refine ⟨0,-1,0,m,n,h0,h1,h0,hm,hn',crossingGerm P Q m n z _ _ _ hp hq ?_ ?_⟩
    · dsimp only [Count62.slope,d]; linear_combination ev z P * hd
    · dsimp only [Count62.slope,d]; ring
  refine ⟨0,0,-1,m,n,h0,h0,h1,hm,hn',crossingGerm P Q m n z _ _ _ hp hq ?_ ?_⟩
  · dsimp only [Count62.slope,e]; ring
  · dsimp only [Count62.slope,e]; linear_combination ev z Q * hd

theorem crossing (S : Surface) (P Q : Pol) (L : Family) (hj : jac P Q = 1)
    (hn : ∀ z, ev z P ≠ 0 ∧ ev z Q ≠ 0)
    (powers : ∀ R, member L R → ∃ m n : ℕ, R = P^m * Q^n)
    (scale : ∃ C : ℝ, 1 ≤ C ∧ ∀ z, S.omega.W z ≤ |ev z P * ev z Q| * C) :
    Nonempty (LogCharts S L) := by
  obtain ⟨N,h⟩ := axisLifts P Q L hj hn powers
  obtain ⟨C,hc,hb⟩ := scale
  refine compactify (h _ C hc (fun z => ?_))
  rw [abs_of_pos (show 0 < S.omega.W z from Real.exp_pos _)]
  exact hb z

/-- Actual translated axes. Neither vanishes at an integer point. -/
def u : Pol := x + MvPolynomial.C (1/2 : K)
def w : Pol := y + MvPolynomial.C (1/2 : K)

theorem axisValues (z : Plane) : ev z u = (z.1:ℝ)+1/2 ∧ ev z w = (z.2:ℝ)+1/2 := by
  have half : ev z (MvPolynomial.C (1/2 : K)) = 1/2 := by
    unfold ev
    rw [MvPolynomial.eval₂Hom_C,map_div₀,map_one,map_ofNat]
  rw [u,w,map_add,map_add,half]
  simp [ev,x,y]

theorem axes : jac u w = 1 ∧ ∀ z, ev z u ≠ 0 ∧ ev z w ≠ 0 := by
  have shift (n : ℤ) : (n:ℝ) + 1 / 2 ≠ 0 := by
    intro e
    have : (2:ℤ) * n + 1 = 0 := by exact_mod_cast (show (2:ℝ) * n + 1 = 0 by linarith)
    omega
  constructor
  · simp [jac,u,w,dx,dy,x,y,MvPolynomial.pderiv_X]
  intro z
  rw [(axisValues z).1,(axisValues z).2]
  exact ⟨shift z.1,shift z.2⟩

/-- A simultaneous, nondegenerate rank-two test with arbitrarily large
inverse orders. The exact product metric gives scale one on this chart. -/
theorem crossingTest (m n : ℕ) :
    ∃ N, Lifts (fun z => |ev z u * ev z w|)
      [(u,w),(u^m*w^n,w^n*u^m),(u,w)] 1 N := by
  obtain ⟨N,h⟩ := axisLifts u w [(u,w),(u^m*w^n,w^n*u^m),(u,w)] axes.1 axes.2 (by
    intro P hp
    have hu : ∃ i j : ℕ, u = u^i*w^j := ⟨1,0,by simp⟩
    have hw : ∃ i j : ℕ, w = u^i*w^j := ⟨0,1,by simp⟩
    simp only [member,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl|rfl|rfl)|(rfl|rfl|rfl))
    · exact hu
    · exact ⟨m,n,rfl⟩
    · exact hu
    · exact hw
    · exact ⟨m,n,mul_comm _ _⟩
    · exact hw)
  exact ⟨N,h _ 1 le_rfl (by simp)⟩

theorem corner :
    Tendsto (fun k : ℕ => ((ev ((k:ℤ),(k:ℤ)) u)⁻¹, (ev ((k:ℤ),(k:ℤ)) w)⁻¹))
      atTop (𝓝 ((0,0) : ℝ × ℝ)) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ) + 1/2) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) (fun _ => by linarith)
      tendsto_natCast_atTop_atTop
  simpa [fun z => (axisValues z).1,fun z => (axisValues z).2] using h.inv_tendsto_atTop.prodMk_nhds h.inv_tendsto_atTop
end Crossing

section Consumer

/-- One exceptional equation for the whole list. No common equation
across different lists is requested or implied. -/
theorem fromMinors (cap : Capture)
    (supply : ∀ L : Family, ∃ S : Surface, Minors S.omega.W L) : Simultaneous := by
  intro L η he
  obtain ⟨S,h⟩ := supply L
  obtain ⟨B,A,hB,ha,lo⟩ := inverseWeight cap S he
  obtain ⟨D,hd,hi⟩ := wedge (Classical.choice (ofMinors h))
  refine ⟨B,D*A,hB,one_le_mul_of_one_le_of_one_le hd ha,?_⟩
  intro z off p hp
  have hw : 0 < S.omega.W z := Real.exp_pos _
  have hu := hi z p hp
  unfold Estimate
  calc
    _ = (|ev z (jac p.1 p.2)| * S.omega.W z) * (S.omega.W z)⁻¹ := by
      rw [mul_inv_cancel_right₀ hw.ne']
    _ ≤ D * bracket (ev z p.1) * bracket (ev z p.2) * (A * H z ^ η) :=
      mul_le_mul hu (lo z off) (by positivity) ((by positivity : 0 ≤
        |ev z (jac p.1 p.2)| * S.omega.W z).trans hu)
    _ = _ := by ring

def Endgame (r : Orbits63.Realization) : Prop := ∀ L T o x,
  (r L T o).2.valid x → x.free →
    ∃ S : Surface, S.base = x.G ∧ S.projectivePlane = Origin62.model.X ∧
      HEq S.projection x.projection ∧ Minors S.omega.W L

theorem onHistory (r : Orbits63.Realization) (h : Endgame r) : Construction := by
  apply Orbits63.construct r
  intro L T o a ha hf
  obtain ⟨S,hg,hp,he,hm⟩ := h L T o a ha hf
  exact ⟨S,hg,hp,he,ofMinors hm⟩

theorem oneCut (cap : Capture) (r : Orbits63.Realization) (h : Endgame r) : Simultaneous :=
  Count62.simultaneous cap (onHistory r h)

theorem application (tv : TVSpec) (geo : Seat54.Geometry) (r : Orbits63.Realization)
    (h : Endgame r) (tail : ArithmeticTail) : PolynomialValues.Statement :=
  Count62.application tv geo (onHistory r h) tail
end Consumer
end LogCharts64
end

/-! Quantifier test for the common counting surface. -/
noncomputable section
namespace LogCharts64
open Count62 Row27 Filter
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open scoped Classical
set_option maxHeartbeats 1600000

def cusp (k : ℕ) : Pol := x^2 - (k:Pol)^2 * y^3
def ray (k n : ℕ) : Plane := ((k:ℤ) * (n:ℤ)^6,(n:ℤ)^4)

theorem cuspJac (k : ℕ) : jac (cusp k) y = 2*x := by
  simp [jac,cusp,dx,dy,x,y,MvPolynomial.pderiv_X]

/-- An entire tail on each scaled cusp. At k=1 this tests exactly
(n^6,n^4) with exponent 1/6. -/
theorem badRay (k : ℕ) (hk : 1 ≤ k) (C : ℝ) (n : ℕ) (hn : 2 ≤ (n:ℝ)) (hc : C < n) :
    ¬ Estimate (cusp k) y (1/6) C (ray k n) := by
  have pk : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk' : 0 < (k:ℝ) := zero_lt_one.trans_le pk
  have hn' : 0 < (n:ℝ) := by linarith
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have ex : ev (ray k n) x = k * (n:ℝ)^6 := by simp [ev,x,ray]
  have ey : ev (ray k n) y = (n:ℝ)^4 := by simp [ev,y,ray]
  have ep : ev (ray k n) (cusp k) = 0 := by
    rw [cusp,map_sub,map_mul,map_pow,map_pow,map_natCast,map_pow,ex,ey]
    ring
  have eh : H (ray k n) = (k:ℝ)*n^6 := by
    have a : ((ray k n).1:ℝ) = k*(n:ℝ)^6 := by simp [ray]
    have b : ((ray k n).2:ℝ) = (n:ℝ)^4 := by simp [ray]
    have ax := le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)^6) pk
    rw [H,a,b,abs_of_pos (by positivity),abs_of_pos (by positivity),
      max_eq_left ((pow_le_pow_right₀ h1 (by decide : 4 ≤ 6)).trans ax),
      max_eq_right (hn.trans ((le_self_pow₀ h1 (by decide : 6 ≠ 0)).trans ax))]
  have er : H (ray k n) ^ ((1:ℝ)/6) ≤ k*n := by
    calc
      _ ≤ ((k * (n:ℝ))^6) ^ ((1:ℝ)/6) := by
        apply Real.rpow_le_rpow (Hpos _).le _ (by norm_num)
        rw [eh,mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ pk (by decide)) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
  rw [Estimate,cuspJac,map_mul,map_ofNat,ex,ep,ey,bracket,bracket,abs_zero,
    max_eq_left zero_le_one,mul_one,abs_of_pos (by positivity),abs_of_pos (by positivity),
    max_eq_right (one_le_pow₀ h1)]
  apply not_le_of_gt
  have hp := Real.rpow_pos_of_pos (Hpos (ray k n)) ((1:ℝ)/6)
  calc
    _ < n * H (ray k n) ^ ((1:ℝ)/6) * (n:ℝ)^4 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc hp) (by positivity)
    _ ≤ n * (k*n:ℝ) * (n:ℝ)^4 := by gcongr
    _ < _ := by
      rw [show (n:ℝ) * (k*n) * n^4 = k*(n:ℝ)^6 by ring]
      exact lt_mul_of_one_lt_left (by positivity) (by norm_num)

theorem uncut (C : ℝ) : ∃ n : ℕ, 2 ≤ n ∧
    ¬ Estimate (x^2-y^3) y (1/6) C ((n:ℤ)^6,(n:ℤ)^4) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 C)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  refine ⟨n,by exact_mod_cast ha.le,?_⟩
  simpa [ray,cusp] using badRay 1 le_rfl C n ha.le hb

section Density
open Polynomial

private theorem fullRay (B : BinaryPolynomial) (k : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, integerEvaluation B (ray k n) = 0) (t : ℚ) :
    MvPolynomial.eval ![(k:ℚ)*t^6,t^4] B = 0 := by
  have e : MvPolynomial.eval₂ C ![C (k:ℚ)*X^6,X^4] B = (0 : ℚ[X]) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨n,hn,ha⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a))).exists
    refine ⟨(n:ℚ),?_,ha⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [specialize]
    simpa [integerEvaluation,evaluation,ray] using hn
  have a := congrArg (Polynomial.eval t) e
  rw [specialize] at a
  simpa using a

theorem denseRays (B : BinaryPolynomial) (T : Set ℕ) (hi : T.Infinite)
    (h : ∀ k ∈ T, ∀ᶠ n : ℕ in atTop, integerEvaluation B (ray k n) = 0) : B = 0 := by
  let Y : Set ℚ := {y | ∃ t : ℚ, 1 ≤ t ∧ y = t^4}
  have hy : Y.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    let b := max 1 (a+1)
    have hb : 1 ≤ b := le_max_left _ _
    exact ⟨b^4,⟨b,hb,rfl⟩,(lt_of_lt_of_le (by linarith : a < a+1)
      (le_max_right 1 (a+1))).trans_le (le_self_pow₀ hb (by decide))⟩
  apply MvPolynomial.funext_set (fun _ => Y) (fun _ => hy)
  intro p hp
  obtain ⟨t,ht,et⟩ := show p 1 ∈ Y from hp 1 (Set.mem_univ _)
  have eq : MvPolynomial.eval₂ C ![X,C (t^4)] B = (0 : ℚ[X]) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun k : ℕ => (k:ℚ)*t^6) :=
      fun i j e => Nat.cast_injective (mul_right_cancel₀ (by positivity : t^6 ≠ 0) e)
    apply (hi.image inj.injOn).mono
    rintro _ ⟨k,hk,rfl⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [specialize,eval_X,eval_C,eval_zero]
    exact fullRay B k (h k hk) t
  have a := congrArg (Polynomial.eval (p 0)) eq
  have ep : ![p 0,t^4] = p := by funext i; fin_cases i <;> simp [et]
  rw [specialize,eval_X,eval_C,ep,eval_zero] at a
  exact a.trans (map_zero _).symm
end Density

theorem finiteOnFixedSurface (cap : Capture) (S : Surface) :
    {k : ℕ | 1 ≤ k ∧ Nonempty (LogCharts S [(cusp k,y)])}.Finite := by
  obtain ⟨B,A,hB,_,lo⟩ := inverseWeight cap S (by norm_num : (0:ℝ) < 1/6)
  by_contra infinite
  apply hB
  apply denseRays B _ infinite
  rintro k ⟨hk,⟨charts⟩⟩
  obtain ⟨D,_,hi⟩ := wedge charts
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 2 (D*A)))]
    with n hn
  obtain ⟨hn2,hc⟩ := max_lt_iff.mp hn
  by_contra off
  apply badRay k hk (D*A) n hn2.le hc
  let z := ray k n
  have hw : 0 < S.omega.W z := Real.exp_pos _
  have hu := hi z (cusp k,y) (List.mem_singleton_self _)
  change |ev z (jac (cusp k) y)| * S.omega.W z ≤
    D * bracket (ev z (cusp k)) * bracket (ev z y) at hu
  unfold Estimate
  calc
    _ = (|ev z (jac (cusp k) y)| * S.omega.W z) * (S.omega.W z)⁻¹ :=
      (mul_inv_cancel_right₀ hw.ne' _).symm
    _ ≤ D * bracket (ev z (cusp k)) * bracket (ev z y) * (A * H z ^ ((1:ℝ)/6)) :=
      mul_le_mul hu (lo z off) (by positivity) ((by positivity : 0 ≤
        |ev z (jac (cusp k) y)| * S.omega.W z).trans hu)
    _ = _ := by ring

theorem noFixed (cap : Capture) : ¬ ∃ S : Surface, ∀ L, Nonempty (LogCharts S L) := by
  rintro ⟨S,h⟩
  exact (Set.Ici_infinite (1:ℕ)) ((finiteOnFixedSurface cap S).subset
    (fun k hk => ⟨hk,h _⟩))

end LogCharts64
end

/-! Boundary and polynomial readback for the actual projective-plane twists. -/
noncomputable section
namespace LogPlane64
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta MvPolynomial
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Origin62 Origin62.Twist HomogeneousLocalization Seat58
open scoped Classical nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

theorem boundary : LineOf (Count62.bd model) (L 1) := by
  rw [Orbits63.actualBoundary]
  have ez : Set.range model.base.ι = (Zchart : Set (plane ℚ)) := by
    rw [actualOpen]
    exact congrArg (fun U : (plane ℚ).Opens => (U : Set (plane ℚ))) (Frame.range (std 2))
  change LineOf (vanishing (X := plane ℚ) (Set.range model.base.ι)ᶜ) (L 1)
  erw [ez]
  refine ⟨lineBundle 1,global (isHomogeneous_X ℚ (2 : Fin 3)),?_⟩
  intro x
  obtain ⟨i,y,rfl⟩ := (coordCover ℚ).exists_eq x
  change Fin 3 at i
  change PrimeSpectrum (Bi ℚ) at y
  let F : Frame ℚ := std i
  have hm : F.embed y ∈ (patch F.embed).val := by
    rw [show (patch F.embed).val = F.embed.opensRange from F.embed.image_top_eq_opensRange]
    exact Scheme.Hom.mem_opensRange.mpr ⟨y,rfl⟩
  refine ⟨readAt 1 F _ (onOpen F y),?_⟩
  change idealAt _ (F.embed y) =
    Ideal.span {readAt 1 F _ (onOpen F y) (atPt (U := ⊤) _ trivial
      (global (isHomogeneous_X ℚ (2 : Fin 3))))} ∧ _
  erw [patchRead F y (isHomogeneous_X ℚ (2 : Fin 3)) hm]
  have hz : F.d (X 2) = 1 ∨ ∃ j, F.d (X 2) = X j := by
    unfold F
    fin_cases i
    · exact .inr ⟨1,(std (R := ℚ) 0).var 1⟩
    · exact .inr ⟨1,(std (R := ℚ) 1).var 1⟩
    · exact .inl (std (R := ℚ) 2).unit
  let a := onPatch F.embed (F.d (X 2))
  have ha : (Ideal.span {a}).IsRadical := by
    rcases hz with h|⟨j,h⟩
    · rw [show a = 1 by unfold a; rw [h,map_one],Ideal.span_singleton_one]
      exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)
    have hp : Prime a := by unfold a; rw [h,MulEquiv.prime_iff]; exact X_prime
    exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical
  refine ⟨principalBoundary (patch F.embed) Zchart a ha (zOpen F) _ hm,?_⟩
  let _ := integralPlane (R := ℚ)
  apply mem_nonZeroDivisors_of_ne_zero
  intro he
  have e := compat F.embed y hm (F.d (X 2))
  erw [he,map_zero] at e
  have inj := IsLocalization.injective (Localization.AtPrime y.asIdeal) (M := y.asIdeal.primeCompl)
    (show y.asIdeal.primeCompl ≤ nonZeroDivisors (Bi ℚ) from fun z hz =>
      mem_nonZeroDivisors_of_ne_zero (fun e => hz (e.symm ▸ y.asIdeal.zero_mem)))
  have hn := inj (e.symm.trans (map_zero _).symm)
  rcases hz with h|⟨j,h⟩
  · exact one_ne_zero (h.symm.trans hn)
  exact X_ne_zero j (h.symm.trans hn)

private def η : S := (show ProjectiveSpectrum (gr ℚ) from
  ⟨⊥,by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,by
    intro h
    exact X_ne_zero (0 : Fin 3) (R := ℚ)
      (h (HomogeneousIdeal.mem_irrelevant_of_mem (gr ℚ) Nat.one_pos
        (isHomogeneous_X ℚ (0 : Fin 3))))⟩)

private theorem eta_mem (i : Fin 3) : η ∈ (std (R := ℚ) i).U :=
  (Proj.mem_basicOpen _ _ _).mpr (X_ne_zero i)

local instance eta_prime : η.asHomogeneousIdeal.toIdeal.IsPrime := η.isPrime

private theorem faithful : Function.Injective (poly η) :=
  IsLocalization.injective (A η) (M := η.asHomogeneousIdeal.toIdeal.primeCompl)
    (show η.asHomogeneousIdeal.toIdeal.primeCompl ≤ nonZeroDivisors (Tri ℚ) from fun _ hz =>
      mem_nonZeroDivisors_of_ne_zero (fun e => hz (e.symm ▸ η.asHomogeneousIdeal.toIdeal.zero_mem)))

private theorem fraction (F : Frame ℚ) (a : Γ(S,F.U)) :
    ∃ k : ℕ, ∃ p : Tri ℚ, p.IsHomogeneous k ∧ ∀ x (h : x ∈ F.U),
      Twist.value F.U x h a * poly x F.H ^ k = poly x p := by
  let e := F.U.topIso.symm ≪≫ (Scheme.Γ.mapIso F.iso.op) ≪≫ Scheme.ΓSpecIso (.of (Bi ℚ))
  obtain ⟨b,hb⟩ := F.surjective (e.hom.hom a)
  have he : (Proj.awayToSection (gr ℚ) F.H).hom b = a := by
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom.hom (_ : Γ(S,F.U)) = e.hom.hom a
    have t : Proj.awayToSection (gr ℚ) F.H ≫ e.hom = CommRingCat.ofHom F.read := by
      change _ ≫ F.U.topIso.inv ≫ F.iso.hom.appTop ≫ _ = _
      erw [← Category.assoc,← Category.assoc]
      change (F.form ≫ F.iso.hom.appTop) ≫ _ = _
      rw [Frame.pullForm,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t) b).trans hb
  obtain ⟨k,p,hp,rfl⟩ := Away.mk_surjective (gr ℚ) F.lin b
  have hh : p.IsHomogeneous k := by simpa [smul_eq_mul] using hp
  rw [← he]
  exact ⟨k,p,hh,ratio_val F hh⟩

/-- Homogeneous numerator after clearing the denominator on a whole patch. -/
private theorem clear {n : ℕ} (s : M n ⊤) (i : Fin 3) :
    ∃ k : ℕ, ∃ p : Tri ℚ, p.IsHomogeneous k ∧ ∀ x : S, x ∈ (std (R := ℚ) i).U →
      s.val ⟨x,trivial⟩ * poly x (X i)^k = poly x (p*X i^n) := by
  let F : Frame ℚ := std i
  obtain ⟨a,ha⟩ := (bij n F (le_refl F.U)).surjective (restrict le_top s)
  obtain ⟨k,p,hp,h⟩ := fraction F a
  refine ⟨k,p,hp,fun x hx => ?_⟩
  have ht : Twist.value F.U x hx a * poly x (X i) ^ n = s.val ⟨x,trivial⟩ :=
    congrArg (fun z : M n F.U => z.val ⟨x,hx⟩) ha
  rw [← ht,mul_right_comm,show poly x (X i) = poly x F.H from rfl,h x hx,map_mul,map_pow]
  rfl

private theorem coprime (p : Tri ℚ) (k l : ℕ)
    (h : (X 0)^k ∣ p * (X 1)^l) : (X 0)^k ∣ p := by
  have prime : Prime (X 0 : Tri ℚ) := X_prime
  have no : ¬ (X 0 : Tri ℚ) ∣ X 1 := by
    rintro ⟨q,hq⟩
    have e := congrArg (MvPolynomial.eval ![(0:ℚ),1,0]) hq
    simp at e
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have a := (dvd_pow_self (X 0) (Nat.succ_ne_zero k)).trans h
    obtain ⟨q,rfl⟩ := (prime.dvd_or_dvd a).resolve_right (fun b => no (prime.dvd_of_dvd_pow b))
    rw [pow_succ',mul_assoc] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih q ((mul_dvd_mul_iff_left prime.ne_zero).mp h))

private theorem polynomial {n : ℕ} (s : M n ⊤) :
    ∃ p : Tri ℚ, p.totalDegree ≤ n ∧ s.val ⟨η,trivial⟩ = poly η p := by
  obtain ⟨k,p,hp,h⟩ := clear s 0
  obtain ⟨l,q,_,g⟩ := clear s 1
  have e : (p * X 0 ^ n) * X 1 ^ l = (q * X 1 ^ n) * X 0 ^ k := by
    apply faithful
    rw [map_mul,map_mul (poly η) (q * _),← h η (eta_mem 0),← g η (eta_mem 1),
      map_pow,map_pow,mul_right_comm]
  obtain ⟨r,hr⟩ := coprime (p * X 0 ^ n) k l (e.symm ▸ dvd_mul_left _ _)
  refine ⟨r,?_,?_⟩
  · by_cases hn : r = 0
    · simp [hn]
    have np : p ≠ 0 := by
      intro z
      exact mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hn (hr.symm.trans (by rw [z,zero_mul]))
    have a := congrArg MvPolynomial.totalDegree hr
    rw [totalDegree_mul_of_isDomain np (pow_ne_zero _ (X_ne_zero _)),
      totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) hn,
      totalDegree_X_pow,totalDegree_X_pow] at a
    have b := hp.totalDegree_le
    omega
  · have t := h η (eta_mem 0)
    rw [hr,map_mul,map_pow,mul_comm (poly η (X 0)^k)] at t
    exact ((unit (std 0) η (eta_mem 0)).pow k).mul_left_inj.mp t

private theorem vanishes {n : ℕ} (s : M n ⊤)
    (h : s.val ⟨η,trivial⟩ = 0) : s = 0 := by
  apply Subtype.ext
  funext y
  obtain ⟨x,_⟩ := y
  obtain ⟨i,z,rfl⟩ := (coordCover ℚ).exists_eq x
  change Fin 3 at i
  let F : Frame ℚ := std i
  obtain ⟨k,p,_,hp⟩ := clear s i
  have t := hp η (eta_mem i)
  rw [h,zero_mul] at t
  have eq : p * X i ^ n = 0 := faithful (t.symm.trans (map_zero _).symm)
  have a := hp (F.embed z) (onOpen F z)
  rw [eq,map_zero] at a
  change s.val ⟨F.embed z,trivial⟩ = 0
  apply ((unit F _ (onOpen F z)).pow k).mul_left_inj.mp
  rw [zero_mul]
  exact a

abbrev Sec (n : ℕ) := Γ(L n,⊤)
local instance rats (n : ℕ) : Module ℚ (Sec n) := globals model.π (L n)
private def polyRead (n : ℕ) : Sec n →+ Tri ℚ where
  toFun s := (polynomial (n := n) s).choose
  map_zero' := by
    apply faithful
    exact (polynomial (n := n) 0).choose_spec.2.symm.trans (map_zero _).symm
  map_add' s t := by
    apply faithful
    rw [map_add,← (polynomial (n := n) s).choose_spec.2,← (polynomial (n := n) t).choose_spec.2,
      ← (polynomial (n := n) (s+t)).choose_spec.2]
    rfl

theorem finiteSections (n : ℕ) : Module.Finite ℚ (Sec n) := by
  let f := (polyRead n).toRatLinearMap
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro s hs
    apply vanishes (n := n)
    have h := (polynomial (n := n) s).choose_spec.2
    change (polynomial (n := n) s).choose = 0 at hs
    rw [hs,map_zero] at h
    exact h
  let U := restrictTotalDegree (Fin 3) ℚ n
  have hu : ∀ s, f s ∈ U := fun s =>
    (mem_restrictTotalDegree _ _ _).mpr (polynomial (n := n) s).choose_spec.1
  exact Module.Finite.of_injective (f.codRestrict U hu) (fun a b h => hi (congrArg Subtype.val h))

def readback (n : ℕ) : Sec n →ₗ[ℚ] BinaryPolynomial :=
  ((infinity ℚ).d.toAddMonoidHom.comp (polyRead n)).toRatLinearMap

theorem readHomogeneous {n : ℕ} {p : Tri ℚ} (hp : p.IsHomogeneous n) :
    readback n (global hp) = (infinity ℚ).d p := by
  apply congrArg (infinity ℚ).d
  exact faithful (polynomial (global hp)).choose_spec.2.symm

theorem boxRange (n : ℕ) : Box n ≤ LinearMap.range (readback (2*n)) := by
  intro p hp
  have hd : p.totalDegree ≤ 2*n := by
    apply Finset.sup_le
    intro d h
    rw [weight]
    have a := (mem_restrictDegree _ _ _).mp hp d h
    rw [two_mul]
    exact Nat.add_le_add (a 0) (a 1)
  have hh : (homogeneous p * (X 2)^(2*n-p.totalDegree)).IsHomogeneous (2*n) := by
    have h := (homogeneous_degree p).mul (isHomogeneous_X_pow 2 (2*n-p.totalDegree))
    rwa [Nat.add_sub_of_le hd] at h
  refine ⟨global hh,?_⟩
  rw [readHomogeneous,map_mul,planeRead,map_pow,show (infinity ℚ).d (X 2) = 1 from
    (infinity ℚ).unit,one_pow,mul_one]

theorem split (n : ℕ) :
    Module.Finite ℚ (Sec (2*n)) ∧ ∃ (s : Box n →ₗ[ℚ] Sec (2*n))
      (r : Sec (2*n) →ₗ[ℚ] BinaryPolynomial), ∀ p, r (s p) = p.val := by
  let r := readback (2*n)
  obtain ⟨j,hj⟩ := LinearMap.exists_rightInverse_of_surjective r.rangeRestrict
    r.range_rangeRestrict
  refine ⟨finiteSections _,j.comp (Submodule.inclusion (boxRange n)),r,fun p => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hj (Submodule.inclusion (boxRange n) p))

open scoped TensorProduct
open MonoidalCategory
private def mult {n m : ℕ} {U : S.Opens} (s : M n U) (t : M m U) : M (n+m) U := by
  refine ⟨fun x => s.val x * t.val x,?_⟩
  intro F
  obtain ⟨a,ha⟩ := s.property F
  obtain ⟨b,hb⟩ := t.property F
  refine ⟨a*b,fun x hx hy => ?_⟩
  dsimp only
  rw [ha x hx hy,hb x hx hy,map_mul,pow_add,mul_mul_mul_comm]

private def mulLin (n m : ℕ) (U : S.Opens) :
    M n U →ₗ[Γ(S,U)] M m U →ₗ[Γ(S,U)] M (n+m) U where
  toFun s := {
    toFun := mult s
    map_add' := by
      intro t r
      apply Subtype.ext
      funext y
      exact mul_add (s.val y) (t.val y) (r.val y)
    map_smul' := by
      intro a t
      apply Subtype.ext
      funext y
      exact mul_left_comm (s.val y) (Twist.value U y.val y.property a) (t.val y) }
  map_add' := by
    intro s t
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    funext y
    exact add_mul (s.val y) (t.val y) (r.val y)
  map_smul' := by
    intro a s
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    funext y
    exact mul_assoc (Twist.value U y.val y.property a) (s.val y) (r.val y)

private abbrev μ (n m : ℕ) (U : S.Opens) := TensorProduct.lift (mulLin n m U)

private theorem times_mul (n m : ℕ) (F : Frame ℚ) (U : S.Opens) (a b : Γ(S,U)) :
    μ n m U (times n F U a ⊗ₜ[Γ(S,U)] times m F U b) = times (n+m) F U (a*b) := by
  rw [TensorProduct.lift.tmul]
  apply Subtype.ext
  funext y
  change (Twist.value U y.val y.property a * poly y.val F.H ^ n) *
    (Twist.value U y.val y.property b * poly y.val F.H ^ m) =
    Twist.value U y.val y.property (a*b) * poly y.val F.H ^ (n+m)
  rw [map_mul,pow_add,mul_mul_mul_comm]

private theorem mul_bij (n m : ℕ) (F : Frame ℚ) {U : S.Opens} (h : U ≤ F.U) :
    Function.Bijective (μ n m U) := by
  let e (k : ℕ) := LinearEquiv.ofBijective _ (bij k F h)
  let t := (TensorProduct.congr (e n).symm (e m).symm).trans
    ((TensorProduct.lid Γ(S,U) Γ(S,U)).trans (e (n+m)))
  have he : μ n m U = t.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    obtain ⟨a,rfl⟩ := (e n).surjective a
    obtain ⟨b,rfl⟩ := (e m).surjective b
    change μ n m U (_ ⊗ₜ[Γ(S,U)] _) = t (_ ⊗ₜ[Γ(S,U)] _)
    unfold t
    rw [LinearEquiv.trans_apply,TensorProduct.congr_tmul,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,TensorProduct.lid_tmul,smul_eq_mul]
    exact times_mul n m F U a b
  rw [he]
  exact t.bijective

private abbrev adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
private abbrev after (T : S.Modules) :=
  (PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)).obj (presheaf T)
private abbrev product (n m : ℕ) := (pre n ⊗ pre m :)
private def pair (n m : ℕ) : product n m ⟶ after (L (n+m)) where
  app U := ModuleCat.ofHom (μ n m U.unop)
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change M n U.unop ⊗[Γ(S,U.unop)] M m U.unop at z
    induction z using TensorProduct.inductionOn
    · rfl
    · rename_i x y hx hy
      erw [map_add,map_add,hx,hy]

private abbrev J := Opens.grothendieckTopology S
private theorem surjective (n m : ℕ) : PresheafOfModules.IsLocallySurjective J (pair n m) := by
  constructor
  intro U s x hx
  obtain ⟨i,z,rfl⟩ := (coordCover ℚ).exists_eq x
  let F : Frame ℚ := std i
  let V := U ⊓ F.U
  let j : V ≤ U := inf_le_left
  refine ⟨V,homOfLE j,?_,⟨hx,onOpen F z⟩⟩
  exact (mul_bij n m F (show V ≤ F.U from inf_le_right)).2 (restrict j s)

private theorem injective (n m : ℕ) : PresheafOfModules.IsLocallyInjective J (pair n m) := by
  constructor
  intro U s t e x hx
  obtain ⟨i,z,rfl⟩ := (coordCover ℚ).exists_eq x
  let F : Frame ℚ := std i
  let V := U.unop ⊓ F.U
  let j : V ≤ U.unop := inf_le_left
  refine ⟨V,homOfLE j,?_,⟨hx,onOpen F z⟩⟩
  apply (mul_bij n m F (show V ≤ F.U from inf_le_right)).1
  have h := (pair n m).naturality (homOfLE j).op
  have a := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) s
  have b := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) t
  exact a.trans ((congrArg (restrict (n := n+m) j) e).trans b.symm)

private theorem comparison (n m : ℕ) : Nonempty (tensor (L n) (L m) ≅ L (n+m)) := by
  let f := (adj.homEquiv (product n m) (L (n+m))).symm (pair n m)
  suffices inst : IsIso f by exact ⟨@asIso _ _ _ _ f inst⟩
  apply isIso_of_coyoneda_map_bijective
  intro T
  let _ := surjective n m
  let _ := injective n m
  have ht : Presheaf.IsSheaf J (after T).presheaf := T.isSheaf
  let b := PresheafOfModules.homEquivOfIsLocallyBijective (pair n m) ht
  let a := (SheafOfModules.fullyFaithfulForget S.ringCatSheaf).homEquiv
    (X := L (n+m)) (Y := T)
  let c := adj.homEquiv (product n m) T
  have h : (fun g : L (n+m) ⟶ T => f ≫ g) = fun g => c.symm (b (a g)) := by
    funext g
    apply c.injective
    erw [Equiv.apply_symm_apply]
    unfold c f
    erw [Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply]
    rfl
  erw [h]
  exact c.symm.bijective.comp (b.bijective.comp a.bijective)


private abbrev OX := SheafOfModules.unit S.ringCatSheaf
private def zeroMap : presheaf OX ⟶ presheaf (L 0) where
  app U := ModuleCat.ofHom (R := Γ(S,U.unop)) (X := Γ(S,U.unop)) (Y := M 0 U.unop) (times 0 (std 2) U.unop)
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact natural 0 (std 2) i.unop.le a

private theorem zeroIso : Nonempty (OX ≅ L 0) := by
  have hi : PresheafOfModules.IsLocallyInjective J zeroMap := by
    constructor
    intro U a b h x hx
    change times 0 (std 2) U.unop a = times 0 (std 2) U.unop b at h
    have e : a = b := by
      apply Twist.ext
      intro y hy
      have e' := congrArg (fun t : M 0 U.unop => t.val ⟨y,hy⟩) h
      change Twist.value _ y hy a * _ ^ 0 = Twist.value _ y hy b * _ ^ 0 at e'
      simpa only [pow_zero,mul_one] using e'
    exact ⟨U.unop,𝟙 _,by rw [e]; rfl,hx⟩
  have hs : PresheafOfModules.IsLocallySurjective J zeroMap := by
    constructor
    intro U s x hx
    obtain ⟨i,z,rfl⟩ := (coordCover ℚ).exists_eq x
    let F : Frame ℚ := std i
    let V := U ⊓ F.U
    let j : V ≤ U := inf_le_left
    refine ⟨V,homOfLE j,?_,⟨hx,onOpen F z⟩⟩
    obtain ⟨a,ha⟩ := (bij 0 F (show V ≤ F.U from inf_le_right)).2 (restrict j s)
    refine ⟨a,?_⟩
    change times 0 (std 2) V a = restrict j s
    rw [← ha]
    apply Subtype.ext
    funext y
    change Twist.value _ y.val y.property a * _ ^ 0 = Twist.value _ y.val y.property a * _ ^ 0
    rw [pow_zero,pow_zero]
  let e := PresheafOfModules.homEquivOfIsLocallyBijective zeroMap OX.isSheaf
  let g := e.symm (𝟙 _)
  have l : zeroMap ≫ g = 𝟙 _ := e.apply_symm_apply _
  have r : g ≫ zeroMap = 𝟙 _ := by
    apply (PresheafOfModules.homEquivOfIsLocallyBijective zeroMap (L 0).isSheaf).injective
    erw [PresheafOfModules.homEquivOfIsLocallyBijective_apply,
      PresheafOfModules.homEquivOfIsLocallyBijective_apply,← Category.assoc,l,
      Category.id_comp]
  exact ⟨(SheafOfModules.forget _).preimageIso ⟨zeroMap,g,l,r⟩⟩

abbrev hyp := pb (𝟙 S) (L 1)
private def identityIso : hyp ≅ L 1 := (Scheme.Modules.pullbackId S).app (L 1)

theorem hyperplane : IsLine hyp := by
  intro x
  obtain ⟨U,h,⟨e⟩⟩ := lineBundle 1 x
  exact ⟨U,h,⟨(SheafOfModules.overFunctor S.ringCatSheaf U).mapIso identityIso ≪≫ e⟩⟩

theorem tensorComparison (n : ℕ) : Nonempty (tensorPow hyp n ≅ L n) := by
  induction n with
  | zero => exact zeroIso
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨t⟩ := comparison n 1
    have eq : tensorPow hyp (n+1) = tensor (tensorPow hyp n) hyp :=
      Function.iterate_succ_apply' (fun M => tensor M hyp) n _
    rw [eq]
    let F := SheafOfModules.forget S.ringCatSheaf
    let l : presheaf (tensorPow hyp n) ≅ presheaf (L n) := F.mapIso e
    let r : presheaf hyp ≅ presheaf (L 1) := F.mapIso identityIso
    exact ⟨(PresheafOfModules.sheafification (𝟙 S.ringCatSheaf.obj)).mapIso
      (tensorIso l r) ≪≫ t⟩

theorem actualSections : Count62.Sections model hyp := by
  intro n
  let M := tensorPow hyp (2*n)
  let _ : Module ℚ Γ(M,⊤) := globals (groundMap ℚ) M
  obtain ⟨e⟩ := tensorComparison (2*n)
  let u := (SheafOfModules.forget S.ringCatSheaf).mapIso e
  let a : Γ(M,⊤) →ₗ[ℚ] Sec (2*n) :=
    (show Γ(M,⊤) →+ Sec (2*n) from (u.hom.app (Opposite.op ⊤)).hom.toAddMonoidHom).toRatLinearMap
  let b : Sec (2*n) →ₗ[ℚ] Γ(M,⊤) :=
    (show Sec (2*n) →+ Γ(M,⊤) from (u.inv.app (Opposite.op ⊤)).hom.toAddMonoidHom).toRatLinearMap
  have l (v : Γ(M,⊤)) : b (a v) = v := by
    have eq := congrArg (fun f => PresheafOfModules.Hom.app f (Opposite.op ⊤)) u.hom_inv_id
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) v
  have r (v : Sec (2*n)) : a (b v) = v := by
    have eq := congrArg (fun f => PresheafOfModules.Hom.app f (Opposite.op ⊤)) u.inv_hom_id
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) v
  obtain ⟨fin,s,t,h⟩ := split n
  have finM : Module.Finite ℚ Γ(M,⊤) := Module.Finite.of_injective a (Function.LeftInverse.injective l)
  refine ⟨finM,
    b.comp s,t.comp a,fun v => ?_⟩
  exact (congrArg t (r (s v))).trans (h v)

/-- At the actual projective origin only the canonical witness and the
two integral metric frames (including the sup formula) remain here. -/
def originSurface
    (h : ∃ K, Canonical model.π K)
    (a : Count62.Framed model hyp)
    (ha : ∀ z v, a.norm z v = (Count62.supH z)⁻¹)
    (b : Count62.Framed model (Count62.logL model)) : Count62.Surface where
  base := model
  allPrimes := rfl
  snc := Orbits63.emptyState.snc
  canonical := ⟨h.choose,L 1,h.choose_spec,boundary⟩
  dim := projectiveDim
  projectivePlane := S
  projection := 𝟙 S
  O1 := L 1
  line := hyperplane
  sections := actualSections
  hyp := a
  supMetric := ha
  omega := b

theorem emptyFinish
    (h : ∃ K, Canonical model.π K)
    (a : Count62.Framed model hyp)
    (ha : ∀ z v, a.norm z v = (Count62.supH z)⁻¹)
    (b : Count62.Framed model (Count62.logL model)) :
    Orbits63.Finish [] Orbits63.emptyHistory := by
  intro X hx _
  change X = Orbits63.emptyState at hx
  subst X
  exact ⟨originSurface h a ha b,rfl,rfl,HEq.rfl,LogCharts64.empty _⟩
end LogPlane64
end
