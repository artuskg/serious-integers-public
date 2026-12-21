import R31CornerJoin63

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Corner63
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 MvPolynomial R31Construct62 R31Construct62.Ar

variable {K F : Type} [Field K] [Field F]
  {α : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {τ : RingP K →+* F}

section Rows

/-- Which of d, l, γ is inverted. The Boolean is true when b is inverted. -/
inductive Omit | d | ell | gamma

section
variable {A : Type} [CommRing A]

def cut (a : Bool) (k : Omit) (p b d l : A) :=
  (if a then b else b-1) * match k with
    | .d => d
    | .ell => l
    | .gamma => l+p*(1+d)

def firstP (a : Bool) (b : A) := if a then b-1 else b
def secondP (k : Omit) (d l : A) := match k with
  | .d => l
  | _ => d
def thirdP (k : Omit) (p d l : A) := match k with
  | .gamma => l
  | _ => l+p*(1+d)

def params (a : Bool) (k : Omit) (p b d l : A) :=
  [firstP a b, secondP k d l, thirdP k p d l]
def weight (k : Omit) (p : A) : A := match k with
  | .d => -p
  | _ => 1

theorem split_product (a : Bool) (k : Omit) (p b d l : A) :
    (params a k p b d l).prod * ((b-1) * cut a k p b d l) =
      (b-1)*l*(l+p*(1+d))*((b-1)*(b*d)) := by
  cases a <;> cases k <;> simp [params,firstP,secondP,thirdP,cut] <;> ring

theorem repeated (a : Bool) (k : Omit) (p b d l : A) (J : Ideal A)
    (hne : cut a k p b d l ∉ J) (h : b-1 ∈ J) : (params a k p b d l).prod ∈ J := by
  cases a with
  | false =>
    apply False.elim
    apply hne
    simp only [cut,Bool.false_eq_true,↓reduceIte]
    exact J.mul_mem_right _ h
  | true =>
    simp only [params,firstP,↓reduceIte,List.prod_cons]
    exact J.mul_mem_right _ h
end

theorem weight_ne (k : Omit) {p : K} (hp : p ≠ 0) : weight k p ≠ 0 := by
  cases k <;> simp [weight,hp]

theorem map_cut {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (a : Bool) (k : Omit) (p b d l : A) :
    f (cut a k p b d l) = cut a k (f p) (f b) (f d) (f l) := by
  cases a <;> cases k <;> simp [cut]

theorem choose_open {p : K} (hp : p ≠ 0) (J : Ideal (RingP K)) (hJ : J.IsPrime) :
    ∃ (a : Bool) (k : Omit), cut a k (C p) (X 5) (X 6) (X 0) ∉ J := by
  have n : (1 : RingP K) ∉ J := (Ideal.ne_top_iff_one J).mp hJ.ne_top
  have pair : ∃ a : Bool, (if a then X 5 else X 5-1 : RingP K) ∉ J := by
    by_cases h : X 5 ∈ J
    · refine ⟨false,fun h' => n ?_⟩
      change X 5 - 1 ∈ J at h'
      simpa using J.sub_mem h h'
    exact ⟨true,h⟩
  obtain ⟨a,ha⟩ := pair
  by_cases h : X 6 ∈ J
  · by_cases hl : X 0 ∈ J
    · refine ⟨a,.gamma,fun hm => ?_⟩
      have hg : X 0 + C p*(1+X 6) ∈ J := (hJ.mem_or_mem hm).resolve_left ha
      have hc : C p ∈ J := by
        convert J.sub_mem (J.sub_mem hg hl) (J.mul_mem_left (C p) h) using 1
        ring
      apply n
      simpa [← map_mul,hp] using J.mul_mem_left (C p⁻¹) hc
    exact ⟨a,.ell,fun hm => hl ((hJ.mem_or_mem hm).resolve_left ha)⟩
  exact ⟨a,.d,fun hm => h ((hJ.mem_or_mem hm).resolve_left ha)⟩

open R31Model59 TrivSqZeroExt

theorem etale (hc : Isolates (fieldQ q) (σ α))
    (a : Bool) (k : Omit) (p : K) (hn : p ≠ 0) (rs : Polys) (hr : rs.length = 48)
    (hu : ∀ w ∈ params a k (C p) (X 5) (X 6) (X 0), w ∈ rs.map (readP α))
    (hd : ∀ i ∈ dep, X i - retract K (X i) ∈ rs.map (readP α))
    (J : Ideal (RingP K)) (hJ : J.IsPrime) :
    readP α (detP (fieldQ q) (rs.map (jac 48))) ∉ J := by
  intro hj
  let A := RingP K ⧸ J
  let π := Ideal.Quotient.mkₐ K J
  let x := fun i : ℕ => π (X i)
  have hπ : aeval x = π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  have hz : ev α x (detP (fieldQ q) (rs.map (jac 48))) = 0 := by
    rw [← word_map,hπ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hj
  obtain ⟨y,⟨i,hi,hne⟩,he⟩ := jac_zero hc x rs hr hz
  let f : RingP K →ₐ[K] DualNumber A := aeval (tangent x y)
  let g : RingP K →ₐ[K] DualNumber A := aeval (tangent x (fun _ => 0))
  have eq (b) (h : b ∈ rs.map (readP α)) : f b = g b := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact he w hw

  have e5 : f (X 5) = g (X 5) := by
    have he5 := eq _ (hu _ List.mem_cons_self)
    cases a <;> simpa [firstP] using he5
  have eY := eq _ (hu _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have eZ := eq _ (hu _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have cf (c : K) : f (C c) = g (C c) := by simp [f,g]
  have e06 : f (X 0) = g (X 0) ∧ f (X 6) = g (X 6) := by
    cases k with
    | gamma => exact ⟨eZ,eY⟩
    | ell =>
      change f (X 6) = g (X 6) at eY
      change f (X 0+C p*(1+X 6)) = g (X 0+C p*(1+X 6)) at eZ
      rw [map_add,map_mul,map_add,map_one,map_add g,map_mul g,map_add g,map_one g,eY,
        cf,add_left_inj] at eZ
      exact ⟨eZ,eY⟩
    | d =>
      change f (X 0) = g (X 0) at eY
      change f (X 0+C p*(1+X 6)) = g (X 0+C p*(1+X 6)) at eZ
      rw [map_add,map_mul,map_add,map_one,map_add g,map_mul g,map_add g,map_one g,eY,
        add_right_inj,cf] at eZ
      have u : IsUnit (g (C p)) := (isUnit_iff_ne_zero.mpr hn).map (g.toRingHom.comp C)
      exact ⟨eY,add_left_cancel (u.mul_left_cancel eZ)⟩
  obtain ⟨e0,e6'⟩ := e06
  have eqi : f (X i) = g (X i) := by
    by_cases h : i ∈ dep
    · have e := eq _ (hd i h)
      have aux (r : RingP K →ₐ[K] DualNumber A) (w : List (RingP K)) (j : ℕ) :
          r (w[j]?.getD 0) = (w.map r)[j]?.getD 0 := by
        rw [List.getElem?_map]
        cases w[j]? <;> simp
      rw [on_head hi,Ar.entry,map_sub,map_mul,aux,aux,map_sub g,map_mul g,aux,aux] at e
      simp only [row12,z4,List.map_cons,List.map_nil,map_mul,map_sub,map_one,e0,e5,e6',
        sub_left_inj] at e
      exact e
    rw [dep_mem] at h
    rcases (show i = 0 ∨ i = 5 ∨ i = 6 by omega) with rfl|rfl|rfl
    · exact e0
    · exact e5
    · exact e6'
  apply hne
  simpa [f,g] using congrArg TrivSqZeroExt.snd eqi

end Rows

section Frames

structure OrderedSite (α p : K) (a : Bool) (k : Omit) (l : Site) : Prop where
  site : readP α l.1.1 = cut a k (C p) (X 5) (X 6) (X 0)
  rows : l.1.2.map (readP α) = dep.map (fun i => X i - retract K (X i))
  pars : l.2.1.1.map (readP α) = params a k (C p) (X 5) (X 6) (X 0)
  extra : l.2.1.2 = []

theorem OrderedSite.len {a : Bool} {k : Omit} {l : Site} {p : K}
    (o : OrderedSite α p a k l) : l.1.2.length = 45 := by
  have h := congrArg List.length o.rows
  rw [List.length_map,List.length_map] at h
  exact h.trans (by decide)

theorem contact [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (a : Bool) (k : Omit) :
    readP α (boundary q (1,0)) - (params a k (C p) (X 5) (X 6) (X 0)).prod *
      ((X 5-1) * cut a k (C p) (X 5) (X 6) (X 0)) ∈ ideal α (baseI q s (1,0)) := by
  rw [split_product]
  exact contact_at hi hd ha cl p hl hg

theorem frames [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hp : p ≠ 0) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (a : Bool) (k : Omit) :
    ∃ l : Site, Frame α q s (1,0) l ∧ OrderedSite α p a k l ∧
      ideal α l.1.2 = ideal α (baseI q s (1,0)) := by
  have hw := (coordinates hi.isolated hd ha).1
  choose c hfit he using fun i => write_small hi.isolated hi.primitive.2 (smallRow K i)
  have he' (i) (h : i < 48) : readP α (c i) = X i - retract K (X i) :=
    (he _).trans (inc_row _ h)
  obtain ⟨b,hb,eb⟩ := write_small hi.isolated hi.primitive.2 (firstP a (X 5) : Small K 48)
  obtain ⟨w,hw',ew⟩ := write_small hi.isolated hi.primitive.2 (secondP k (X 6) (X 0) : Small K 48)
  obtain ⟨g,hg',eg⟩ := write_small hi.isolated hi.primitive.2
    (thirdP k (C p) (X 6) (X 0) : Small K 48)
  obtain ⟨d,hd',ed⟩ := write_small hi.isolated hi.primitive.2
    (cut a k (C p) (X 5) (X 6) (X 0) : Small K 48)
  let l : Site := ((d,dep.map c),([b,w,g],[]),[])
  have ord : OrderedSite α p a k l := by
    refine ⟨?_,?_,?_,rfl⟩
    · change readP α d = _
      rw [ed]
      cases a <;> cases k <;> simp [inc,cut]
    · change (dep.map c).map (readP α) = _
      rw [List.map_map]
      exact List.map_congr_left fun i h => he' _ ((dep_mem i).mp h).1
    · change [b,w,g].map (readP α) = _
      cases a <;> cases k <;> simp [eb,ew,eg,params,inc,firstP,secondP,thirdP]
  have hI : ideal α l.1.2 = ideal α (baseI q s (1,0)) :=
    (rows_ideal he').trans (chart_kernel hi hd ha cl).1.symm
  have hlen := ord.len
  let D : RingP K := cut a k (C p) (X 5) (X 6) (X 0)
  let E : RingP K := (params a k (C p) (X 5) (X 6) (X 0)).prod
  have er : readP α (reducedP q l) = E := by
    rw [reducedP,read_prod hi.isolated,ord.pars]
  have hB := contact hi hd ha cl p hl hg a k
  have hs : ideal α (baseI q s (1,0)) ≤ ideal α (siteI q s (1,0) l) := by
    intro x hx
    exact (cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩
  refine ⟨l,⟨?_,hd.symm,?_,?_,?_,?_,?_,?_⟩,ord,hI⟩
  · rw [hlen,hd,hw]
  · rw [hw]
    intro c h
    simp only [l,List.append_nil,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    rcases h with rfl|h|rfl|rfl|rfl
    · exact hd'
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact hfit i
    · exact hb
    · exact hw'
    · exact hg'
  · intro c h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs (hI ▸ gen α h))
  · intro c h
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (cons_ideal _ _ _ _).mpr
    exact ⟨0,_,hI.symm ▸ gen α h,by simp⟩
  · intro J hj _
    refine ⟨_,List.mem_cons_self,?_⟩
    rw [frameJ,hw]
    let rs := l.1.2 ++ l.2.1.1 ++ l.2.1.2
    have hr : rs.length = 48 := by rw [show rs = _ from rfl,List.length_append,List.length_append,hlen];rfl

    apply etale hi.isolated a k p hp _ hr _ _ J hj
    · intro x hx
      rw [← ord.pars] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨y,List.mem_append_left _ (List.mem_append_right _ hy),rfl⟩
    · intro i hi'
      exact List.mem_map.mpr ⟨c i,List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨_,hi',rfl⟩)),he' _ ((dep_mem i).mp hi').1⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (cons_ideal _ _ _ _).mpr
    refine ⟨(X 5-1)*D,_,hs hB,?_⟩
    rw [er]
    change _ = _ + (_ - E * ((X 5-1) * D))
    ring
  · intro J hJ hin
    have hsite : ideal α (siteI q s (1,0) l) ≤ J := by
      intro x hx
      exact hin ((cons_ideal _ _ _ _).mpr ⟨0,x,hx,by simp⟩)
    have nd : D ∉ J := by
      have hu := hsite (gen α List.mem_cons_self)
      rw [inverseEq,read_sub,read_mul hi.isolated,read_one,ord.site] at hu
      exact avoid_factor hJ hu
    have hmem : E * ((X 5-1)*D) ∈ J := by
      have htot := hin (gen α List.mem_cons_self)
      simpa only [sub_sub_cancel] using J.sub_mem htot (hsite (hs hB))
    rw [er]
    rcases hJ.mem_or_mem hmem with h|h
    · exact h

    exact repeated a k (C p) (X 5) (X 6) (X 0) J nd ((hJ.mem_or_mem h).resolve_right nd)

end Frames

section Determinant

open Matrix R31Model59 TrivSqZeroExt

def dy (k : Omit) (e : ℕ → I48 → F) := match k with
  | .d => e 0
  | _ => e 6

def dz (k : Omit) (p : F) (e : ℕ → I48 → F) := match k with
  | .gamma => e 0
  | _ => e 0 + p • e 6

/-- With tail (5,6,7) and fixed first 45 rows, the omitted-d case
has multiplier -p. The other two cases have multiplier +1. -/
theorem orientation (k : Omit) (N M : Sq F) (p b d t l : F) (e : ℕ → I48 → F)
    (ht : ∀ i : I48, i.val < 45 → N i = M i)
    (h4 : N 3 = e 4)
    (h7 : N 4 = e 7 - ((b-1) • e 0 + l • e 5))
    (n1 : N 45 = e 5 - b • e 4)
    (n2 : N 46 = e 6 - d • e 4)
    (n3 : N 47 = e 7 - t • e 4)

    (m1 : M 45 = e 5) (m2 : M 46 = dy k e) (m3 : M 47 = dz k p e) :
    weight k p * N.det = (b-1) * M.det := by
  have base (A : Sq F) (top : ∀ i : I48, i.val < 45 → A i = M i)
      (a1 : A 45 = e 5) (a2 : A 46 = e 6) (a3 : A 47 = e 0) :
      N.det = (b-1) * A.det := by
    let B := A.submatrix (Equiv.swap 46 47) id
    have b2 : B 46 = e 0 := by funext j; simp [B,a3]
    have b3 : B 47 = e 6 := by funext j; simp [B,a2]
    let W := B.updateRow 47 (e 0 + (1:F) • e 6)
    have hw : W.det = B.det := addRow _ 47 46 (by decide) 1 _ (by rw [b3,b2];module)
    have wb : B.det = -A.det := by
      rw [show B = _ from rfl,det_permute,Equiv.Perm.sign_swap (by decide : (46:I48) ≠ 47)]
      simp
    have hit (i : I48) (hi : i.val < 45) : N i = W i := by
      have u : i ≠ 46 := by intro h; subst i; exact (by decide : ¬ (46:I48).val < 45) hi
      have v : i ≠ 47 := by intro h; subst i; exact (by decide : ¬ (47:I48).val < 45) hi
      rw [ht i hi,← top i hi]
      funext j
      simp [W,B,updateRow_apply,v,Equiv.swap_apply_of_ne_of_ne u v]
    have w1 : W 45 = e 5 := by
      funext j
      simp [W,B,updateRow_apply,a1,show (45:I48) ≠ 47 by decide,
        Equiv.swap_apply_of_ne_of_ne (by decide : (45:I48) ≠ 46) (by decide : (45:I48) ≠ 47)]
    have w2 : W 46 = e 0 := by simp [W,b2,show (46:I48) ≠ 47 by decide]
    have w3 : W 47 = e 0 + (1:F) • e 6 := by simp [W]
    have eq := signs N W 1 b d t l e hit h4 h7 n1 n2 n3 w1 w2 w3
    simpa only [hw,wb,one_mul,neg_mul_neg] using eq
  cases k with
  | d =>
    have eq := signs N M p b d t l e ht h4 h7 n1 n2 n3 m1 m2 m3
    rw [weight,neg_mul,eq,neg_mul,neg_neg]
  | gamma =>
    rw [weight.eq_def,one_mul]
    exact base M (fun _ _ => rfl) m1 m2 m3
  | ell =>
    let A := M.updateRow 47 (e 0)
    change M 46 = e 6 at m2
    change M 47 = e 0 + p • e 6 at m3
    have ha : A.det = M.det := addRow _ 47 46 (by decide) (-p) _ (by rw [m3,m2];module)
    rw [weight.eq_def,one_mul,← ha]
    apply base
    · intro i hi
      have v : i ≠ 47 := by intro h; subst i; exact (by decide : ¬ (47:I48).val < 45) hi
      simp [A,v]
    · simp [A,m1,show (45:I48) ≠ 47 by decide]
    · simp [A,m2,show (46:I48) ≠ 47 by decide]
    · simp [A]

section
variable [Algebra K F]

theorem signed_eval (hc : Isolates (fieldQ q) (σ α)) (x : ℕ → F) (hh : x 4 = 1)
    (p : K) (a : Bool) (k : Omit) (rs us : Polys)
    (h : rs.length = 45)
    (hr : (rs.map (readP α))[3]? = some (X 4-1))
    (ht : (rs.map (readP α))[4]? = some (X 7 - (X 5-1)*X 0))
    (hu : us.map (readP α) = params a k (C p) (X 5) (X 6) (X 0)) :
    let pull := rs.map (jac 48) ++ [atom 5,atom 6,atom 7].map (logRow (fieldQ q) 48 (atom 4))
    let frame := (rs ++ us).map (jac 48)
    weight k (algebraMap K F p) * ev α x (detP (fieldQ q) pull) =
      (x 5-1) * ev α x (detP (fieldQ q) frame) := by
  intro pull frame
  have len : (rs.map (jac 48)).length = 45 := by rw [List.length_map,h]
  have hlen : us.length = 3 := by simpa [params] using congrArg List.length hu
  rw [eval_det hc x pull 48 (by simp [pull,h]),eval_det hc x frame 48 (by simp [frame,h,hlen])]
  have htop (i : I48) (hi : i.val < 45) :
      full α x pull i = full α x frame i := by
    have h' : i.val < (rs.map (jac 48)).length := by omega
    funext j
    simp only [full,Matrix.of_apply,pull,frame,List.map_append,List.getElem?_append_left h']
  obtain ⟨h4,h7,h5,h0,h6⟩ := drows x p
  have hv (i : I48) (hi : i.val < 45) (w : RingP K)
      (he : (rs.map (readP α))[i.val]? = some w) : full α x pull i = derivAt x w := by
    rw [htop i hi]
    apply jac_mapped
    rw [List.map_append,List.getElem?_append_left (by rw [List.length_map,h];exact hi),he]

  have hY : derivAt x (secondP k (X 6) (X 0) : RingP K) = dy k dir := by
    cases k <;> funext j <;> simp [dy,secondP,derivAt]
  have hZ : derivAt x (thirdP k (C p) (X 6) (X 0) : RingP K) =
      dz k (algebraMap K F p) dir := by
    cases k
    · exact h6
    · exact h6
    · exact h0
  have hX : derivAt x (firstP a (X 5) : RingP K) = dir 5 := by
    cases a
    · funext j; simp [firstP,derivAt]
    · exact h5
  apply orientation k (full α x pull) (full α x frame) _ _ (x 6) (x 7) (x 0) dir htop
  · exact (hv 3 (by decide) _ hr).trans h4
  · exact (hv 4 (by decide) _ ht).trans h7
  · apply log_entry hc _ hh
    rw [List.getElem?_append_right (by rw [len];decide),len]
    rfl
  · apply log_entry hc _ hh
    rw [List.getElem?_append_right (by rw [len];decide),len]
    rfl
  · apply log_entry hc _ hh
    rw [List.getElem?_append_right (by rw [len];decide),len]
    rfl
  · refine Eq.trans (jac_mapped _ _ _ _ ?_) hX
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,h];decide),
        List.length_map,h,hu]
    rfl
  · refine Eq.trans (jac_mapped _ _ _ _ ?_) hY
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,h];decide),
        List.length_map,h,hu]
    rfl
  · refine Eq.trans (jac_mapped _ _ _ _ ?_) hZ
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,h];decide),
        List.length_map,h,hu]
    rfl

end

theorem signed_pull (hc : Isolates (fieldQ q) (σ α)) (r : RingP K →+* F)
    (hd : dimQ q = 3) (hm : widthQ q s = 48) (hh : r (X 4) = 1)
    {l : Site} {p : K} {a : Bool} {k : Omit} (o : OrderedSite α p a k l) :
    r (C (weight k p)) * r (readP α (pullJ q s (1,0) l)) =
      (r (X 5)-1) * r (readP α (frameJ q s l)) := by
  have hr : (l.1.2.map (readP α))[3]? = some (X 4-1) := by
    rw [o.rows,List.getElem?_map,show dep[3]? = some 4 by decide]
    simp [retract,Ar.entry,row12,z4]
  have ht : (l.1.2.map (readP α))[4]? = some (X 7 - (X 5-1)*X 0) := by
    rw [o.rows,List.getElem?_map,show dep[4]? = some 7 by decide]
    simp [retract,Ar.entry,row12,z4]
  let : Algebra K F := (r.comp C).toAlgebra
  let x : ℕ → F := fun i => r (X i)
  have hx : (aeval x : RingP K →ₐ[K] F).toRingHom = r := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval x (C c) = _
      rw [aeval_C]
      rfl
    intro i
    change aeval x (X i) = _
    rw [aeval_X]
  have he (a : Poly) : r (readP α a) = ev α x a := (DFunLike.congr_fun hx _).symm.trans
    (word_map x a)
  have hy : tailY q (1,0) = [atom 5,atom 6,atom 7] := by
    simp [tailY,slot,hd,show List.range 3 = [0,1,2] from rfl]
  have hz : y0 q (1,0) = atom 4 := by simp [y0,slot,hd]
  rw [he,he,pullJ,frameJ,hm,o.extra,List.append_nil,hy,hz]

  have hw : r (C (weight k p)) = weight k (algebraMap K F p) := by
    change (r.comp C) (weight k p) = weight k ((r.comp C) p)
    cases k <;> simp [weight]
  rw [hw]
  exact signed_eval hc x hh p a k l.1.2 l.2.1.1 o.len hr ht o.pars

end Determinant

section Regularity

/-- The multiplier uses precisely the two omitted factors and the oriented minor. -/
def coeffAt (r : RingP K →+* F) (α p : K) (k : Omit) (l : Site) :=
  (r (C (weight k p)) * r (readP α l.1.1))⁻¹

theorem regular {r : RingP K →+* F} (p : K) (k : Omit) (hd : dimQ q = 3)
    (hh : widthQ q s = 48) (l : Site) (a : Point τ r α q s (1,0))
    (hf : r (X 5) = τ (X 0)) (hg : r (X 6) = τ (X 1))
    (ht : (r (X 5)-1)*r (X 0) = τ (X 2))
    (hinv : r (X (widthQ q s)) * r (readP α l.1.1) = 1)
    (hc : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) :
    coeffAt r α p k l ∈ reg r 49 ∧
      ∀ z ∈ basics q, coeffAt r α p k l * atT τ α z ∈ reg r 49 := by
  let R := reg r 49
  have hd' : coeffAt r α p k l ∈ R := by
    rw [hh] at hinv
    have hi : (r (readP α l.1.1))⁻¹ = r (X 48) := (eq_inv_of_mul_eq_one_left hinv).symm
    rw [coeffAt,_root_.mul_inv_rev,hi,
      ← show r (C (weight k p)⁻¹) = (r (C (weight k p)))⁻¹ from map_inv₀ (r.comp C) _]
    exact R.mul_mem (in_reg r (by decide : 48 < 49)) (c_reg r _ _)
  refine ⟨hd',?_⟩
  have xb : r (X 5) ∈ R := in_reg r (by decide : 5 < 49)
  have xd : r (X 6) ∈ R := in_reg r (by decide : 6 < 49)
  have xt : τ (X 2) ∈ R := ht ▸ R.mul_mem (R.sub_mem xb R.one_mem) (in_reg r (by decide : 0 < 49))
  have u := R.mul_mem (c_reg r p 49) (R.sub_mem xb R.one_mem)
  intro z hz
  apply R.mul_mem hd'
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at hz
  unfold atT
  rcases hz with rfl|rfl|rfl
  · rw [hc,map_add,map_mul,map_mul,map_sub,map_one,map_add,map_one,← a.co,← hf,← hg]
    exact R.add_mem (R.mul_mem u (R.add_mem R.one_mem xd)) xt
  · rw [shiftP,hd,read_atom]
    exact xt
  · rw [hj,map_mul,map_mul,map_sub,map_one,← a.co,← hf,← hg]
    exact R.mul_mem u xd

theorem cleared [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    {l : Site} {a : Bool} {k : Omit} (o : OrderedSite α p a k l)
    (r : RingP K →+* F) (h4 : r (X 4) = 1)
    (hker : RingHom.ker r = ideal α (both q s (1,0) l)) :
    r (readP α (factorLeft q s (1,0) l)) * (r (C (weight k p)) * r (readP α l.1.1)) =
      r (readP α (denom q s (1,0) l)) := by
  have hs := R31Corner63.signed_pull hi.isolated r hd (coordinates hi.isolated hd ha).1 h4 o
  have hy : r (readP α (y0 q (1,0))) = 1 := by simp [y0,slot,hd,read_atom,h4]
  have hd' : r (readP α (denom q s (1,0) l)) =
      r (readP α (frameJ q s l)) * r (readP α (boundary q (1,0))) := by
    rw [denom,boundary,divisorP,read_mul hi.isolated,read_prod hi.isolated,read_prod hi.isolated]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hi.isolated,
      read_prod hi.isolated,map_mul,map_pow,hy,one_pow,one_mul,mul_one,mul_assoc]
  have hB := contact hi hd ha cl p hl hg a k
  have sub : ideal α (baseI q s (1,0)) ≤ RingHom.ker r := by
    rw [hker]
    apply (below_ideal _ _ _).mpr
    exact fun _ he => gen α (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have hb := RingHom.mem_ker.mp (sub hB)
  rw [map_sub,sub_eq_zero] at hb

  rw [hd',hb,factorLeft,read_prod hi.isolated,reducedP,o.site]
  simp only [read_prod hi.isolated,o.pars,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    read_pow hi.isolated,map_pow,hy,one_pow,mul_one,map_mul,map_sub,map_one]
  linear_combination r ((params a k (C p) (X 5) (X 6) (X 0)).prod) *
    r (cut a k (C p) (X 5) (X 6) (X 0)) * hs

/-- At the generic torus point the graph is nonzero, by testing the all-ones point.
This argument does not invert the graph on a site. -/
theorem graph_ne (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (p : K) (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hk : RingHom.ker τ = ideal α [torusEq q]) :
    τ (readP α (graphP q)) ≠ 0 := by
  let r := MvPolynomial.eval (fun _ : ℕ => (1:K))
  have sub : RingHom.ker τ ≤ RingHom.ker r := by
    rw [hk]
    apply (below_ideal _ _ _).mpr
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [RingHom.mem_ker,torus_read hc,hd]
    simp [r,productX,show List.range 3 = [0,1,2] from rfl]
  intro hz
  have he := RingHom.mem_ker.mp (sub (RingHom.mem_ker.mpr hz))
  simp [r,hg] at he

theorem cut_ne (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (p : K) (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hk : RingHom.ker τ = ideal α [torusEq q])
    {r : RingP K →+* F} (pt : Point τ r α q s (1,0))
    {l : Site} {a : Bool} {k : Omit} (o : OrderedSite α p a k l) :
    r (readP α l.1.1) ≠ 0 := by
  obtain ⟨_,h5,h6,ht,hn⟩ := chart_values hc hd ha hk pt
  have nu : r (X 5)-1 ≠ 0 := by
    rw [h5,← (pivot_values hc hd ha τ).1]
    exact pt.hu
  have nl : r (X 0) ≠ 0 := right_ne_zero_of_mul (ht.symm ▸ tor_nonzero hc hk 2 (by omega) :
    (r (X 5)-1)*r (X 0) ≠ 0)
  have ng : r (X 0)+r (C p)*(1+r (X 6)) ≠ 0 := by
    have eq : τ (readP α (graphP q)) =
        (r (X 5)-1)*(r (X 0)+r (C p)*(1+r (X 6))) := by
      rw [hg,map_add,map_mul,map_mul,map_sub,map_add,map_one,← pt.co,← h5,← h6,← ht]
      ring
    exact right_ne_zero_of_mul (eq ▸ graph_ne hc hd p hg hk)
  rw [o.site,map_cut,cut.eq_def]
  apply mul_ne_zero
  · cases a
    · exact nu
    · exact left_ne_zero_of_mul hn
  cases k
  · exact right_ne_zero_of_mul hn
  · exact nl
  · exact ng

end Regularity

section Patches

section
variable {A : Type} [CommRing A]

/-- Cubic in the four homogeneous coordinates (u,B,D,T), with a pivot factor. -/
def cubic (a : Bool) (k : Omit) (p u B D T : A) :=
  ((if a then B else B-u) * (match k with
    | .d => D
    | .ell => T
    | .gamma => T+p*(u+D))) * u

theorem homogenize (a : Bool) (k : Omit) (p u b d l : A) :
    cubic a k p u (b*u) (d*u) (u*l) = cut a k p b d l * u^3 := by
  cases a <;> cases k <;> simp [cubic,cut] <;> ring

theorem cut_mem (a : Bool) (k : Omit) {R : Subring A} {p b d l : A}
    (hp : p ∈ R) (hb : b ∈ R) (hd : d ∈ R) (hl : l ∈ R) :
    cut a k p b d l ∈ R := by
  apply R.mul_mem
  · cases a
    · exact R.sub_mem hb R.one_mem
    · exact hb
  cases k
  · exact hd
  · exact hl
  · exact R.add_mem hl (R.mul_mem hp (R.add_mem R.one_mem hd))

theorem cube_mem (a : Bool) (k : Omit) {R : Subring A} {p u B D T : A}
    (hp : p ∈ R) (hu : u ∈ R) (hb : B ∈ R) (hd : D ∈ R) (ht : T ∈ R) :
    cubic a k p u B D T ∈ R := by
  apply R.mul_mem _ hu
  apply R.mul_mem
  · cases a
    · exact R.sub_mem hb hu
    · exact hb
  cases k
  · exact hd
  · exact ht
  · exact R.add_mem ht (R.mul_mem hp (R.add_mem hu hd))
end

def lambdaAt (τ : RingP K →+* F) := τ (X 2) / (τ (X 0)-1)
def siteFactor (τ : RingP K →+* F) (p : K) (a : Bool) (k : Omit) :=
  cut a k (τ (C p)) (τ (X 0)) (τ (X 1)) (lambdaAt τ)

structure Shape (τ : RingP K →+* F) (p : K) (a : Bool) (k : Omit) (i : Patch F) : Prop where
  pivot : i.u = τ (X 0)-1
  form : i.h = siteFactor τ p a k * i.u^3
  degree : i.d = 3
  deltaEq : i.δ = (τ (C (weight k p)) * siteFactor τ p a k)⁻¹
  constants : ∀ c : K, τ (C c) ∈ i.R
  b : τ (X 0) ∈ i.R
  d : τ (X 1) ∈ i.R
  l : lambdaAt τ ∈ i.R
  deltaReg : i.δ ∈ i.R

def patches (τ : RingP K →+* F) (p : K) (i : Patch F) :=
  ∃ a k, Shape τ p a k i

variable {p : K} {a a' : Bool} {k k' : Omit} {i j : Patch F}

theorem Shape.homogeneous (x : Shape τ p a k i) :
    i.h = cubic a k (τ (C p)) i.u (τ (X 0)*i.u) (τ (X 1)*i.u) (τ (X 2)) := by
  have he : i.u * lambdaAt τ = τ (X 2) := by
    rw [lambdaAt,← x.pivot,mul_div_cancel₀ _ i.hu]
  rw [x.form,← he,homogenize]
  rfl

theorem Shape.torus (x : Shape τ p a k i) :
    i.h ∈ reg τ 4 ∧ i.δ⁻¹ ∈ away (reg τ 4) i.h := by
  let T := reg τ 4
  let R := away T i.h
  have sub : T ≤ R := fun _ hy => Subring.subset_closure (Set.mem_insert_of_mem _ hy)
  have b : τ (X 0) ∈ T := in_reg _ (by decide : 0 < 4)
  have d : τ (X 1) ∈ T := in_reg _ (by decide : 1 < 4)
  have t : τ (X 2) ∈ T := in_reg _ (by decide : 2 < 4)
  have u : i.u ∈ T := x.pivot.symm ▸ T.sub_mem b T.one_mem
  have cp : τ (C p) ∈ T := c_reg _ _ _
  constructor
  · rw [x.homogeneous]
    exact cube_mem a k cp u (T.mul_mem b u) (T.mul_mem d u) t
  have hi : i.h⁻¹ ∈ R := Subring.subset_closure (Set.mem_insert _ _)
  have ui : i.u⁻¹ ∈ R := by
    let v := if a then τ (X 0)*i.u else τ (X 0)*i.u-i.u
    let w := match k with
      | .d => τ (X 1)*i.u
      | .ell => τ (X 2)
      | .gamma => τ (X 2)+τ (C p)*(i.u+τ (X 1)*i.u)
    have hv : v ∈ T := by
      unfold v
      split
      · exact T.mul_mem b u
      · exact T.sub_mem (T.mul_mem b u) u
    have hw : w ∈ T := by
      unfold w
      split
      · exact T.mul_mem d u
      · exact t
      · exact T.add_mem t (T.mul_mem cp (T.add_mem u (T.mul_mem d u)))
    have eq : i.u⁻¹ = v*w*i.h⁻¹ := by
      apply (eq_inv_of_mul_eq_one_left _).symm
      rw [mul_right_comm,show v*w*i.u = i.h from x.homogeneous.symm,mul_inv_cancel₀ i.hh]
    rw [eq]
    exact R.mul_mem (sub (T.mul_mem hv hw)) hi
  have ll : lambdaAt τ ∈ R := by
    rw [lambdaAt,← x.pivot,div_eq_mul_inv]
    exact R.mul_mem (sub t) ui
  rw [x.deltaEq,inv_inv]
  exact R.mul_mem (sub (c_reg _ _ _)) (cut_mem a k (sub cp) (sub b) (sub d) ll)

theorem compare (x : Shape τ p a k i) (y : Shape τ p a' k' j) :
    i.u / j.u = 1 ∧ R31Resolve60.tag i j = siteFactor τ p a k ∧
    R31Resolve60.tag i j ∈ j.R ∧ j.δ / i.δ ∈ j.R := by
  have he := x.pivot.trans y.pivot.symm
  have ht : R31Resolve60.tag i j = siteFactor τ p a k := by
    rw [R31Resolve60.tag,x.degree,x.form,he,mul_div_cancel_right₀ _ (pow_ne_zero _ j.hu)]
  have hs : siteFactor τ p a k ∈ j.R := cut_mem a k (y.constants p) y.b y.d y.l
  refine ⟨by rw [he,div_self j.hu],ht,ht.symm ▸ hs,?_⟩
  rw [x.deltaEq,div_inv_eq_mul]
  exact j.R.mul_mem y.deltaReg (j.R.mul_mem (y.constants _) hs)

theorem compatible (p : K) (L : List (Patch F)) (h : ∀ i ∈ L, patches τ p i) :
    Compatible (reg τ 4) L := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,_,x⟩ := h i hi
    rw [x.pivot]
    exact (reg τ 4).sub_mem (in_reg τ (by decide : 0 < 4)) (reg τ 4).one_mem
  · intro i hi
    obtain ⟨_,_,x⟩ := h i hi
    exact x.torus.1
  · intro i hi
    obtain ⟨_,_,x⟩ := h i hi
    exact x.torus.2
  all_goals
    intro i hi j hj
    obtain ⟨_,_,x⟩ := h i hi
    obtain ⟨_,_,y⟩ := h j hj
    obtain ⟨hu,_,ht,hr⟩ := compare x y
  · rw [hu]
    exact j.R.one_mem
  · exact ht
  · exact Subring.subset_closure (Set.mem_insert_of_mem _ hr)

end Patches

section Assembly

section
variable [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hp : p ≠ 0) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (hk : RingHom.ker τ = ideal α [torusEq q])
    (havePt : available τ α q s (1,0))
include hi hd ha cl hp hl hg hj hk havePt

/-- One witness for the site, ring, both kernel directions and all frame identities. -/
theorem localFrame (a : Bool) (k : Omit) :
    ∃ l : Site, OrderedSite α p a k l ∧ ideal α l.1.2 = ideal α (baseI q s (1,0)) ∧
    ∃ i : Patch F, Shape τ p a k i ∧ ∃ z : LocalFrame τ α q s (1,0) l i,
      RingHom.ker z.ρ = ideal α (both q s (1,0) l) ∧
      z.ρ (X 48) * z.ρ (readP α l.1.1) = 1 ∧ i.R = reg z.ρ 49 ∧
      i.δ = coeffAt z.ρ α p k l := by
  obtain ⟨l,hf,o,hI⟩ := frames hi hd ha cl p hp hl hg a k
  have hw := (coordinates hi.isolated hd ha).1
  rcases havePt with h | ⟨ρ,pt₀,_,pick⟩
  · rw [(chart_kernel hi hd ha cl).1,RingHom.mem_ker,map_one] at h
    exact (one_ne_zero h).elim
  obtain ⟨r,pt,ker,_,inv⟩ := pick l (hf.ambient _ List.mem_cons_self)
    (cut_ne hi.isolated hd ha p hg hk pt₀ o)
  obtain ⟨h4,h5,h6,ht,_⟩ := chart_values hi.isolated hd ha hk pt
  have hu := (pivot_values hi.isolated hd ha τ).1
  have nu : τ (X 0)-1 ≠ 0 := hu ▸ pt.hu
  have ll : r (X 0) = lambdaAt τ := by
    rw [lambdaAt,eq_div_iff nu,mul_comm,← h5,ht]
  have eq : r (readP α l.1.1) = siteFactor τ p a k := by
    rw [o.site,map_cut,pt.co,h5,h6,ll]
    rfl
  have nd := cut_ne hi.isolated hd ha p hg hk pt o
  have nm : r (C (weight k p)) ≠ 0 :=
    (map_ne_zero_iff (r.comp C) (r.comp C).injective).mpr (weight_ne k hp)
  let i : Patch F := ⟨reg r 49,τ (X 0)-1,coeffAt r α p k l,
    siteFactor τ p a k * (τ (X 0)-1)^3,3,nu,inv_ne_zero (mul_ne_zero nm nd),
    mul_ne_zero (eq ▸ nd) (pow_ne_zero _ nu)⟩
  have regE := regular p k hd hw l pt h5 h6 ht inv hg hj
  have shape : Shape τ p a k i := by
    refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,regE.1⟩
    · change coeffAt r α p k l = _
      rw [coeffAt,eq,pt.co]
    · intro c
      rw [← pt.co]
      exact c_reg r _ _
    · rw [← h5]
      exact in_reg r (by decide : 5 < 49)
    · rw [← h6]
      exact in_reg r (by decide : 6 < 49)
    · rw [← ll]
      exact in_reg r (by decide : 0 < 49)
  refine ⟨l,o,hI,i,shape,⟨r,pt,ker.le,hf,hu.symm,?_,?_,?_,regE.2⟩,ker,?_,rfl,rfl⟩
  · rw [hw]
  · exact (compare shape shape).2.1.trans eq.symm
  · change _ = _ * coeffAt r α p k l
    rw [coeffAt,← div_eq_mul_inv,eq_div_iff (mul_ne_zero nm nd)]
    exact cleared hi hd ha cl p hl hg o r h4 ker
  · rw [hw] at inv
    exact inv

theorem covers : Covers τ α q s (patches τ p) (1,0) := by
  intro J hJ _
  obtain ⟨a,k,h⟩ := choose_open hp J hJ
  obtain ⟨l,o,_,i,x,z,_⟩ := localFrame hi hd ha cl p hp hl hg hj hk havePt a k
  exact ⟨l,⟨i,⟨a,k,x⟩,⟨z⟩⟩,by rw [o.site]; exact h⟩

/-- Choose all six witnesses before receiving a prime, in a fixed order. -/
theorem six :
    ∃ L : List (Patch F), L.length = 6 ∧ (∀ i ∈ L, patches τ p i) ∧
      Compatible (reg τ (dimQ q+1)) L ∧ Covers τ α q s (· ∈ L) (1,0) := by
  let keys : List (Bool × Omit) :=
    [(false,.gamma),(false,.ell),(false,.d),(true,.gamma),(true,.ell),(true,.d)]
  have allKeys (a : Bool) (k : Omit) : (a,k) ∈ keys := by
    cases a <;> cases k <;> simp [keys]
  have ex (b : Bool × Omit) :
      ∃ i : Patch F, Shape τ p b.1 b.2 i ∧
        ∃ l : Site, OrderedSite α p b.1 b.2 l ∧ Nonempty (LocalFrame τ α q s (1,0) l i) := by
    obtain ⟨l,o,_,i,x,z,_⟩ := localFrame hi hd ha cl p hp hl hg hj hk havePt b.1 b.2
    exact ⟨i,x,l,o,⟨z⟩⟩
  choose i hx using ex
  have mem (j : Patch F) (h : j ∈ keys.map i) : patches τ p j := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact ⟨b.1,b.2,(hx b).1⟩
  refine ⟨keys.map i,by rw [List.length_map]; rfl,mem,?_,?_⟩
  · rw [hd]
    exact compatible p _ mem
  intro J hJ _
  obtain ⟨a,k,h⟩ := choose_open hp J hJ
  obtain ⟨l,o,z⟩ := (hx (a,k)).2
  exact ⟨l,⟨i (a,k),List.mem_map.mpr ⟨_,allKeys a k,rfl⟩,z⟩,by rw [o.site]; exact h⟩

end

/-- A point through the site ideal. The second inverse slot remains free. -/
theorem test_point [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    {p : K} {a : Bool} {k : Omit} {l : Site} (o : OrderedSite α p a k l)
    (b d t : K) (hne : cut a k p b d t ≠ 0) :
    ∃ r : RingP K →+* K, ideal α (siteI q s (1,0) l) ≤ RingHom.ker r ∧
      r (readP α l.1.1) ≠ 0 ∧ (∀ c, r (C c) = c) ∧ r (X 5) = b ∧ r (X 6) = d ∧
      r (X 0) = t ∧ r (X 4) = 1 ∧ r (X 7) = (b-1)*t ∧ r (X 49) = 0 := by
  let x := fun i : ℕ => if i = 5 then b else if i = 6 then d else if i = 0 then t
    else if i = 48 then (cut a k p b d t)⁻¹ else 0
  let r := (MvPolynomial.eval x).comp (retract K)
  have h5 : r (X 5) = b := by rw [RingHom.comp_apply,(fixes K).1,eval_X];rfl
  have h6 : r (X 6) = d := by rw [RingHom.comp_apply,(fixes K).2.1,eval_X];rfl
  have h0 : r (X 0) = t := by rw [RingHom.comp_apply,(fixes K).2.2.1,eval_X];rfl
  have hc (c) : r (C c) = c := by simp [r,retract]
  have hs : r (readP α l.1.1) = cut a k p b d t := by rw [o.site,map_cut,hc,h5,h6,h0]
  have hw : r (X (widthQ q s)) = (cut a k p b d t)⁻¹ := by
    rw [(coordinates hi.isolated hd ha).1,RingHom.comp_apply,(fixes K).2.2.2 48 le_rfl,eval_X]
    rfl
  refine ⟨r,?_,hs.symm ▸ hne,hc,h5,h6,h0,?_,?_,?_⟩
  · apply (below_ideal _ _ _).mpr
    intro w h
    rcases List.mem_cons.mp h with rfl|h
    · rw [RingHom.mem_ker,inverseEq,read_sub,read_mul hi.isolated,read_atom,read_one,
        map_sub,map_mul,map_one,hs,hw,mul_inv_cancel₀ hne,sub_self]
    have hm := gen α (ps := baseI q s (1,0)) h
    rw [(chart_kernel hi hd ha cl).1,RingHom.mem_ker] at hm
    rw [RingHom.mem_ker,RingHom.comp_apply,hm,map_zero]
  all_goals simp [r,retract,Ar.entry,row12,z4,x]

/-- Each proposed open has a prime missed by the other five. This is
irredundancy within the fixed six, with no assertion about other atlases. -/
theorem indispensable [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    {p : K} (hp : p ≠ 0) {a : Bool} {k : Omit} {l : Site} (o : OrderedSite α p a k l) :
    ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (siteI q s (1,0) l) ≤ J ∧
      readP α l.1.1 ∉ J ∧ ∀ c j, cut c j (C p) (X 5) (X 6) (X 0) ∉ J ↔ c = a ∧ j = k := by
  let b : K := if a then 1 else 0
  let d : K := match k with | .d => -1 | _ => 0
  let t : K := match k with | .ell => -p | _ => 0
  have one (c : Bool) (j : Omit) : cut c j p b d t ≠ 0 ↔ c = a ∧ j = k := by
    cases a <;> cases k <;> cases c <;> cases j <;> simp [b,d,t,cut,hp]
  obtain ⟨r,hs,hn,hc,h5,h6,h0,_⟩ := test_point hi hd ha cl o b d t
    ((one a k).mpr ⟨rfl,rfl⟩)
  refine ⟨RingHom.ker r,RingHom.ker_isPrime r,hs,fun h => hn (RingHom.mem_ker.mp h),?_⟩
  intro c j
  simp only [RingHom.mem_ker,map_cut,hc,h5,h6,h0]
  exact one c j

section
variable [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (p : K) (hp : p ≠ 0) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (hk : RingHom.ker τ = ideal α [torusEq q])
    (havePt : available τ α q s (1,0))
include hi hd ha cl hp hl hg hj hk havePt

theorem corner :
    ∃ l : Site, OrderedSite α p false .gamma l ∧
      (∃ i, Shape τ p false .gamma i ∧ Nonempty (LocalFrame τ α q s (1,0) l i)) ∧
      ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (siteI q s (1,0) l) ≤ J ∧
      readP α l.1.1 ∉ J ∧ X 5 ∈ J ∧ X 6 ∈ J ∧ X 0 ∈ J ∧ X 5 * X 6 ∈ J ∧ X 49 ∈ J := by
  obtain ⟨l,o,_,i,x,z,_⟩ := localFrame hi hd ha cl p hp hl hg hj hk havePt false .gamma
  obtain ⟨r,hs,hn,_,h5,h6,h0,_,_,h49⟩ := test_point hi hd ha cl o 0 0 0 (by simp [cut,hp])
  refine ⟨l,o,⟨i,x,⟨z⟩⟩,RingHom.ker r,RingHom.ker_isPrime r,hs,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [RingHom.mem_ker,hn,h5,h6,h0,h49]

/-- A genuine graph zero in the torus, with γ retained, and both omitted factors units. -/
theorem graph_zero :
    ∃ l : Site, OrderedSite α p false .d l ∧
      (∃ i, Shape τ p false .d i ∧ Nonempty (LocalFrame τ α q s (1,0) l i)) ∧
      ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (siteI q s (1,0) l) ≤ J ∧
      readP α l.1.1 ∉ J ∧ readP α (divisorP q (1,0)) ∉ J ∧
      X 0 + C p*(1+X 6) ∈ J ∧ readP α (graphHom q (1,0)) ∈ J := by
  obtain ⟨l,o,_,i,x,z,_⟩ := localFrame hi hd ha cl p hp hl hg hj hk havePt false .d
  obtain ⟨r,hs,hn,hc,h5,h6,h0,h4,h7,_⟩ := test_point hi hd ha cl o 2 1 (-2*p) (by norm_num [cut])
  have ng : r (X 0+C p*(1+X 6)) = 0 := by rw [map_add,map_mul,map_add,map_one,h0,hc,h6];ring
  have nd : r (readP α (divisorP q (1,0))) ≠ 0 := by
    rw [divisorP,read_prod hi.isolated,tailY,y0,hd,show List.range 3 = [0,1,2] from rfl]
    norm_num [slot,hd,read_atom,h4,h5,h6,h7,hp]
  refine ⟨l,o,⟨i,x,⟨z⟩⟩,RingHom.ker r,RingHom.ker_isPrime r,hs,
    fun h => hn (RingHom.mem_ker.mp h),fun h => nd (RingHom.mem_ker.mp h),
    RingHom.mem_ker.mpr ng,?_⟩
  have sub : ideal α (baseI q s (1,0)) ≤ RingHom.ker r := by
    intro y hy
    exact hs ((cons_ideal _ _ _ _).mpr ⟨0,y,hy,by simp⟩)
  have hb := RingHom.mem_ker.mp (sub (contact_at hi hd ha cl p hl hg))
  rw [map_sub,sub_eq_zero,boundary,read_mul hi.isolated,map_mul,map_mul,map_mul,ng,
    mul_zero,zero_mul] at hb
  exact RingHom.mem_ker.mpr ((mul_eq_zero.mp hb).resolve_left nd)
end

/-- The original M = 1 observation. A single field works for every encoding and closure.
The existential encoding prevents vacuity of the following universal statement. -/
theorem selected (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    let q := movingQ 1
    let H := movingH r.K q
    let p := (Moving.P : r.K)
    ∃ (F : Type) (_ : Field F) (τ : RingP r.K →+* F),
      RingHom.ker τ = ideal r.α [torusEq q] ∧ H ≠ [] ∧
      (1 : RingP r.K) ∈ Ideal.span (insert (readP r.α (torusEq q)) (Set.range
        (fun j : Fin H.length => inc (H.get j)))) ∧
      (∀ L : List (Patch F), (∀ i ∈ L, patches τ p i) → Compatible (reg τ (dimQ q+1)) L) ∧
      (∃ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) ∧ h.map (readP r.α) = H.map inc ∧
        ∃ e : Polys, Closure r.α q ((h,e),[],0)) ∧
      ∀ h : Polys, (∀ z ∈ h, Fits (dimQ q+1) z) → h.map (readP r.α) = H.map inc →
      ∀ e : Polys, Closure r.α q ((h,e),[],0) →
      let s : Spec := ((h,e),[],0)
      (∀ v ∈ pivots q s, available τ r.α q s v) ∧ (1,0) ∈ pivots q s ∧
      Covers τ r.α q s (patches τ p) (1,0) ∧
      (∃ L : List (Patch F), L.length = 6 ∧ (∀ i ∈ L, patches τ p i) ∧
        Compatible (reg τ (dimQ q+1)) L ∧ Covers τ r.α q s (· ∈ L) (1,0)) ∧
      (∃ l : Site, OrderedSite r.α p false .gamma l ∧
        (∃ i, Shape τ p false .gamma i ∧ Nonempty (LocalFrame τ r.α q s (1,0) l i)) ∧
        ∃ J : Ideal (RingP r.K), J.IsPrime ∧ ideal r.α (siteI q s (1,0) l) ≤ J ∧
        readP r.α l.1.1 ∉ J ∧ X 5 ∈ J ∧ X 6 ∈ J ∧ X 0 ∈ J ∧ X 5 * X 6 ∈ J ∧ X 49 ∈ J) ∧
      (∃ l : Site, OrderedSite r.α p false .d l ∧
        (∃ i, Shape τ p false .d i ∧ Nonempty (LocalFrame τ r.α q s (1,0) l i)) ∧
        ∃ J : Ideal (RingP r.K), J.IsPrime ∧ ideal r.α (siteI q s (1,0) l) ≤ J ∧
        readP r.α l.1.1 ∉ J ∧ readP r.α (divisorP q (1,0)) ∉ J ∧
        X 0 + C p*(1+X 6) ∈ J ∧ readP r.α (graphHom q (1,0)) ∈ J) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  have hi : InputData r.σ r.α (movingQ 1) := r.input
  have hd := (moving_rank hi).1
  obtain ⟨hn,he,h1⟩ := moving_span hi.isolated hd
  obtain ⟨F,k,τ,hk,hg⟩ := pivot_fields hi
  have compat : ∀ L : List (Patch F), (∀ i ∈ L, patches τ (Moving.P : r.K) i) →
      Compatible (reg τ (dimQ (movingQ 1)+1)) L := by
    rw [hd]
    exact compatible _
  refine ⟨F,k,τ,hk,fun h => (by decide : (12:ℕ) ≠ 0) (hn.symm.trans (congrArg List.length h)),
    h1,compat,one_encoding hi _,?_⟩
  intro h fit eq e cl s
  have ha : s.1.1.map (readP r.α) = aux12 (X 0) (X 1) (X 2) := eq.trans he
  have hv := (coordinates hi.isolated hd ha).2.1
  obtain ⟨hl,hG,hJ⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hG hJ
  have hp : (Moving.P : r.K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  have pt := hg s fit cl _ hv
  have cov := covers hi hd ha cl _ hp hl hG hJ hk pt
  have h6 := six hi hd ha cl _ hp hl hG hJ hk pt
  exact ⟨hg s fit cl,hv,cov,h6,corner hi hd ha cl _ hp hl hG hJ hk pt,
    graph_zero hi hd ha cl _ hp hl hG hJ hk pt⟩

end Assembly

end R31Corner63
end
