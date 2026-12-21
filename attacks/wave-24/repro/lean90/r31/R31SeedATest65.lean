import R31SeedAJac65
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedA65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63 R31Transport64
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ r : RingP K →+* F} {l : Site}

open R31Pivots63 (vars bounded get_map Uval tor_vals)
open Kind
variable {e : Kind}

open R31Model59 TrivSqZeroExt Matrix
open R31Pivots63 (Mat ix vector bt act actLog bottom)

theorem Cut.frame [NumberField K] (cut : Cut α e p l)
    (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s)
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2) :
    Frame α q s (V e) l ∧ (readP α (reducedP q l))^6 ∈
      ideal α (boundary q (V e) :: siteI q s (V e) l) := by
  have hw := (width hi.isolated hd ha e).1
  have hI := cut.ideal_eq hi hd ha cl
  let R := ideal α (siteI q s (V e) l)
  let π := Ideal.Quotient.mk R
  have sub : ideal α (baseI q s (V e)) ≤ R :=
    fun z hz => (cons_ideal _ _ _ _).mpr ⟨0,z,hz,by simp⟩
  have eq : Sol e (fun z => π (X z)) :=
    (equations hi hd ha cl e π).mp fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (sub h)
  have un : siteP e (π (C p)) (fun z => π (X z)) * π (X (widthQ q s)) = 1 := by
    have h : π (readP α (inverseEq (fieldQ q) l.1.1 (widthQ q s))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (gen α List.mem_cons_self)
    rwa [inverseEq,read_sub,read_mul hi.isolated,read_one,read_atom,cut.site,
      map_sub,map_mul,map_site,map_one,sub_eq_zero] at h
  have lift (w : Poly) (z : RingP K) (h : π (readP α w) ∣ π z) :
      z ∈ ideal α (w :: siteI q s (V e) l) := by
    obtain ⟨a,ha'⟩ := h
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (cons_ideal _ _ _ _).mpr ⟨b,z-b*readP α w,?_,by ring⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (z-b*readP α w) = 0
    rw [map_sub,map_mul,ha',mul_comm,sub_self]
  have hD := divides e (π (C p)) _ _ _ _ un
  have hE := cut.reduced hi.isolated π
  have hB := boundary_value hi.isolated hd ha hl hg π eq
  have h6 : (readP α (reducedP q l))^6 ∈ ideal α (boundary q (V e) :: siteI q s (V e) l) :=
    lift _ _ (by rw [map_pow,hB,hE];exact hD.2)
  refine ⟨⟨by rw [cut.len.1,hd,hw],by change (params l).length = _;rw [cut.len.2,hd],
    by rw [hw];exact cut.fits,?_,?_,?_,?_,?_⟩,h6⟩
  · intro w hw'
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (sub (hI ▸ gen α hw'))
  · intro w hw'
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (cons_ideal _ _ _ _).mpr ⟨0,_,hI.symm ▸ gen α hw',by simp⟩
  · intro Q hQ hsub
    refine ⟨_,List.mem_cons_self,?_⟩
    let f := Ideal.Quotient.mkₐ K Q
    let x := fun i : ℕ => f (X i)
    have hf : aeval x = f := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
    have hs : Sol e x := (equations hi hd ha cl e f.toRingHom).mp
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (sub h))
    intro hz
    apply etale hi.isolated cut x hs
    rw [← Ar.word_map,hf]
    rw [frameJ,List.append_assoc,hw] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (lift _ _ (by rw [hB,hE];exact hD.1))
  · intro Q hQ hs
    exact hQ.mem_of_pow_mem 6 (hs h6)

def sign (e : Kind) : A := match e with | s0 | u0 => -1 | _ => 1
def delta (e : Kind) (j k u : A) := (sign e : A)*u*H e j k

theorem log_identity (e : Kind) (p i j k : A) :
    allB e p i j k * (Log e i j k).det * H e j k ^ 4 =
      (M e : A) * (H e j k ^ 2 * Bnd e p i j k * ((sign e : A)*H e j k)) := by
  rw [bnd]
  cases e <;> norm_num [Log,Matrix.det_fin_three,H,M,sign,allB] <;> ring

theorem cleared (e : Kind) (p i j k u n b : F) (hu : D e p i j k * u = 1)
    (h : (M e : F)*n = (Log e i j k).det*b) :
    E e p i j k * n * H e j k ^ 4 =
      b*H e j k ^ 2*Bnd e p i j k * delta e j k u := by
  apply mul_left_cancel₀ (Mne (A := F) e)
  calc
    _ = (E e p i j k * D e p i j k) * ((M e : F)*n) * H e j k ^ 4 * u := by
      linear_combination -((M e : F)*E e p i j k*n*H e j k^4) * hu
    _ = allB e p i j k * (Log e i j k).det * H e j k ^ 4 * (b*u) := by
      rw [splitB,h];ring
    _ = _ := by rw [log_identity,delta];ring

theorem Cut.jac (cut : Cut α e p l) (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hs : Sol e (fun z => r (X z)))
    (hu : r (X 48) * r (readP α l.1.1) = 1) :
    let x := fun z => r (X z)
    r (readP α (factorLeft q s (V e) l)) = r (readP α (denom q s (V e) l)) *
      delta e (J e x) (T e x) (r (X 48)) := by
  intro x
  let : Algebra K F := (r.comp C).toAlgebra
  have hx : (aeval x : RingP K →ₐ[K] F).toRingHom = r := by
    apply MvPolynomial.ringHom_ext
    · intro a; change aeval x (C a) = _;rw [aeval_C];rfl
    intro z;change aeval x (X z) = _;rw [aeval_X]
  have he (a : Poly) : r (readP α a) = ev α x a := (DFunLike.congr_fun hx _).symm.trans
    (Ar.word_map x a)
  obtain ⟨hw,_,hz,_⟩ := width hc hd ha e
  have hy : r (readP α (y0 q (V e))) = H e (J e x) (T e x) := by
    rw [y0,read_atom,hz]
    exact (columns hs).1
  have hb : r (readP α (denom q s (V e) l)) = r (readP α (frameJ q s l)) *
      (H e (J e x) (T e x))^2 * Bnd e (r (C p)) (I e x) (J e x) (T e x) := by
    rw [← boundary_value hc hd ha hl hg r hs,← hy,denom,boundary,divisorP,
      read_mul hc,read_prod hc,read_prod hc,hd]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hc,read_prod hc,
      map_mul,map_pow,map_one]
    ring
  rw [mul_comm,cut.site,map_site] at hu
  have hJ : (M e : F) * r (readP α (pullJ q s (V e) l)) =
      (Log e (I e x) (J e x) (T e x)).det * r (readP α (frameJ q s l)) := by
    rw [he,he,pullJ,frameJ,List.append_assoc,hw,tailY,y0,hd,hz]
    simp only [hz]
    exact ordered hc cut x hs
  rw [hb,factorLeft,read_prod hc]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hc,hl,
    map_mul,map_pow,hy,mul_one,cut.reduced hc]
  rw [← mul_assoc]
  exact cleared e _ _ _ _ _ _ _ hu hJ

/-- The projected row is exactly (h,bh,y,z). The scalar h is only cancelled
in the generic field. It is never inverted in a regular representative. -/
theorem regular (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (pt : Point τ r α q s (V e)) (hs : Sol e (fun z => r (X z)))
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) :
    let x := fun z => r (X z)
    ∀ a ∈ basics q, delta e (J e x) (T e x) (r (X 48))*atT τ α a ∈ reg r 49 := by
  intro x a ha'
  let R := reg r 49
  let h := H e (J e x) (T e x)
  let b := Xv e (I e x) (J e x)
  have hv (n) (hn : n < 49) : x n ∈ R := in_reg r hn
  have hi : I e x ∈ R := R.sub_mem (hv _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide))
    (by cases e <;> first | exact R.zero_mem | exact R.one_mem)
  have hj' : J e x ∈ R := hv _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)
  have hb : b ∈ R := by
    cases e
    · exact R.add_mem R.one_mem hi
    · exact R.add_mem R.one_mem (R.mul_mem hi hj')
    · exact R.add_mem R.one_mem (R.mul_mem hi hj')
    · exact hi
    · exact hi
  have hu : (sign e : F) * r (X 48) ∈ R := R.mul_mem
    (by cases e <;> first | exact R.one_mem | exact R.neg_mem R.one_mem) (hv 48 (by decide))
  have hp : τ (C p) ∈ R := by rw [← pt.co];exact Ar.c_reg r p _
  have hb0 := (pivot_bound pt.valid).1
  have hz : 0 < dimQ q + 1 := by omega
  obtain ⟨h0,h1,_,_⟩ := columns hs
  have hy (j : ℕ) (hj : j < dimQ q) :
      x (off e+(j+1)) = h * τ (X j) := by
    apply mul_right_cancel₀ pt.hu
    have a := pt.norm _ (slot_lt hb0 hz)
    have b' := pt.norm _ (slot_lt hb0 (Nat.succ_lt_succ hj))
    unfold U at a b'
    unfold atT at a b'
    rw [column hc hb0 hz,coordP,mul_one,(width hc hd ha e).2.2.1,h0] at a
    rw [column hc hb0 (Nat.succ_lt_succ hj),coordP,map_mul,(width hc hd ha e).2.2.1] at b'
    change r (X (off e + (j+1))) * _ = H e (J e (fun z => r (X z))) (T e (fun z => r (X z))) * _ * _
    rw [← a] at b'
    exact b'.trans (mul_right_comm _ _ _)
  have hn : h ≠ 0 := by
    have he : x (θ e) = 1 := (solve hs _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)).trans (coords e _ _ _).2.2.2
    intro z
    have hc0 : x (off e + 0) = 0 := h0.trans z
    have hc2 := hy 1 (by omega)
    have hc3 := hy 2 (by omega)
    rw [z,zero_mul] at hc2 hc3
    cases e <;> simp only [θ,V,off] at he hc0 hc2 hc3
    all_goals exact zero_ne_one (by first | exact hc0.symm.trans he | exact hc2.symm.trans he |
      exact hc3.symm.trans he)
  have hx : τ (X 0) = b := mul_left_cancel₀ hn
    ((hy 0 (by omega)).symm.trans (h1.trans (mul_comm _ _)))
  have hh : h ∈ R := by rw [show h = x (off e+0) from h0.symm];exact hv (off e+0) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)
  have hvy : h * τ (X 1) ∈ R := by rw [← hy 1 (by omega)];exact hv (off e+2) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)
  have hvt : h * τ (X 2) ∈ R := by rw [← hy 2 (by omega)];exact hv (off e+3) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)
  rw [delta,mul_assoc]
  apply R.mul_mem hu
  simp only [basics,List.mem_cons,List.not_mem_nil,or_false] at ha'
  unfold atT
  rcases ha' with rfl|rfl|rfl
  · rw [hg,map_add,map_mul,map_mul,map_sub,map_one,map_add,map_one,hx]
    change h * _ ∈ R
    rw [mul_add,mul_left_comm h _ (1+_),mul_add h,mul_one]
    exact R.add_mem (R.mul_mem (R.mul_mem hp (R.sub_mem hb R.one_mem)) (R.add_mem hh hvy)) hvt
  · rw [shiftP,hd,read_atom]
    exact hvt
  · rw [hj,map_mul,map_mul,map_sub,map_one,hx,mul_left_comm]
    exact R.mul_mem (R.mul_mem hp (R.sub_mem hb R.one_mem)) hvy

structure Input [NumberField K] (σ : K →+* ℂ) (α p : K) (q : Request) (s : Spec)
    (τ : RingP K →+* F) : Prop extends Data σ α p q s where
  hp : p ≠ 0
  hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1
  ht : RingHom.ker τ = ideal α [torusEq q]
  av : ∀ v ∈ pivots q s, Ar.available τ α q s v

def Good (α : K) (q : Request) (s : Spec) (v : Pivot) (Q : Ideal (RingP K)) :=
  ∃ l, Seed α q s v l ∧ readP α l.1.1 ∉ Q

theorem direct [NumberField K] (h : Input σ α p q s τ) (e : Kind)
    (Q : Ideal (RingP K)) (hQ : Q.IsPrime) (hsub : ideal α (baseI q s (V e)) ≤ Q)
    (live : let r := Ideal.Quotient.mk Q
            siteP e (r (C p)) (fun z => r (X z)) ≠ 0) :
    Good α q s (V e) Q := by
  have av := h.av _ (width h.hi.isolated h.hd h.ha e).2.1
  have ht := h.ht
  obtain ⟨l,cut⟩ := makeCut h.hi e p
  have hn : readP α l.1.1 ∉ Q := by
    intro hz
    have hh : Ideal.Quotient.mk Q (readP α l.1.1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [cut.site,map_site] at hh
    exact live hh
  rcases av with he|⟨t,pt,_,pick⟩
  · exact ((Ideal.ne_top_iff_one Q).mp hQ.ne_top (hsub he)).elim
  obtain ⟨fr,pow6⟩ := cut.frame h.hi h.hd h.ha h.cl h.hl h.hg
  have hs : t (readP α l.1.1) ≠ 0 := by
    obtain ⟨y,hy⟩ := on_width (α := α) (fitH fr)
    rw [← hy] at hn ⊢
    exact fun e => hn (hsub ((saturated h.hi ht h.cl pt.valid pt.hu pt.co pt.norm).2 y e))
  obtain ⟨ψ,b,hk,_,inv⟩ := pick l (fitH fr) hs
  rw [h.hw] at inv
  have sol := (equations h.hi h.hd h.ha h.cl e ψ).mp
    (saturated h.hi ht h.cl b.valid b.hu b.co b.norm).1
  have jac := cut.jac h.hi.isolated h.hd h.ha h.hl h.hg sol inv
  have test : Test α q s (V e) l := by
    refine ⟨fr,?_⟩
    intro f hf
    have hr := regular h.hi.isolated h.hd h.ha b sol h.hg h.hj f hf
    rw [← show widthQ q s + 1 = 49 by rw [h.hw]] at hr
    obtain ⟨z,hz⟩ := hr
    change ψ (inc z) = _ at hz
    exact ⟨z,by rw [← hk,RingHom.mem_ker,map_sub,map_mul,map_mul,hz,jac,
      read_back h.hi.isolated (basic_fit h.hi f hf) b.co (b.backEq h.hi.isolated),mul_assoc,sub_self]⟩
  refine ⟨l,⟨⟨test,pow6⟩,?_⟩,hn⟩
  rw [cut.eqs,(width h.hi.isolated h.hd h.ha e).2.2.2]
  refine List.mem_map.mpr ⟨θ e,by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide,?_⟩
  rw [rows,(coords e _ _ _).2.2.2]
end R31SeedA65
end
