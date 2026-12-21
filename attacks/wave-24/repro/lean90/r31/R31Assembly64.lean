import R31AssemblySpec64

/-! Simultaneous raw frames, padding and Test avoidance on the three source pivots. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Assembly64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Corner63 (Omit OrderedSite Shape)
open R31Pivots63 (V Mode Made)
variable {K F : Type} [Field K] [Field F] {α p : K} {σ : K →+* ℂ}
  {q : Request} {s : Spec} {τ : RingP K →+* F} {v : Pivot} {l : Site} {i : Patch F}

/-- Reuse the degree certificate of repad, retaining the actual map of a.
No identification of two arbitrary inhabitants of Nonempty is needed. -/
theorem preserve (a : LocalFrame τ α q s v l i)
    (hk : RingHom.ker a.ρ = ideal α (both q s v l))
    (n : ℕ) (hn : degreeP l.1.1 < i.d+n) :
    ∃ c : Chart τ α q s v l (padPatch i n), c.ρ = a.ρ ∧
      RingHom.ker c.ρ = RingHom.ker a.ρ ∧ tag (padPatch i n) (padPatch i n) = tag i i ∧
      (padPatch i n).R = i.R ∧ (padPatch i n).u = i.u ∧ (padPatch i n).δ = i.δ := by
  obtain ⟨d⟩ := repad a hk n hn
  exact ⟨⟨⟨a.ρ,a.point,a.frame,a.coord,a.ringEq,(pad_self i n).trans a.principal,hk,d.pad⟩,
    a.jacobian,a.logRegular⟩,rfl,rfl,pad_self i n,rfl,rfl,rfl⟩

theorem too_short (n : ℕ) (h : i.d + n ≤ degreeP l.1.1) :
    ¬ Nonempty (Chart τ α q s v l (padPatch i n)) :=
  fun ⟨c⟩ => (Nat.not_lt_of_ge h) c.pad

theorem upgrade [NumberField K] (hi : InputData σ α q) {k : Key}
    (o : Origin τ α q s p l i k) (w : readP α l.1.1 = k.den p)
    (a : LocalFrame τ α q s k.atPivot l i)
    (hk : RingHom.ker a.ρ = ideal α (both q s k.atPivot l))
    (inv : a.ρ (X 48) * a.ρ (readP α l.1.1) = 1) : Nonempty (Entry τ α q s p k) := by
  obtain ⟨c,he,_,hs,_⟩ := preserve a hk (bump l) (by unfold bump; omega)
  exact ⟨⟨l,i,o,w,a,hk,inv,c,he,hs,c.test hi⟩⟩

section Side
open R31Pivots63

/-- Specialize the normalized equations, including the equation for L.
This is a prime over the whole base ideal and evaluates all three cuts at once. -/
theorem side_prime [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (e : Bool) (p x y z w : K)
    (hw : if e then (1-x*z)*w = z else w = 1) :
    ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s (V e)) ≤ Q ∧
      ∀ m, siteP e m (C p) X ∉ Q ↔ D e m p x y z ≠ 0 := by
  let r := MvPolynomial.eval (form e x y z w)
  obtain ⟨hx,hy,hz,_,hs⟩ := recover (e := e) (fun a => r (X a)) x y z w hw
    (by intro a _; simp [r])
  refine ⟨RingHom.ker r,RingHom.ker_isPrime _,(equations hi hd ha cl e r).mpr hs,fun m => ?_⟩
  rw [RingHom.mem_ker,map_site,siteP,hx,hy,hz,show r (C p) = p by simp [r]]

/-- The sixth mode is real, but redundant on the false side. For all
other modes specialize to a point on no other open of this same pivot. -/
theorem isolated_mode [NumberField K] (hp : p ≠ 0) (e : Bool) (m : Mode)
    (keep : e = true ∨ m ≠ .middle) :
    ∃ x y z w : K, (if e then (1-x*z)*w = z else w = 1) ∧
      ∀ b, D e b p x y z ≠ 0 ↔ b = m := by
  cases e <;> cases m
  · exact ⟨0,0,0,1,rfl,by intro b; cases b <;> simp [D,G,Gj,Gk]⟩
  · refine ⟨0,0,-p⁻¹,1,rfl,?_⟩
    intro b
    cases b <;> simp [D,G,Gj,Gk,hp]
  · simp at keep
  · exact ⟨0,0,0,0,by simp,by intro b; cases b <;> simp [D,G,Gj,Gk,hp]⟩
  · exact ⟨0,0,-p,-p,by simp,by intro b; cases b <;> simp [D,G,Gj,Gk,hp]⟩
  · let x := (4*p)⁻¹
    let z := -(4*p)
    have hx : x*z = -1 := by
      unfold x z
      rw [mul_neg,inv_mul_cancel₀ (mul_ne_zero (by norm_num) hp)]
    have hz : (-x)*z = 1 := by rw [neg_mul,hx,neg_neg]
    have hp' : p*x = 1/4 := by unfold x; field_simp
    refine ⟨x,-x,z,-(2*p),?_,?_⟩
    · simp only [ite_true,hx]; unfold z; ring
    have g : G true p x (-x) z = 0 := by
      simp only [G,ite_true,hx,hz]; unfold z; ring
    have gk : Gk true p x (-x) z = 0 := by
      simp only [Gk,ite_true,hx,hz]; linear_combination -4 * hp'
    have gj : (-x) * Gj true p x (-x) z ≠ 0 := by
      simp only [Gj,ite_true,hx]
      exact mul_ne_zero (neg_ne_zero.mpr (by simp [x,hp]))
        (mul_ne_zero (mul_ne_zero hp (by norm_num)) (by simp [z,hp]))
    intro b
    cases b
    · simp [D,g]
    · simp [D,gk]
    exact iff_of_true gj rfl

theorem side_present [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hp : p ≠ 0) (e : Bool) (m : Mode) :
    ∃ Q : Ideal (RingP K), Q.IsPrime ∧ ideal α (baseI q s (V e)) ≤ Q ∧
      siteP e m (C p) X ∉ Q := by
  by_cases h : e = true ∨ m ≠ .middle
  · obtain ⟨x,y,z,w,hw,iso⟩ := isolated_mode hp e m h
    obtain ⟨Q,hQ,sub,hb⟩ := side_prime hi hd ha cl e p x y z w hw
    exact ⟨Q,hQ,sub,(hb m).mpr ((iso m).mpr rfl)⟩
  push Not at h
  obtain ⟨he,rfl⟩ := h
  have ef : e = false := Bool.eq_false_iff.mpr he
  subst e
  obtain ⟨Q,hQ,sub,hb⟩ := side_prime hi hd ha cl false p 0 1 1 1 rfl
  exact ⟨Q,hQ,sub,(hb _).mpr (by simp [D,Gj,hp])⟩

/-- Strengthen the pointwise construction of on_open. The two existential
witnesses in its conclusion alone need not expose the same site or map.
Here the Made proof and the exact kernel are built from the very same li. -/
theorem side_entry [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1) (hp : p ≠ 0)
    (kt : RingHom.ker τ = ideal α [torusEq q]) (e : Bool) (m : Mode)
    (av : Ar.available τ α q s (V e)) : Nonempty (Entry τ α q s p (.side e m)) := by
  obtain ⟨l,cut⟩ := makeCut hi e m p
  obtain ⟨Q,hQ,hsub,hcut⟩ := side_present hi hd ha cl hp e m
  have hn : readP α l.1.1 ∉ Q := cut.site.symm ▸ hcut
  obtain ⟨hw,hv,_⟩ := width hi.isolated hd ha e
  obtain ⟨hf,h6⟩ := cut.frame hi hd ha cl hl hg
  rcases av with h | ⟨r,a,_,pick⟩
  · exact (hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (hsub h))).elim
  have fit := hf.ambient _ List.mem_cons_self
  have nd : r (readP α l.1.1) ≠ 0 := by
    intro hz
    obtain ⟨b,hb⟩ := on_width (α := α) fit
    apply hn
    rw [← hb]
    exact hsub ((saturated hi kt cl hv a.hu a.co a.norm).2 b (show r (inc b) = 0 by rw [hb,hz]))
  obtain ⟨ρ,pt,ker,_,inv⟩ := pick l fit nd
  rw [hw] at inv
  have nρ : ρ (X 48) ≠ 0 := left_ne_zero_of_mul (inv.symm ▸ one_ne_zero)
  have ns : ρ (readP α l.1.1) ≠ 0 := right_ne_zero_of_mul (inv.symm ▸ one_ne_zero)
  let x := fun z => ρ (X z)
  have hs : Sol e x := (equations hi hd ha cl e ρ).mp (saturated hi kt cl hv pt.hu pt.co pt.norm).1
  obtain ⟨a1,b1,c1,ax,ay,at'⟩ := point_values hi.isolated hd ha kt pt
  let δ := delta e (I e x) (J e x) (T e x) (ρ (X 48))
  have nδ : δ ≠ 0 := mul_ne_zero (mul_ne_zero (by cases e;exact neg_ne_zero.mpr one_ne_zero;exact one_ne_zero)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero a1 b1) c1) (by cases e;exact one_ne_zero;exact c1))) nρ
  let u := U τ α q s (slot q (V e))
  let d := degreeP (padAt (slot q (V e)) l.1.1)+1
  let i : Patch F := ⟨reg ρ 49,u,δ,ρ (readP α l.1.1)*u^d,d,pt.hu,nδ,
    mul_ne_zero ns (pow_ne_zero _ pt.hu)⟩
  let li : LocalFrame τ α q s (V e) l i := by
    refine ⟨ρ,pt,ker.le,hf,rfl,by rw [hw],?_,cut.jac hi.isolated hd ha hl hg hs inv,
      R31Pivots63.regular hd pt hg hj ax ay at'⟩
    exact mul_div_cancel_right₀ _ (pow_ne_zero d pt.hu)
  have shape : i.h = i.u * atT τ α (substP (fieldQ q) (embedP q s)
      (padAt (slot q (V e)) l.1.1)) := by
    have hb := at_slot hv
    rw [embed_len] at hb
    have hone : ρ (X (slot q (V e))) = 1 := mul_right_cancel₀ pt.hu
      ((pt.norm _ hb).trans (one_mul _).symm)
    obtain ⟨hfit,hh⟩ := pad_shape hb fit
    change ρ (readP α l.1.1) * u ^ (degreeP _ + 1) = u * τ _
    rw [homogeneous_subst hi.isolated pt.co pt.norm hfit hh,pad_value ρ hone,pow_succ]
    unfold u
    ring
  have made : Made τ α q s p i := ⟨e,m,l,cut,h6,li,ker,rfl,shape⟩
  exact upgrade hi (k := .side e m) (l := l) (i := i) ⟨cut,made,h6,rfl,shape⟩ cut.site li ker inv

/-- On the false side, D_last = G - 1 even at a nonclosed prime.
The remaining side uses the original domain argument. -/
theorem side_choice [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hp : p ≠ 0) (e : Bool)
    (Q : Ideal (RingP K)) (hQ : Q.IsPrime) (sub : ideal α (baseI q s (V e)) ≤ Q) :
    ∃ m, Key.side e m ∈ keys ∧ siteP e m (C p) X ∉ Q := by
  cases e
  · by_cases h : siteP false .plain (C p) X ∈ Q
    · refine ⟨.last,by simp [keys],fun h' => (Ideal.ne_top_iff_one Q).mp hQ.ne_top ?_⟩
      have diff : siteP false .plain (C p) X - siteP false .last (C p) X = 1 := by
        simp only [siteP,D,G,Gk,Bool.false_eq_true,ite_false]
        ring
      rw [← diff]
      exact Q.sub_mem h h'
    exact ⟨.plain,by simp [keys],h⟩
  let f := Ideal.Quotient.mk Q
  let x := fun z => f (X z)
  have hs : Sol true x := (equations hi hd ha cl true f).mp fun _ h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (sub h)
  have hw := (solve hs).2.2
  have hp' : f (C p) ≠ 0 := (map_ne_zero_iff (f.comp C) (f.comp C).injective).mpr hp
  obtain ⟨m,hm⟩ := R31Pivots63.choose_open true (f (C p)) (I true x) (J true x) (T true x) hp'
    (left_ne_zero_of_mul (hw.symm ▸ one_ne_zero))
  refine ⟨m,by cases m <;> simp [keys],fun hn => hm ?_⟩
  have he : f (siteP true m (C p) X) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
  rw [map_site] at he
  exact he

end Side

theorem mixed_common [NumberField K] (hi : InputData σ α q)
    (kt : RingHom.ker τ = ideal α [torusEq q])
    (fit : ∀ z ∈ s.1.1, Fits (dimQ q+1) z) (cl : Closure α q s)
    (L : List (Patch F)) (h : ∀ i ∈ L, ∃ v l, Nonempty (Chart τ α q s v l i)) :
    Common (reg τ (dimQ q+1)) L := by
  have c := mixed_frames hi kt fit cl L h
  exact ⟨⟨c.tu,c.th,c.tor,c.coord,c.reg,c.overlap⟩,twist c⟩

section Assembly
variable [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hp : p ≠ 0)
include hi hd ha cl

theorem actual_corner (hp : p ≠ 0) (t : Family τ α q s p) : CornerPrime t := by
  let b := t (.ar false .gamma)
  have o : OrderedSite α p false .gamma b.site := b.origin.1
  obtain ⟨r,hs,hn,_,h5,h6,h0,_,_,h49⟩ :=
    R31Corner63.test_point hi hd ha cl o 0 0 0 (by simp [R31Corner63.cut,hp])
  change ∃ J : Ideal (RingP K), J.IsPrime ∧ ideal α (siteI q s (1,0) b.site) ≤ J ∧
    readP α b.site.1.1 ∉ J ∧ X 5 ∈ J ∧ X 6 ∈ J ∧ X 0 ∈ J ∧ X 5 * X 6 ∈ J ∧ X 49 ∈ J
  refine ⟨RingHom.ker r,RingHom.ker_isPrime r,hs,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [RingHom.mem_ker,hn,h5,h6,h0,h49]

include hp

theorem omissions (t : Family τ α q s p) : Essential t := by
  intro k hk
  cases k with
  | ar a j =>
    have o : OrderedSite α p a j (t (.ar a j)).site := (t (.ar a j)).origin.1
    obtain ⟨Q,hQ,sub,hn,one⟩ := R31Corner63.indispensable hi hd ha cl hp o
    refine ⟨Q,hQ,fun y hy => sub ((cons_ideal _ _ _ _).mpr ⟨0,y,hy,by simp⟩),hn,?_⟩
    intro b he hb
    rw [(t b).word] at hb
    cases b with
    | ar c omitted =>
      obtain ⟨rfl,rfl⟩ := (one c omitted).mp hb
      rfl
    | side e m => cases e <;> simp [Key.atPivot,R31Pivots63.V] at he
  | side e m =>
    have keep : e = true ∨ m ≠ .middle := by
      cases e <;> cases m <;> simp [keys] at hk ⊢
    obtain ⟨x,y,z,w,hw,iso⟩ := isolated_mode hp e m keep
    obtain ⟨Q,hQ,sub,one⟩ := side_prime hi hd ha cl e p x y z w hw
    refine ⟨Q,hQ,sub,?_,?_⟩
    · rw [(t _).word]
      exact (one m).mpr ((iso m).mpr rfl)
    intro b he hb
    rw [(t b).word] at hb
    cases b with
    | ar a j => cases e <;> simp [Key.atPivot,R31Pivots63.V] at he
    | side c d =>
      have same : c = e := by cases c <;> cases e <;> simp [Key.atPivot,R31Pivots63.V] at he ⊢
      subst c
      rw [(iso d).mp ((one d).mp hb)]

theorem choose_key (hv : v ∈ three) (Q : Ideal (RingP K)) (hQ : Q.IsPrime)
    (sub : ideal α (baseI q s v) ≤ Q) :
    ∃ k ∈ keys, k.atPivot = v ∧ k.den p ∉ Q := by
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · obtain ⟨a,j,h⟩ := R31Corner63.choose_open hp Q hQ
    exact ⟨.ar a j,by cases a <;> cases j <;> simp [keys],rfl,h⟩
  · obtain ⟨m,hm,h⟩ := side_choice hi hd ha cl hp false Q hQ sub
    exact ⟨.side false m,hm,rfl,h⟩
  obtain ⟨m,hm,h⟩ := side_choice hi hd ha cl hp true Q hQ sub
  exact ⟨.side true m,hm,rfl,h⟩

theorem source_avoid (t : Family τ α q s p) (hv : v ∈ three) :
    Avoid α (baseI q s v) (fun l => Test α q s v l ∧
      ∃ i ∈ keys.map (piece t), Nonempty (Chart τ α q s v l i)) := by
  intro Q hQ sub
  obtain ⟨k,hk,rfl,hn⟩ := choose_key hi hd ha cl hp hv Q hQ sub
  exact ⟨(t k).site,⟨(t k).test,piece t k,List.mem_map.mpr ⟨k,hk,rfl⟩,⟨(t k).chart⟩⟩,
    by rw [(t k).word]; exact hn⟩

theorem join (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (kt : RingHom.ker τ = ideal α [torusEq q]) (fit : ∀ z ∈ s.1.1, Fits (dimQ q+1) z)
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v) :
    Joined τ α q s p := by
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length ha
  have ar := (Ar.coordinates hi.isolated hd ha).2.1
  have side (b) := (R31Pivots63.width hi.isolated hd ha b).2.1
  have each (k : Key) : Nonempty (Entry τ α q s p k) := by
    cases k with
    | ar a j =>
      obtain ⟨l,o,_,i,x,z,hk,inv,_⟩ := R31Corner63.localFrame hi hd ha cl p hp hl hg hj kt
        (av _ ar) a j
      exact upgrade hi (k := .ar a j) (l := l) (i := i) ⟨o,x⟩ o.site z hk inv
    | side b m => exact side_entry hi hd ha cl hl hg hj hp kt b m (av _ (side b))
  let t : Family τ α q s p := fun k => Classical.choice (each k)
  have mix := mixed_common hi kt fit cl
  refine ⟨av,?_,?_,mix,t,rfl,?_,?_,omissions hi hd ha cl hp t,actual_corner hi hd ha cl hp t⟩
  · rw [pivots,len,hd]; decide
  · rw [pivots,len,hd]; decide
  · apply mix
    intro i h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact ⟨k.atPivot,(t k).site,⟨(t k).chart⟩⟩
  intro v hv
  have both := source_avoid hi hd ha cl hp t hv
  refine ⟨?_,?_,?_⟩
  · simp only [three,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ar
    · exact side false
    exact side true
  · intro Q hQ sub
    obtain ⟨l,⟨_,i,hm,⟨c⟩⟩,hn⟩ := both Q hQ sub
    exact ⟨l,⟨i,hm,⟨c.toLocalFrame⟩⟩,hn⟩
  intro Q hQ sub
  obtain ⟨l,⟨d,_⟩,hn⟩ := both Q hQ sub
  exact ⟨l,d,hn⟩
end Assembly

/-- Keep the selected eleven as a prefix. Only outside the three pivots
does the construction call realize on a new local test. -/
theorem extend [NumberField K] (hi : InputData σ α q)
    (kt : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (fit : ∀ z ∈ s.1.1, Fits (dimQ q+1) z)
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v)
    (t : Family τ α q s p) (ok : Worked t) (rest : Rest α q s) :
    (∀ v ∈ pivots q s, Avoid α (baseI q s v) (Test α q s v)) ∧
    ∃ suffix : List (Patch F),
      let L := keys.map (piece t) ++ suffix
      (∀ v ∈ pivots q s, Covers τ α q s (· ∈ L) v) ∧
      Common (reg τ (dimQ q+1)) L := by
  let P := fun i : Patch F => ∃ v l, Nonempty (Chart τ α q s v l i)
  have inP (i) (h : i ∈ keys.map (piece t)) : P i := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact ⟨k.atPivot,(t k).site,⟨(t k).chart⟩⟩
  have whole := ok.2.2.1
  constructor
  · intro v hv
    by_cases h : v ∈ three
    · exact (whole v h).2.2
    exact rest v hv h
  have cover (v) (hv : v ∈ pivots q s) : Covers τ α q s P v := by
    intro J hJ sub
    by_cases h : v ∈ three
    · obtain ⟨l,⟨i,hm,a⟩,hn⟩ := (whole v h).2.1 J hJ sub
      exact ⟨l,⟨i,inP _ hm,a⟩,hn⟩
    obtain ⟨l,d,hn⟩ := rest v hv h J hJ sub
    obtain ⟨i,⟨c⟩⟩ := realize hi kt cl (av v hv) d hJ sub hn
    exact ⟨l,⟨i,⟨v,l,⟨c⟩⟩,⟨c.toLocalFrame⟩⟩,hn⟩
  obtain ⟨L,hL,cov⟩ := select_all cover
  refine ⟨L,?_,mixed_common hi kt fit cl _ ?_⟩
  · intro v hv J hJ sub
    obtain ⟨l,⟨i,hm,a⟩,hn⟩ := cov v hv J hJ sub
    exact ⟨l,⟨i,List.mem_append_right _ hm,a⟩,hn⟩
  intro i hm
  exact (List.mem_append.mp hm).elim (inP i) (hL i)

theorem on_encoding [NumberField K] (hi : InputData σ α (movingQ 1))
    (kt : RingHom.ker τ = ideal α [torusEq (movingQ 1)])
    (red : LocalProblem α (movingQ 1) → Relative α (movingQ 1))
    (h : Polys) (fit : ∀ z ∈ h, Fits (dimQ (movingQ 1)+1) z)
    (enc : h.map (readP α) = (movingH K (movingQ 1)).map inc)
    (e : Polys) (cl : Closure α (movingQ 1) ((h,e),[],0))
    (av : ∀ v ∈ pivots (movingQ 1) ((h,e),[],0), Ar.available τ α (movingQ 1) ((h,e),[],0) v) :
    AtEncoding τ α (movingQ 1) h e (Moving.P : K) := by
  let q := movingQ 1
  let s : Spec := ((h,e),[],0)
  have hd := (moving_rank hi).1
  obtain ⟨len,he,h1⟩ := moving_span hi.isolated hd
  have hn : movingH K q ≠ [] := fun eq => (by decide : (12:ℕ) ≠ 0)
    (len.symm.trans (congrArg List.length eq))
  have ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) := enc.trans he
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  have hp : (Moving.P : K) ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  have joined := join hi hd ha cl hp hl hg hj kt fit av
  refine ⟨joined,fun rest => ?_⟩
  obtain ⟨t,ok⟩ := joined.2.2.2.2
  obtain ⟨sites,L,cov,com⟩ := extend hi kt cl fit av t ok rest
  have loc : LocalProblem α q := ⟨movingH K q,hn,h1,h,fit,enc,e,cl,sites⟩
  exact ⟨loc,red loc,keys.map (piece t) ++ L,cov,com⟩

theorem assemble (f : Solver) : Assembly f := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  let q := movingQ 1
  have hi : InputData r.σ r.α q := r.input
  obtain ⟨len,_,h1⟩ := moving_span hi.isolated (moving_rank hi).1
  obtain ⟨F,k,τ,kt,av⟩ := pivot_fields hi
  have all (h : Polys) (fit : ∀ z ∈ h, Fits (dimQ q+1) z)
      (enc : h.map (readP r.α) = (movingH r.K q).map inc)
      (e : Polys) (cl : Closure r.α q ((h,e),[],0)) :
      AtEncoding τ r.α q h e (Moving.P : r.K) :=
    on_encoding hi kt (reduce_one (live_request f 1)) h fit enc e cl (av _ fit cl)
  obtain ⟨h,fit,enc,e,cl⟩ := one_encoding hi (movingH r.K q)
  exact ⟨F,k,τ,kt,len,fun eq => (by decide : (12:ℕ) ≠ 0)
    (len.symm.trans (congrArg List.length eq)),h1,⟨h,fit,enc,e,cl,all h fit enc e cl⟩,all⟩

theorem moving (f : Solver) : MovingResult f := by
  let r := observed (live_request f 1)
  let := r.fld
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := assemble f
  intro rest
  obtain ⟨h,fit,enc,e,cl,hrest⟩ := rest
  obtain ⟨loc,rel,_⟩ := (all h fit enc e cl).2 hrest
  exact ⟨loc,rel⟩

theorem trials : Trials := by
  refine ⟨?_,full_degree_miss⟩
  intro p hp
  exact (exceptional_point p hp).2

theorem complete_uniform (hm : MovingInputs) (ho : OtherRequests) : R31Glue63.Uniform := by
  intro f hf hs a req
  by_cases h : a = R31Roots57.seedState (Moving.datum 1) 0
  · subst a
    exact (moving f (hm f hf hs)).1
  exact ho f hf hs a h req

theorem consume : Consumer := by
  intro hm ho hs
  have u := complete_uniform hm ho
  exact ⟨u,R31Glue63.selected u,R31Glue63.strict u hs,R31Glue63.endpoint u hs⟩

theorem target : Target :=
  ⟨fun f => ⟨assemble f,moving f⟩,trials,consume⟩


/-- The exact cost in pivot powers. The uniform bump used in Entry is safe
even for an arbitrarily long representative of a short polynomial. -/
theorem least_padding (a : LocalFrame τ α q s v l i)
    (hk : RingHom.ker a.ρ = ideal α (both q s v l)) (n : ℕ) :
    Nonempty (Chart τ α q s v l (padPatch i n)) ↔ degreeP l.1.1 + 1 - i.d ≤ n := by
  constructor
  · rintro ⟨c⟩
    have h : degreeP l.1.1 < i.d+n := c.pad
    omega
  exact fun h => repad a hk n (by omega)

/-- Padding words to their maximum length preserves their coded degree,
including the empty polynomial and repeated monomials. -/
theorem word_degree (b : ℕ) (w : Poly) : degreeP (padAt b w) = degreeP w := by
  have len (t) (ht : t ∈ padAt b w) : t.1.length = degreeP w := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    simp only [List.length_append,List.length_replicate,Nat.sub_add_cancel (degree_ge hy)]
  have bound (z : Poly) (hz : ∀ t ∈ z, t.1.length = degreeP w) : degreeP z ≤ degreeP w := by
    induction z with
    | nil => exact Nat.zero_le _
    | cons t z ih =>
      exact max_le (hz t List.mem_cons_self).le
        (ih (fun x hx => hz x (List.mem_cons_of_mem _ hx)))
  refine le_antisymm (bound _ len) ?_
  cases w with
  | nil => exact le_rfl
  | cons t z =>
    have ht : (List.replicate (degreeP (t::z) - t.1.length) b ++ t.1,t.2) ∈ padAt b (t::z) :=
      List.mem_map.mpr ⟨t,List.mem_cons_self,rfl⟩
    exact (len _ ht).symm.le.trans (degree_ge ht)

/-- Direct rival for an arbitrary raw Made witness. This gives its own
site, not necessarily the external site in a separate cover assertion. -/
theorem raw_made [NumberField K] (hi : InputData σ α q) (h : Made τ α q s p i) :
    ∃ b m l, R31Pivots63.Cut α b m p l ∧
      Nonempty (Chart τ α q s (V b) l i) ∧ Test α q s (V b) l := by
  obtain ⟨b,m,l,cut,_,a,hk,hd,_⟩ := h
  rw [word_degree] at hd
  let c : Chart τ α q s (V b) l i :=
    ⟨⟨a.ρ,a.point,a.frame,a.coord,a.ringEq,a.principal,hk,by omega⟩,a.jacobian,a.logRegular⟩
  exact ⟨b,m,l,cut,⟨c⟩,c.test hi⟩

end R31Assembly64
end
