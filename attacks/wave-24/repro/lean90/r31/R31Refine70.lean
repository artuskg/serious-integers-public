import R31RefineData70
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Refine70
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad Star gap peak dropPeak)
open R31Centres67 R31Arrangement68 R31Tail69
open R31Repair67 (SmallInc)
open R31Image68 (trim)
open R31Centres67 (entry)
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
  {q : R31Query57.Request} {H G : Rows K q} {τ : RingP K →+* F}

open scoped Classical
variable {n i k : ℕ} {A : Subring F}
section Kernel
/-- Specialize a zero in the generic torus, allowing arbitrary coefficient maps. -/
theorem specialize (hk : RingHom.ker τ = ideal α [torusEq q])
    {E : Type} [Field E] (f : RingP K →+* E)
    (tor : f (readP α (torusEq q)) = 0)
    {b : RingP K} (hb : τ b = 0) : f b = 0 := by
  have sub : ideal α [torusEq q] ≤ RingHom.ker f := by
    apply (below_ideal _ _ _).mpr
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact RingHom.mem_ker.mpr tor
  exact RingHom.mem_ker.mp (sub (hk ▸ (RingHom.mem_ker.mpr hb : b ∈ RingHom.ker τ)))

theorem clearSmall {m : ℕ} (D : RingP K) (N : Fin m → RingP K) (p : Small K m) :
    ∃ (r : ℕ) (b : RingP K), ∀ {E : Type} [Field E]
      (f : RingP K →+* E) (g : Small K m →+* E),
      (∀ a, g (C a) = f (C a)) →
      (∀ j, g (X j) * f D = f (N j)) → g p * f D ^ r = f b := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,?_⟩
    intro E _ f g co _
    simp [co]
  | add a b h l =>
    obtain ⟨r,x,u⟩ := h
    obtain ⟨s,y,v⟩ := l
    refine ⟨r+s,x*D^s+y*D^r,?_⟩
    intro E _ f g co rel
    simp only [map_add,map_mul,map_pow]
    rw [← u f g co rel,← v f g co rel]
    ring
  | mul_X a j h =>
    obtain ⟨r,x,u⟩ := h
    refine ⟨r+1,x*N j,?_⟩
    intro E _ f g co rel
    rw [map_mul,map_mul,← u f g co rel,← rel j,pow_succ]
    ring

def ratios (q : R31Query57.Request) (H : Rows K q) (i : ℕ) (t : RingP K →+* F) :=
  eval₂Hom (t.comp C) (fun j => t (entry q H j) / t (atRow q H i))
def valid (q : R31Query57.Request) (H : Rows K q) (i : ℕ) (t : RingP K →+* F) :=
  i < H.length ∧ t (atRow q H i) ≠ 0

theorem point (hk : RingHom.ker τ = ideal α [torusEq q]) (h : valid q H i τ) :
    Ratio α q H (i,0) τ (ratios q H i τ) := by
  have e : entry q H (slot q (i,0)) = atRow q H i := by
    rw [atSlot h.1 (Nat.succ_pos _),coordP,mul_one]
  refine ⟨RingHom.mem_ker.mp (hk.symm ▸ gen α List.mem_cons_self :
    readP α (torusEq q) ∈ RingHom.ker τ),e.symm ▸ h.2,fun a => by simp [ratios],?_⟩
  intro j _
  simp [ratios,e,div_mul_cancel₀ _ h.2]

theorem contraction (hk : RingHom.ker τ = ideal α [torusEq q])
    {ρ : RingP K →+* F} (pt : Ratio α q H (i,0) τ ρ)
    {J : Ideal (RingP K)} (im : ImageIdeal α q H (i,0) J) :
    (1 : RingP K) ∉ J ∧ Ideal.comap (SmallInc K (sizeQ q H)) J =
      RingHom.ker (ρ.comp (SmallInc K (sizeQ q H))) := by
  refine ⟨fun h => one_ne_zero (show (1:F) = 0 from
    (map_one ρ).symm.trans ((im _).mp h F τ ρ pt)),?_⟩
  let m := sizeQ q H
  let D := entry q H (slot q (i,0))
  let N := fun j : Fin m => entry q H j.val
  have usePt {E : Type} [Field E] {t r : RingP K →+* E}
      (z : Ratio α q H (i,0) t r) (j : Fin m) :
      (r.comp (SmallInc K m)) (X j) * t D = t (N j) := by
    change r (rename Fin.val (X j)) * t D = t (N j)
    rw [rename_X]
    exact z.2.2.2 j.val j.isLt
  ext p
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.comp_apply,im]
  refine ⟨fun f => f F τ ρ pt,?_⟩
  intro hp E _ t r z
  obtain ⟨l,b,clear⟩ := clearSmall D N p
  have hb := clear τ (ρ.comp (SmallInc K m)) (fun c => by simpa [SmallInc] using pt.2.2.1 c)
    (usePt pt)
  rw [RingHom.comp_apply,hp,zero_mul] at hb
  have u := clear t (r.comp (SmallInc K m)) (fun c => by simpa [SmallInc] using z.2.2.1 c)
    (usePt z)
  rw [specialize hk t z.1 hb.symm] at u
  exact (mul_eq_zero.mp u).resolve_right (pow_ne_zero _ z.2.1)
end Kernel

section Products
def valRow (q : R31Query57.Request) (H : Rows K q) (t : RingP K →+* F) (j : ℕ) :=
  t (atRow q H j)
def InRows (q : R31Query57.Request) (H : Rows K q) (i : ℕ) (t : RingP K →+* F) (A : Subring F) :=
  ∀ j < H.length, valRow q H t j / valRow q H t i ∈ A
def BaseIn (t : RingP K →+* F) (A : Subring F) :=
  XX t ∈ A ∧ YY t ∈ A ∧ BB t ∈ A ∧ TT t ∈ A

theorem prodValid (a : valid q H i τ) (b : valid q G k τ) :
    valid q (tensorRows q H G) (i*G.length+k) τ := by
  refine ⟨by rw [tensorLength]; exact indexBound a.1 b.1,?_⟩
  rw [atTensor a.1 b.1,map_mul]
  exact mul_ne_zero a.2 b.2

theorem fraction {j l : ℕ} (a : valid q H i τ) (b : valid q G k τ)
    (h : j < H.length) (g : l < G.length) :
    valRow q (tensorRows q H G) τ (j*G.length+l) /
      valRow q (tensorRows q H G) τ (i*G.length+k) =
      valRow q H τ j / valRow q H τ i * (valRow q G τ l / valRow q G τ k) := by
  simp only [valRow,atTensor h g,atTensor a.1 b.1,map_mul,div_mul_div_comm]

theorem prodIn (a : valid q H i τ) (b : valid q G k τ) :
    InRows q (tensorRows q H G) (i*G.length+k) τ A ↔
      InRows q H i τ A ∧ InRows q G k τ A := by
  have bound {u v : ℕ} (h : u < H.length) (g : v < G.length) :
      u*G.length+v < (tensorRows q H G).length := by rw [tensorLength]; exact indexBound h g
  constructor
  · intro w
    constructor
    · intro j hj
      have h := w _ (bound hj b.1)
      rwa [fraction a b hj b.1,div_self (show valRow q G τ k ≠ 0 from b.2),mul_one] at h
    intro l hl
    have h := w _ (bound a.1 hl)
    rwa [fraction a b a.1 hl,div_self (show valRow q H τ i ≠ 0 from a.2),one_mul] at h
  rintro ⟨h,g⟩ j hj
  rw [tensorLength] at hj
  obtain ⟨u,hu,v,hv,rfl⟩ := decompose hj
  rw [fraction a b hu hv]
  exact A.mul_mem (h u hu) (g v hv)

theorem col (_a : valid q H i τ) {j l : ℕ} (h : j < H.length) (g : l < dimQ q+1) :
    ratios q H i τ (X (slot q (j,l))) =
      valRow q H τ j / valRow q H τ i * τ (coordP K l) := by
  rw [ratios,eval₂Hom_X',atSlot h g,map_mul,div_mul_eq_mul_div]
  rfl

theorem cols (a : valid q H i τ) {l : ℕ} (g : l < dimQ q+1) :
    ratios q H i τ (X (slot q (i,l))) = τ (coordP K l) := by
  rw [col a a.1 g,div_self (show valRow q H τ i ≠ 0 from a.2),one_mul]

theorem generated (hd : dimQ q = 4) (a : valid q H i τ) :
    (∀ j < sizeQ q H, ratios q H i τ (X j) ∈ A) ↔ BaseIn τ A ∧ InRows q H i τ A := by
  constructor
  · intro h
    have base (l) (hl : l < 4) : τ (X l) ∈ A := by
      have hg : l+1 < dimQ q + 1 := by omega
      rw [show X l = coordP K (l+1) from rfl,← cols a hg]
      exact h _ (indexBound a.1 hg)
    refine ⟨⟨base 0 (by decide),base 1 (by decide),base 2 (by decide),base 3 (by decide)⟩,?_⟩
    intro j hj
    have g := h (slot q (j,0)) (indexBound hj (Nat.succ_pos _))
    rwa [col a hj (Nat.succ_pos _),coordP,map_one,mul_one] at g
  rintro ⟨⟨x,y,b,t⟩,r⟩ j hj
  obtain ⟨u,hu,l,hl,rfl⟩ := decompose (show j < H.length*(dimQ q+1) from hj)
  change ratios q H i τ (X (slot q (u,l))) ∈ A
  rw [col a hu hl]
  apply A.mul_mem (r u hu)
  rw [hd] at hl
  interval_cases l
  · rw [coordP,map_one]; exact A.one_mem
  · exact x
  · exact y
  · exact b
  exact t

theorem certify (hd : dimQ q = 4) (hk : RingHom.ker τ = ideal α [torusEq q])
    (a : valid q H i τ) {U : List F}
    (desc : ∀ A : Subring F, (SS τ)⁻¹ ∈ A →
      (BaseIn τ A ∧ InRows q H i τ A ↔ ∀ u ∈ U, u ∈ A)) :
    Contract α q H i τ (ratios q H i τ) U := by
  obtain ⟨J,im,_⟩ := (kernelLaw α q H H).2 (i,0)
  exact ⟨a.1,point hk a,⟨J,im⟩,fun _ => contraction hk (point hk a),
    fun _ _ s => (generated hd a).trans (desc _ s)⟩

theorem delta (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4) (a : valid q H i τ) :
    ratios q H i τ (readP α (divisorP q (i,0))) = SS τ * (YY τ * TT τ) := by
  have e (l : ℕ) (h : l < 4) :
      ratios q H i τ (X (slot q (i,l+1))) = τ (X l) := cols a (by omega)
  rw [divisorP,read_prod hc,tailY,y0,hd,show List.range 4 = [0,1,2,3] by decide]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_atom,
    cols a (Nat.succ_pos _),coordP,map_one,map_mul,e 0 (by decide),e 1 (by decide),
    e 2 (by decide),e 3 (by decide),SS,XX,YY,BB,TT]
  ring
end Products

section Packets
def Allowed (K : Type) [Field K] := axes K 3 ++ [linP K]
theorem choices {u : RingP K} (h : u ∈ Allowed K) :
    u = 1 ∨ u = X 0 ∨ u = X 1 ∨ u = X 2 ∨ u = linP K := by
  simpa [Allowed,axes,show List.range 3 = [0,1,2] by decide] using h

theorem keepP (hd : dimQ q = 4) : kept q (linP K) := by
  have hx : inc (shrink q (X 0 : RingP K)) = X 0 := keepX (by omega)
  unfold kept linP inc shrink
  unfold inc shrink at hx
  rw [map_sub,map_sub,hx,map_one,map_one]

theorem simpleRow {u : RingP K} (hd : dimQ q = 4) (h : u ∈ Allowed K) : kept q u := by
  rcases choices h with rfl|rfl|rfl|rfl|rfl
  · simp [kept,inc,shrink]
  · exact keepX (by omega)
  · exact keepX (by omega)
  · exact keepX (by omega)
  exact keepP hd

theorem baseMem {u : RingP K} (b : BaseIn τ A) (h : u ∈ Allowed K) : τ u ∈ A := by
  rcases choices h with rfl|rfl|rfl|rfl|rfl
  · rw [map_one];exact A.one_mem
  · exact b.1
  · exact b.2.1
  · exact b.2.2.1
  rw [linP,map_sub,map_one]
  exact A.sub_mem b.1 A.one_mem

theorem dressMem (b : BaseIn τ A) (m) (u : RingP K) (h : u ∈ wordsOf (axes K 3) m) :
    τ u ∈ A := by
  induction m generalizing u with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    rw [map_one];exact A.one_mem
  | succ m ih =>
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    rw [map_mul]
    exact A.mul_mem (baseMem b (List.mem_append_left _ hz)) (ih _ hw)

theorem rawMember {L : List (RingP K)} {u : RingP K} (hu : u ∈ L) :
    u ∈ raw q L :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨1,wordsOne _ _,mul_one _⟩⟩),
      List.mem_map.mpr ⟨1,wordsOne _ _,mul_one _⟩⟩)

theorem rawIndex {L : List (RingP K)} {u : RingP K} (hu : u ∈ L) (ke : kept q u) :
    ∃ a < (packet q L).length, atRow q (packet q L) a = u := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp
    (show shrink q u ∈ packet q L from List.mem_map.mpr ⟨_,rawMember hu,rfl⟩)
  exact ⟨j,hj,by rw [atRow,List.getElem?_eq_getElem hj,eq]; exact ke⟩

theorem regularPacket (hd : dimQ q = 4) (b : BaseIn τ A)
    {L : List (RingP K)} (sub : L ⊆ Allowed K)
    {u : RingP K} (pv : atRow q (packet q L) i = u)
    (ht : TT τ / τ u ∈ A) (hl : ∀ z ∈ L, τ z / τ u ∈ A) :
    InRows q (packet q L) i τ A := by
  intro j hj
  obtain ⟨p,hp,e⟩ := List.mem_map.mp (show (packet q L)[j] ∈ (raw q L).map (shrink q)
    from List.getElem_mem hj)
  unfold valRow
  rw [atRow,List.getElem?_eq_getElem hj,← e,pv]
  change τ (inc (shrink q p)) / τ u ∈ A
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [show inc (shrink q (productX K (dimQ q))) = _ from keepProduct q,hd]
    have h : productX K 4 = X 0 * X 1 * X 2 * X 3 := by
      simp [productX,show List.range 4 = [0,1,2,3] by decide,mul_assoc]
    rw [h,map_mul,map_mul,map_mul,mul_div_assoc]
    exact A.mul_mem (A.mul_mem (A.mul_mem b.1 b.2.1) b.2.2.1) ht
  obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  have mul {n : ℕ} (s w : RingP K) (hw : w ∈ wordsOf (axes K (dimQ q-1)) n)
      (hh : τ (inc (shrink q s)) / τ u ∈ A) :
      τ (inc (shrink q (s*w))) / τ u ∈ A := by
    have ke : inc (shrink q w) = w := keepWords n hw
    rw [show inc (shrink q (s*w)) = inc (shrink q s)*w by
      unfold inc shrink at ke ⊢; rw [map_mul,map_mul,ke]]
    rw [map_mul,mul_div_right_comm]
    rw [hd] at hw
    exact A.mul_mem hh (dressMem b _ w hw)
  apply mul z w hw
  rcases List.mem_cons.mp hz with rfl|hz
  · rw [show inc (shrink q (X (dimQ q-1) : RingP K)) = _ from keepX (by omega),hd]
    exact ht
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  apply mul x y hy
  rw [show inc (shrink q x) = x from simpleRow hd (sub hx)]
  exact hl x hx

def passing (L : List (RingP K)) := ∀ z ∈ L, z = X 1 ∨ z = linP K

theorem allSub (n : ℕ) : axes K 3 ++ repeatP K n ⊆ Allowed K := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact List.mem_append_left _ h
  exact List.mem_append_right _ (List.mem_singleton.mpr (List.mem_replicate.mp h).2)

theorem markedSub {L : List (RingP K)} (m : marked 3 (repeatP K n) L) : L ⊆ Allowed K :=
  fun _ h => allSub n ((List.mem_sublists.mp m.2.1).subset h)

theorem active {S : List (List (RingP K))} (hs : Schedule 3 (repeatP K n) S) :
    ∃ L ∈ S, passing L := by
  let z : K × (ℕ → K) := (1,fun j => if j = 1 then 0 else 1)
  let t : K × (ℕ → K) := (1,fun _ => 1)
  have hit : z ∈ locus 3 [X 1,linP K] := by simp [locus,lin,z,linP]
  have hp : t ∈ locus 3 [linP K] := by simp [locus,lin,t,linP]
  have non (c) (h : c ∈ axes K 3) : locus 3 [linP K] ≠ locus 3 [c] := by
    intro eq
    have ht : t ∈ locus 3 [c] := eq ▸ hp
    rcases List.mem_cons.mp h with rfl|h
    · simp [t,locus,lin] at ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp [t,locus,lin] at ht
  have m : marked 3 (repeatP K n) [X 1,linP K] := by
    refine ⟨?_,?_,⟨z,hit⟩,linP K,by simp,non,X 1,by simp,non _ ?_⟩
    · rw [repeatP,List.prod_replicate]
      apply pow_ne_zero
      intro h
      have ev := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
      simp [linP] at ev
    · apply List.mem_sublists.mpr
      rw [repeatP,List.replicate_succ]
      change [X 1,linP K].Sublist (1::X 0::X 1::X 2::linP K::_)
      exact .cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨1,List.mem_range.mpr (by decide),rfl⟩)
  obtain ⟨L,hL,eq⟩ := List.mem_map.mp (hs.2.1 _ m)
  have hz : z ∈ locus 3 L := eq.symm ▸ hit
  refine ⟨L,hL,?_⟩
  intro u hu
  have val := hz.2 u hu
  rcases choices (markedSub (hs.1 L hL) hu) with rfl|rfl|rfl|rfl|rfl
  · simp [z,lin] at val
  · simp [z,lin] at val
  · exact .inl rfl
  · simp [z,lin] at val
  exact .inr rfl

structure Nonzero (t : RingP K →+* F) : Prop where
  x : XX t ≠ 0
  y : YY t ≠ 0
  b : BB t ≠ 0
  t0 : TT t ≠ 0
  p : PP t ≠ 0

theorem yRatio (nz : Nonzero τ) : TT τ / YY τ = VV τ * ZZ τ := by
  unfold VV ZZ
  field_simp [nz.p,nz.y]

theorem packetPivot (hd : dimQ q = 4) (nz : Nonzero τ) {L : List (RingP K)}
    (m : marked 3 (repeatP K n) L) :
    ∃ j, valid q (packet q L) j τ ∧
      ∀ A : Subring F, BaseIn τ A → (SS τ)⁻¹ ∈ A →
        (VV τ ∈ A → ZZ τ ∈ A → InRows q (packet q L) j τ A) ∧
        (InRows q (packet q L) j τ A → passing L → VV τ ∈ A) := by
  have sub := markedSub m
  by_cases pass : passing L
  · obtain ⟨p,hp,_,r,hr,dif⟩ := m.2.2.2
    have both : X 1 ∈ L ∧ linP K ∈ L := by
      rcases pass _ hp with rfl|rfl <;> rcases pass _ hr with rfl|rfl
      · exact False.elim (dif rfl)
      · exact ⟨hp,hr⟩
      · exact ⟨hr,hp⟩
      exact False.elim (dif rfl)
    obtain ⟨j,hj,pv⟩ := rawIndex both.1 (simpleRow hd (sub both.1))
    refine ⟨j,⟨hj,by rw [pv];exact nz.y⟩,?_⟩
    intro A b _
    constructor
    · intro v z
      refine regularPacket hd b sub pv ?_ ?_
      · rw [show τ (X 1) = YY τ from rfl,yRatio nz]
        exact A.mul_mem v z
      intro l hl
      rcases pass _ hl with rfl|rfl
      · rw [div_self (show τ (X 1) ≠ 0 from nz.y)]
        exact A.one_mem
      rw [linP,map_sub,map_one]
      exact v
    intro a _
    obtain ⟨l,hl,pe⟩ := rawIndex both.2 (simpleRow hd (sub both.2))
    have h := a l hl
    unfold valRow at h
    rw [pe,pv,linP,map_sub,map_one] at h
    exact h
  unfold passing at pass
  push Not at pass
  obtain ⟨u,hu,h1,hp⟩ := pass
  have inv : τ u ≠ 0 ∧ ∀ A : Subring F, BaseIn τ A → (SS τ)⁻¹ ∈ A → (τ u)⁻¹ ∈ A := by
    rcases choices (sub hu) with rfl|rfl|e|rfl|e
    · simp
    · refine ⟨nz.x,fun A b hs => ?_⟩
      have e : (XX τ)⁻¹ = BB τ * (SS τ)⁻¹ := by unfold SS; field_simp [nz.x,nz.b]
      change (XX τ)⁻¹ ∈ A
      rw [e]; exact A.mul_mem b.2.2.1 hs
    · exact False.elim (h1 e)
    · refine ⟨nz.b,fun A b hs => ?_⟩
      have e : (BB τ)⁻¹ = XX τ * (SS τ)⁻¹ := by unfold SS; field_simp [nz.x,nz.b]
      change (BB τ)⁻¹ ∈ A
      rw [e];exact A.mul_mem b.1 hs
    exact False.elim (hp e)
  obtain ⟨j,hj,pv⟩ := rawIndex hu (simpleRow hd (sub hu))
  refine ⟨j,⟨hj,by rw [pv];exact inv.1⟩,?_⟩
  intro A b hs
  have v := inv.2 A b hs
  refine ⟨fun _ _ => regularPacket hd b sub pv ?_ ?_,fun _ a => False.elim (h1 ((a u hu).resolve_right hp))⟩
  · rw [div_eq_mul_inv];exact A.mul_mem b.2.2.2 v
  intro l hl
  rw [div_eq_mul_inv];exact A.mul_mem (baseMem b (sub hl)) v

theorem packets (hd : dimQ q = 4) (nz : Nonzero τ)
    (S : List (List (RingP K))) (ms : ∀ L ∈ S, marked 3 (repeatP K n) L)
    (a : valid q H i τ) :
    ∃ j, valid q (grow q H (S.map (packet q))) j τ ∧
      ∀ A : Subring F, BaseIn τ A → (SS τ)⁻¹ ∈ A →
        (InRows q H i τ A → VV τ ∈ A → ZZ τ ∈ A →
          InRows q (grow q H (S.map (packet q))) j τ A) ∧
        (InRows q (grow q H (S.map (packet q))) j τ A →
          InRows q H i τ A ∧ ∀ L ∈ S, passing L → VV τ ∈ A) := by
  induction S generalizing H i with
  | nil => exact ⟨i,a,fun _ _ _ => ⟨fun h _ _ => h,fun h => ⟨h,by simp⟩⟩⟩
  | cons L S ih =>
    obtain ⟨l,hl,d⟩ := packetPivot hd nz (ms L List.mem_cons_self)
    obtain ⟨j,hj,u⟩ := ih (fun _ h => ms _ (List.mem_cons_of_mem L h)) (prodValid a hl)
    refine ⟨j,hj,?_⟩
    intro A b s
    obtain ⟨f,g⟩ := u A b s
    obtain ⟨m,r⟩ := d A b s
    refine ⟨fun h v z => f ((prodIn a hl).mpr ⟨h,m v z⟩) v z,?_⟩
    intro h
    obtain ⟨o,p⟩ := g h
    obtain ⟨t,w⟩ := (prodIn a hl).mp o
    refine ⟨t,?_⟩
    intro M hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact r w
    exact p M hm

theorem start (hd : dimQ q = 4) (nz : Nonzero τ)
    {S : List (List (RingP K))} (hs : Schedule 3 (repeatP K n) S) :
    let W := grow q (startRows q (repeatP K n)) (S.map (packet q))
    ∃ j, valid q W j τ ∧ ∀ A : Subring F, BaseIn τ A → (SS τ)⁻¹ ∈ A →
      (VV τ ∈ A → ZZ τ ∈ A → InRows q W j τ A) ∧ (InRows q W j τ A → VV τ ∈ A) := by
  intro W
  let L := axes K (dimQ q - 1) ++ repeatP K n
  have sub : L ⊆ Allowed K := by unfold L; rw [hd];exact allSub n
  have one : (1 : RingP K) ∈ L := List.mem_append_left _ List.mem_cons_self
  obtain ⟨l,hl,pv⟩ := rawIndex one (simpleRow hd (sub one))
  have a : valid q (packet q L) l τ := ⟨hl,by rw [pv,map_one];exact one_ne_zero⟩
  obtain ⟨j,hj,t⟩ := packets hd nz S hs.1 a
  obtain ⟨M,hm,pass⟩ := active hs
  refine ⟨j,hj,?_⟩
  intro A b s
  obtain ⟨u,v⟩ := t A b s
  refine ⟨u (regularPacket hd b sub pv ?_ ?_),fun h => (v h).2 M hm pass⟩
  · rw [map_one,div_one];exact b.2.2.2
  intro z hz
  rw [map_one,div_one];exact baseMem b (sub hz)
end Packets

section Strips
theorem readBlock (hd : dimQ q = 4) {p : RingP K} (hp : kept q p) :
    valRow q (block q p) τ 0 = XX τ * YY τ * BB τ * TT τ ∧
    valRow q (block q p) τ 1 = XX τ * YY τ * BB τ * τ p := by
  have e : kept q (ground K q) := by
    have eq : ground K q = X 0 * X 1 * X 2 := by
      simp [ground,hd,productX,show List.range 3 = [0,1,2] by decide,mul_assoc]
    rw [eq]
    exact keepMul (keepMul (keepX (by omega)) (keepX (by omega))) (keepX (by omega))
  have base : ground K q = X 0 * X 1 * X 2 := by
    simp [ground,hd,productX,show List.range 3 = [0,1,2] by decide,mul_assoc]
  change τ (inc (shrink q (productX K (dimQ q)))) = _ ∧ τ (inc (shrink q (ground K q * p))) = _
  rw [show inc (shrink q (productX K (dimQ q))) = _ from keepProduct q,
    show inc (shrink q (ground K q * p)) = _ from keepMul e hp, productEq K (by omega : 0 < dimQ q),
    base,fibreX,hd]
  simp only [map_mul,XX,YY,BB,TT]
  constructor <;> first | rfl | trivial

theorem twoRows (h : G.length = 2) (a : valid q G k τ) :
    InRows q G k τ A ↔ valRow q G τ (1-k) / valRow q G τ k ∈ A := by
  refine ⟨fun u => u _ (by omega),?_⟩
  intro t j hj
  by_cases eq : j = k
  · rw [eq,div_self (show valRow q G τ k ≠ 0 from a.2)]
    exact A.one_mem
  have := a.1
  rw [show j = 1-k by omega]
  exact t

theorem keepPow (hd : dimQ q = 4) (l : ℕ) : kept q ((linP K)^l) := by
  have h := keepP (K := K) hd
  unfold kept inc shrink at h ⊢
  rw [map_pow,map_pow,h]

theorem tBlock (hd : dimQ q = 4) (nz : Nonzero τ) (l : ℕ) :
    let G := block q ((linP K)^(l+2))
    valid q G 0 τ ∧ valRow q G τ 1 / valRow q G τ 0 = PP τ ^ l * WW τ := by
  intro G
  obtain ⟨a,b⟩ := readBlock (τ := τ) hd (keepPow hd (l+2))
  have ne := mul_ne_zero (mul_ne_zero nz.x nz.y) nz.b
  refine ⟨⟨by change 0 < 2;decide,?_⟩,?_⟩
  · change valRow q G τ 0 ≠ 0
    rw [a];exact mul_ne_zero ne nz.t0
  rw [a,b,map_pow,linP,map_sub,map_one,mul_div_mul_left _ _ ne]
  change PP τ ^ (l+2) / TT τ = _
  rw [pow_add,mul_div_assoc];rfl

def later (K : Type) [Field K] (q : R31Query57.Request) (l : ℕ) := block q ((linP K)^(l+2))
theorem laterList (hd : dimQ q = 4) (nz : Nonzero τ)
    (a : valid q H i τ) (T : List ℕ) :
    ∃ j, valid q (grow q H (T.map (later K q))) j τ ∧
      ∀ A : Subring F, InRows q (grow q H (T.map (later K q))) j τ A ↔
        InRows q H i τ A ∧ ∀ l ∈ T, PP τ ^ l * WW τ ∈ A := by
  induction T generalizing H i with
  | nil => exact ⟨i,a,fun A => by simp [grow]⟩
  | cons l T ih =>
    obtain ⟨h,e⟩ := tBlock hd nz l
    obtain ⟨j,hj,r⟩ := ih (prodValid a h)
    refine ⟨j,hj,?_⟩
    intro A
    change InRows q (grow q (tensorRows q H (block q ((linP K)^(l+2)))) (T.map (later K q))) j τ A ↔ _
    rw [r,prodIn a h,twoRows rfl h]
    simp only [show 1-0 = (1:ℕ) by decide,e,List.forall_mem_cons,and_assoc]

theorem listEq (q : R31Query57.Request) (n : ℕ) :
    strips q (repeatP K n) = block q (linP K) :: (List.range n).map (later K q) := by
  unfold strips repeatP
  rw [List.length_replicate,show n+2-1 = n+1 by omega,List.range_succ_eq_map,
    List.map_cons,List.map_map,List.take_replicate,min_eq_left (by omega : 0+1 ≤ n+2),
    List.prod_replicate,pow_one]
  congr 1
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  simp only [Function.comp_apply,List.take_replicate,min_eq_left (by omega : j.succ+1 ≤ n+2),
    List.prod_replicate,later]

theorem firstStrip (hd : dimQ q = 4) (nz : Nonzero τ) :
    valid q (block q (linP K)) 1 τ ∧
      ∀ A : Subring F, InRows q (block q (linP K)) 1 τ A ↔ ZZ τ ∈ A := by
  obtain ⟨a,b⟩ := readBlock (τ := τ) hd (keepP hd)
  have ne := mul_ne_zero (mul_ne_zero nz.x nz.y) nz.b
  rw [show τ (linP K) = PP τ by rw [linP,map_sub,map_one];rfl] at b
  have h : valid q (block q (linP K)) 1 τ := by
    refine ⟨by change 1 < 2;decide,?_⟩
    change valRow q (block q (linP K)) τ 1 ≠ 0
    rw [b];exact mul_ne_zero ne nz.p
  refine ⟨h,?_⟩
  intro A
  rw [twoRows rfl h,show 1-1 = (0:ℕ) by decide,a,b,mul_div_mul_left _ _ ne]
  rfl

theorem bareIn (hd : dimQ q = 4) (nz : Nonzero τ)
    {S : List (List (RingP K))} (hs : Schedule 3 (repeatP K n) S) :
    let H := before q n S
    ∃ i, valid q H i τ ∧ ∀ A : Subring F, (SS τ)⁻¹ ∈ A →
      (BaseIn τ A ∧ InRows q H i τ A ∧ PP τ ^ n * WW τ ∈ A ↔
        ∀ u ∈ bareCoords τ, u ∈ A) := by
  intro H
  obtain ⟨j,hj,w⟩ := start hd nz hs
  obtain ⟨a,e⟩ := firstStrip hd nz
  obtain ⟨l,hl,u⟩ := laterList hd nz (prodValid hj a) (List.range n)
  dsimp only [H,before]
  rw [listEq]
  refine ⟨l,hl,?_⟩
  intro A s
  simp only [bareCoords,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  change BaseIn τ A ∧ InRows q (grow q (tensorRows q
    (grow q (startRows q (repeatP K n)) (S.map (packet q))) (block q (linP K)))
      ((List.range n).map (later K q))) l τ A ∧ _ ↔ _
  rw [u,prodIn hj a,e]
  constructor
  · rintro ⟨b,⟨⟨r,z⟩,mem⟩,last⟩
    refine ⟨b.2.1,(w A b s).2 r,z,?_,A.sub_mem b.2.2.1 A.one_mem⟩
    by_cases h : n = 0
    · simpa [h] using last
    simpa using mem 0 (List.mem_range.mpr (by omega))
  rintro ⟨y,v,z,x,d⟩
  have p : PP τ ∈ A := by
    rw [show PP τ = VV τ * YY τ from (div_mul_cancel₀ _ nz.y).symm]
    exact A.mul_mem v y
  have b : BaseIn τ A := by
    refine ⟨?_,y,?_,?_⟩
    · simpa [PP] using A.add_mem p A.one_mem
    · simpa using A.add_mem d A.one_mem
    rw [show TT τ = ZZ τ * PP τ from (div_mul_cancel₀ _ nz.p).symm]
    exact A.mul_mem z p
  exact ⟨b,⟨⟨(w A b s).1 v z,z⟩,fun l _ => A.mul_mem (A.pow_mem p l) x⟩,
    A.mul_mem (A.pow_mem p n) x⟩
end Strips

section Generic
theorem nzBase (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (hk : RingHom.ker τ = ideal α [torusEq q]) : Nonzero τ := by
  refine ⟨tor_nonzero hc hk _ (by omega : 0 < dimQ q),
    tor_nonzero hc hk _ (by omega : 1 < dimQ q),
    tor_nonzero hc hk _ (by omega : 2 < dimQ q),
    tor_nonzero hc hk _ (by omega : 3 < dimQ q),?_⟩
  let E := FractionRing (RingP K)
  let j := algebraMap (RingP K) E
  have inj : Function.Injective j := IsFractionRing.injective _ _
  let t := R31Construct62.ins j 4 (productX K 4)
  have ne : j (productX K 4) ≠ 0 := by
    apply (map_ne_zero_iff j inj).mpr
    simp [productX,show List.range 4 = [0,1,2,3] by decide]
  have eq : t (readP α (torusEq q)) = 0 := by
    rw [torus_read hc,hd,map_sub,map_mul,map_one]
    have fix : t (productX K 4) = j (productX K 4) := by
      simp [productX,show List.range 4 = [0,1,2,3] by decide,t,ins_X]
    rw [fix,show t (X 4) = _ from ins_X j 4 _ 4,ite_eq_left rfl,mul_inv_cancel₀ ne,sub_self]
  intro e
  have hz : τ (linP K) = 0 := by rw [linP,map_sub,map_one];exact e
  have h := specialize hk t eq hz
  have ht : t (linP K) = j (linP K) := by simp [linP,t,ins_X]
  rw [ht,map_eq_zero_iff _ inj] at h
  have v := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:K))) h
  simp [linP] at v

def den (K : Type) [Field K] : RingP K := linP K * X 1 * X 3
def nums (K : Type) [Field K] (k : ℕ) : Fin 4 → RingP K :=
  let p := linP K
  let y : RingP K := X 1
  let t : RingP K := X 3
  let a : RingP K := X 2 - 1
  if k = 0 then ![t^2*y,y^2*p^2,p^2*t,a*den K]
  else ![y*den K,t^2,p^3*y,a*den K]

theorem rational (h : Nonzero τ) (k : ℕ) (l : Fin 4) :
    coords τ k l * τ (den K) = τ (nums K k l) := by
  have np : τ (X 0) - 1 ≠ 0 := h.p
  have ny : τ (X 1) ≠ 0 := h.y
  have nt : τ (X 3) ≠ 0 := h.t0
  by_cases e : k = 0 <;> fin_cases l <;>
    simp [coords,nums,den,linP,ZZ,WW,VV,XX,YY,TT,PP,BB,e] <;>
      field_simp

theorem separate
    (hk : RingHom.ker τ = ideal α [torusEq q]) (nz : Nonzero τ)
    {E : Type} [Field E] (t : RingP K →+* E) (tor : t (readP α (torusEq q)) = 0)
    (nt : Nonzero t) (k : ℕ)
    (inj : Function.Injective (eval₂Hom (t.comp C) (coords t k))) :
    Function.Injective (eval₂Hom (τ.comp C) (coords τ k)) := by
  intro x y eq
  let g := eval₂Hom (τ.comp C) (coords τ k)
  let f := eval₂Hom (t.comp C) (coords t k)
  obtain ⟨l,b,w⟩ := clearSmall (den K) (nums K k) (x-y)
  have h := w τ g (fun c => by simp [g]) (fun i => by
    unfold g; rw [eval₂Hom_X'];exact rational nz k i)
  rw [map_sub,sub_eq_zero.mpr (show g x = g y from eq),zero_mul] at h
  have use := w t f (fun c => by simp [f]) (fun i => by
    unfold f; rw [eval₂Hom_X'];exact rational nt k i)
  have d : t (den K) ≠ 0 := by
    rw [den,map_mul,map_mul,linP,map_sub,map_one]
    exact mul_ne_zero (mul_ne_zero nt.p nt.y) nt.t0
  rw [specialize hk t tor h.symm,map_sub] at use
  exact inj (sub_eq_zero.mp ((mul_eq_zero.mp use).resolve_right (pow_ne_zero _ d)))

theorem independent (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (hk : RingHom.ker τ = ideal α [torusEq q]) (nz : Nonzero τ) (k : ℕ) :
    Function.Injective (eval₂Hom (τ.comp C) (coords τ k)) := by
  let E := FractionRing (Small K 4)
  let j := algebraMap (Small K 4) E
  have inj : Function.Injective j := IsFractionRing.injective _ _
  let c := j (X 0)
  let u := j (X 1)
  let d := j (X 2)
  let a := j (X 3)
  let p := c*u*d
  let x := 1+p
  let b := 1+a
  let y := if k = 0 then c*u else c
  let z := if k = 0 then c else c*u
  let t := p*z
  have nc : c ≠ 0 := (map_ne_zero_iff j inj).mpr (X_ne_zero _)
  have nu : u ≠ 0 := (map_ne_zero_iff j inj).mpr (X_ne_zero _)
  have nd : d ≠ 0 := (map_ne_zero_iff j inj).mpr (X_ne_zero _)
  have np := mul_ne_zero (mul_ne_zero nc nu) nd
  have ny : y ≠ 0 := by unfold y;split;exact mul_ne_zero nc nu;exact nc
  have nz' : z ≠ 0 := by unfold z;split;exact nc;exact mul_ne_zero nc nu
  have nt := mul_ne_zero np nz'
  have nx : x ≠ 0 := by
    have h : x = j (1+X 0*X 1*X 2) := by simp only [x,p,c,u,d,map_mul,map_add,map_one]
    rw [h,map_ne_zero_iff _ inj]
    intro eq
    have e := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (0:K))) eq
    simp at e
  have nb : b ≠ 0 := by
    have h : b = j (1+X 3) := by simp only [b,a,map_add,map_one]
    rw [h,map_ne_zero_iff _ inj]
    intro eq
    have e := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (0:K))) eq
    simp at e
  let f := eval₂Hom (j.comp C) (fun l : ℕ =>
    if l = 0 then x else if l = 1 then y else if l = 2 then b else
    if l = 3 then t else (x*y*b*t)⁻¹)
  have hx : XX f = x := by simp [XX,f]
  have hy : YY f = y := by simp [YY,f]
  have hb : BB f = b := by simp [BB,f]
  have ht : TT f = t := by simp [TT,f]
  have hp : PP f = p := by rw [PP,hx];exact add_sub_cancel_left _ _
  have tor : f (readP α (torusEq q)) = 0 := by
    rw [torus_read hc,hd,map_sub,map_mul,map_one,
      show productX K 4 = X 0*X 1*X 2*X 3 by
        simp [productX,show List.range 4 = [0,1,2,3] by decide,mul_assoc],
      map_mul,map_mul,map_mul]
    simp only [XX,YY,BB,TT] at hx hy hb ht
    rw [hx,hy,hb,ht,show f (X 4) = (x*y*b*t)⁻¹ by simp [f],
      mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero nx ny) nb) nt),sub_self]
  have nf : Nonzero f := ⟨hx.symm ▸ nx,hy.symm ▸ ny,hb.symm ▸ nb,ht.symm ▸ nt,hp.symm ▸ np⟩
  have coord : coords f k = fun l => j (X l) := by
    have ez : ZZ f = z := by rw [ZZ,ht,hp];exact mul_div_cancel_left₀ _ np
    have ea : BB f-1 = a := by rw [hb];exact add_sub_cancel_left _ _
    by_cases e : k = 0
    · have ev : VV f = d := by
        rw [VV,hp,hy,show y = c*u by simp [y,e]]
        exact mul_div_cancel_left₀ _ (mul_ne_zero nc nu)
      have eu : YY f / z = u := by
        rw [hy,show y = c*u by simp [y,e],show z = c by simp [z,e]]
        exact mul_div_cancel_left₀ _ nc
      rw [coords,ite_eq_left e,ez,eu,ev,ea,show z = c by simp [z,e]]
      funext l; fin_cases l <;> rfl
    have ew : WW f = d := by
      rw [WW,hp,ht]
      change p^2 / (p*z) = d
      rw [sq,mul_div_mul_left _ _ np,show z = c*u by simp [z,e]]
      exact mul_div_cancel_left₀ _ (mul_ne_zero nc nu)
    have eu : z / YY f = u := by
      rw [hy,show y = c by simp [y,e],show z = c*u by simp [z,e]]
      exact mul_div_cancel_left₀ _ nc
    rw [coords,ite_eq_right e,ez,eu,ew,ea,hy,show y = c by simp [y,e]]
    funext l; fin_cases l <;> rfl
  have eq : eval₂Hom (f.comp C) (coords f k) = j := by
    apply MvPolynomial.ringHom_ext
    · intro s;simp [f]
    intro l;rw [eval₂Hom_X',coord]
  apply separate hk nz f tor nf k
  rwa [eq]
end Generic

section Repair
theorem eulerDiff (K : Type) [Field K] (n k : ℕ) :
    X 2 * pderiv 2 (polar K n k) - X 0 * pderiv 0 (polar K n k) = polar K n k := by
  have a : (0:Fin 4) ≠ 2 := by decide
  have b : (1:Fin 4) ≠ 2 := by decide
  have c : (1:Fin 4) ≠ 0 := by decide
  induction n with
  | zero =>
    by_cases h : k = 0 <;>
      simp [polar,opp,h,pderiv_X_of_ne b,
        pderiv_X_of_ne c,pderiv_X_of_ne a.symm,mul_comm]
  | succ n ih =>
    have r : polar K (n+1) k = X 0 * X 1 * X 2 * polar K n k := by
      rw [polar,polar,opp,opp,pow_succ',mul_assoc]
    rw [r]
    simp only [pderiv_mul,pderiv_X_self,pderiv_X_of_ne a,pderiv_X_of_ne a.symm,
      pderiv_X_of_ne b,pderiv_X_of_ne c]
    linear_combination X 0 * X 1 * X 2 * ih

theorem transversal (K : Type) [Field K] (n k : ℕ) : Test K n k := by
  intro E _ f c u d s hs
  constructor
  · simp [hs,mul_eq_zero,or_assoc]
  intro l b _ supported atOne rel
  have e := congrArg f (eulerDiff K n k)
  rw [map_sub,map_mul,map_mul] at e
  have clear (i : Fin 4) : b * (f (X i) * f (pderiv i (polar K n k))) = 0 := by
    linear_combination f (X i) * rel i - supported i
  have z : b * f (polar K n k) = 0 := by rw [← e,mul_sub,clear,clear,sub_zero]
  rw [mul_add,mul_one,z,add_zero] at atOne
  exact ⟨funext (fun i => by simpa [atOne] using rel i),atOne⟩

theorem repairRows (hd : dimQ q = 4) :
    PowerRow q (extra K q) ∧
    atRow q (extra K q) 0 = X 0 * X 1 * X 2 * X 3 ∧
    atRow q (extra K q) 1 = X 0 * X 1 * X 2 * (linP K * X 1) := by
  have e : ground K q = X 0 * X 1 * X 2 := by
    simp [ground,hd,productX,show List.range 3 = [0,1,2] by decide,mul_assoc]
  have g : kept q (ground K q) := by
    rw [e]; exact keepMul (keepMul (keepX (by omega)) (keepX (by omega))) (keepX (by omega))
  refine ⟨blockPower _ _,?_,?_⟩
  · change inc (shrink q (productX K (dimQ q))) = _
    rw [show inc (shrink q (productX K (dimQ q))) = _ from keepProduct q,
      productEq K (by omega : 0 < dimQ q),e,fibreX,hd]
  change inc (shrink q (ground K q * (linP K * X 1))) = _
  exact (show inc (shrink q (ground K q * (linP K * X 1))) = _ from
    keepMul g (keepMul (keepP hd) (keepX (by omega)))).trans (by rw [e])

theorem repairRatio (hd : dimQ q = 4) (nz : Nonzero τ) (h : k < 2) :
    valid q (extra K q) k τ ∧
    valRow q (extra K q) τ (1-k) / valRow q (extra K q) τ k = coords τ k 1 := by
  obtain ⟨_,a,b⟩ := repairRows (K := K) hd
  have r : valRow q (extra K q) τ 0 = XX τ * YY τ * BB τ * TT τ := by
    rw [valRow,a,map_mul,map_mul,map_mul];rfl
  have s : valRow q (extra K q) τ 1 = XX τ * YY τ * BB τ * (PP τ * YY τ) := by
    rw [valRow,b,map_mul,map_mul,map_mul,map_mul,linP,map_sub,map_one];rfl
  have ne := mul_ne_zero (mul_ne_zero nz.x nz.y) nz.b
  interval_cases k
  · refine ⟨⟨by change 0 < 2;decide,?_⟩,?_⟩
    · change valRow q (extra K q) τ 0 ≠ 0
      rw [r];exact mul_ne_zero ne nz.t0
    change valRow q (extra K q) τ 1 / valRow q (extra K q) τ 0 = YY τ / ZZ τ
    rw [r,s,mul_div_mul_left _ _ ne,ZZ]
    field_simp [nz.p,nz.t0]
  refine ⟨⟨by change 1 < 2;decide,?_⟩,?_⟩
  · change valRow q (extra K q) τ 1 ≠ 0
    rw [s];exact mul_ne_zero ne (mul_ne_zero nz.p nz.y)
  change valRow q (extra K q) τ 0 / valRow q (extra K q) τ 1 = ZZ τ / YY τ
  rw [r,s,mul_div_mul_left _ _ ne,ZZ]
  field_simp [nz.p,nz.y]

theorem chartLaw (nz : Nonzero τ) (k n : ℕ) :
    let e := coords τ k
    let c := e 0
    let u := e 1
    let d := e 2
    (if k = 0 then YY τ = c*u ∧ WW τ = u*d else ZZ τ = c*u ∧ VV τ = u*d) ∧
    SS τ = locusUnit c u d (e 3) ∧ YY τ * TT τ = c^3*u^2*d ∧
    PP τ ^ n * WW τ = opp n k c u d ∧
    ∀ A : Subring F, ((∀ z ∈ bareCoords τ, z ∈ A) ∧ u ∈ A ↔ ∀ z ∈ [c,u,d,e 3], z ∈ A) := by
  intro e c u d
  have hn : ZZ τ ≠ 0 := div_ne_zero nz.t0 nz.p
  have yv : YY τ * VV τ = PP τ := mul_div_cancel₀ _ nz.y
  have zw : ZZ τ * WW τ = PP τ := by
    unfold ZZ WW;field_simp [nz.t0,nz.p]
  have tp : TT τ = ZZ τ * PP τ := (div_mul_cancel₀ _ nz.p).symm
  have a : e 3 = BB τ - 1 := by simp [e,coords];split <;> rfl
  have inv : (if k = 0 then YY τ = c*u ∧ WW τ = u*d else ZZ τ = c*u ∧ VV τ = u*d) ∧
      PP τ = c*u*d ∧ YY τ * ZZ τ = c^2*u ∧ WW τ = (if k = 0 then u*d else d) ∧
      ∀ A : Subring F, ((∀ z ∈ bareCoords τ, z ∈ A) ∧ u ∈ A ↔ ∀ z ∈ [c,u,d,e 3], z ∈ A) := by
    by_cases h : k = 0
    · have r : c = ZZ τ := by simp [c,e,coords,h]
      have v : d = VV τ := by simp [d,e,coords,h]
      have y : YY τ = c*u := by
        rw [r,show u = YY τ / ZZ τ by simp [u,e,coords,h],mul_div_cancel₀ _ hn]
      have w : WW τ = u*d := by
        apply mul_left_cancel₀ hn
        rw [zw,← yv,y,r,v,mul_assoc]
      rw [ite_eq_left h,ite_eq_left h]
      refine ⟨⟨y,w⟩,by rw [← y,v,yv],by rw [y,r];ring,w,?_⟩
      intro A
      simp only [bareCoords,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
        and_true,a,← r,← v,y,w]
      exact ⟨fun ⟨⟨_,x,z,_,b⟩,l⟩ => ⟨z,l,x,b⟩,
        fun ⟨z,l,x,b⟩ => ⟨⟨A.mul_mem z l,x,z,A.mul_mem l x,b⟩,l⟩⟩
    have r : c = YY τ := by simp [c,e,coords,h]
    have v : d = WW τ := by simp [d,e,coords,h]
    have z : ZZ τ = c*u := by
      rw [r,show u = ZZ τ / YY τ by simp [u,e,coords,h],mul_div_cancel₀ _ nz.y]
    have w : VV τ = u*d := by
      apply mul_left_cancel₀ nz.y
      rw [yv,← zw,z,r,v,mul_assoc]
    rw [ite_eq_right h,ite_eq_right h]
    refine ⟨⟨z,w⟩,by rw [← z,v,zw],by rw [z,r];ring,v.symm,?_⟩
    intro A
    simp only [bareCoords,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true,a,← r,← v,z,w]
    exact ⟨fun ⟨⟨x,_,_,y,b⟩,l⟩ => ⟨x,l,y,b⟩,
      fun ⟨x,l,y,b⟩ => ⟨⟨x,A.mul_mem l y,A.mul_mem x l,y,b⟩,l⟩⟩
  obtain ⟨rel,p,m,w,eq⟩ := inv
  refine ⟨rel,?_,?_,?_,eq⟩
  · rw [SS,locusUnit,a,← p,PP];ring
  · rw [tp,← mul_assoc,m,p];ring
  rw [opp,← p,← w]

theorem joinedValid (w : G.length = 2) (a : valid q H i τ) (b : valid q G k τ) :
    valid q (tensorRows q H G) (i*2+k) τ := by simpa only [w] using prodValid a b

theorem joinedIn (w : G.length = 2) (a : valid q H i τ) (b : valid q G k τ) :
    InRows q (tensorRows q H G) (i*2+k) τ A ↔ InRows q H i τ A ∧
      valRow q G τ (1-k) / valRow q G τ k ∈ A := by
  simpa only [w,twoRows w b] using (prodIn (A := A) a b)

theorem joinedVal (w : G.length = 2) (a : valid q H i τ) (b : valid q G k τ)
    {j l : ℕ} (h : j < H.length) (g : l < 2) :
    valRow q (tensorRows q H G) τ (j*2+l) / valRow q (tensorRows q H G) τ (i*2+k) =
      valRow q H τ j / valRow q H τ i * (valRow q G τ l / valRow q G τ k) := by
  simpa only [w] using fraction a b h (show l < G.length by omega)

theorem lastRows (hd : dimQ q = 4) (nz : Nonzero τ) (a : valid q H i τ) (n : ℕ) :
    let V := tensorRows q H (block q (repeatP K n).prod)
    let ρ := ratios q V (i*2) τ
    valid q V (i*2) τ ∧
    (∀ A : Subring F, InRows q V (i*2) τ A ↔ InRows q H i τ A ∧ PP τ ^ n * WW τ ∈ A) ∧
    ρ (other q (i,0) 0) = PP τ ^ n * WW τ ∧
    ∀ l < H.length, ρ (X (slot q (l*2,0))) = valRow q H τ l / valRow q H τ i := by
  intro V ρ
  let G := block q (repeatP K n).prod
  have t : valid q G 0 τ ∧ valRow q G τ 1 / valRow q G τ 0 = PP τ ^ n * WW τ := by
    unfold G repeatP;rw [List.prod_replicate];exact tBlock hd nz n
  have v : valid q V (i*2) τ := joinedValid rfl a t.1
  have coord {l r : ℕ} (hl : l < H.length) (hr : r < 2) :
      ρ (X (slot q (l*2+r,0))) =
        valRow q H τ l / valRow q H τ i * (valRow q G τ r / valRow q G τ 0) := by
    have h : l*2+r < V.length := by
      unfold V; rw [tensorLength];exact indexBound hl hr
    unfold ρ
    rw [col v h (Nat.succ_pos _),coordP,map_one,mul_one]
    exact joinedVal rfl a t.1 hl hr
  refine ⟨v,?_,?_,?_⟩
  · intro A
    exact (joinedIn (A := A) rfl a t.1).trans (by rw [show 1-0 = (1:ℕ) by decide,t.2])
  · change ρ (X (slot q (i*2+1,0))) = _
    rw [coord a.1 (by decide),div_self (show valRow q H τ i ≠ 0 from a.2),one_mul,t.2]
  intro l hl
  have eq := coord hl (by decide : 0 < 2)
  rwa [Nat.add_zero,div_self (show valRow q G τ 0 ≠ 0 from t.1.2),mul_one] at eq

theorem child (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (hk : RingHom.ker τ = ideal α [torusEq q]) (nz : Nonzero τ)
    (a : valid q H i τ)
    (desc : ∀ A : Subring F, (SS τ)⁻¹ ∈ A →
      (BaseIn τ A ∧ InRows q H i τ A ∧ PP τ ^ n * WW τ ∈ A ↔
        ∀ u ∈ bareCoords τ, u ∈ A)) (h : k < 2) : Chart α q n H i τ k := by
  unfold Chart
  intro B j V e c u d
  obtain ⟨b,ratio⟩ := repairRatio hd nz h
  have bj : valid q B j τ := joinedValid rfl a b
  obtain ⟨v,inside,op,old⟩ := lastRows hd nz bj n
  obtain ⟨rel,s,m,y,alg⟩ := chartLaw nz k n
  refine ⟨independent hc hd hk nz k,rel,s,⟨ratios q V (j*2) τ,certify hd hk v ?_,?_,?_,op,
    op.trans y⟩,transversal _ _ _⟩
  · intro A hs
    have ib : InRows q B j τ A ↔ InRows q H i τ A ∧ u ∈ A :=
      (joinedIn rfl a b).trans (by rw [ratio])
    rw [inside,ib,← alg A,← desc A hs]
    tauto
  · have bound : i*2+(1-k) < B.length := by
      unfold B;rw [tensorLength]; exact indexBound a.1 (by omega : 1-k < 2)
    rw [old _ bound]
    exact (joinedVal rfl a b a.1 (by omega : 1-k < 2)).trans (by
      rw [div_self (show valRow q H τ i ≠ 0 from a.2),one_mul,ratio])
  exact (delta hc hd v).trans (congrArg (SS τ * ·) m)

theorem orderedRepair : LocalGoal := by
  intro K _ α σ q hc hd n S hs
  obtain ⟨pow,r,s⟩ := repairRows (K := K) hd
  obtain ⟨F,field,t,hk⟩ := torus_field hc
  have nz := nzBase hc hd hk
  have nodeEq : ZZ t * WW t = YY t * VV t := by
    unfold ZZ WW VV
    field_simp [nz.p,nz.y,nz.t0]
  obtain ⟨i,a,desc⟩ := bareIn hd nz hs
  obtain ⟨v,inside,_⟩ := lastRows hd nz a n
  refine ⟨pow,r,s,F,field,t,hk,mul_ne_zero nz.x nz.b,nodeEq,i,⟨_,certify hd hk v ?_⟩,
    fun _ h => child hc hd hk nz a desc h⟩
  intro A ha
  rw [inside];exact desc A ha
end Repair

section Global
variable {D E : Cover} {U V : Cell} {e f : Pair}

theorem cornersIff : e ∈ corners D i ↔
    ∃ U ∈ D, (e.1 ∈ U ∧ e.2 ∈ U) ∧ 0 < ordAt i e.1 ∧ ordAt i e.2 < 0 := by
  simp only [corners,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_product]

theorem ends (h : e ∈ corners D i) : 0 < ordAt i e.1 ∧ ordAt i e.2 < 0 := by
  obtain ⟨_,_,_,w⟩ := cornersIff.mp h
  exact w

theorem freshRay (h : U ∈ D) : exceptional D e ∉ U := by
  intro m
  have l : (exceptional D e).1 ≤ (D.biUnion id).sup Prod.fst :=
    Finset.le_sup (Finset.mem_biUnion.mpr ⟨U,h,m⟩)
  exact Nat.not_succ_le_self _ l

theorem children (h : U ∈ D) (a : e.1 ∈ U) (b : e.2 ∈ U) :
    insert (exceptional D e) (U.erase e.1) ∈ subdivide D e ∧
    insert (exceptional D e) (U.erase e.2) ∈ subdivide D e := by
  constructor <;> exact Finset.mem_biUnion.mpr ⟨U,h,by simp [a,b]⟩

theorem birth (h : V ∈ subdivide D e) :
    ∃ U ∈ D, (¬ (e.1 ∈ U ∧ e.2 ∈ U) ∧ V = U) ∨
      (e.1 ∈ U ∧ e.2 ∈ U) ∧ (V = insert (exceptional D e) (U.erase e.1) ∨
        V = insert (exceptional D e) (U.erase e.2)) := by
  obtain ⟨U,hu,r⟩ := Finset.mem_biUnion.mp h
  refine ⟨U,hu,?_⟩
  by_cases m : e.1 ∈ U ∧ e.2 ∈ U
  · exact .inr ⟨m,by simpa [m] using r⟩
  exact .inl ⟨m,by simpa [m] using r⟩

theorem inherited (h : V ∈ subdivide D e) :
    ∃ U ∈ D, (∀ a ∈ V, a ∈ U ∨ (a = exceptional D e ∧ e.1 ∈ U ∧ e.2 ∈ U)) ∧
      ¬ (e.1 ∈ V ∧ e.2 ∈ V) := by
  obtain ⟨U,hu,r⟩ := birth h
  refine ⟨U,hu,?_⟩
  rcases r with ⟨m,rfl⟩|⟨⟨a,b⟩,s⟩
  · exact ⟨fun _ h => .inl h,m⟩
  have left : e.1 ≠ exceptional D e := fun eq => freshRay hu (eq ▸ a)
  have right : e.2 ≠ exceptional D e := fun eq => freshRay hu (eq ▸ b)
  rcases s with rfl|rfl
  · refine ⟨?_,by simp [left]⟩
    intro x hx
    exact (Finset.mem_insert.mp hx).elim (fun e => .inr ⟨e,a,b⟩)
      (fun p => .inl (Finset.mem_erase.mp p).2)
  refine ⟨?_,by simp [right]⟩
  intro x hx
  exact (Finset.mem_insert.mp hx).elim (fun e => .inr ⟨e,a,b⟩)
    (fun p => .inl (Finset.mem_erase.mp p).2)

theorem keepSigns (p : Comparable D i) : Comparable (subdivide D e) i := by
  intro V hv
  obtain ⟨U,hu,m,_⟩ := inherited hv
  have eq : ordAt i (exceptional D e) = ordAt i e.1 + ordAt i e.2 := rfl
  rcases p U hu with h|h
  · left
    intro x hx
    rcases m x hx with r|⟨rfl,a,b⟩
    · exact h x r
    rw [eq];exact add_nonneg (h _ a) (h _ b)
  right
  intro x hx
  rcases m x hx with r|⟨rfl,a,b⟩
  · exact h x r
  rw [eq];exact add_nonpos (h _ a) (h _ b)

theorem starCover (h : e ∈ corners D i) :
    Star (ordAt i) (corners D i) (corners (subdivide D e) i) e := by
  obtain ⟨p,m⟩ := ends h
  refine ⟨p,m,?_⟩
  intro f hf
  obtain ⟨V,hv,⟨a,b⟩,x,y⟩ := cornersIff.mp hf
  obtain ⟨U,hu,u,old⟩ := inherited hv
  rcases u f.1 a with r|⟨r,ra,_⟩
  · rcases u f.2 b with t|⟨t,_,tb⟩
    · exact .inl ⟨cornersIff.mpr ⟨U,hu,⟨r,t⟩,x,y⟩,fun eq => old (eq ▸ And.intro a b)⟩
    exact .inr (.inr ⟨by rw [t];rfl,y,cornersIff.mpr ⟨U,hu,⟨r,tb⟩,x,m⟩⟩)
  rcases u f.2 b with t|⟨t,_⟩
  · exact .inr (.inl ⟨by rw [r];rfl,x,cornersIff.mpr ⟨U,hu,⟨ra,t⟩,p,y⟩⟩)
  rw [r] at x
  rw [t] at y
  exact False.elim (lt_asymm x y)

theorem rankLess {a b c : ℕ} (h : a < b) :
    (max a c)^2 + min a c < (max b c)^2 + min b c := by
  by_cases eq : max a c = max b c
  · rw [eq];omega
  have lt : max a c + 1 ≤ max b c := by omega
  have bd := Nat.pow_le_pow_left lt 2
  have ml : min a c ≤ max a c := by omega
  rw [show (max a c + 1)^2 = (max a c)^2 + 2 * max a c + 1 by ring] at bd
  omega

theorem newLower (he : e ∈ corners D i) (hf : f ∈ corners (subdivide D e) i)
    {r : ℕ} (bd : ∀ a ∈ corners D i, weight i a ≤ r) :
    (f ∈ corners D i ∧ f ≠ e) ∨ weight i f < r := by
  obtain ⟨pos,neg,step⟩ := starCover he
  rcases step f hf with old|⟨eq,h,mem⟩|⟨eq,h,mem⟩
  · exact .inl old
  · right
    apply lt_of_lt_of_le _ (bd _ mem)
    exact rankLess (c := (ordAt i f.2).natAbs)
      (show (ordAt i f.1).natAbs < (ordAt i e.1).natAbs by omega)
  right
  apply lt_of_lt_of_le _ (bd _ mem)
  unfold weight
  dsimp only
  rw [max_comm (ordAt i f.1).natAbs,min_comm (ordAt i f.1).natAbs,
    max_comm (ordAt i f.1).natAbs,min_comm (ordAt i f.1).natAbs]
  apply rankLess
  omega

def highSet (D : Cover) (i r : ℕ) := (corners D i).filter (fun e => weight i e = r)

theorem drop (bd : ∀ a ∈ corners D i, weight i a ≤ n) (h : e ∈ highSet D i n) :
    (∀ a ∈ corners (subdivide D e) i, weight i a ≤ n) ∧
      (highSet (subdivide D e) i n).card < (highSet D i n).card := by
  have he := (Finset.mem_filter.mp h).1
  constructor
  · intro f hf
    exact (newLower he hf bd).elim (fun r => bd f r.1) le_of_lt
  apply Finset.card_lt_card
  constructor
  · intro f hf
    obtain ⟨hf,w⟩ := Finset.mem_filter.mp hf
    have old := (newLower he hf bd).resolve_right (by omega)
    exact Finset.mem_filter.mpr ⟨old.1,w⟩
  intro sub
  obtain ⟨hf,w⟩ := Finset.mem_filter.mp (sub h)
  exact ((newLower he hf bd).resolve_right (by omega)).2 rfl

theorem noConflict (empty : corners D i = ∅) : Comparable D i := by
  intro U hu
  by_cases le : ∀ a ∈ U, 0 ≤ ordAt i a
  · exact .inl le
  push Not at le
  obtain ⟨a,ha,na⟩ := le
  right
  intro b hb
  by_contra! pos
  have edge : (b,a) ∈ corners D i := cornersIff.mpr ⟨U,hu,⟨hb,ha⟩,pos,na⟩
  rw [empty] at edge
  exact Finset.notMem_empty _ edge

theorem oneJob (D : Cover) (i : ℕ) :
    ∃ E, Relation.ReflTransGen Step D E ∧ Comparable E i := by
  suffices aux : ∀ n : ℕ, ∀ D : Cover, (∀ a ∈ corners D i, weight i a ≤ n) →
      ∃ E, Relation.ReflTransGen Step D E ∧ Comparable E i by
    exact aux ((corners D i).sup (weight i)) D (fun _ h => Finset.le_sup h)
  intro n
  induction n with
  | zero =>
    intro U bd
    refine ⟨U,.refl,noConflict (Finset.eq_empty_of_forall_notMem ?_)⟩
    intro e he
    have a := (ends he).1
    have b := bd e he
    have p : 0 < max (ordAt i e.1).natAbs (ordAt i e.2).natAbs := by omega
    have l := pow_pos p 2
    exact (not_lt_of_ge b) (lt_of_lt_of_le l (Nat.le_add_right _ _))
  | succ n ih =>
    intro U bd
    generalize eq : (highSet U i (n+1)).card = m
    induction m using Nat.strong_induction_on generalizing U with
    | h m sub =>
      by_cases h : (highSet U i (n+1)).Nonempty
      · obtain ⟨e,he⟩ := h
        obtain ⟨next,lt⟩ := drop bd he
        obtain ⟨E,path,ok⟩ := sub _ (lt.trans_eq eq) _ next rfl
        obtain ⟨mem,top⟩ := Finset.mem_filter.mp he
        have st : Step U (subdivide U e) := ⟨i,e,⟨mem,fun f hf => (bd f hf).trans_eq top.symm⟩,rfl⟩
        exact ⟨E,.head st path,ok⟩
      apply ih
      intro e he
      have ne : weight i e ≠ n+1 := fun a => h ⟨e,Finset.mem_filter.mpr ⟨he,a⟩⟩
      exact Nat.le_of_lt_succ ((bd e he).lt_of_ne ne)

theorem preserved (h : Relation.ReflTransGen Step D E) (i : ℕ) :
    Comparable D i → Comparable E i := by
  induction h with
  | refl => exact id
  | tail _ h ih =>
    obtain ⟨j,e,_,rfl⟩ := h
    exact fun p => keepSigns (ih p)

theorem simultaneous : Simultaneous := by
  intro D tasks
  induction tasks generalizing D with
  | nil => exact ⟨D,.refl,fun _ h => h,by simp⟩
  | cons i tasks ih =>
    obtain ⟨U,h,u⟩ := oneJob D i
    obtain ⟨E,r,p,q⟩ := ih U
    refine ⟨E,h.trans r,preserved (h.trans r),?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl|h
    · exact p _ u
    exact q _ h

theorem fixedSequence (q : R31Query57.Request) (L : List (RingP K)) :
    ∃ E, Relation.ReflTransGen Step (arrangement q L) E ∧
      (∀ i, Comparable (arrangement q L) i → Comparable E i) ∧
      ∀ i ≤ L.length, Comparable E i := by
  obtain ⟨E,path,carry,done⟩ := simultaneous (arrangement q L) (jobs K L)
  exact ⟨E,path,carry,fun i hi => done i (List.mem_range.mpr (by omega))⟩

theorem liftSteps {I : Cover → List (Rows K q) → Prop}
    (lift : ∀ E B, I E B → ∀ i e, highest E i e →
      ∃ G, PowerRow q G ∧ I (subdivide E e) (B ++ [G]))
    (path : Relation.ReflTransGen Step D E)
    {B : List (Rows K q)} (p : PowerList q B) (h : I D B) :
    ∃ T, PowerList q (B ++ T) ∧ I E (B ++ T) := by
  induction path with
  | refl => exact ⟨[],by simpa using p,by simpa using h⟩
  | tail _ t ih =>
    obtain ⟨i,e,he,rfl⟩ := t
    obtain ⟨T,pr,r⟩ := ih
    obtain ⟨G,g,u⟩ := lift _ _ r i e he
    refine ⟨T ++ [G],?_,by rwa [← List.append_assoc]⟩
    rw [← List.append_assoc]
    intro Z hz
    rcases List.mem_append.mp hz with z|z
    · exact pr Z z
    obtain rfl := List.mem_singleton.mp z
    exact g

theorem ready {L : List (RingP K)} (data : Geometry α q H L) :
    ReadyFrames α q H L := by
  obtain ⟨I,⟨B,p,h⟩,move,finish⟩ := data
  obtain ⟨E,path,_,done⟩ := fixedSequence q L
  obtain ⟨T,pr,r⟩ := liftSteps move path p h
  exact ⟨B ++ T,pr,finish E (B ++ T) r (fun i hi =>
    done i (Nat.le_of_lt_succ (List.mem_range.mp hi)))⟩

theorem supplyOfBridge (h : Bridge) : Supply := by
  intro g a aw st req bad large sp r
  let := r.fld
  let := r.nf
  obtain ⟨L,eq,lin⟩ := sp
  have sl : splitList r.α (ask a) L := ⟨eq,lin⟩
  obtain ⟨S,sch⟩ := (prefixLaw r.input L sl).1
  exact ⟨L,S,sl,sch,ready (h g a aw st req bad large ⟨L,eq,lin⟩ L S sl sch)⟩

theorem toRemaining (h : Bridge) : R31Arrangement68.Remaining :=
  R31Tail69.remaining (supplyOfBridge h)
end Global

section Monomials
variable {U : Cell} {D : Cover} {R : Type} [CommRing R]

def mon (U : Cell) (a : Ray → ℕ) (z : Ray → R) := ∏ r ∈ U, z r ^ a r
def pullOrd (w x y : Ray) (a : Ray → ℕ) (r : Ray) :=
  if r = w then a x + a y else a r
def pullPoint (w x y : Ray) (z : Ray → R) (r : Ray) :=
  if r = x then z w else if r = y then z w * z y else z r

theorem childMon {x y w : Ray} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (fresh : w ∉ U) (a : Ray → ℕ) (z : Ray → R) :
    mon U a (pullPoint w x y z) =
      mon (insert w (U.erase x)) (pullOrd w x y a) z := by
  have ny : y ∈ U.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have fw : w ∉ U.erase x := fun h => fresh (Finset.mem_erase.mp h).2
  have yw : y ≠ w := by intro e; exact fresh (e ▸ hy)
  let T := (U.erase x).erase y
  have eq : mon T a (pullPoint w x y z) = mon T (pullOrd w x y a) z := by
    apply Finset.prod_congr rfl
    intro r hr
    obtain ⟨ry,h⟩ := Finset.mem_erase.mp hr
    obtain ⟨rx,m⟩ := Finset.mem_erase.mp h
    have rw' : r ≠ w := by intro e;exact fresh (e ▸ m)
    simp [pullPoint,pullOrd,rx,ry,rw']
  have l : mon U a (pullPoint w x y z) =
      mon T a (pullPoint w x y z) * (z w*z y)^a y * z w^a x := by
    unfold mon T
    rw [← Finset.prod_erase_mul _ _ hx,← Finset.prod_erase_mul _ _ ny]
    simp only [pullPoint,ite_true,ite_eq_right ne.symm]
  rw [l,eq]
  unfold mon T
  rw [Finset.prod_insert fw,← Finset.prod_erase_mul _ _ ny]
  rw [show pullOrd w x y a w = a x + a y by simp [pullOrd],
    show pullOrd w x y a y = a y by simp [pullOrd,yw],mul_pow,pow_add]
  ring

def presents (U : Cell) (i : ℕ) (a b : Ray → ℕ) : Prop :=
  ∀ r ∈ U, (a r : ℤ) - b r = ordAt i r

theorem orderChild {e : Pair} (h : U ∈ D) {x y : Ray}
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (side : (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1))
    {a b : Ray → ℕ} (p : presents U i a b) :
    let w := exceptional D e
    presents (insert w (U.erase x)) i (pullOrd w x y a) (pullOrd w x y b) ∧
    ∀ {R : Type} [CommRing R] (z : Ray → R),
      mon U a (pullPoint w x y z) = mon (insert w (U.erase x)) (pullOrd w x y a) z ∧
      mon U b (pullPoint w x y z) = mon (insert w (U.erase x)) (pullOrd w x y b) z := by
  intro w
  have fw : w ∉ U := freshRay h
  refine ⟨?_,fun z => ⟨childMon hx hy ne fw a z,childMon hx hy ne fw b z⟩⟩
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl|m
  · have eq : ordAt i w = ordAt i x + ordAt i y := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact add_comm _ _
    simp only [pullOrd,ite_true,Nat.cast_add,eq]
    have u := p x hx
    have v := p y hy
    omega
  have m' := (Finset.mem_erase.mp m).2
  have nr : r ≠ w := by intro er; exact fw (er ▸ m')
  simpa [pullOrd,nr] using p r m'

theorem principal {a b : Ray → ℕ} (c : Comparable D i) (u : U ∈ D) (p : presents U i a b)
    (z : Ray → R) :
    (mon U a z ∣ mon U b z ∨ mon U b z ∣ mon U a z) ∧
    ∃ g ∈ [mon U a z,mon U b z], Ideal.span ({mon U a z,mon U b z} : Set R) = Ideal.span {g} := by
  have divides (f g : Ray → ℕ) (h : ∀ r ∈ U, f r ≤ g r) : mon U f z ∣ mon U g z := by
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    exact pow_dvd_pow _ (h r hr)
  have le : mon U a z ∣ mon U b z ∨ mon U b z ∣ mon U a z := by
    rcases c U u with x|x
    · exact .inr (divides _ _ (fun r hr => by have := x r hr;have := p r hr;omega))
    exact .inl (divides _ _ (fun r hr => by have := x r hr;have := p r hr;omega))
  refine ⟨le,?_⟩
  have span (x y : R) (d : x ∣ y) : Ideal.span ({x,y} : Set R) = Ideal.span {x} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro t (rfl|h)
      · exact Ideal.subset_span (Set.mem_singleton _)
      obtain rfl := Set.mem_singleton_iff.mp h
      exact Ideal.mem_span_singleton.mpr d
    exact Ideal.span_mono (by simp)
  rcases le with v|v
  · exact ⟨_,List.mem_cons_self,span _ _ v⟩
  exact ⟨mon U b z,by simp,by rw [Set.pair_comm];exact span _ _ v⟩
end Monomials

theorem principalAll (q : R31Query57.Request) (L : List (RingP K)) :
    ∃ E, Relation.ReflTransGen Step (arrangement q L) E ∧
      ∀ i, (i ≤ L.length ∨ Comparable (arrangement q L) i) →
      ∀ U ∈ E, ∀ a b, presents U i a b →
      ∀ {R : Type} [CommRing R] (z : Ray → R),
        (mon U a z ∣ mon U b z ∨ mon U b z ∣ mon U a z) ∧
        ∃ g ∈ [mon U a z,mon U b z],
          Ideal.span ({mon U a z,mon U b z} : Set R) = Ideal.span {g} := by
  obtain ⟨E,path,old,new⟩ := fixedSequence q L
  exact ⟨E,path,fun i hi _ u _ _ p _ _ z =>
    principal (hi.elim (new i) (old i)) u p z⟩

theorem bothOrders {D : Cover} {e : Pair} {U : Cell} (he : e ∈ corners D i)
    (h : U ∈ D) (hx : e.1 ∈ U) (hy : e.2 ∈ U) :
    let w := exceptional D e
    ∀ x y, (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) →
      let V := insert w (U.erase x)
      V ∈ subdivide D e ∧ ∀ j a b, presents U j a b →
        presents V j (pullOrd w x y a) (pullOrd w x y b) ∧
        ∀ {R : Type} [CommRing R] (z : Ray → R),
          mon U a (pullPoint w x y z) = mon V (pullOrd w x y a) z ∧
          mon U b (pullPoint w x y z) = mon V (pullOrd w x y b) z := by
  intro w x y side V
  have ne : e.1 ≠ e.2 := by
    intro eq
    obtain ⟨a,b⟩ := ends he
    rw [eq] at a
    exact lt_asymm a b
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(children h hx hy).1,fun _ _ _ p => orderChild h hx hy ne (.inl ⟨rfl,rfl⟩) p⟩
  exact ⟨(children h hx hy).2,fun _ _ _ p => orderChild h hy hx ne.symm (.inr ⟨rfl,rfl⟩) p⟩

section Presentation
/-- Variables z,w,y,v,a on the bare image. -/
def bareEval (t : RingP K →+* F) : Small K 5 →+* F :=
  eval₂Hom (t.comp C) ![ZZ t,WW t,YY t,VV t,BB t-1]
def blowZ (K : Type) [Field K] : Small K 5 →+* Small K 4 :=
  eval₂Hom C ![X 0,X 1*X 2,X 0*X 1,X 2,X 3]

theorem exactNode (K : Type) [Field K] : RingHom.ker (blowZ K) = Ideal.span {node K} := by
  let I := Ideal.span {node K}
  let π := Ideal.Quotient.mk I
  let R := Small K 5 ⧸ I
  let D := π (X 0)
  let A := Localization.Away D
  let g := algebraMap R A
  let t := g.comp π
  have unit : IsUnit (t (X 0)) :=
    IsLocalization.map_units A (⟨D,1,pow_one D⟩ : Submonoid.powers D)
  let u := t (X 2) * (↑unit.unit⁻¹ : A)
  have y : t (X 0) * u = t (X 2) := by
    unfold u;rw [mul_left_comm,unit.mul_val_inv,mul_one]
  have w : u * t (X 3) = t (X 1) := by
    have z : t (node K) = 0 := by
      change g (π (node K)) = 0
      rw [show π (node K) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _)),map_zero]
    rw [node,map_sub,map_mul,map_mul,sub_eq_zero] at z
    apply unit.mul_left_cancel
    rw [← mul_assoc,y,z]
  let r : Small K 4 →+* A := eval₂Hom (t.comp C) ![t (X 0),u,t (X 3),t (X 4)]
  have back : r.comp (blowZ K) = t := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [r,blowZ]
    intro j
    fin_cases j <;> simp [r,blowZ,w,y]
  apply le_antisymm
  · intro p hp
    have eq : g (π p) = g 0 := by
      change t p = g 0
      rw [← back,RingHom.comp_apply,RingHom.mem_ker.mp hp,map_zero,map_zero]
    obtain ⟨⟨b,n,hn⟩,s⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers D) A).mp eq
    apply (nodeSat K p).mpr
    refine ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change π _ = 0
    change D^n = b at hn
    rw [map_mul,map_pow,show π (X 0) = D from rfl,hn]
    exact s.trans (mul_zero _)
  apply Ideal.span_le.mpr
  rintro p (rfl : p = node K)
  apply RingHom.mem_ker.mpr
  simp [node,blowZ,mul_assoc]

theorem kernelAtNode (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (hk : RingHom.ker τ = ideal α [torusEq q]) :
    RingHom.ker (bareEval τ) = Ideal.span {node K} := by
  have nz := nzBase hc hd hk
  let f := eval₂Hom (τ.comp C) (coords τ 0)
  have inj : Function.Injective f := independent hc hd hk nz 0
  have m := (chartLaw nz 0 0).1
  change YY τ = ZZ τ * (YY τ / ZZ τ) ∧ WW τ = YY τ / ZZ τ * VV τ at m
  have eq : bareEval τ = f.comp (blowZ K) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f,bareEval,blowZ]
    intro j
    fin_cases j <;> simp [f,bareEval,blowZ,coords,← m.1,← m.2]
  rw [eq,← exactNode K]
  ext p
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ inj,RingHom.mem_ker]

/-- Six variables in the same order, followed by the opposite repair ratio. -/
def strictEqs (K : Type) [Field K] (k : ℕ) : Ideal (Small K 6) :=
  if k = 0 then Ideal.span {X 2 - X 0*X 5, X 1 - X 5*X 3}
  else Ideal.span {X 0 - X 2*X 5, X 3 - X 5*X 1}
def strictMap (K : Type) [Field K] (k : ℕ) : Small K 6 →+* Small K 4 :=
  if k = 0 then eval₂Hom C ![X 0,X 1*X 2,X 0*X 1,X 2,X 3,X 1]
  else eval₂Hom C ![X 0*X 1,X 2,X 0,X 1*X 2,X 3,X 1]
def joinedEval (t : RingP K →+* F) (k : ℕ) : Small K 6 →+* F :=
  eval₂Hom (t.comp C) ![ZZ t,WW t,YY t,VV t,BB t-1,coords t k 1]

theorem strictPresentation (K : Type) [Field K] (k : ℕ) :
    Function.Surjective (strictMap K k) ∧ RingHom.ker (strictMap K k) = strictEqs K k := by
  let ι : Small K 4 →+* Small K 6 := if k = 0 then eval₂Hom C ![X 0,X 5,X 3,X 4]
    else eval₂Hom C ![X 2,X 5,X 1,X 4]
  have sectionEq : (strictMap K k).comp ι = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a;by_cases h : k = 0 <;> simp [strictMap,ι,h]
    intro j
    by_cases h : k = 0 <;> fin_cases j <;> simp [strictMap,ι,h]
  refine ⟨fun p => ⟨ι p,DFunLike.congr_fun sectionEq p⟩,?_⟩
  let I := strictEqs K k
  let π := Ideal.Quotient.mk I
  have mod : (π.comp ι).comp (strictMap K k) = π := by
    apply MvPolynomial.ringHom_ext
    · intro a;by_cases h : k = 0 <;> simp [strictMap,ι,h]
    intro j
    by_cases h : k = 0
    · have a : π (X 2) = π (X 0)*π (X 5) := by
        rw [← map_mul];apply Ideal.Quotient.eq.mpr;unfold I; rw [strictEqs]; split <;> first | contradiction | exact Ideal.subset_span (by simp)
      have b : π (X 1) = π (X 5)*π (X 3) := by
        rw [← map_mul];apply Ideal.Quotient.eq.mpr;unfold I; rw [strictEqs]; split <;> first | contradiction | exact Ideal.subset_span (by simp)
      fin_cases j <;> simp [strictMap,ι,h,a,b]
    have a : π (X 0) = π (X 2)*π (X 5) := by
      rw [← map_mul];apply Ideal.Quotient.eq.mpr;unfold I; rw [strictEqs]; split <;> first | contradiction | exact Ideal.subset_span (by simp)
    have b : π (X 3) = π (X 5)*π (X 1) := by
      rw [← map_mul];apply Ideal.Quotient.eq.mpr;unfold I; rw [strictEqs]; split <;> first | contradiction | exact Ideal.subset_span (by simp)
    fin_cases j <;> simp [strictMap,ι,h,a,b]
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    rw [← mod,RingHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]
  by_cases h : k = 0
  · rw [strictEqs,ite_eq_left h];apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl <;> simp [RingHom.mem_ker,strictMap,h]
  rw [strictEqs,ite_eq_right h];apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl <;> simp [RingHom.mem_ker,strictMap,h]

theorem saturatedChildren (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 4)
    (hk : RingHom.ker τ = ideal α [torusEq q]) (k : ℕ) :
    RingHom.ker (joinedEval τ k) = strictEqs K k := by
  have nz := nzBase hc hd hk
  let f := eval₂Hom (τ.comp C) (coords τ k)
  have inj : Function.Injective f := independent hc hd hk nz k
  have m := (chartLaw nz k 0).1
  have eq : joinedEval τ k = f.comp (strictMap K k) := by
    apply MvPolynomial.ringHom_ext
    · intro a;by_cases h : k = 0 <;> simp [joinedEval,f,strictMap,h]
    intro l
    by_cases h : k = 0
    · simp [h,coords] at m
      fin_cases l <;> simp [h,joinedEval,f,strictMap,coords,← m.1,← m.2]
    simp [h,coords] at m
    fin_cases l <;> simp [h,joinedEval,f,strictMap,coords,← m.1,← m.2]
  rw [eq,← (strictPresentation K k).2]
  ext p
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ inj,RingHom.mem_ker]
end Presentation

end R31Refine70
end
