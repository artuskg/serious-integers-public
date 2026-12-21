import R31RepairFreeze67
/-! Finite conormal fibers and the observed square. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Repair67
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open R31General64 (spanOne)
open R31Faces66 (Bad LocalData ProjectiveData offGrid)
open R31Shift66 (scale UnitsAt Moves)
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
variable {K F : Type} [Field K] [Field F] {α p c : K} {σ : K →+* ℂ}
  {q u : Request} {s t : Spec} {v : Pivot} {f : Solver} {m d : ℕ}

open R31Model59 (tangent ev differential)
open TrivSqZeroExt
open R31Shift66 (scale_C scale_X undo surj fitted scalarMem)

abbrev InWidth (m : ℕ) (x : RingP K) : Prop := ∃ a : Small K m, inc a = x

theorem iw_mul {x y : RingP K} (hx : InWidth m x) (hy : InWidth m y) : InWidth m (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp [inc]⟩

theorem iw_pow {x : RingP K} (hx : InWidth m x) (n : ℕ) : InWidth m (x^n) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^n,by simp [inc]⟩

theorem iw_sub {x y : RingP K} (hx : InWidth m x) (hy : InWidth m y) : InWidth m (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by simp [inc]⟩

theorem iw_list {L : List (RingP K)} (hl : ∀ p ∈ L, InWidth m p) : InWidth m L.prod := by
  induction L with
  | nil => exact ⟨1,by simp [inc]⟩
  | cons a b ih => exact iw_mul (hl a List.mem_cons_self) (ih (fun z h => hl z (List.mem_cons_of_mem _ h)))

theorem iw_scale {w : ℕ → K} {x : RingP K} (hx : InWidth m x) : InWidth m (scale w x) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,h⟩ := fitted w a
  exact ⟨b,h.symm⟩

theorem partialRead (α : K) (p : Poly) (j : Fin m) :
    readP α (partialP j.val p) = grad j (readP α p) := by
  have hy (i : ℕ) (h : m ≤ i) : (if i = j.val then (1:RingP K) else 0) = 0 := by
    simp [show i ≠ j.val by omega]
  rw [← R31Join65.decode,grad,Ar.word_map,differential α _ _ hy]
  simp [Fin.val_inj]

theorem stacked (hc : Isolates (fieldQ q) (σ α)) (ws : Polys) (hn : ws.length = m) :
    readP α (detP (fieldQ q) (ws.map (jac m))) = (stack m (ws.map (readP α))).det := by
  rw [← R31Join65.decode,R31Model59.eval_det hc _ _ m (by simp [hn])]
  congr 1
  ext i j
  simp [stack,R31Model59.row,jac,getP,show i.val < ws.length by rw [hn];exact i.isLt,
    R31Join65.decode,partialRead]

theorem rigid [NumberField K] (hi : InputData σ α q) {L : List (RingP K)} (hn : L.length = m)
    (hf : ∀ p ∈ L, InWidth m p) (P : Ideal (RingP K)) (hp : P.IsPrime)
    (nd : (stack m L).det ∉ P) :
    let A := RingP K ⧸ P
    let x : ℕ → A := fun i => Ideal.Quotient.mk P (X i)
    ∀ y : ℕ → A, (∀ p ∈ L,
      aeval (tangent x y) p = aeval (tangent x (fun _ => 0)) p) →
      ∀ i < m, y i = 0 := by
  intro A x y he i hi'
  obtain ⟨ws,hws,rfl⟩ := R31Faces66.encodeList hi L hf
  rw [List.length_map] at hn
  let π := Ideal.Quotient.mk P
  let z : ℕ → A := fun j => if j < m then y j else 0
  have hz (j) (h : m ≤ j) : z j = 0 := by simp [z,Nat.not_lt.mpr h]
  let M := stack m (ws.map (readP α))
  have non : (π.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h => nd (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have eq : (π.mapMatrix M).mulVec (fun j => y j.val) = 0 := by
    funext j
    have hj : j.val < ws.length := by rw [hn];exact j.isLt
    let r := ws[j.val]
    have hr : r ∈ ws := List.getElem_mem _
    have e := he _ (List.mem_map_of_mem hr)
    rw [Ar.word_map (α := α) (tangent x y) r,Ar.word_map (α := α) (tangent x (fun _ => 0)) r,← R31Model59.ev_bound (fits_clean (hws r hr))
      (x := tangent x z) (y := tangent x y) (fun k hk => by simp [tangent,z,hk])] at e
    have e' := congrArg TrivSqZeroExt.snd e
    rw [differential _ _ _ hz,differential _ _ _ (m := m) (fun _ _ => rfl)] at e'
    have val (a : Poly) : ev α x a = π (readP α a) := by
      have id : aeval x = Ideal.Quotient.mkₐ K P := by
        apply MvPolynomial.algHom_ext
        intro k
        rw [aeval_X]; rfl
      rw [← Ar.word_map x a,id];rfl
    simpa [Matrix.mulVec,dotProduct,M,stack,hj,r,← partialRead,z,val] using e'
  by_contra hn'
  exact non (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,fun h => hn' (congrFun h ⟨i,hi'⟩),eq⟩)

open scoped Pointwise
theorem splitPowers {A : Type} [CommRing A] {L W : List A}
    (h : List.Forall₂ (fun x y => ∃ n : ℕ, y = x^(n+1)) L W) :
    L.prod ∣ W.prod ∧ ∃ k : ℕ, W.prod ∣ L.prod^k := by
  induction h with
  | nil => exact ⟨dvd_refl _,0,by simp⟩
  | @cons x y l w e _ ih =>
    obtain ⟨n,rfl⟩ := e
    obtain ⟨ha,k,hk⟩ := ih
    refine ⟨mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero _)) ha,n+1+k,?_⟩
    rw [List.prod_cons,List.prod_cons,mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hk.trans (pow_dvd_pow _ (by omega)))


theorem multiplies {I : Ideal (RingP K)} {ps : Polys} {x : RingP K}
    (hx : ∀ p ∈ ps, x * readP α p ∈ I) :
    ∀ y ∈ ideal α ps, x * y ∈ I := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,hw,rfl⟩ := hz
    exact hx w hw
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add];exact I.add_mem ha hb
  | smul a b _ h => rw [smul_eq_mul,mul_left_comm];exact I.mul_mem_left a h

theorem conormal [NumberField K] (hi : InputData σ α q) {ps : Polys}
    {I : Ideal (Small K m)} {b : Small K m}
    (fits : ∀ p ∈ ps, Fits m p)
    (ker : ∀ z : Small K m, z ∈ I ↔ inc z ∈ ideal α ps)
    (fib : CrossingFibers I d b) : LocalData (ideal α ps) m d (inc b) := by
  intro J hj sub
  let ι := SmallInc K m
  let Q := Ideal.comap ι J
  obtain ⟨M,hm,hq⟩ := Q.exists_le_maximal (hj.comap ι).ne_top
  have hI : I ≤ M := fun z hz => hq (show z ∈ Q from sub ((ker z).mp hz))
  obtain ⟨R,L,T,nr,nl,inside,genF,⟨δ,nd,jac⟩,W,s,u,ns,nu,powers,bc⟩ := fib M hm hI
  let V := Ideal.span {x | x ∈ R}
  obtain ⟨r,hr,hgen⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := M) (N := V) (P := I) (IsNoetherian.noetherian I) le_rfl genF
  have nr' : r ∉ M := fun e => (Ideal.ne_top_iff_one M).mp hm.isPrime.ne_top
    (by simpa using M.sub_mem e hr)
  let D := r * δ * (s * u)
  have nD : inc D ∉ J := fun e => hm.isPrime.mul_notMem (hm.isPrime.mul_notMem nr' nd)
    (hm.isPrime.mul_notMem ns nu) (hq e)
  have len : (R ++ (L ++ T)).length = m := by rw [List.length_append,nl,nr]
  let U := Ideal.span {x | x ∈ R.map inc}
  have liftV : V ≤ Ideal.comap ι U := by
    apply Ideal.span_le.mpr
    intro z hz
    exact Ideal.subset_span (show inc z ∈ R.map inc from List.mem_map_of_mem hz)
  have clear : ∀ z ∈ ideal α ps, inc r * z ∈ U := by
    apply multiplies
    intro p hp
    obtain ⟨z,hz⟩ := on_width (α := α) (fits p hp)
    have mem := (ker z).mpr (by rw [hz];exact gen α hp)
    have mul : inc (r*z) ∈ U := liftV (hgen (Submodule.smul_mem_pointwise_smul z r I mem))
    rw [show inc (r*z) = inc r * inc z by simp [inc],hz] at mul
    exact mul
  have bound (z) (hz : z ∈ (R ++ (L ++ T)).map inc) : InWidth m z := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨x,rfl⟩
  have eL : (L.map inc).prod = inc L.prod := (map_list_prod (rename (Fin.val : Fin m → ℕ)) L).symm
  refine ⟨inc D,R.map inc,L.map inc,T.map inc,nD,by simpa,by simpa using nl,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨D,rfl⟩
    exact bound z (by simpa using h)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (ker z).mp (inside z hz)
  · intro y hy
    refine ⟨1,?_⟩
    have h := U.mul_mem_left (inc δ * (inc s * inc u)) (clear y hy)
    rw [pow_one,show inc D = inc r * inc δ * (inc s * inc u) by simp [D,inc]]
    convert h using 1
    ring
  · intro P hp _ avoid
    rw [← List.map_append,← List.map_append]
    apply rigid hi (by rw [List.length_map,len]) bound P hp
    intro e
    apply avoid
    rw [← jac] at e
    rw [show inc D = inc r * inc δ * (inc s * inc u) by simp [D,inc]]
    exact P.mul_mem_right _ (P.mul_mem_left _ e)
  · obtain ⟨z,hz⟩ := (splitPowers powers).1
    refine ⟨1,inc (r * δ * u * u * z),?_⟩
    have e := (ker _).mp (I.mul_mem_left (r * δ * u) bc)
    rw [hz] at e
    rw [eL]
    simp only [pow_one,D,inc,map_mul,map_sub] at e ⊢
    convert e using 1
    ring
  obtain ⟨k,z,hz⟩ := (splitPowers powers).2
  refine ⟨1,k,inc (r * δ * s * s * z),?_⟩
  have e := (ker _).mp (I.mul_mem_left (-(r * δ * s * z)) bc)
  have eq : D * L.prod^k - (r * δ * s * s * z) * b =
      -(r * δ * s * z) * (s*b-u*W.prod) := by rw [hz];unfold D;ring
  suffices inc (D * L.prod^k - (r * δ * s * s * z) * b) ∈ ideal α ps by
    rw [eL]
    simpa only [pow_one,inc,map_mul,map_pow,map_sub] using this
  rw [eq];exact e

theorem entry_read (hc : Isolates (fieldQ q) (σ α)) {i : ℕ} (hi : i < widthQ q s) :
    readP α (getP (embedP q s) i) = entryAt (s.1.1.map (readP α)) (dimQ q) i := by
  let a := i / (dimQ q+1)
  let j := i % (dimQ q+1)
  have ha : a < s.1.1.length := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hi
  have hj : j < dimQ q+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have e : slot q (a,j) = i := by
    rw [slot];exact (Nat.div_add_mod' _ _)
  have h := column (s := s) hc ha hj
  rw [e] at h
  rw [h]
  simp [entryAt,getP,List.getElem?_eq_getElem ha,a,j]


theorem imageKernel [NumberField K] (hi : InputData σ α q) {τ : RingP K →+* F}
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (hv : v ∈ pivots q s) (hn : U τ α q s (slot q v) ≠ 0) :
    let r := ratio τ (s.1.1.map (readP α)) (dimQ q) (slot q v)
    let n := widthQ q s
    RingHom.ker (finiteMap r n) = Ideal.comap (SmallInc K n) (ideal α (baseI q s v)) ∧
    Nonempty ((Small K n ⧸ Ideal.comap (SmallInc K n) (ideal α (baseI q s v))) ≃+* ↥(reg r n)) ∧
    AllZero α (baseI q s v) (rankOne q s v) := by
  intro r n
  have ek (i) (h : i < n) : U τ α q s i =
      τ (entryAt (s.1.1.map (readP α)) (dimQ q) i) := congrArg τ (entry_read hi.isolated h)
  have hk : slot q v < n := by simpa only [embed_len] using at_slot hv
  have rc (b : K) : r (C b) = τ (C b) := by simp [r,ratio]
  have rx (i) (h : i < n) : r (X i) * U τ α q s (slot q v) = U τ α q s i := by
    rw [ek _ hk,ek i h]
    simp [r,ratio,div_mul_cancel₀ _ (show τ _ ≠ 0 from (ek _ hk) ▸ hn)]
  obtain ⟨a,b⟩ := saturated hi ht cl hv hn rc rx
  have he : RingHom.ker (finiteMap r n) = Ideal.comap (SmallInc K n) (ideal α (baseI q s v)) :=
    le_antisymm (fun z hz => b z (RingHom.mem_ker.mp hz)) (fun _ hz => a hz)
  refine ⟨he,?_,segre_closed hi.isolated cl hv⟩
  rw [← he]
  exact ⟨RingHom.quotientKerEquivRange _⟩

theorem general : General := by
  intro K inst nf σ α q hi img
  obtain ⟨H,ne,span,F,k,τ,ht,localize⟩ := img
  suffices x : ProjectiveData α q from ⟨x,R31Faces66.projective hi x⟩
  refine ⟨H,ne,span,?_⟩
  intro h e enc s cl v hv proper
  have eq : s.1.1.map (readP α) = H.map inc := enc
  have len : s.1.1.length = H.length := by simpa using congrArg List.length eq
  obtain ⟨ha,hj⟩ := pivot_bound hv
  have hn : U τ α q s (slot q v) ≠ 0 :=
    fun hz => proper (empty_pivot hi.isolated ht cl hv hz).1
  have nz := hn
  have lt : slot q v < widthQ q s := by simpa only [embed_len] using at_slot hv
  rw [U,atT,entry_read hi.isolated lt,eq] at nz
  obtain ⟨b,hb,hf⟩ := localize v (len ▸ ha) hj nz
  have ker := (imageKernel hi ht cl hv hn).1
  rw [eq] at ker
  have w : widthQ q s = H.length * (dimQ q+1) := by rw [widthQ,len]
  have ff := base_fits cl hv
  rw [w] at ff ker
  rw [w,← hb]
  exact conormal hi ff (fun z => by rw [ker];rfl) hf


theorem gradMul (j : Fin m) (x y : RingP K) :
    grad j (x*y) = x * grad j y + grad j x * y := by
  let w := tangent (fun i => X i : ℕ → RingP K) (fun i => if i = j.val then 1 else 0)
  have h : (fstHom K (RingP K) (RingP K)).comp (aeval w) = AlgHom.id K (RingP K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X]
    simp [w]
  have e (z : RingP K) : (aeval w z).fst = z := DFunLike.congr_fun h z
  change (aeval w (x*y)).snd = _
  rw [map_mul,snd_mul,e,e,smul_eq_mul,op_smul_eq_mul]
  rfl

theorem gradC (j : Fin m) (a : K) : grad j (C a) = 0 := by rw [grad,aeval_C];rfl
theorem gradX (j : Fin m) (i : ℕ) :
    grad j (X i : RingP K) = if i = j.val then 1 else 0 := by rw [grad,aeval_X,R31Model59.tangent_snd]
theorem gradAdd (j : Fin m) (a b : RingP K) : grad j (a+b) = grad j a + grad j b := by simp [grad]

theorem iw_grad (j : Fin m) {x : RingP K} (hx : InWidth m x) : InWidth m (grad j x) := by
  obtain ⟨a,rfl⟩ := hx
  induction a using MvPolynomial.induction_on with
  | C k => exact ⟨0,by simp [inc,gradC]⟩
  | add a b ha hb =>
    obtain ⟨z,hz⟩ := ha
    obtain ⟨w,hw⟩ := hb
    refine ⟨z+w,?_⟩
    simp only [inc,map_add,gradAdd] at *
    rw [hz,hw]
  | mul_X a i h =>
    obtain ⟨z,hz⟩ := h
    refine ⟨a * (if i.val = j.val then 1 else 0) + z * X i,?_⟩
    simp only [inc,map_add,map_mul,rename_X,gradMul,gradX,apply_ite,map_one,map_zero] at *
    rw [hz]

theorem iw_det {L : List (RingP K)} (hf : ∀ x ∈ L, InWidth m x) :
    InWidth m (stack m L).det := by
  have h (i j : Fin m) : InWidth m (stack m L i j) := by
    apply iw_grad
    cases h : L[i.val]? with
    | none => exact ⟨0,by simp [inc]⟩
    | some a => exact hf a (List.mem_iff_getElem?.mpr ⟨_,h⟩)
  choose a ha using h
  refine ⟨(Matrix.of a).det,?_⟩
  change SmallInc K m _ = _
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => ha i j)

theorem iw_agree {A : Type} [CommRing A] {r t : RingP K →+* A}
    (hc : ∀ k, r (C k) = t (C k)) (hx : ∀ j < m, r (X j) = t (X j))
    {p : RingP K} (hp : InWidth m p) : r p = t p := by
  obtain ⟨a,rfl⟩ := hp
  induction a using MvPolynomial.induction_on with
  | C k => simpa [inc] using hc k
  | add a b ha hb => simp only [inc,map_add] at *;rw [ha,hb]
  | mul_X a i ha => simp only [inc,map_mul,rename_X] at *;rw [ha,hx _ i.isLt]

/-- Eliminate the coded principal inverse, even for a nonreduced ideal. -/
theorem desaturate (hc : Isolates (fieldQ q) (σ α)) {a : Poly} {ps : Polys}
    (hd : InWidth m (readP α a)) (hf : ∀ t ∈ ps, InWidth m (readP α t))
    {x : RingP K} (hx : InWidth m x)
    (hm : x ∈ ideal α (inverseEq (fieldQ q) a m :: ps)) :
    ∃ n : ℕ, (readP α a)^n*x ∈ ideal α ps := by
  let I := ideal α ps
  let R := RingP K ⧸ I
  let π := Ideal.Quotient.mk I
  let D := π (readP α a)
  let A := Localization.Away D
  let g := algebraMap R A
  let t := g.comp π
  have u : IsUnit (t (readP α a)) :=
    IsLocalization.map_units A (⟨D,1,pow_one D⟩ : Submonoid.powers D)
  let r := eval₂Hom (t.comp C) (fun j => if j = m then (↑u.unit⁻¹ : A) else t (X j))
  have agree {z} (h : InWidth m z) : r z = t z :=
    iw_agree (r := r) (t := t) (fun k => by simp [r]) (fun j hj => by simp [r,hj.ne]) h
  have le : ideal α (inverseEq (fieldQ q) a m :: ps) ≤ RingHom.ker r := by
    apply (below_ideal _ _ _).mpr
    intro z hz
    rw [RingHom.mem_ker]
    rcases List.mem_cons.mp hz with rfl|h
    · rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,agree hd,
        show r (X m) = ↑u.unit⁻¹ by simp [r],u.mul_val_inv,sub_self]
    rw [agree (hf z h),show t _ = g (π (readP α z)) from rfl,
      show π (readP α z) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (gen _ h),map_zero]
  have he : g (π x) = g 0 := by
    rw [map_zero];exact (agree hx).symm.trans (RingHom.mem_ker.mp (le hm))
  obtain ⟨⟨y,n,hn⟩,h⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers D) A).mp he
  refine ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π _ = 0
  change D^n = y at hn
  rw [map_mul,map_pow,show π (readP α a) = D from rfl,hn]
  exact h.trans (mul_zero _)

theorem eliminateList (hc : Isolates (fieldQ q) (σ α)) {a : Poly} {ps rs : Polys}
    (hd : InWidth m (readP α a)) (hf : ∀ t ∈ rs, InWidth m (readP α t))
    (fp : ∀ z ∈ ps, InWidth m (readP α z))
    (defn : AllZero α (inverseEq (fieldQ q) a m :: rs) ps) :
    ∀ x ∈ ideal α ps, ∃ n : ℕ, (readP α a)^n*x ∈ ideal α rs := by
  intro x hx
  let I := ideal α rs
  let D := readP α a
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,hw,rfl⟩ := hz
    exact desaturate hc hd hf (fp _ hw) (Ideal.Quotient.eq_zero_iff_mem.mp (defn _ hw))
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨i+j,?_⟩
    convert I.add_mem (I.mul_mem_left (D^j) hi) (I.mul_mem_left (D^i) hj) using 1
    unfold D
    ring
  | smul z y _ h =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,by rw [smul_eq_mul,mul_left_comm];exact I.mul_mem_left _ hi⟩

/-- The construction of R31Construct62.pivot_fields only uses fit of the
base words, which follows from Closure. Auxiliary words may have unused terms. -/
theorem availableAll [NumberField K] (hi : InputData σ α q) :
    ∃ (F : Type) (_ : Field F) (τ : RingP K →+* F), RingHom.ker τ = ideal α [torusEq q] ∧
      ∀ (s : Spec), Closure α q s → ∀ v ∈ pivots q s, Ar.available τ α q s v := by
  obtain ⟨F,f,t,ht,hb⟩ := independent_base hi
  refine ⟨F,f,t,ht,?_⟩
  intro s cl v hv
  rcases hb s cl v hv with h|⟨r,rc,rx,hu,hk⟩
  · exact Or.inl h
  right
  let m := widthQ q s
  let D := readP α (divisorP q v)
  let ρ := ins r (m+1) D
  have hf := divisor_fit hi.isolated hv
  have hn := divisor_ne hi.isolated ht hv hu rx
  have kρ : RingHom.ker ρ = ideal α (torusI q s v) :=
    ins_ideal hi.isolated hk hf hn (Nat.le_succ m)
      (fun p hp => ins_read _ _ (Nat.le_succ m) (base_fits cl hv p hp))
  have tor : t (readP α (torusEq q)) = 0 := by
    rw [← RingHom.mem_ker,ht]
    exact gen α List.mem_cons_self
  have pt : Point t ρ α q s v := by
    refine ⟨fun c => (ins_C _ _ _ _).trans (rc c),?_,hv,hu,tor,?_⟩
    · intro i h
      rw [show ρ (X i) = r (X i) by rw [show ρ = _ from rfl,ins_X,ite_eq_right (Nat.lt_succ_of_lt h).ne]]
      exact rx _ h
    · rw [← RingHom.mem_ker,kρ]
      exact gen α List.mem_cons_self
  refine ⟨ρ,pt,kρ,?_⟩
  intro l hl hh
  let B := readP α l.1.1
  let ψ := ins ρ m B
  have fixed (j) (hj : j < m) : ψ (X j) = ρ (X j) := by
    rw [show ψ = _ from rfl,ins_X,ite_eq_right hj.ne]
  have fixD : ψ D = ρ D := ins_read _ _ le_rfl hf
  have kp : RingHom.ker ψ = ideal α (both q s v l) := by
    apply ins_ideal hi.isolated kρ hl hh le_rfl
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · change ψ (readP α (inverseEq _ _ _)) = _
      rw [inverseEq,read_sub,read_mul hi.isolated,read_atom,read_one,map_sub,map_mul,map_one,
        map_sub,map_mul,map_one,show ψ (readP α (divisorP q v)) = _ from fixD]
      rw [show ψ = _ from rfl,ins_X,ite_eq_right (Nat.succ_ne_self m)]
    exact ins_read _ _ le_rfl (base_fits cl hv p hp)
  refine ⟨ψ,⟨fun c => (ins_C _ _ _ _).trans (pt.co c),?_,hv,hu,tor,?_⟩,kp,fixed,?_⟩
  · intro j hj
    rw [fixed j hj]
    exact pt.norm _ hj
  · rw [← RingHom.mem_ker,kp]
    exact gen α (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [show ψ = _ from rfl,ins_X,ite_eq_left rfl,ins_read _ _ le_rfl hl]
    exact inv_mul_cancel₀ hh

theorem boundaryFit [NumberField K] (hi : InputData σ α q) (hv : v ∈ pivots q s) :
    InWidth (widthQ q s) (readP α (boundary q v)) := by
  apply on_width
  apply prod_fits hi.isolated (divisor_fit hi.isolated hv)
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  refine ⟨?_,(hi.boundedGraph z hz).2⟩
  intro i h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  apply slot_lt (pivot_bound hv).1
  rcases List.mem_append.mp hj with hj|hj
  · obtain rfl := (List.mem_replicate.mp hj).2
    exact Nat.succ_pos _
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  exact Nat.succ_lt_succ ((hi.boundedGraph z hz).1 k hk)

section FieldCut
variable {l : Site} {τ : RingP K →+* F} {i : Patch F}
variable [NumberField K] (a : LocalRows τ α q s v l i)
  (hi : InputData σ α q) (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
include a hi ht cl

theorem descendZero {x : RingP K} (hx : InWidth (widthQ q s) x) (he : a.cut x = 0) :
    x ∈ ideal α (baseI q s v) := by
  obtain ⟨z,rfl⟩ := hx
  apply (saturated hi ht cl a.point.valid a.point.hu a.point.co a.point.norm).2 z
  exact (iw_agree (r := a.ρ) (t := a.cut) (fun k => (a.point.co k).trans (a.cutC k).symm)
    (fun j hj => (a.cutX j hj.le).symm) ⟨z,rfl⟩).trans he

theorem descendFactor {x y : RingP K} (hx : InWidth (widthQ q s) x)
    (hy : InWidth (widthQ q s) y) (h : ∃ z ∈ i.R, a.cut x = z * a.cut y) :
    ∃ (n : ℕ) (u : RingP K), readP α l.1.1 ^ n*x-u*y ∈ ideal α (baseI q s v) := by
  let D := readP α l.1.1
  let R := reg a.ρ (widthQ q s)
  have hd : Fits (widthQ q s) l.1.1 := a.frame.ambient _ List.mem_cons_self
  have hd' : a.cut D = a.ρ D := a.cut_read hd
  have hn : a.ρ D ≠ 0 := by
    rw [show a.ρ D = R31Resolve60.tag i i from a.principal.symm]
    exact div_ne_zero i.hh (pow_ne_zero _ i.hu)
  have incR : i.R ≤ away R (a.ρ D) := by
    apply a.generators hi.isolated
    · intro k
      rw [← a.point.co]
      exact incl _ _ (Ar.c_reg _ _ _)
    · intro j hj
      rw [← a.norm j hj]
      exact incl _ _ (in_reg _ hj)
    rw [a.principal];exact invert _ _
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨n,we⟩ := remove_pole (show a.ρ D ∈ R from of_fit _ hd) hn (incR hz)
  obtain ⟨u,hu⟩ := we n le_rfl
  change a.ρ (inc u) = a.ρ D ^ n * z at hu
  have eq : a.cut (inc u) = a.ρ (inc u) :=
    iw_agree (r := a.cut) (t := a.ρ) (fun k => (a.cutC k).trans (a.point.co k).symm)
      (fun j hj => a.cutX j hj.le) (m := widthQ q s) ⟨u,rfl⟩
  refine ⟨n,inc u,descendZero a hi ht cl
    (iw_sub (iw_mul (iw_pow (on_width hd) n) hx) (iw_mul ⟨u,rfl⟩ hy)) ?_⟩
  rw [map_sub,map_mul,map_mul,map_pow,eq,hu,e,show a.cut (readP α l.1.1) = _ from hd']
  ring

/-- Actual localized reducedness removes padding even on h = 0. -/
theorem repadFactors {b : RingP K}
    (fb : InWidth (widthQ q s) b)
    (same : (Ideal.span {readP α (boundary q v)}).radical = (Ideal.span {b}).radical) :
    let D := readP α l.1.1
    let E := (l.2.1.1.map (readP α)).prod
    (∃ (n : ℕ) (u : RingP K), D^n*b-u*E ∈ ideal α (baseI q s v)) ∧
    (∃ (n k : ℕ) (u : RingP K), D^n*E^k-u*b ∈ ideal α (baseI q s v)) := by
  intro D E
  have fe : InWidth (widthQ q s) E := by
    apply iw_list
    intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact on_width (a.frame.ambient _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ hw))))
  have ee : a.cut E = a.E := by
    have he : E = readP α (reducedP q l) := (read_prod hi.isolated _).symm
    rw [he,a.cutE hi.isolated]
  obtain ⟨⟨x,hx,ex⟩,n,y,hy,ey⟩ := a.contact hi cl
  have red := (R31Lift65.presentation hi ht cl a).2
  obtain ⟨j,hj⟩ := Ideal.mem_radical_iff.mp
    (show b ∈ (Ideal.span {readP α (boundary q v)}).radical from by
      rw [same];exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hj
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp
    (show readP α (boundary q v) ∈ (Ideal.span {b}).radical from by
      rw [← same];exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hk
  constructor
  · apply descendFactor a hi ht cl fb fe
    rw [ee]
    apply red _ (a.cut_mem _) j
    refine ⟨x * a.cut w,i.R.mul_mem hx (a.cut_mem w),?_⟩
    rw [← map_pow,hw,map_mul,a.cutB hi,ex];ring
  have eq : a.B ^ k = a.cut b * a.cut z := by
    rw [← a.cutB hi,← map_pow,hz,map_mul]
  have h : ∃ u ∈ i.R, a.cut (E^(n*k)) = u * a.cut b := by
    refine ⟨y^k*a.cut z,i.R.mul_mem (i.R.pow_mem hy k) (a.cut_mem _),?_⟩
    rw [map_pow,ee,pow_mul,ey,mul_pow,eq];ring
  obtain ⟨m,u,hu⟩ := descendFactor a hi ht cl (iw_pow fe _) fb h
  exact ⟨m,n*k,u,hu⟩
end FieldCut


/-- Replace the jet test by the single ambient determinant on the entire open. -/
def Sites (I : Ideal (RingP K)) (m d : ℕ) (b : RingP K) : Prop :=
  ∀ J : Ideal (RingP K), J.IsPrime → I ≤ J →
    ∃ (D : RingP K) (R L T : List (RingP K)),
      D ∉ J ∧ R.length + d = m ∧ (L ++ T).length = d ∧
      (∀ p ∈ D :: (R ++ (L ++ T)), InWidth m p) ∧
      (∀ p ∈ R, p ∈ I) ∧
      (∀ p ∈ I, ∃ n : ℕ, D^n * p ∈ Ideal.span {z | z ∈ R}) ∧
      (∀ P : Ideal (RingP K), P.IsPrime → I ≤ P → D ∉ P →
        (stack m (R ++ (L ++ T))).det ∉ P) ∧
      (∃ (n : ℕ) (u : RingP K), D^n * b - u * L.prod ∈ I) ∧
      (∃ (n k : ℕ) (u : RingP K), D^n * L.prod^k - u * b ∈ I)

theorem unpack [NumberField K] (hi : InputData σ α q) {I : Ideal (RingP K)} {b : RingP K}
    (h : Sites I m d b) : LocalData I m d b := by
  intro J hj sub
  obtain ⟨D,R,L,T,nd,nr,nl,fit,rin,genR,avoid,factors⟩ := h J hj sub
  exact ⟨D,R,L,T,nd,nr,nl,fit,rin,genR,fun P hp le hn =>
    rigid hi (by rw [List.length_append,nl,nr]) (fun _ h => fit _ (List.mem_cons_of_mem D h))
      P hp (avoid _ hp le hn),factors⟩

theorem fromFrames [NumberField K] (hi : InputData σ α q) (cl : Closure α q s)
    (hv : v ∈ pivots q s) {b : RingP K} (fb : InWidth (widthQ q s) b)
    (same : (Ideal.span {readP α (boundary q v)}).radical = (Ideal.span {b}).radical)
    (av : Avoid α (baseI q s v) (Frame α q s v)) :
    Sites (ideal α (baseI q s v)) (widthQ q s) (dimQ q) b := by
  intro J hj sub
  obtain ⟨l,fr,hn⟩ := av J hj sub
  obtain ⟨F,k,τ,ht,all⟩ := availableAll hi
  obtain ⟨i,⟨a⟩⟩ := R31General64.lift_rows hi ht cl (all s cl v hv) fr hj sub hn
  let D := readP α l.1.1
  let W := l.1.2 ++ (l.2.1.1 ++ l.2.1.2)
  have nW : W.length = widthQ q s := by rw [show W = _ from rfl,List.length_append,fr.params,fr.codim]
  have hd : InWidth (widthQ q s) D := on_width (fr.ambient _ List.mem_cons_self)
  have fit (p) (h : p ∈ W) : InWidth (widthQ q s) (readP α p) :=
    on_width (fr.ambient p (List.mem_cons_of_mem _ h))
  have fitW (p) (h : p ∈ W.map (readP α)) : InWidth (widthQ q s) p := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact fit x hx
  have fitI (p) (h : p ∈ baseI q s v) : InWidth (widthQ q s) (readP α p) :=
    on_width (base_fits cl hv p h)
  have det : readP α (frameJ q s l) = (stack (widthQ q s) (W.map (readP α))).det := by
    rw [frameJ,List.append_assoc]
    exact stacked hi.isolated W nW
  refine ⟨D,l.1.2.map (readP α),l.2.1.1.map (readP α),l.2.1.2.map (readP α),hn,
    by simpa using fr.codim,by simpa using fr.params,?_,?_,?_,?_,repadFactors a hi ht cl fb same⟩
  · rw [← List.map_append,← List.map_append]
    exact List.forall_mem_cons.mpr ⟨hd,fitW⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    apply descendZero a hi ht cl (fit p (List.mem_append_left _ hp))
    exact RingHom.mem_ker.mp (a.cut_site hi.isolated cl (Ideal.Quotient.eq_zero_iff_mem.mp (fr.restrict p hp)))
  · have e : Ideal.span {z | z ∈ l.1.2.map (readP α)} = ideal α l.1.2 := by
      rw [ideal];congr 1;ext z;exact List.mem_map
    rw [e]
    exact eliminateList hi.isolated hd (fun x hx => fit x (List.mem_append_left _ hx)) fitI fr.defineChart
  intro P hp le nd bad
  rw [← List.map_append,← List.map_append,← det] at bad
  have one : (1 : RingP K) ∈ ideal α (frameJ q s l :: siteI q s v l) := by
    have h : readP α unitP ∈ ideal α (frameJ q s l :: siteI q s v l) := one_gen fr.etale
    rwa [read_one] at h
  let S := frameJ q s l :: baseI q s v
  let inv := inverseEq (fieldQ q) l.1.1 (widthQ q s)
  have swapped : (1 : RingP K) ∈ ideal α (inv :: S) := by
    apply (show ideal α (frameJ q s l :: siteI q s v l) ≤ ideal α (inv :: S) from ?_) one
    apply (below_ideal _ _ _).mpr
    intro p h
    apply gen
    change p ∈ frameJ q s l :: inv :: baseI q s v at h
    simpa only [S,List.mem_cons,or_left_comm] using h
  have fs : ∀ p ∈ S, InWidth (widthQ q s) (readP α p) :=
    List.forall_mem_cons.mpr ⟨det.symm ▸ iw_det fitW,fitI⟩
  obtain ⟨n,h⟩ := desaturate hi.isolated hd fs ⟨1,by simp [inc]⟩ swapped
  rw [mul_one] at h
  obtain ⟨x,y,hy,eq⟩ := (cons_ideal _ _ _ _).mp h
  exact nd (hp.mem_of_pow_mem n (eq.symm ▸ P.add_mem (P.mul_mem_left x bad) (le hy)))

theorem gradScale (w : ℕ → K) (j : Fin m) (x : RingP K) :
    grad j (scale w x) = scale w (grad j x) * C (w j.val) := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [scale_C,gradC,map_zero,zero_mul]
  | add a b ha hb => rw [map_add,gradAdd,gradAdd,ha,hb,map_add,add_mul]
  | mul_X a i ha =>
    rw [map_mul,scale_X,gradMul,gradMul j (C _),gradC,gradX,ha,
      gradMul,gradX,map_add,map_mul,map_mul,scale_X]
    by_cases eq : i = j.val
    · subst i;simp;ring
    simp [eq];ring

theorem stackScale (w : ℕ → K) (R : List (RingP K)) (hr : R.length = m) :
    (stack m (R.map (scale w))).det =
      scale w (stack m R).det * C (∏ j : Fin m, w j.val) := by
  have eq : stack m (R.map (scale w)) = (scale w).mapMatrix (stack m R) *
      Matrix.diagonal (fun j => C (w j.val)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    simp [stack,show i.val < R.length by rw [hr];exact i.isLt,gradScale]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal,← RingHom.map_det,map_prod]


theorem pushSites {w : ℕ → K} {I J : Ideal (RingP K)} {b : RingP K}
    (hw : UnitsAt w) (move : Moves w I J) (sites : Sites I m d b) :
    Sites J m d (scale w b) := by
  let φ := scale w
  intro P hp sub
  have liftP {Q : Ideal (RingP K)} (le : J ≤ Q) : I ≤ Ideal.comap φ Q :=
    fun x hx => le ((move x).mp hx)
  obtain ⟨D,R,L,T,nd,nr,nl,fit,inside,generate,det,⟨i,x,hx⟩,⟨j,k,y,hy⟩⟩ :=
    sites _ (hp.comap φ) (liftP sub)
  refine ⟨φ D,R.map φ,L.map φ,T.map φ,nd,by simpa,by simpa using nl,?_,?_,?_,?_,?_,?_⟩
  · rw [← List.map_append,← List.map_append,← List.map_cons]
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact iw_scale (fit a ha)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact (move a).mp (inside a ha)
  · intro z hz
    obtain ⟨a,rfl⟩ := surj hw z
    obtain ⟨n,hn⟩ := generate a ((move _).mpr hz)
    have le : Ideal.span {z | z ∈ R} ≤ Ideal.comap φ (Ideal.span {z | z ∈ R.map φ}) := by
      apply Ideal.span_le.mpr
      intro r hr
      exact Ideal.subset_span (show φ r ∈ R.map φ from List.mem_map_of_mem hr)
    refine ⟨n,?_⟩
    simpa only [Ideal.mem_comap,map_mul,map_pow,φ] using le hn
  · intro Q hq l hn
    rw [← List.map_append,← List.map_append,stackScale w _ (by rw [List.length_append,nl,nr]),
      mul_comm,scalarMem (Finset.prod_ne_zero_iff.mpr fun a _ => hw a.val)]
    exact det _ (hq.comap φ) (liftP l) hn
  · refine ⟨i,φ x,?_⟩
    simpa only [φ,map_sub,map_mul,map_pow,map_list_prod] using (move _).mp hx
  exact ⟨j,k,φ y,by simpa only [φ,map_sub,map_mul,map_pow,map_list_prod] using (move _).mp hy⟩

theorem radMap {x y : RingP K} (φ : RingP K →+* RingP K)
    (e : (Ideal.span {x}).radical = (Ideal.span {y}).radical) :
    (Ideal.span {φ x}).radical = (Ideal.span {φ y}).radical := by
  have aux (a b : RingP K) (h : a ∈ (Ideal.span {b}).radical) :
      (Ideal.span {φ a}).radical ≤ (Ideal.span {φ b}).radical := by
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp h
    have hm : φ a ∈ (Ideal.span {φ b}).radical :=
      ⟨n,Ideal.mem_span_singleton.mpr (by rw [← map_pow];exact map_dvd φ (Ideal.mem_span_singleton.mp hn))⟩
    exact (Ideal.radical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))).trans_eq (Ideal.radical_idem _)
  exact le_antisymm (aux _ _ (by rw [← e];exact Ideal.le_radical (Ideal.subset_span rfl)))
    (aux _ _ (by rw [e];exact Ideal.le_radical (Ideal.subset_span rfl)))

theorem changeCover [NumberField K] (hi : InputData σ α u) (hj : InputData σ α q)
    (cs : Closure α u s) (_ct : Closure α q t)
    (vs : v ∈ pivots u s) (vt : v ∈ pivots q t)
    (hd : dimQ u = dimQ q) (he : widthQ u s = widthQ q t)
    {w : ℕ → K} (hw : UnitsAt w)
    (move : Moves w (ideal α (baseI u s v)) (ideal α (baseI q t v)))
    (rad : (Ideal.span {scale w (readP α (boundary u v))}).radical =
      (Ideal.span {readP α (boundary q v)}).radical)
    (av : Avoid α (baseI u s v) (Frame α u s v)) :
    Geom α q t v ∧ Avoid α (baseI q t v) (Frame α q t v) := by
  have e := radMap (scale w⁻¹) rad
  rw [undo hw] at e
  have fb := iw_scale (w := w⁻¹) (boundaryFit hj vt)
  rw [← he] at fb
  have sites := pushSites hw move (fromFrames hi cs vs fb e av)
  rw [he,hd,show scale w (scale w⁻¹ _) = readP α (boundary q v) by
    simpa using undo hw.inv (readP α (boundary q v))] at sites
  have g := unpack hj sites
  have hg : Geom α q t v := g
  exact ⟨hg,R31Faces66.codeSite hj g⟩

theorem frameEquiv [NumberField K] (hi : InputData σ α u) (hj : InputData σ α q)
    (cs : Closure α u s) (ct : Closure α q t)
    (vs : v ∈ pivots u s) (vt : v ∈ pivots q t)
    (hd : dimQ u = dimQ q) (he : widthQ u s = widthQ q t)
    {w : ℕ → K} (hw : UnitsAt w)
    (move : Moves w (ideal α (baseI u s v)) (ideal α (baseI q t v)))
    (rad : (Ideal.span {scale w (readP α (boundary u v))}).radical =
      (Ideal.span {readP α (boundary q v)}).radical) :
    (Geom α u s v ↔ Geom α q t v) ∧
    (Avoid α (baseI u s v) (Frame α u s v) ↔ Avoid α (baseI q t v) (Frame α q t v)) := by
  have e := radMap (scale w⁻¹) rad
  rw [undo hw] at e
  have fst := changeCover hi hj cs ct vs vt hd he hw move rad
  have snd := changeCover hj hi ct cs vt vs hd.symm he.symm hw.inv (move.rev hw) e.symm
  exact ⟨⟨fun a => (fst (R31Faces66.codeSite hi a)).1,fun b => (snd (R31Faces66.codeSite hj b)).1⟩,
    fun a => (fst a).2,fun b => (snd b).2⟩


theorem torUnits (hp : p ≠ 0) (hc : c ≠ 0) : UnitsAt (torDiag p c) := by
  intro i;unfold torDiag;split_ifs <;> simp [hp,hc]

theorem colNe (hp : p ≠ 0) (hc : c ≠ 0) (j : ℕ) : col p c j ≠ 0 := by
  unfold col;split_ifs <;> simp [hp,hc]

theorem diagUnits (hp : p ≠ 0) (hc : c ≠ 0) (m : ℕ) (v : Pivot) :
    UnitsAt (pivotDiag p c m v) := by
  intro i;unfold pivotDiag;split
  · exact div_ne_zero (colNe hp hc _) (colNe hp hc _)
  exact one_ne_zero

section Pairing
variable [NumberField K] (a : Pair σ α p c u q s t)
include a

theorem Pair.len : s.1.1.length = t.1.1.length := by
  simpa using (congrArg List.length a.enc).symm
theorem Pair.width : widthQ u s = widthQ q t := by rw [widthQ,widthQ,a.ds,a.dt,a.len]
theorem Pair.piv : pivots u s = pivots q t := by rw [pivots,pivots,a.ds,a.dt,a.len]

theorem Pair.torus : Moves (torDiag p c) (ideal α [torusEq u]) (ideal α [torusEq q]) := by
  apply R31Shift66.Trans.moves (torUnits a.hp a.hc)
  simp only [R31Shift66.Trans,List.map_cons,List.map_nil,List.cons.injEq,and_true,
    torus_read a.dst.isolated,torus_read a.src.isolated,a.dt,a.ds]
  have h : C (p*c) * C ((p*c)⁻¹) = (1 : RingP K) := by
    rw [← map_mul,mul_inv_cancel₀ (mul_ne_zero a.hp a.hc),map_one]
  simp only [mul_inv_rev,map_mul] at h
  norm_num [productX,show List.range 3 = [0,1,2] from rfl,torDiag]
  linear_combination -(X 0 * X 1 * X 2 * X 3) * h

theorem Pair.embed {i : ℕ} (hi : i < widthQ q t) :
    scale (torDiag p c) (readP α (getP (embedP u s) i)) =
      C (col p c (i%4)) * readP α (getP (embedP q t) i) := by
  have hs : i < widthQ u s := by rwa [a.width]
  rw [entry_read a.src.isolated hs,entry_read a.dst.isolated hi,a.enc,a.ds,a.dt]
  have hcol (j) (h : j < 4) : scale (torDiag p c) (coordP K j) = C (col p c j) * coordP K j := by
    interval_cases j <;> norm_num [coordP,col,torDiag]
  have ha : i/4 < (s.1.1.map (readP α)).length := by
    rw [List.length_map,Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    rw [widthQ,a.ds] at hs;exact hs
  rw [List.length_map] at ha
  simp only [entryAt,show 3+1 = (4 : ℕ) by rfl,List.getElem?_map,map_mul,
    hcol _ (Nat.mod_lt _ (by decide : 0 < 4))]
  rw [List.getElem?_eq_getElem ha];simp only [Option.map_some,Option.getD_some];ring

theorem Pair.kernel (hv : v ∈ pivots q t) :
    Moves (pivotDiag p c (widthQ q t) v) (ideal α (baseI u s v)) (ideal α (baseI q t v)) := by
  have vs : v ∈ pivots u s := by rwa [a.piv]
  obtain ⟨F,k,τ,ht⟩ := torus_field a.dst.isolated
  let τ' := τ.comp (scale (torDiag p c))
  have ht' : RingHom.ker τ' = ideal α [torusEq u] := by
    ext x
    rw [a.torus x,← ht];simp only [RingHom.mem_ker,τ',RingHom.comp_apply]
  let n := widthQ q t
  let j := slot q v
  let w := pivotDiag p c n v
  have hj : j < n := by simpa only [embed_len] using at_slot hv
  have jm : j%4 = v.2 := by
    have h := (pivot_bound hv).2
    rw [a.dt] at h
    unfold j slot;rw [a.dt];omega
  have js : slot u v = j := by unfold j;rw [slot,slot,a.dt,a.ds]
  have val (i : ℕ) (h : i < n) :
      U τ' α u s i = τ (C (col p c (i%4))) * U τ α q t i := by
    unfold U atT τ'
    rw [RingHom.comp_apply,a.embed h,map_mul]
  have nz : τ (C (col p c v.2)) ≠ 0 :=
    (map_ne_zero_iff (τ.comp C) (τ.comp C).injective).mpr (colNe a.hp a.hc _)
  by_cases hz : U τ α q t j = 0
  · have h₀ := (empty_pivot a.dst.isolated ht a.ct hv hz).1
    have h₁ := (empty_pivot a.src.isolated ht' a.cs vs (by rw [js,val j hj,hz,mul_zero])).1
    rw [(Ideal.eq_top_iff_one _).mpr h₀,(Ideal.eq_top_iff_one _).mpr h₁]
    intro x;simp
  let r := eval₂Hom (τ.comp C) (fun i => U τ α q t i / U τ α q t j)
  have rc (b : K) : r (C b) = τ (C b) := by simp [r]
  have rx (i : ℕ) (_ : i < n) : r (X i) * U τ α q t j = U τ α q t i := by
    simp [r,div_mul_cancel₀ _ hz]
  have kt := saturated a.dst ht a.ct hv hz rc rx
  let b := r.comp (scale w)
  have bc (z : K) : b (C z) = τ' (C z) := by simp [b,τ',rc]
  have bx (i : ℕ) (h : i < widthQ u s) :
      b (X i) * U τ' α u s (slot u v) = U τ' α u s i := by
    rw [a.width] at h
    rw [js,val j hj,val i h,jm]
    change i < n at h
    simp only [b,RingHom.comp_apply,scale_X,map_mul,rc,w,pivotDiag,ite_eq_left h]
    have e : τ (C (col p c (i%4) / col p c v.2)) * τ (C (col p c v.2)) =
        τ (C (col p c (i%4))) := by
      rw [← map_mul,← map_mul,div_mul_cancel₀ _ (colNe a.hp a.hc _)]
    rw [mul_mul_mul_comm,e,rx i h]
  have ks := saturated a.src ht' a.cs vs
    (by rw [js,val j hj,jm];exact mul_ne_zero nz hz) bc bx
  have fs := base_fits a.cs vs
  rw [a.width] at fs ks
  exact R31Shift66.fittedKernel (n := n) (diagUnits a.hp a.hc _ v) fs (base_fits a.ct hv) ks kt

theorem Pair.normalized (hv : v ∈ pivots q t) {j : ℕ} (hj : j < 4) :
    pivotDiag p c (widthQ q t) v (v.1*4+j) = col p c j * (col p c v.2)⁻¹ := by
  have h := slot_lt (pivot_bound hv).1 (show j < dimQ q+1 by rw [a.dt];exact hj)
  rw [slot,a.dt] at h
  rw [pivotDiag,ite_eq_left h,show (v.1*4+j)%4 = j by omega,div_eq_mul_inv]

theorem Pair.scaled (hv : v ∈ pivots q t) :
    scale (pivotDiag p c (widthQ q t) v) (readP α (boundary u v)) =
    C (p*c^2*(col p c v.2)⁻¹^8) * (X (v.1*4))^2 * contact2 p v := by
  have hg : readP α (graphP u) = C c * (X 0 - C (1:K)) * (1 + X 1) + X 2 := by
    rw [map_one];exact a.gs
  rw [R31Shift66.contact a.src.isolated a.ds a.deg hg]
  simp only [map_mul,map_pow,map_add,map_sub,map_one,scale_C,scale_X,
    a.normalized hv (j := 0) (by decide),a.normalized hv (j := 1) (by decide),
    a.normalized hv (j := 2) (by decide),a.normalized hv (j := 3) (by decide)]
  norm_num [col,contact2,B₂]
  ring
end Pairing


open R31Faces66 (bXY bX bY bT Power offCoeff) in
theorem quadratic (hp : p ≠ 0) (hg : readP α (graphP q) = square p) :
    2 ≤ degreeP (graphP q) := by
  have hxy : bXY ∈ (readP α (graphP q)).support := by
      rw [hg,mem_support_iff,square,offCoeff]
      have h0 : (0 : Power) ≠ bXY := fun h =>
        (by simpa [bXY,bX,bY] using congrArg (fun t : Power => t 0) h : False)
      have h1 : bX ≠ bXY := fun h =>
        (by simpa [bXY,bX,bY] using congrArg (fun t : Power => t 1) h : False)
      have h2 : bY ≠ bXY := fun h =>
        (by simpa [bXY,bX,bY] using congrArg (fun t : Power => t 0) h : False)
      have h3 : bT ≠ bXY := fun h =>
        (by simpa [bXY,bX,bY,bT] using congrArg (fun t : Power => t 2) h : False)
      simp [h0,h1,h2,h3,hp]
  have h := (le_totalDegree hxy).trans (true_degree α (graphP q))
  change Finsupp.degree bXY ≤ degreeP (graphP q) at h
  rw [show bXY = expo [0,1] by simp [bXY,bX,bY,expo],expo_len] at h
  exact h

theorem paddedSquare (hi : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (hp : p ≠ 0) (hg : readP α (graphP q) = square p) (v : Pivot) :
    readP α (boundary q v) = (X (v.1*4))^(degreeP (graphP q)-2) * contact2 p v := by
  let W : Words → RingP K := fun w => (w.map X).prod
  have h : readP α (graphP q) =
      C p * W [0] + C (-1) * W [] + C p * W [0,1] + C (-1) * W [1] + C 1 * W [2] := by
    rw [hg];simp [square,W];ring
  have h2 := quadratic hp hg
  obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le h2
  rw [boundary,read_mul hi,divisorP,read_prod hi,graphHom,padded,h,
    hom_add,hom_add,hom_add,hom_add]
  unfold W
  rw [hom_word,hom_word,hom_word,hom_word,hom_word]
  rw [en,Nat.add_comm 2 n]
  simp [y0,tailY,hd,show List.range 3 = [0,1,2] from rfl,read_atom,liftIndex,slot,
    contact2,B₂,pow_add]
  ring

theorem paddingRad {h b : RingP K} (d : h ∣ b) (n : ℕ) :
    (Ideal.span {h^n*b}).radical = (Ideal.span {b}).radical := by
  apply R31Proj60.radical_compare (k := n+1) (dvd_mul_left _ _)
  rw [pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd d n) (dvd_refl b)

theorem radScalar {k : K} (hk : k ≠ 0) (b : RingP K) :
    Ideal.span {C k*b} = Ideal.span {b} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr ((scalarMem hk _).mpr (Ideal.subset_span rfl))
  apply Ideal.span_le.mpr
  exact Set.singleton_subset_iff.mpr ((scalarMem hk _).mp (Ideal.subset_span rfl))

theorem transport : Transport := by
  intro K inst nf σ α p c u q s t a
  refine ⟨a.torus,a.torus.rev (torUnits a.hp a.hc),a.piv,a.width,?_⟩
  intro v hv w h S B
  have vs : v ∈ pivots u s := by rwa [a.piv]
  have hu := diagUnits a.hp a.hc (widthQ q t) v
  have mov := a.kernel hv
  have hs := a.scaled hv
  have hb := paddedSquare a.dst.isolated a.dt a.hp a.gt v
  have fix : w (slot q v) = 1 := by
    have lt := (pivot_bound hv).2
    rw [a.dt] at lt
    unfold w
    rw [slot,a.dt,a.normalized hv lt,mul_inv_cancel₀ (colNe a.hp a.hc _)]
  have hk : p*c^2*(col p c v.2)⁻¹^8 ≠ 0 :=
    mul_ne_zero (mul_ne_zero a.hp (pow_ne_zero _ a.hc)) (pow_ne_zero _ (inv_ne_zero (colNe a.hp a.hc _)))
  have rad : (Ideal.span {S}).radical = (Ideal.span {B}).radical := by
    have div : (X (v.1*4) : RingP K) ∣ contact2 p v := by
      simp only [contact2,B₂,Nat.add_zero]
      exact (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
        (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    unfold S w B
    rw [hs,hb,mul_assoc,radScalar hk,paddingRad div,paddingRad div]
  refine ⟨hu,fix,fun i hi => ite_eq_right (Nat.not_lt.mpr hi),mov,mov.rev hu,hs,quadratic a.hp a.gt,hb,rad,?_⟩
  exact frameEquiv a.src a.dst a.cs a.ct vs hv (a.ds.trans a.dt.symm) a.width hu mov rad


theorem listedUse [NumberField K] (hi : InputData σ α q) {W : List (RingP K)}
    (ls : Listed α q W) : ProjectiveData α q ∧ LocalProblem α q := by
  obtain ⟨H,ne,sp,eq,all⟩ := ls
  have x : ProjectiveData α q := by
    refine ⟨H,ne,sp,?_⟩
    intro h e enc s cl v hv _
    exact (all s (enc.trans eq) cl v hv).1
  exact ⟨x,R31Faces66.projective hi x⟩

theorem listTransport [NumberField K] (hi : InputData σ α u) (hj : InputData σ α q)
    (ds : dimQ u = 3) (dt : dimQ q = 3) (deg : degreeP (graphP u) = 4)
    (gs : readP α (graphP u) = C c * (X 0 - 1) * (1 + X 1) + X 2)
    (hp : p ≠ 0) (hc : c ≠ 0) (gt : readP α (graphP q) = square p)
    {W V : List (RingP K)} (av : OneCover α u W) (eq : V = W.map (scale (torDiag p c)))
    (H : List (Small K (dimQ q + 1))) (ne : H ≠ []) (sp : spanOne α q H) (ew : H.map inc = V) :
    Listed α q V := by
  obtain ⟨s,es,cs,all⟩ := av
  refine ⟨H,ne,sp,ew,?_⟩
  intro t et ct v hv
  have enc : t.1.1.map (readP α) = (s.1.1.map (readP α)).map (scale (torDiag p c)) := by
    rw [et,eq,es]
  have a : Pair σ α p c u q s t := ⟨hi,hj,ds,dt,deg,gs,gt,hp,hc,enc,cs,ct⟩
  have vs : v ∈ pivots u s := by rwa [a.piv]
  have h := (transport a).2.2.2.2 v hv
  have ht := h.2.2.2.2.2.2.2.2.2.2.mp (all v vs)
  exact ⟨unpack hj (fromFrames hj ct hv (boundaryFit hj hv) rfl ht),ht⟩

theorem spanFirst (hi : Isolates (fieldQ q) (σ α)) (dt : dimQ q = 3)
    (H : List (Small K (dimQ q + 1))) (n : 0 < H.length)
    (w : RingP K) (h : productX K 3 * X 3 = w * inc (H.get ⟨0,n⟩)) :
    spanOne α q H := by
  let I : Ideal (RingP K) := Ideal.span (insert (readP α (torusEq q))
    (Set.range (fun j : Fin H.length => inc (H.get j))))
  have ht : readP α (torusEq q) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hx : inc (H.get ⟨0,n⟩) ∈ I := Ideal.subset_span (Or.inr ⟨⟨0,n⟩,rfl⟩)
  rw [torus_read hi,dt,h] at ht
  change (1 : RingP K) ∈ I
  simpa only [sub_sub_cancel] using I.sub_mem (I.mul_mem_left w hx) ht

theorem narrow : Narrow := by
  intro K inst nf σ α p c q u hi hj ds dt deg gs hp hc gt av
  let H := Triple (1 : Small K (dimQ q+1)) (C p * X 0)
    (X ⟨min 1 (dimQ q),by omega⟩) (C c * X ⟨min 2 (dimQ q),by omega⟩)
  have ew : H.map inc = three p c := by
    simp [H,inc,Triple,three,dt,map_ofNat]
    ring
  have eq : three p c = (Triple 1 (X 0) (X 1) (X 2)).map (scale (torDiag p c)) := by
    norm_num [three,Triple,torDiag,map_ofNat]
  have sp : spanOne α q H := by
    apply spanFirst hj.isolated dt H (by change 0 < 3;decide) (C ((p*c)⁻¹) * X 1 * X 3)
    have h : C ((p*c)⁻¹) * C (p*c) = (1:RingP K) := by
      rw [← map_mul,inv_mul_cancel₀ (mul_ne_zero hp hc),map_one]
    simp only [map_mul] at h
    simp only [productX,show List.range 3 = [0,1,2] from rfl,H,Triple,List.get_eq_getElem,
      List.getElem_cons_zero,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      inc,map_mul,rename_C,rename_X]
    simp [dt,mul_inv_rev] at h ⊢
    linear_combination -(X 0*X 1*X 2*X 3) * h
  have ls := listTransport hi hj ds dt deg gs hp hc gt av eq H (by simp [H,Triple]) sp ew
  exact ⟨ls,listedUse hj ls⟩

theorem family : Family := by
  intro K inst nf σ α p a hj dt hp gt c
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  obtain ⟨u,hi,ds,deg,gs,js⟩ := R31Shift66.normalized hj dt Moving.P
  obtain ⟨s,src,all⟩ := R31Shift66.normalizedMenu hi ds deg hc gs js
  have av : OneCover α u (aux12 (X 0) (X 1) (X 2)) := by
    refine ⟨s,src.ha,src.cl,?_⟩
    intro v hv J hJ sub
    obtain ⟨l,hl,hn⟩ := all v hv J hJ sub
    exact ⟨l,hl.1.1,hn⟩
  let q := ask a
  let H := aux12 (C p * X 0 : Small K (dimQ q+1))
    (X ⟨min 1 (dimQ q),by omega⟩) (C c * X ⟨min 2 (dimQ q),by omega⟩)
  let V := aux12 (C p * X 0 : RingP K) (X 1) (C c * X 2)
  have ew : H.map inc = V := by simp [H,V,inc,aux12,q,dt]
  have eq : V = (aux12 (X 0) (X 1) (X 2)).map (scale (torDiag p c)) := by
    norm_num [V,aux12,torDiag]
  have sp : spanOne α q H := by
    apply spanFirst hj.isolated dt H (by change 0 < 12;decide) (C c⁻¹ * X 0 * X 1 * X 3)
    have h : C c⁻¹ * C c = (1:RingP K) := by rw [← map_mul,inv_mul_cancel₀ hc,map_one]
    simp [productX,show List.range 3 = [0,1,2] from rfl,H,aux12,inc,q,dt]
    linear_combination -(X 0*X 1*X 2*X 3) * h
  have ls := listTransport hi hj ds dt deg gs hp hc gt av eq H (by simp [H,aux12]) sp ew
  exact ⟨hc,ls,listedUse hj ls⟩


variable {a : State}

theorem sqHere (req : Required f a) (sq : Sq req) :
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a) ∧ Here req := by
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,p,hp,hg⟩ := sq
  exact (family r.input hd hp hg).2.2

theorem atImage (req : Required f a) (im : AtImage req) :
    @ProjectiveData (observed req).K (observed req).fld (observed req).α (ask a) ∧ Here req := by
  let r := observed req
  let := r.fld
  let := r.nf
  exact general r.input im

theorem repaired : Repaired := by
  refine ⟨R31Faces66.observeOffGrid.1,?_⟩
  intro f k hk
  obtain ⟨hr,away,all⟩ := R31Faces66.observeOffGrid.2 f k hk
  refine ⟨hr,away,?_⟩
  intro req
  let r := observed req
  let := r.fld
  let := r.nf
  obtain ⟨hd,hg,bad⟩ := all req
  exact ⟨bad,sqHere req ⟨hd,(Moving.P : r.K),Nat.cast_ne_zero.mpr Moving.pos.ne',hg⟩⟩

theorem unstuck (hr : Partrec f) (hp : Positive f) (req : Required f a) (sq : Sq req) :
    ∃ j, j ∈ execute f (serve service) discriminant a :=
  (execution_iff hr hp req).mpr (sqHere req sq).2

theorem fallback : FallbackInput → R31Faces66.Fallback := by
  intro x f a away st req bad
  by_cases sq : Sq req
  · exact (sqHere req sq).1
  exact (atImage req (x f a away st req bad sq)).1

theorem withoutNewton : WithoutNewton := by
  have ro : Roots ↔ OtherRoots @Here := by
    constructor
    · exact fun r f hf hp d k hl hk a st req _ => r f hf hp d k hl hk a st req
    intro r f hf hp d k hl hk a st req
    by_cases sq : Sq req
    · exact (sqHere req sq).2
    exact r f hf hp d k hl hk a st req sq
  have ch : Children ↔ OtherChildren @Here := by
    constructor
    · exact fun r f hf hp t path j job i mem b op a st req _ =>
        r f hf hp t path j job i mem b op a st req
    intro r f hf hp t path j job i mem b op a st req
    by_cases sq : Sq req
    · exact (sqHere req sq).2
    exact r f hf hp t path j job i mem b op a st req sq
  refine ⟨ro,ch,fun x => ro.mpr ?_,fun x => ch.mpr ?_⟩
  · intro f hf hp d k hl hk a st req sq
    exact (atImage req (x f hf hp d k hl hk a st req sq)).2
  · intro f hf hp t path j job i mem b op a st req sq
    exact (atImage req (x f hf hp t path j job i mem b op a st req sq)).2

theorem reduction : Reduction := by
  intro good
  obtain ⟨r,c,_⟩ := R31Faces66.residual (R31Faces66.criterion good)
  have ro : Roots ↔ AtRoots @Here := by
    constructor
    · exact fun x f hf hp d k hl hk a st req _ _ => x f hf hp d k hl hk a st req
    intro x
    apply r.mpr
    intro f hf hp d k hl hk a st req bad
    by_cases sq : Sq req
    · exact (sqHere req sq).2
    exact x f hf hp d k hl hk a st req bad sq
  have ch : Children ↔ AtChildren @Here := by
    constructor
    · exact fun x f hf hp t path j job i mem b op a st req _ _ =>
        x f hf hp t path j job i mem b op a st req
    intro x
    apply c.mpr
    intro f hf hp t path j job i mem b op a st req bad
    by_cases sq : Sq req
    · exact (sqHere req sq).2
    exact x f hf hp t path j job i mem b op a st req bad sq
  refine ⟨ro,ch,fun x => ro.mpr ?_,fun x => ch.mpr ?_⟩
  · intro f hf hp d k hl hk a st req bad sq
    exact (atImage req (x f hf hp d k hl hk a st req bad sq)).2
  · intro f hf hp t path j job i mem b op a st req bad sq
    exact (atImage req (x f hf hp t path j job i mem b op a st req bad sq)).2

theorem target : Target :=
  ⟨repaired,family,transport,narrow,general,reduction,withoutNewton,fallback⟩

theorem application : Application := (useTarget target).1
theorem direct : Direct := (useTarget target).2
end R31Repair67
end
