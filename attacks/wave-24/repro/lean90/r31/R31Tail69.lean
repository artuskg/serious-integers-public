import R31Arrangement68
import R31Image68
/-! Local cancellation on the ordered images, cumulative two-row modifications,
and a finite-fibre criterion on the resulting charts. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Tail69
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 R31Glue63 MvPolynomial
open R31Roots57 R31Disc57 R31Expand56.Ready R31Join65
open Row31.Phase SkolemPositivity.Arithmetic.Roth.Positivity
open SkolemPositivity.Arithmetic.Roth.Subspace
open R31Faces66 (Bad LocalData ProjectiveData Criterion)
open R31Centres67 R31Arrangement68
variable {K F : Type} [Field K] [Field F] {α : K} {σ : K →+* ℂ}
  {q : R31Query57.Request} {H G : Rows K q} {v : Pivot} {k : ℕ}
  {I J : Ideal (RingP K)} {c b : ℕ → RingP K}
open R31Centres67 (entry)
open R31Repair67 (SmallInc)
open R31Image68 (trim rowsAt)

section Cancel

/-- Genericity is used only for the ideal of the actual image, including
its free variables. A unit ideal is handled separately. -/
theorem imagePrime [NumberField K] (hi : InputData σ α q)
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1)
    (im : ImageIdeal α q H v I) (proper : (1 : RingP K) ∉ I) : I.IsPrime := by
  obtain ⟨h,_,eq,e,cl⟩ := one_encoding hi H
  let s : Spec := ((h,e),[],0)
  have len : h.length = H.length := by simpa using congrArg List.length eq
  have hv : v ∈ pivots q s := List.mem_flatMap.mpr
    ⟨v.1,List.mem_range.mpr (ha.trans_eq len.symm),List.mem_map.mpr ⟨v.2,List.mem_range.mpr hj,rfl⟩⟩
  have iden := uniqueImage im (imageIdeal (s := s) hi eq cl hv)
  rw [iden] at proper ⊢
  obtain ⟨E,field,τ,_,all⟩ := independent_base hi
  obtain ⟨r,_,_,_,ker⟩ := (all s cl v hv).resolve_left proper
  rw [← ker]
  exact RingHom.ker_isPrime r

def chartMap (q : R31Query57.Request) (H G : Rows K q) (k : ℕ) :=
  sliceHom K q (sizeQ q H) G.length k

def num (q : R31Query57.Request) (H G : Rows K q) (k : ℕ) (b : ℕ → RingP K) :=
  numer q (sizeQ q (tensorRows q H G)) G.length k b

/-- The equations are compared modulo the original ideal on the open u ≠ 0.
The common multiplier may vanish at the chosen residue prime. -/
def Common (I : Ideal (RingP K)) (n : ℕ) (c b : ℕ → RingP K) (u e : RingP K) :=
  ∀ i < n, u * c i - e * b i ∈ I

theorem scaledNum {u e : RingP K} (hk : k < G.length)
    (rel : Common I G.length c b u e) (ρ : RingP K →+* F) (zero : I ≤ RingHom.ker ρ)
    (i : ℕ) :
    ρ u * ρ (num q H G k c i) = ρ e * ρ (num q H G k b i) := by
  have eq (j) (hj : j < G.length) : ρ u * ρ (c j) = ρ e * ρ (b j) := by
    have z := RingHom.mem_ker.mp (zero (rel j hj))
    rwa [map_sub,map_mul,map_mul,sub_eq_zero] at z
  simp only [num,numer]
  split
  · rw [map_mul,map_mul,mul_left_comm,eq _ (Nat.mod_lt _ (by omega)),mul_left_comm]
  · rw [map_mul,map_mul,mul_left_comm,eq k hk,mul_left_comm]

/-- Cancel a common exceptional multiplier on a principal neighborhood.
No power of e or u is needed in the new saturation. The exponent on the
*divided* pivot is internal to membership for each polynomial. -/
theorem cancelOn [NumberField K] (hi : InputData σ α q)
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1) (hk : k < G.length)
    (read : Reads α q H G v c) (old : ImageIdeal α q H v I)
    (new : ImageIdeal α q (tensorRows q H G) (joined G.length v k) J)
    (sat : Saturated (chartMap q H G k) (c k) (num q H G k c) I J)
    {u e : RingP K} (rel : Common I G.length c b u e)
    (live : chartMap q H G k u ∉ J) :
    Saturated (chartMap q H G k) (b k) (num q H G k b) I J := by
  let φ := chartMap q H G k
  let A := relations φ (b k) (num q H G k b) I
  have jpr : J.IsPrime := by
    apply imagePrime hi (H := tensorRows q H G) (v := joined G.length v k) _ hj new
    · exact fun h => live (by rw [(Ideal.eq_top_iff_one J).mpr h];exact Submodule.mem_top)
    · change v.1 * G.length + k < _
      rw [tensorLength]; exact indexBound ha hk
  have raw (x) (hx : x ∈ relations φ (c k) (num q H G k c) I) : x ∈ J :=
    (sat x).mpr ⟨0,by simpa using hx⟩
  have down (x) (hx : x ∈ I) : φ x ∈ J :=
    raw _ ((show I.map φ ≤ relations φ (c k) (num q H G k c) I from le_sup_left)
      (Ideal.mem_map_of_mem φ hx))
  have ipr := imagePrime hi ha hj old (fun h => live (down u (by
    rw [(Ideal.eq_top_iff_one I).mpr h];exact Submodule.mem_top)))
  have nz : φ (c k) ∉ J := by
    intro h
    apply jpr.ne_top
    apply (Ideal.eq_top_iff_one J).mpr
    apply (new _).mpr
    intro E _ τ r pt
    obtain ⟨base,ne⟩ := lowerRatio ha hj hk pt
    obtain ⟨s,_,val⟩ := read E τ _ base
    apply False.elim
    apply ne
    rw [← val k hk]
    change r (φ (c k)) * s = 0
    rw [(new _).mp h E τ r pt,zero_mul]
  have de : φ e * φ (b k) ∉ J := by
    intro z
    have s := down _ (rel k hk)
    rw [map_sub,map_mul,map_mul] at s
    exact jpr.mul_notMem live nz (by simpa using J.add_mem s z)
  have en : φ e ∉ J := fun h => de (J.mul_mem_right _ h)
  have bn : φ (b k) ∉ J := fun h => de (J.mul_mem_left _ h)
  have sub : A ≤ J := by
    apply sup_le
    · exact Ideal.map_le_iff_le_comap.mpr (fun x hx => down x hx)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have z := raw _ ((show Ideal.span (Set.range (fun i => φ (c k) * X i -
        φ (num q H G k c i))) ≤ relations φ (c k) (num q H G k c) I from le_sup_right)
        (Ideal.subset_span ⟨i,rfl⟩))
    apply (jpr.mem_or_mem (show φ e * (φ (b k) * X i - φ (num q H G k b i)) ∈ J from ?_)).resolve_left en
    apply (new _).mpr
    intro E _ τ r pt
    let ρ := r.comp φ
    have incI : I ≤ RingHom.ker ρ := fun x hx => RingHom.mem_ker.mpr ((new _).mp (down x hx) E τ r pt)
    have a := scaledNum (H := H) hk rel ρ incI i
    have d := RingHom.mem_ker.mp (incI (rel k hk))
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at d
    have eq := (new _).mp z E τ r pt
    rw [map_sub,map_mul,sub_eq_zero] at eq
    simp only [ρ,RingHom.comp_apply] at a d
    rw [map_mul,map_sub,map_mul,mul_sub,← mul_assoc,← d,← a,mul_assoc,eq,sub_self]
  intro p
  constructor
  · intro hp
    obtain ⟨n,w,hw,ev⟩ := clearing φ (b k) (num q H G k b) I (sliceC _ _ _) p
    have kill : (u * c k) * w ∈ I := by
      apply (old _).mpr
      intro E _ τ ρ pt
      rw [map_mul,map_mul]
      by_cases h : ρ u * ρ (c k) = 0
      · rw [h,zero_mul]
      have cn := right_ne_zero_of_mul h
      have incI : I ≤ RingHom.ker ρ := fun x hx => RingHom.mem_ker.mpr ((old _).mp hx E τ ρ pt)
      have d := RingHom.mem_ker.mp (incI (rel k hk))
      rw [map_sub,map_mul,map_mul,sub_eq_zero] at d
      have ne := left_ne_zero_of_mul (show ρ e * ρ (b k) ≠ 0 from d ▸ h)
      let r : RingP K →+* E := eval₂Hom (ρ.comp C) (fun i => ρ (num q H G k c i) / ρ (c k))
      have eq (i : ℕ) : ρ (c k) * r (X i) = ρ (num q H G k c i) := by
        simp [r,mul_div_cancel₀ _ cn]
      have pt' : Ratio α q (tensorRows q H G) (joined G.length v k) τ r := by
        refine ⟨pt.1,?_,fun z => by simpa [r] using pt.2.2.1 z,?_⟩
        · have lt : 0 < sizeQ q (tensorRows q H G) := by
            rw [sizeQ,tensorLength]
            exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos _)
          obtain ⟨a,na,bv,_⟩ := numEq ha hj hk c read pt 0 lt
          rw [bv];exact mul_ne_zero cn na
        intro i il
        obtain ⟨a,_,bv,iv⟩ := numEq ha hj hk c read pt i il
        rw [bv,iv,mul_left_comm,← mul_assoc,eq]; rfl
      have eq' (i : ℕ) : ρ (b k) * r (X i) = ρ (num q H G k b i) := by
        apply mul_left_cancel₀ ne
        rw [← mul_assoc,← d,mul_assoc,eq,scaledNum (H := H) hk rel ρ incI]
      rw [← ev E ρ r (fun z => by simp [r]) eq',(new _).mp hp E τ r pt',mul_zero,mul_zero]
    have win := (ipr.mem_or_mem kill).resolve_left
      (show u * c k ∉ I from fun h => jpr.mul_notMem live nz (by simpa using down _ h))
    have incl : I.map φ ≤ A := le_sup_left
    exact ⟨n,by simpa using A.add_mem hw (incl (Ideal.mem_map_of_mem φ win))⟩
  rintro ⟨n,h⟩
  exact (jpr.mem_or_mem (sub h)).resolve_left (fun h => bn (jpr.mem_of_pow_mem n h))

/-- The same old image and the same new image are used on every proper
open meeting the joined chart. In particular e can be any power product. -/
theorem compareStep [NumberField K] (hi : InputData σ α q)
    {S : List (Rows K q)} (sq : SequenceLaw α q H S) (P T : List (Rows K q))
    (cut : S = P ++ G :: T) (ha : v.1 < (grow q H P).length) (hj : v.2 < dimQ q+1) :
    let W := grow q H P
    ∃ c I, Reads α q W G v c ∧ ImageIdeal α q W v I ∧
      ∀ k < G.length, ∃ J, ImageIdeal α q (tensorRows q W G) (joined G.length v k) J ∧
        Saturated (chartMap q W G k) (c k) (num q W G k c) I J ∧
        ∀ u e b, Common I G.length c b u e → chartMap q W G k u ∉ J →
          Saturated (chartMap q W G k) (b k) (num q W G k b) I J := by
  intro W
  obtain ⟨d,A,rd,old,h⟩ := atStep sq P T cut v ha hj
  refine ⟨d,A,rd,old,?_⟩
  intro j hju
  obtain ⟨B,new,sat⟩ := h j hju
  exact ⟨B,new,sat,fun _ _ _ common ok => cancelOn hi ha hj hju rd old new sat common ok⟩
end Cancel
section Pencils
def fibreX (K : Type) [Field K] (q : R31Query57.Request) : RingP K := X (dimQ q-1)
def ground (K : Type) [Field K] (q : R31Query57.Request) := productX K (dimQ q-1)
def block (q : R31Query57.Request) (p : RingP K) : Rows K q :=
  [shrink q (productX K (dimQ q)),shrink q (ground K q * p)]

theorem blockPower (q : R31Query57.Request) (p : RingP K) : PowerRow q (block q p) :=
  ⟨_,List.mem_cons_self,1,by rw [pow_one];exact keepProduct q⟩

theorem productEq (K : Type) [Field K] (hd : 0 < dimQ q) :
    productX K (dimQ q) = ground K q * fibreX K q := by
  have h (n : ℕ) : productX K (n+1) = productX K n * X n := by
    simp [productX,List.range_succ]
  simpa only [Nat.sub_add_cancel hd,ground,fibreX] using h (dimQ q-1)

def short (q : R31Query57.Request) (p : RingP K) := ∀ i ∈ p.vars, i < dimQ q

theorem blockEntries (hd : 0 < dimQ q) {p : RingP K} (hp : short q p) :
    atRow q (block q p) 0 = ground K q * fibreX K q ∧
    atRow q (block q p) 1 = ground K q * p := by
  have hg : kept q (ground K q) := by
    unfold kept ground inc shrink productX
    simp only [map_list_prod,List.map_map,Function.comp_def]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i h
    have := List.mem_range.mp h
    exact keepX (by omega)
  exact ⟨(show inc (shrink q (productX K (dimQ q))) = _ from keepProduct q).trans
    (productEq K hd),keepMul hg (keepSmall (fun i h => (hp i h).le))⟩

theorem splitShort {L A : List (RingP K)} (sl : splitList α q L) (sub : A ⊆ L) :
    short q A.prod := by
  induction A with
  | nil => simp [short]
  | cons p A ih =>
    intro i h
    rw [List.prod_cons] at h
    rcases Finset.mem_union.mp (vars_mul p A.prod h) with a|a
    · have := (sl.2 p (sub List.mem_cons_self)).2 i a
      omega
    exact ih (fun _ m => sub (List.mem_cons_of_mem _ m)) i a

def axisH (K : Type) [Field K] (q : R31Query57.Request) (v : Pivot) : RingP K :=
  X (slot q (v.1,0))
def axisT (K : Type) [Field K] (q : R31Query57.Request) (v : Pivot) : RingP K :=
  X (liftIndex q v (dimQ q-1))
def pencil (q : R31Query57.Request) (v : Pivot) (d : ℕ) (p : RingP K) (i : ℕ) : RingP K :=
  if i = 0 then axisH K q v ^ (d-1) * axisT K q v else homAt q v d p

theorem evaluateHom {p : RingP K} (hp : short q p) (d : ℕ) (bd : p.totalDegree ≤ d)
    {τ ρ : RingP K →+* F} (ha : v.1 < H.length) (hj : v.2 < dimQ q+1)
    (pt : Ratio α q H v τ ρ) :
    ρ (homAt q v d p) = ρ (axisH K q v) ^ d * τ p := by
  let y := ρ (axisH K q v)
  conv => rhs; rw [p.as_sum]
  rw [homAt,sum_def,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have le : Finsupp.degree e ≤ d := (le_totalDegree he).trans bd
  have dir (i) (m : i ∈ e.support) : ρ (X (liftIndex q v i)) = y * τ (X i) :=
    (inverseLaw H v ha hj τ ρ pt).2 i (hp i ((mem_vars_iff_mem_support i).mpr ⟨e,he,m⟩))
  have mult : (∏ i ∈ e.support, ρ (X (liftIndex q v i)) ^ e i) =
      y ^ Finsupp.degree e * ∏ i ∈ e.support, τ (X i) ^ e i := by
    calc
      _ = ∏ i ∈ e.support, (y ^ e i * τ (X i) ^ e i) := by
        apply Finset.prod_congr rfl
        intro i m
        rw [dir i m,mul_pow]
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum];rfl
  simp only [monomial_eq,rename_C,map_mul,Finsupp.prod,map_prod,map_pow,rename_X,pt.2.2.1]
  rw [mult]
  change y^(d-Finsupp.degree e) * (_ * (y^Finsupp.degree e * _)) = y^d * _
  rw [mul_left_comm (y^_) (τ (C _)),← mul_assoc (y^_) (y^_),← pow_add,Nat.sub_add_cancel le,mul_left_comm]

theorem pencilReads [NumberField K] (hi : InputData σ α q) {p : RingP K}
    (hp : short q p) {d : ℕ} (pos : 1 ≤ d) (bd : p.totalDegree ≤ d)
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1) :
    Reads α q H (block q p) v (pencil q v d p) := by
  intro E _ τ ρ pt
  have hd : 0 < dimQ q := lt_of_lt_of_le (by decide : 0 < 3) (actual hi).1
  have ht := pt.1
  rw [torus_read hi.isolated,productEq K hd,map_sub,map_mul,map_mul,map_one,sub_eq_zero] at ht
  have ng := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one ht)
  have nh : ρ (axisH K q v) ≠ 0 := left_ne_zero_of_mul_eq_one (inverseLaw H v ha hj τ ρ pt).1
  have eq : ρ (axisT K q v) = ρ (axisH K q v) * τ (fibreX K q) :=
    (inverseLaw H v ha hj τ ρ pt).2 _ (by omega : dimQ q-1 < dimQ q)
  refine ⟨τ (ground K q) / ρ (axisH K q v)^d,div_ne_zero ng (pow_ne_zero _ nh),?_⟩
  intro j lt
  change j < 2 at lt
  have mul (a : E) : ρ (axisH K q v)^d * a * (τ (ground K q) / ρ (axisH K q v)^d) =
      τ (ground K q) * a := by
    rw [mul_right_comm,mul_div_cancel₀ _ (pow_ne_zero d nh)]
  interval_cases j
  · rw [(blockEntries hd hp).1,map_mul,pencil,ite_eq_left rfl,map_mul,map_pow,eq,← mul_assoc,
      ← pow_succ,Nat.sub_add_cancel pos,mul]
  rw [(blockEntries hd hp).2,map_mul,pencil,ite_eq_right (by decide : 1 ≠ (0:ℕ)),
    evaluateHom hp d bd ha hj pt,mul]

/-- Each block has two raw generators; these are the two equations *on*
the Segre image, including the exceptional fibre and nonclosed points. -/
def other (q : R31Query57.Request) (v : Pivot) (k : ℕ) : RingP K :=
  X (crossSlot q 2 v.1 (1-k) v.2)

theorem pivotEquation {p : RingP K} (ha : v.1 < H.length) (hj : v.2 < dimQ q+1)
    (hk : k < 2) (rd : Reads α q H (block q p) v c)
    (im : ImageIdeal α q (tensorRows q H (block q p)) (joined 2 v k) J) :
    let φ := chartMap q H (block q p) k
    φ (c k) * other q v k - φ (c (1-k)) ∈ J := by
  intro φ
  apply (im _).mpr
  intro E _ τ r pt
  have hk' : k < (block q p).length := hk
  have hl : 1-k < (block q p).length := by change 1-k < 2;omega
  have base := (lowerRatio ha hj hk' pt).1
  obtain ⟨u,nu,sc⟩ := rd E τ _ base
  have mul (j) (h : j < (block q p).length) :
      τ (entry q (tensorRows q H (block q p)) (crossSlot q 2 v.1 j v.2)) =
      τ (entry q H (slot q v)) * (r (φ (c j)) * u) := by
    rw [show crossSlot q 2 v.1 j v.2 = crossSlot q (block q p).length v.1 j v.2 from rfl,
      crossEntry ha h hj,map_mul,← sc j h];rfl
  have b : v.1 * 2 + (1-k) < (tensorRows q H (block q p)).length := by
    rw [tensorLength];exact indexBound ha hl
  have a := pt.2.2.2 (crossSlot q 2 v.1 (1-k) v.2) (indexBound b hj)
  rw [show slot q (joined 2 v k) = crossSlot q 2 v.1 k v.2 from rfl,mul k hk',mul _ hl] at a
  rw [map_sub,map_mul,sub_eq_zero]
  apply mul_right_cancel₀ nu
  apply mul_left_cancel₀ base.2.1
  rw [← a,other]
  ring

/-- Prefix products retain the list order, including all occurrences.
Extra power blocks C, fixed globally, may refine the resulting charts. -/
def strips (q : R31Query57.Request) (L : List (RingP K)) :=
  (List.range (L.length-1)).map fun i => block q (L.take (i+1)).prod

def plan (q : R31Query57.Request) (L : List (RingP K)) (C : List (Rows K q)) :=
  strips q L ++ C ++ [block q L.prod]

theorem planPower {L : List (RingP K)} {C : List (Rows K q)}
    (ok : ∀ G ∈ C, PowerRow q G) : ∀ G ∈ plan q L C, PowerRow q G := by
  intro W hw
  rcases List.mem_append.mp hw with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact blockPower _ _
    exact ok W h
  rw [List.mem_singleton.mp h];exact blockPower _ _

theorem stripSequence [NumberField K] (hi : InputData σ α q)
    {L : List (RingP K)} (sl : splitList α q L) (pow : PowerRow q H) :
    SequenceLaw α q H (plan q L []) := by
  intro P B T cut W
  have sub : ∀ Z ∈ P, PowerRow q Z := by
    intro Z z
    apply planPower (L := L) (C := []) (by simp)
    rw [cut];exact List.mem_append_left _ z
  have mem : B ∈ plan q L [] := by rw [cut];simp
  have pr := planPower (C := []) (by simp) B mem
  refine ⟨growPower pow sub,pr,.inr ⟨B,pr,rfl⟩,?_,transform _ _ _ _⟩
  have ex : ∃ A ⊆ L, B = block q A.prod := by
    rcases List.mem_append.mp mem with h|h
    · rw [List.append_nil] at h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨_,List.take_subset _ _,rfl⟩
    exact ⟨L,fun _ h => h,List.mem_singleton.mp h⟩
  obtain ⟨A,s,rfl⟩ := ex
  intro w ha hj
  exact ⟨_,pencilReads hi (splitShort sl s) (d := A.prod.totalDegree+1)
    (Nat.succ_pos _) (Nat.le_succ _) ha hj⟩
end Pencils
section Boundary

/-- In the actual chart, even through the exceptional locus, the ratio
of the two homogeneous sections is an ambient Segre coordinate. -/
theorem pairRelation [NumberField K] (hi : InputData σ α q) {p : RingP K}
    (hp : short q p) {d : ℕ} (pos : 1 ≤ d) (bd : p.totalDegree ≤ d)
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1) (hk : k < 2)
    (im : ImageIdeal α q (tensorRows q H (block q p)) (joined 2 v k) J) :
    let c := pencil q (joined 2 v k) d p
    c k * other q v k - c (1-k) ∈ J := by
  intro w
  have lt (i) (h : i < 2) : v.1*2+i < (tensorRows q H (block q p)).length := by
    rw [tensorLength]
    exact indexBound ha (show i < (block q p).length from h)
  apply (im _).mpr
  intro E _ τ r pt
  obtain ⟨u,nu,sc⟩ := pencilReads hi hp pos bd (v := joined 2 v k) (lt k hk) hj E τ r pt
  have mul (i) (h : i < 2) :
      τ (entry q (tensorRows q H (block q p)) (crossSlot q 2 v.1 i v.2)) =
      τ (entry q H (slot q v)) * (r (w i) * u) := by
    have hl : i < (block q p).length := h
    rw [show crossSlot q 2 v.1 i v.2 = crossSlot q (block q p).length v.1 i v.2 from rfl,
      crossEntry ha hl hj,map_mul,← sc i hl]
  have h1 : 1-k < 2 := by omega
  have a := pt.2.2.2 (crossSlot q 2 v.1 (1-k) v.2) (indexBound (lt _ h1) hj)
  have ne := pt.2.1
  rw [show slot q (joined 2 v k) = crossSlot q 2 v.1 k v.2 from rfl,mul k hk] at a ne
  rw [mul _ h1] at a
  rw [map_sub,map_mul,sub_eq_zero]
  apply mul_right_cancel₀ nu
  apply mul_left_cancel₀ (left_ne_zero_of_mul ne)
  rw [← a,other]
  ring

/-- Any number of factors can be stripped in one identity. The suffix is
not reduced, sorted or made square-free. Both sides use the full twist. -/
theorem propagate {A B : List (RingP K)} {d : ℕ}
    (a : A.prod.totalDegree ≤ d) (b : B.prod.totalDegree ≤ d)
    {R : Type} [CommRing R] (π : RingP K →+* R) (z : R)
    (hk : k < 2)
    (rel : π (pencil q v d A.prod k) * z = π (pencil q v d A.prod (1-k))) :
    let h := axisH K q v
    let t := h^(d-1)*axisT K q v
    let _f := homAt q v d A.prod
    let g := homAt q v d B.prod
    π (h^d*t + homAt q v (d+d) (A++B).prod) =
      π (pencil q v d A.prod k) *
        (if k = 0 then π h^d + z * π g else π h^d * z + π g) := by
  intro h t f g
  rw [List.prod_append,homMul q v a b,map_add,map_mul π (h^d) t,map_mul π (homAt q v d A.prod) _,map_pow]
  interval_cases k
  · change π h^d * π t + π f * π g = π t * (π h^d + z * π g)
    change π t * z = π f at rel
    rw [← rel];ring
  change π h^d * π t + π f * π g = π f * (π h^d * z + π g)
  change π f * z = π t at rel
  rw [← rel];ring

theorem axesDivide [NumberField K] (hi : InputData σ α q) (v : Pivot) :
    axisH K q v ∣ readP α (divisorP q v) ∧ axisT K q v ∣ readP α (divisorP q v) := by
  have hd : 0 < dimQ q := lt_of_lt_of_le (by decide : 0 < 3) (actual hi).1
  have eq : List.range (dimQ q) = List.range (dimQ q-1) ++ [dimQ q-1] := by
    rw [← List.range_succ,← Nat.add_one, Nat.sub_add_cancel (show 1 ≤ dimQ q from hd)]
  rw [divisorP,read_prod hi.isolated,List.map_cons,List.prod_cons,y0,read_atom]
  refine ⟨dvd_mul_right _ _,dvd_mul_of_dvd_right ?_ _⟩
  rw [tailY,eq,List.map_append,List.map_append,List.prod_append,List.map_singleton,
    List.map_singleton,List.prod_singleton,read_atom]
  exact dvd_mul_left _ _

def simple (α : K) (q : R31Query57.Request) (v : Pivot) (k : ℕ) :=
  readP α (divisorP q (joined 2 v k)) * (1 + other q v k)

theorem ratioDiv {R : Type} [CommRing R] (t f z a : R) (hk : k < 2)
    (h : (if k = 0 then t else f) * z = (if 1-k = 0 then t else f))
    (dv : t ∣ a) :
    f + t = (1 + z) * (if k = 0 then t else f) ∧ (if k = 0 then t else f) ∣ a := by
  interval_cases k
  · change t*z = f at h
    change f+t = (1+z)*t ∧ t ∣ a
    exact ⟨by rw [← h];ring,dv⟩
  change f*z = t at h
  change f+t = (1+z)*f ∧ f ∣ a
  exact ⟨by rw [← h];ring,dvd_trans ⟨z,h.symm⟩ dv⟩

/-- Both divisibilities are on the original image. The exponent is uniform
even at h=0 and over the F-pivot, where the pivot need not divide the
coordinate product in the ambient polynomial ring. -/
theorem stripBoundary [NumberField K] (hi : InputData σ α q)
    {L : List (RingP K)} (sl : splitList α q L)
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1) (hk : k < 2)
    (im : ImageIdeal α q (tensorRows q H (block q L.prod)) (joined 2 v k) J) :
    let w := joined 2 v k
    let d := degreeP (graphP q)
    let π := Ideal.Quotient.mk J
    let r := pencil q w d L.prod k
    let D := readP α (divisorP q w)
    let s := simple α q v k
    let B := readP α (boundary q w)
    π B = π s * π r ∧ π r ∣ π D ^ d ∧ π s ∣ π B ∧ π B ∣ π s ^ (d+1) := by
  intro w d π r D s B
  have pos : 1 ≤ d := (actual hi).2.1
  have bd : L.prod.totalDegree ≤ d := by
    rw [← sl.1];exact (true_degree α _).trans (degreeAppend _ (shiftP q))
  let t := axisH K q w ^ (d-1) * axisT K q w
  let f := homAt q w d L.prod
  have eq : readP α (graphHom q w) = f + t := by
    unfold f
    rw [factorLaw hi L sl w,homPad q w L.prod d bd,homProduct];rfl
  have rel := Ideal.Quotient.eq.mpr (pairRelation hi (splitShort sl (A := L) (fun _ h => h))
    pos bd ha hj hk im)
  rw [map_mul] at rel
  obtain ⟨dh,dt⟩ := axesDivide hi w
  have div : π t ∣ π D ^ d := by
    have e : t ∣ D ^ d := by
      have h := mul_dvd_mul (pow_dvd_pow_of_dvd dh (d-1)) dt
      rw [← pow_succ,Nat.sub_add_cancel pos] at h
      exact h
    rw [← map_pow];exact map_dvd π e
  have first : π B = π s * π r ∧ π r ∣ π D ^ d := by
    have eb : π B = π D * (π f + π t) := by
      unfold B
      rw [boundary,read_mul hi.isolated,eq,map_mul,map_add]
    have pe (i : ℕ) : π (pencil q w d L.prod i) = (if i = 0 then π t else π f) := by
      unfold pencil; split <;> rfl
    change π (pencil q w d L.prod k) * π (other q v k) = π (pencil q w d L.prod (1-k)) at rel
    rw [pe,pe] at rel
    obtain ⟨e,div'⟩ := ratioDiv _ _ _ _ hk rel div
    have fac : π s = π D * (1 + π (other q v k)) := by
      change π (D * (1+other q v k)) = _
      rw [map_mul,map_add,map_one]
    unfold r
    rw [eb,fac,pe,e,mul_assoc]
    exact ⟨rfl,div'⟩
  refine ⟨first.1,first.2,⟨_,first.1⟩,?_⟩
  have ds : π D ∣ π s := map_dvd π (dvd_mul_right _ _)
  rw [first.1,pow_succ']
  exact mul_dvd_mul (dvd_refl _) (first.2.trans (pow_dvd_pow_of_dvd ds d))

/-- Keep the identical D, equations and parameters over *each* prime.
Only the second exponent and the clearing witnesses change. -/
theorem transfer {m d : ℕ} {a b : RingP K} {n : ℕ}
    (ab : Ideal.Quotient.mk I a ∣ Ideal.Quotient.mk I b)
    (ba : Ideal.Quotient.mk I b ∣ Ideal.Quotient.mk I a ^ n)
    (loc : LocalData I m d a) : LocalData I m d b := by
  intro P hp le
  obtain ⟨D,R,L,T,nd,nr,nl,fit,inside,genR,rig,⟨i,u,h⟩,j,k,v,g⟩ := loc P hp le
  obtain ⟨w,hw⟩ := ab
  obtain ⟨x,hx⟩ := ba
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  have a1 := Ideal.Quotient.eq.mpr h
  have a2 := Ideal.Quotient.eq.mpr g
  simp only [map_pow,map_mul] at a1 a2
  refine ⟨D,R,L,T,nd,nr,nl,fit,inside,genR,rig,⟨i,u*s,Ideal.Quotient.eq.mp ?_⟩,
    j*n,k*n,v^n*t,Ideal.Quotient.eq.mp ?_⟩
  · simp only [map_mul,map_pow,hw]
    rw [← mul_assoc,a1];ring
  simp only [map_mul,map_pow,pow_mul]
  rw [← mul_pow,a2,mul_pow,hx]
  ring
end Boundary
section Terminal
open R31Image68 (jet StrictChart LocallyAssociated divisorPowers SupportAt recover)
variable {m d : ℕ}

/-- Reduced coordinate boundary only. The other row coordinate is transverse
where it is -1. No graph divisor, exponents, generators, minors, clearing
power or open neighborhood is requested. -/
def FrameAt (A : Ideal (Small K m)) (d : ℕ) (D z : Small K m) : Prop :=
  Algebra.FormallySmooth K (Small K m ⧸ A) ∧
  ∀ (M : Ideal (Small K m)) [M.IsMaximal], A ≤ M →
    let E := Small K m ⧸ M
    let N := rowsAt M (A : Set (Small K m))
    Module.finrank E N + d = m ∧
    ∃ L : List (Small K m), (∀ l ∈ L, l ∈ M) ∧
      Module.finrank E (N ⊔ rowsAt M {x | x ∈ L} : Submodule E (Fin m → E)) =
        Module.finrank E N + L.length ∧ SupportAt A M D L ∧
      (1+z ∈ M → jet M z ∉ N ⊔ rowsAt M {x | x ∈ L})

theorem appendAxis {A : Ideal (Small K m)} {D z : Small K m}
    (fr : FrameAt A d D z) : StrictChart A d (D*(1+z)) := by
  refine ⟨fr.1,?_⟩
  intro M hm le
  let := Ideal.Quotient.field M
  obtain ⟨dim,L,mem,lin,loc,tr⟩ := fr.2 M le
  obtain ⟨B,hB,u,unit,eq⟩ := recover _ loc
  let π := Ideal.Quotient.mk A
  let U := M.primeCompl.map π
  let j := (algebraMap (Small K m ⧸ A) (Localization U)).comp π
  let N := rowsAt M (A : Set (Small K m))
  change j D = u * j (divisorPowers B).prod at eq
  refine ⟨dim,?_⟩
  by_cases h : 1+z ∈ M
  · refine ⟨(1+z,0)::B,?_,?_,?_⟩
    · change ∀ l ∈ (1+z) :: R31Image68.axes B, l ∈ M
      rw [hB]
      intro l hl
      exact (List.mem_cons.mp hl).elim (fun e => e.symm ▸ h) (mem l)
    · have avoid := tr h
      have je : jet M (1+z) = jet M z := by
        ext i
        simp [R31Image68.jet]
      have av : jet M (1+z) ∉ N ⊔ rowsAt M {x | x ∈ L} := by rw [je];exact avoid
      have r : R31Image68.axes ((1+z,0)::B) = (1+z)::L := congrArg (List.cons _) hB
      rw [r,List.length_cons,show {p | p ∈ (1+z)::L} = insert (1+z) {p | p ∈ L} by ext; simp]
      unfold N at av
      unfold R31Image68.rowsAt at *
      rw [Set.image_insert_eq,Submodule.span_insert,sup_comm (Submodule.span _ {_}),
        ← sup_assoc,Submodule.finrank_sup_span_singleton av,lin,add_assoc]
    · refine ⟨u,unit,?_⟩
      change j (D*(1+z)) = u * j ((1+z)^1 * (divisorPowers B).prod)
      rw [map_mul,eq,pow_one,map_mul]; ring
  have unit' : IsUnit (j (1+z)) := by
    let x : U := ⟨π (1+z),Submonoid.mem_map.mpr ⟨_,h,rfl⟩⟩
    exact IsLocalization.map_units (Localization U) x
  refine ⟨B,by rw [hB];exact mem,by rw [hB];exact lin,u * j (1+z),unit.mul unit',?_⟩
  change j (D*(1+z)) = _ * j (divisorPowers B).prod
  rw [map_mul,eq];ring

theorem finiteLocal [NumberField K] (hi : InputData σ α q)
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1)
    (im : ImageIdeal α q H v I) {a : Small K (sizeQ q H)}
    (cert : StrictChart (Ideal.comap (SmallInc K (sizeQ q H)) I) (dimQ q) a) :
    LocalData I (sizeQ q H) (dimQ q) (inc a) := by
  obtain ⟨h,_,eq,e,cl⟩ := one_encoding hi H
  let s : Spec := ((h,e),[],0)
  have len : h.length = H.length := by simpa using congrArg List.length eq
  have hv : v ∈ pivots q s := List.mem_flatMap.mpr
    ⟨v.1,List.mem_range.mpr (ha.trans_eq len.symm),List.mem_map.mpr ⟨v.2,List.mem_range.mpr hj,rfl⟩⟩
  have iden := uniqueImage im (imageIdeal (s := s) hi eq cl hv)
  have hw : widthQ q s = sizeQ q H := congrArg (· * (dimQ q+1)) len
  have ff := base_fits cl hv
  rw [hw] at ff
  rw [iden] at cert ⊢
  exact R31Repair67.conormal hi ff (fun _ => Iff.rfl) (R31Image68.fibres cert)

def EndFrames (α : K) (q : R31Query57.Request) (H : Rows K q) (p : RingP K) : Prop :=
  let V := tensorRows q H (block q p)
  let m := sizeQ q V
  ∀ v : Pivot, v.1 < H.length → v.2 < dimQ q+1 → ∀ k < 2,
    ∀ J, ImageIdeal α q V (joined 2 v k) J → (1 : RingP K) ∉ J →
      FrameAt (Ideal.comap (SmallInc K m) J) (dimQ q)
        (trim K m (readP α (divisorP q (joined 2 v k)))) (trim K m (other q v k))

theorem fromFrames [NumberField K] (hi : InputData σ α q)
    {L : List (RingP K)} (sl : splitList α q L) (fr : EndFrames α q H L.prod) :
    OnImages α q (tensorRows q H (block q L.prod)) := by
  let V := tensorRows q H (block q L.prod)
  let m := sizeQ q V
  rintro ⟨a,j⟩ ha hj J im proper
  change a < V.length at ha
  have width : V.length = H.length * 2 := tensorLength
  rw [width] at ha
  obtain ⟨i,ib,k,hk,rfl⟩ := decompose ha
  let v : Pivot := (i,j)
  let w := joined 2 v k
  have hw : w.1 < V.length := by rw [width]; exact indexBound ib hk
  have ct := appendAxis (fr v ib hj k hk J im proper)
  have hr := finiteLocal hi (v := w) hw hj im ct
  let D := readP α (divisorP q w)
  have rd : inc (trim K m D) = D := by
    obtain ⟨h,_,eq,e,_⟩ := one_encoding hi V
    let s : Spec := ((h,e),[],0)
    have len : h.length = V.length := by simpa using congrArg List.length eq
    have p : w ∈ pivots q s := List.mem_flatMap.mpr
      ⟨w.1,List.mem_range.mpr (hw.trans_eq len.symm),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
    have fit := divisor_fit hi.isolated p
    rw [show widthQ q s = m from congrArg (· * (dimQ q+1)) len] at fit
    obtain ⟨x,hx⟩ := on_width (α := α) fit
    unfold D
    rw [← hx,R31Image68.retract]
  have rz : inc (trim K m (other q v k)) = other q v k := by
    have idx : crossSlot q 2 v.1 (1-k) v.2 < m := by
      have bound : v.1 * 2 + (1-k) < V.length := by
        rw [width];exact indexBound ib (by omega : 1-k < 2)
      exact indexBound bound hj
    simp [other,trim,inc,idx]
  have iden : inc (trim K m D * (1 + trim K m (other q v k))) = simple α q v k := by
    change _ = D * (1+other q v k)
    unfold inc at *
    rw [map_mul,map_add,map_one,rd,rz]
  change LocalData J m (dimQ q) (inc (trim K m D * (1 + trim K m (other q v k)))) at hr
  rw [iden] at hr
  obtain ⟨_,_,ab,ba⟩ := stripBoundary hi sl (v := v) ib hj hk im
  exact transfer ab ba hr
end Terminal
section Successive

def divided (q : R31Query57.Request) (v : Pivot) (k : ℕ) (p : RingP K)
    (n i : ℕ) : RingP K :=
  let w := joined 2 v k
  if i = 0 then axisH K q w ^ n * (if k = 0 then 1 else other q v k)
  else homAt q w 1 p ^ n * (if k = 0 then other q v k else 1)

theorem homPower (q : R31Query57.Request) (v : Pivot) {p x : RingP K} {d : ℕ}
    (bd : x.totalDegree ≤ d) (lin : p.totalDegree ≤ 1) (n : ℕ) :
    (x*p^n).totalDegree ≤ d+n ∧
    homAt q v (d+n) (x*p^n) = homAt q v d x * homAt q v 1 p ^ n := by
  induction n with
  | zero => simpa using bd
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc]
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ih.1 lin),?_⟩
    rw [homMul q v ih.1 lin,ih.2,pow_succ,mul_assoc]

/-- Between two consecutive pencils, cancel the previous pivot in the
actual quotient. On the base chart one step (n=1) gives (h z, ℓ).
On the fibre chart the same step gives (h, ℓ z). -/
theorem divideNext [NumberField K] (hi : InputData σ α q)
    {p x : RingP K} (hx : short q x) {d : ℕ} (pos : 1 ≤ d) (bd : x.totalDegree ≤ d)
    (lin : p.totalDegree ≤ 1) (n : ℕ)
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1) (hk : k < 2)
    (im : ImageIdeal α q (tensorRows q H (block q x)) (joined 2 v k) I) :
    let w := joined 2 v k
    Common I 2 (pencil q w (d+n) (x*p^n)) (divided q v k p n) 1 (pencil q w d x k) := by
  intro w
  let π := Ideal.Quotient.mk I
  have h := Ideal.Quotient.eq.mpr (pairRelation hi hx pos bd ha hj hk im)
  rw [map_mul] at h
  have all (i : ℕ) (lt : i < 2) :
      π (pencil q w d x k) * π (if i = k then 1 else other q v k) = π (pencil q w d x i) := by
    by_cases eq : i = k
    · rw [ite_eq_left eq,map_one,mul_one,eq]
    rw [ite_eq_right eq,show i = 1-k by omega];exact h
  intro i il
  rw [one_mul,← Ideal.Quotient.eq,map_mul]
  have e0 : pencil q w (d+n) (x*p^n) 0 = axisH K q w ^ n * pencil q w d x 0 := by
    simp only [pencil,↓reduceIte]
    rw [show d+n-1 = n+(d-1) by omega,pow_add,mul_assoc]
  have e1 : pencil q w (d+n) (x*p^n) 1 = homAt q w 1 p ^ n * pencil q w d x 1 := by
    simp only [pencil,ite_eq_right (by decide : 1 ≠ (0:ℕ)),(homPower q w bd lin n).2,mul_comm]
  change π (pencil q w (d+n) (x*p^n) i) = π (pencil q w d x k) * π (divided q v k p n i)
  interval_cases i
  · have a := all 0 (by decide)
    rw [e0]
    unfold divided
    simp only [↓reduceIte,eq_comm (a := 0) (b := k)] at a ⊢
    rw [map_mul,map_mul,← a,mul_left_comm]
  have a := all 1 (by decide)
  rw [e1]
  unfold divided
  simp only [ite_eq_right (by decide : 1 ≠ (0:ℕ))]
  rw [show (if 1 = k then (1 : RingP K) else other q v k) =
        (if k = 0 then other q v k else 1) by interval_cases k <;> rfl] at a
  rw [map_mul,map_mul,← a,mul_left_comm]

/-- A global equality modulo the old image also deals with empty pivots.
The multiplier is nonzero at every old torus evaluation by the power row. -/
theorem dividedReads (hc : Isolates (fieldQ q) (σ α)) (pow : PowerRow q G)
    (old : ImageIdeal α q H v I) (rd : Reads α q H G v c) {e : RingP K}
    (com : Common I G.length c b 1 e) : Reads α q H G v b := by
  intro E _ τ ρ pt
  obtain ⟨s,ns,sc⟩ := rd E τ ρ pt
  have val (j) (hj : j < G.length) : ρ (b j) * (ρ e * s) = τ (atRow q G j) := by
    have h := (old _).mp (com j hj) E τ ρ pt
    rw [one_mul,map_sub,map_mul,sub_eq_zero] at h
    rw [← sc j hj,h]; ring
  have pr := RingHom.ker_isPrime τ
  obtain ⟨z,hz,ne⟩ := (powerFree hc pow).2 _ pr (RingHom.mem_ker.mpr pt.1)
  obtain ⟨j,je⟩ := List.mem_iff_get.mp hz
  have eq : atRow q G j.val = inc z := by
    rw [atRow,List.getElem?_eq_getElem j.isLt,Option.getD_some,← je];rfl
  exact ⟨_,right_ne_zero_of_mul (show ρ (b j.val) * (ρ e * s) ≠ 0 by
    rw [val _ j.isLt,eq];exact fun h => ne (RingHom.mem_ker.mpr h)),val⟩

theorem bothCharts [NumberField K] (hi : InputData σ α q)
    {p x : RingP K} (hx : short q x) {d : ℕ} (pos : 1 ≤ d) (bd : x.totalDegree ≤ d)
    (lin : p.totalDegree ≤ 1) (n : ℕ) (next : short q (x*p^n))
    (ha : v.1 < H.length) (hj : v.2 < dimQ q+1) (hk : k < 2)
    (im : ImageIdeal α q (tensorRows q H (block q x)) (joined 2 v k) I) :
    let W := tensorRows q H (block q x)
    let B := block q (x*p^n)
    let w := joined 2 v k
    let a := pencil q w (d+n) (x*p^n)
    let b := divided q v k p n
    Reads α q W B w b ∧
      ∀ l < 2, ∃ J, ImageIdeal α q (tensorRows q W B) (joined 2 w l) J ∧
        Saturated (chartMap q W B l) (a l) (num q W B l a) I J ∧
        Saturated (chartMap q W B l) (b l) (num q W B l b) I J ∧
        (let φ := chartMap q W B l
         φ (b l) * other q w l - φ (b (1-l)) ∈ J) := by
  intro W B w a b
  have lt : w.1 < W.length := by
    unfold W;rw [tensorLength];exact indexBound ha hk
  have rd : Reads α q W B w a :=
    pencilReads hi next (by omega : 1 ≤ d+n) (homPower q w bd lin n).1 lt hj
  have db : Reads α q W B w b :=
    dividedReads hi.isolated (blockPower _ _) im rd (divideNext hi hx pos bd lin n ha hj hk im)
  refine ⟨db,?_⟩
  intro l hl
  obtain ⟨J,new,_⟩ := (kernelLaw α q (tensorRows q W B) B).2 (joined 2 w l)
  exact ⟨J,new,transform α q W B w lt hj a rd l hl I J im new,
    transform α q W B w lt hj b db l hl I J im new,pivotEquation lt hj hl db new⟩

/-- Local model over any coefficient domain, with all orders and both
pivots. The first equation cuts out the strict graph after stripping one
order; no exceptional parameter is inverted. -/
theorem localBlowup {R : Type} [CommRing R] (e z a f : R) (n : ℕ) :
    let raw := fun x y : R => Ideal.span ({a*x,a*y} : Set R)
    raw e (e*z) = Ideal.span {a*e} ∧ raw (e*z) e = Ideal.span {a*e} ∧
    Ideal.span ({e,e*z} : Set R) = Ideal.span {e} ∧
    Ideal.span ({e*z,e} : Set R) = Ideal.span {e} ∧
    e*z + e^(n+1)*f = e*(z+e^n*f) ∧
    e + (e*z)^(n+1)*f = e*(1+e^n*z^(n+1)*f) ∧
    (∀ P : Ideal R, P.IsPrime → e ∈ P → 0 < n →
      (z+e^n*f ∈ P ↔ z ∈ P) ∧ 1+e^n*z^(n+1)*f ∉ P) := by
  intro raw
  have aux (x : R) : Ideal.span ({x,x*z} : Set R) = Ideal.span {x} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro t ht
      rcases ht with rfl|ht
      · exact Ideal.subset_span rfl
      obtain rfl := Set.mem_singleton_iff.mp ht
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))
  unfold raw
  rw [← mul_assoc,Set.pair_comm (a*e*z) (a*e),Set.pair_comm (e*z) e,aux,aux]
  refine ⟨rfl,rfl,rfl,rfl,by ring,by ring,?_⟩
  intro P hp he hn
  have en := P.pow_mem_of_mem he n hn
  have ef := P.mul_mem_right f en
  have g := P.mul_mem_right f (P.mul_mem_right (z^(n+1)) en)
  refine ⟨⟨fun h => by simpa using P.sub_mem h ef,fun h => P.add_mem h ef⟩,fun h => ?_⟩
  exact (Ideal.ne_top_iff_one P).mp hp.ne_top (by simpa using P.sub_mem h g)
end Successive
section Linear
open R31Centres67.PivotRing
variable {ι : Type} [DecidableEq ι]

def rawLinear (j : ι) (e : BigRing K ι) : Ideal (BigRing K ι) :=
  Ideal.span (Set.range fun i => e * R31Centres67.PivotRing.equation K j i)

/-- In a linear direction chart the kernel after saturation is exactly
the strict equations. The common exceptional section need not be a unit. -/
theorem linearSat (j : ι) (e : BigRing K ι) (ne : PivotRing.chart K j e ≠ 0) (p : BigRing K ι) :
    p ∈ RingHom.ker (PivotRing.chart K j) ↔
      ∃ n : ℕ, (e * X (.inl j))^n * p ∈ rawLinear j e := by
  let A := rawLinear j e
  have ker := (presentation K j).2
  have mul (x) (hx : x ∈ RingHom.ker (PivotRing.chart K j)) : e*x ∈ A := by
    rw [ker] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w,rfl⟩ := hz
      exact Ideal.subset_span ⟨w,rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add];exact A.add_mem ha hb
    | smul a b _ h => rw [smul_eq_mul,mul_left_comm];exact A.mul_mem_left a h
  have sub : A ≤ RingHom.ker (PivotRing.chart K j) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [ker]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  constructor
  · intro hp
    refine ⟨1,?_⟩
    rw [pow_one,mul_right_comm]
    exact A.mul_mem_right _ (mul p hp)
  rintro ⟨n,h⟩
  have z := RingHom.mem_ker.mp (sub h)
  have nj : PivotRing.chart K j (X (.inl j)) ≠ 0 := by simp [PivotRing.chart,substDir]
  rw [map_mul,map_pow,map_mul] at z
  exact RingHom.mem_ker.mpr ((mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (mul_ne_zero ne nj)))

/-- A comparison to a chart presentation can be checked on the raw
relations. The surjection must account for *all* ambient variables.
The kernel of the coordinate elimination is checked separately. -/
theorem linearImage {φ : RingP K →+* RingP K} {D : RingP K} {N : ℕ → RingP K}
    (sat : Saturated φ D N I J) (j : ι) (e : BigRing K ι) (ne : PivotRing.chart K j e ≠ 0)
    (ψ : RingP K →+* BigRing K ι) (onto : Function.Surjective ψ)
    (killed : RingHom.ker ψ ≤ relations φ D N I)
    (eq : (relations φ D N I).map ψ = rawLinear j e)
    (pivot : ψ (φ D) = e * X (.inl j)) :
    Function.Surjective ((PivotRing.chart K j).comp ψ) ∧
    J = RingHom.ker ((PivotRing.chart K j).comp ψ) := by
  refine ⟨(presentation K j).1.comp onto,?_⟩
  let A := relations φ D N I
  have back (p) : ψ p ∈ rawLinear j e ↔ p ∈ A := by
    rw [← eq]
    constructor
    · intro h
      obtain ⟨x,hx,ex⟩ := (Ideal.mem_map_iff_of_surjective ψ onto).mp h
      have hker : p-x ∈ RingHom.ker ψ := RingHom.mem_ker.mpr (by rw [map_sub,ex,sub_self])
      exact (show p-x+x = p by ring) ▸ A.add_mem (killed hker) hx
    exact Ideal.mem_map_of_mem ψ
  ext p
  change p ∈ J ↔ ψ p ∈ RingHom.ker (PivotRing.chart K j)
  rw [sat,linearSat j e ne,← pivot]
  simp only [← map_pow,← map_mul,back]
  rfl

def form (s : Finset ι) (f : ι → K) : MvPolynomial ι K := ∑ i ∈ s, C (f i) * X i
def direction (j : ι) (s : Finset ι) (f : ι → K) : MvPolynomial ι K :=
  ∑ i ∈ s, C (f i) * substDir K j i

/-- A simultaneous equation in the chart ring, before taking any residue.
Repeated and proportional forms are kept in their given positions. -/
theorem linearGraph (j : ι) (s : Finset ι) (a : ι → K) (L : List (ι → K))
    (t r : MvPolynomial ι K) :
    let e : MvPolynomial ι K := X j
    let W := direction j s a * (L.map (direction j s)).prod * pull K j r
    e*t + pull K j (form s a * (L.map (form s)).prod * r) = e*(t+e^L.length*W) ∧
      ∀ P : Ideal (MvPolynomial ι K), P.IsPrime → e ∈ P → L ≠ [] →
        (t+e^L.length*W ∈ P ↔ t ∈ P) := by
  intro e W
  have one (f : ι → K) : pull K j (form s f) = e * direction j s f := by
    rw [form,direction,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [pull,e,mul_left_comm]
  have all : pull K j (L.map (form s)).prod = e^L.length * (L.map (direction j s)).prod := by
    rw [map_list_prod,List.map_map]
    simp only [Function.comp_def,one,List.prod_map_mul,List.map_const',List.prod_replicate]
  refine ⟨?_,?_⟩
  · rw [map_mul,map_mul,one,all]
    unfold W
    ring
  intro P _ he h
  have m := P.mul_mem_right W (P.pow_mem_of_mem he _ (List.length_pos_iff.mpr h))
  exact ⟨fun a => by simpa using P.sub_mem a m,fun a => P.add_mem a m⟩
end Linear
section Obstruction
/-- On a boundary pivot let t=e t₁ and p=e p₁. On the next base
pivot t₁=p₁ z, the pair (t,p²) has the common factor e p₁.
After division it is (z,e p₁). The z-chart has equation z w=e p₁.
The final variable is free, so the expected dimension is four. -/
def node (K : Type) [Field K] : Small K 5 := X 0 * X 1 - X 2 * X 3

theorem nodeTransition {R : Type} [CommRing R] (e p z w : R) (n : ℕ) :
    (e*p*z)*w - (e*p)^2 = e*p*(z*w-e*p) ∧
    e*p*z + (e*p)^(n+2) = e*p*(z+(e*p)^(n+1)) ∧
    (z*w - z*e*p = z*(w-e*p)) ∧
    (e*z*w-e*p = e*(z*w-p)) := by
  constructor
  · ring
  constructor
  · rw [pow_succ' _ (n+1)];ring
  constructor <;> ring

/-- Saturation by the pivot does not remove the node. -/
theorem nodeSat (K : Type) [Field K] (a : Small K 5) :
    a ∈ Ideal.span {node K} ↔
      ∃ n : ℕ, (X 0)^n * a ∈ Ideal.span {node K} := by
  have pr : Prime (X 0 : Small K 5) := X_prime
  have nd : ¬ (X 0 : Small K 5) ∣ node K := by
    rintro ⟨u,h⟩
    have val := congrArg (MvPolynomial.eval (fun i : Fin 5 => if i = 0 then (0:K) else 1)) h
    simp [node,show (2:Fin 5) ≠ 0 by decide,show (3:Fin 5) ≠ 0 by decide] at val
  constructor
  · exact fun h => ⟨0,by simpa⟩
  rintro ⟨n,h⟩
  rw [Ideal.mem_span_singleton] at h ⊢
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨x,hx⟩ := h
    rw [pow_succ',mul_assoc] at hx
    obtain ⟨y,rfl⟩ := (pr.dvd_or_dvd (show (X 0 : Small K 5) ∣ node K * x from
      ⟨_,hx.symm⟩)).resolve_left nd
    rw [mul_left_comm (node K)] at hx
    exact ih ⟨y,mul_left_cancel₀ pr.ne_zero hx⟩

/-- The required dimension test fails even if one may choose arbitrary
branch coordinates and an arbitrary proposed opposite ratio. -/
theorem nodeObstruction (K : Type) [Field K] (D z : Small K 5) :
    ¬ FrameAt (Ideal.span {node K}) 4 D z := by
  intro h
  let e := MvPolynomial.eval (fun _ : Fin 5 => (0:K))
  obtain ⟨M,hm,sub⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime e).ne_top
  have zero (i : Fin 5) : Ideal.Quotient.mk M (X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (sub (RingHom.mem_ker.mpr (by simp [e])))
  have le : Ideal.span {node K} ≤ M := by
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (sub (RingHom.mem_ker.mpr (by simp [e,node])))
  have rank := (h.2 M le).1
  have van : R31Image68.rowsAt M (Ideal.span {node K} : Ideal (Small K 5)) = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    change R31Image68.jet M (node K * q) = 0
    ext i
    simp only [R31Image68.jet,node,pderiv_mul,map_sub,map_add,map_mul,zero,
      mul_zero,zero_mul,add_zero,sub_zero,Pi.zero_apply]
  rw [van] at rank
  let := Ideal.Quotient.field M
  simp at rank
end Obstruction

section Packet
theorem shortMul {p r : RingP K} (a : short q p) (b : short q r) : short q (p*r) := by
  intro i h
  exact (Finset.mem_union.mp (vars_mul p r h)).elim (a i) (b i)

theorem shortRaw {A L : List (RingP K)} (sl : splitList α q L)
    (sub : A ⊆ axes K (dimQ q-1) ++ L) (hd : 0 < dimQ q)
    (p : RingP K) (h : p ∈ raw q A) : short q p := by
  have xv (i) (hi : i < dimQ q) : short q (X i : RingP K) := by
    simpa [short] using hi
  have ax (z : RingP K) (hz : z ∈ axes K (dimQ q-1)) : short q z := by
    rcases List.mem_cons.mp hz with rfl|hz
    · simp [short]
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have := List.mem_range.mp hi
    exact xv i (by omega)
  have words (n : ℕ) (z : RingP K) (hz : z ∈ wordsOf (axes K (dimQ q-1)) n) :
      short q z := by
    induction n generalizing z with
    | zero =>
      obtain rfl := List.mem_singleton.mp hz
      simp [short]
    | succ n ih =>
      obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hz
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact shortMul (ax b hb) (ih u hu)
  rcases List.mem_cons.mp h with rfl|h
  · have aux (n) (a : n ≤ dimQ q) : short q (productX K n) := by
      induction n with
      | zero => simp [productX,short]
      | succ n ih =>
        rw [show productX K (n+1) = productX K n * X n by simp [productX,List.range_succ]]
        exact shortMul (ih (by omega)) (xv n a)
    exact aux _ le_rfl
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  apply shortMul _ (words _ _ hz)
  rcases List.mem_cons.mp hb with rfl|hb
  · exact xv _ (by omega)
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hb
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  apply shortMul _ (words _ _ hz)
  rcases List.mem_append.mp (sub hp) with h|h
  · exact ax p h
  intro i hi
  have := (sl.2 p h).2 i hi
  omega

def affineRows (q : R31Query57.Request) (a : ℕ) (G : Rows K q) (i : ℕ) :=
  rename (liftIndex q (a,0)) (atRow q G i)

theorem affineRead {a : ℕ} (ha : a < H.length)
    (ok : ∀ p ∈ G.map inc, short q p) : Reads α q H G (a,0) (affineRows q a G) := by
  intro E _ τ ρ pt
  obtain ⟨u,coord⟩ := inverseLaw H (a,0) ha (Nat.succ_pos _) τ ρ pt
  simp only [coordP,map_one,mul_one] at u
  refine ⟨1,one_ne_zero,?_⟩
  intro j hj
  have sh : short q (atRow q G j) := ok _ (by
    rw [atRow,List.getElem?_eq_getElem hj,Option.getD_some]
    exact List.mem_map_of_mem (List.getElem_mem hj))
  rw [affineRows,mul_one,(atRow q G j).as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [monomial_eq,map_mul,rename_C,pt.2.2.1,Finsupp.prod,map_prod,map_pow,rename_X]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro i h
  have r := coord i (sh i ((mem_vars_iff_mem_support i).mpr ⟨e,he,h⟩))
  rw [u,one_mul] at r
  exact congrArg (· ^ e i) r

/-- An actual archived flat step in the affine column. The displayed
generators cut out the fibre and the original forms as ideals. The two
saturations use the *same* I and J as atStep, for every packet pivot. -/
theorem affineStep [NumberField K] (hi : InputData σ α q)
    {L A : List (RingP K)} (sl : splitList α q L)
    (P T : List (List (RingP K))) (sch : Schedule (dimQ q-1) L (P ++ A::T))
    (a : ℕ) (ha : a < (grow q (startRows q L) (P.map (packet q))).length) :
    let W := grow q (startRows q L) (P.map (packet q))
    let G := packet q A
    let c := affineRows q a G
    let ψ := (rename (liftIndex q (a,0)) : RingP K →ₐ[K] RingP K).toRingHom
    Ideal.span {p | ∃ i < G.length, c i = p} =
      (Ideal.span {p | p ∈ (fibreX K q :: A)}).map ψ ∧
    ∃ I, ImageIdeal α q W (a,0) I ∧ Reads α q W G (a,0) c ∧
      ∀ k < G.length, ∃ J, ImageIdeal α q (tensorRows q W G) (joined G.length (a,0) k) J ∧
        Saturated (chartMap q W G k) (c k) (num q W G k c) I J ∧
        ∀ u e b, Common I G.length c b u e → chartMap q W G k u ∉ J →
          Saturated (chartMap q W G k) (b k) (num q W G k b) I J := by
  intro W G c ψ
  obtain ⟨_,ex,sq,_,_,_⟩ := (prefixLaw hi L sl).2 (P ++ A::T) sch
  have m : A ∈ P ++ A::T := by simp
  have hd : 0 < dimQ q := lt_of_lt_of_le (by decide : 0 < 3) (actual hi).1
  have eq : G.map inc = raw q A := ex A m
  have sub := (List.mem_sublists.mp (sch.1 A m).2.1).subset
  have rd : Reads α q W G (a,0) c := affineRead ha (by rw [eq];exact shortRaw sl sub hd)
  constructor
  · unfold fibreX
    rw [← affineIdeal q hd A,Ideal.map_span,← eq]
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨i,h,rfl⟩
      refine ⟨inc G[i],List.mem_map_of_mem (List.getElem_mem h),?_⟩
      simp only [c,affineRows,atRow,List.getElem?_eq_getElem h,Option.getD_some];rfl
    rintro ⟨p,mem,rfl⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,il,rfl⟩ := List.mem_iff_getElem.mp hz
    refine ⟨i,il,?_⟩
    simp only [c,affineRows,atRow,List.getElem?_eq_getElem il,Option.getD_some];rfl
  obtain ⟨_,I,_,old,steps⟩ := atStep (G := G) sq (P.map (packet q)) (T.map (packet q))
    (by rw [List.map_append,List.map_cons]) (a,0) ha (Nat.succ_pos _)
  refine ⟨I,old,rd,?_⟩
  intro k hk
  obtain ⟨J,new,_⟩ := steps k hk
  have sat := transform α q W G (a,0) ha (Nat.succ_pos _) c rd k hk I J old new
  exact ⟨J,new,sat,fun _ _ _ h live =>
    cancelOn hi (v := (a,0)) ha (Nat.succ_pos _) hk rd old new sat h live⟩
end Packet

section Assembly

/-- The correction blocks, if any, are selected before even the first
terminal pivot. For L empty a single constant-product pencil is used. -/
def ReadyFrames (α : K) (q : R31Query57.Request) (W : Rows K q)
    (L : List (RingP K)) : Prop :=
  ∃ C : List (Rows K q), (∀ Z ∈ C, PowerRow q Z) ∧
    EndFrames α q (grow q W (strips q L ++ C)) L.prod

theorem uniformRows [NumberField K] (hi : InputData σ α q)
    {L : List (RingP K)} (sl : splitList α q L) (ok : ReadyFrames α q H L) :
    ∃ C : List (Rows K q), (∀ Z ∈ C, PowerRow q Z) ∧
      (∀ Z ∈ plan q L C, PowerRow q Z) ∧ OnImages α q (grow q H (plan q L C)) := by
  obtain ⟨C,pr,fr⟩ := ok
  refine ⟨C,pr,planPower pr,?_⟩
  rw [plan,grow,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact fromFrames hi sl fr

/-- Follow the given order vector from the left, with a real tensor
extension for each unit of order. No artificial successor after zero. -/
theorem stages {B : List (Rows K q)} (good : ∀ Z ∈ B, PowerRow q Z)
    (charts : OnImages α q (grow q H B)) (orders : List ℕ) (len : orders.sum = B.length) :
    Starts α q H (.monomial orders) := by
  induction B generalizing H orders with
  | nil =>
    have corr : Correction α q H :=
      ⟨Unit,Unit,fun _ => 0,fun _ => ∅,fun _ => H,(),rfl,
        by simp,by simp,fun _ _ => charts⟩
    have terminal : Starts α q H .done :=
      ⟨Unit,fun _ => .done,fun _ => H,(),rfl,rfl,by simp,fun _ _ => corr⟩
    exact prepend (.inl rfl) (.finished orders len) terminal
  | cons Z B ih =>
    have dec (L : List ℕ) (h : L.sum = B.length+1) :
        ∃ P n T, L = P ++ (n+1)::T ∧ P.sum = 0 := by
      induction L with
      | nil => simp at h
      | cons a L step =>
        cases a with
        | zero =>
          obtain ⟨P,n,T,eq,r⟩ := step (by simpa using h)
          exact ⟨0::P,n,T,by rw [eq];rfl,by simp [r]⟩
        | succ a => exact ⟨[],a,L,rfl,rfl⟩
    obtain ⟨P,n,T,rfl,_⟩ := dec orders len
    have smaller : (P ++ n::T).sum = B.length := by
      simp only [List.sum_append,List.sum_cons,List.length_cons] at len ⊢
      omega
    exact prepend (.inr ⟨Z,good Z List.mem_cons_self,rfl⟩) (.strip P T n)
      (ih (fun z h => good z (List.mem_cons_of_mem _ h)) charts _ smaller)

theorem ordered [NumberField K] (hi : InputData σ α q)
    {L : List (RingP K)} (sl : splitList α q L) (ne : L ≠ [])
    (fr : EndFrames α q (grow q H (strips q L)) L.prod)
    (orders : List ℕ) (lengths : orders.sum = L.length) :
    Starts α q H (.monomial orders) := by
  apply stages (B := plan q L []) (planPower (by simp)) _ orders
  · have h := List.length_pos_iff.mpr ne
    simp only [plan,strips,List.length_append,List.length_map,List.length_range,
      List.length_cons,List.length_nil,Nat.add_zero]
    omega
  rw [plan,List.append_nil,grow,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact fromFrames hi sl fr

theorem scheduledTail [NumberField K] (hi : InputData σ α q)
    {L : List (RingP K)} (sl : splitList α q L)
    {S : List (List (RingP K))} (sch : Schedule (dimQ q-1) L S)
    (ready : ReadyFrames α q (grow q (startRows q L) (S.map (packet q))) L) :
    let W := grow q (startRows q L) (S.map (packet q))
    SequenceLaw α q W (plan q L []) ∧ Tail α q W ∧
      ProjectRows α q ∧ Simultaneous α q ∧ LocalProblem α q := by
  intro W
  obtain ⟨_,_,_,power,_,finish⟩ := (prefixLaw hi L sl).2 S sch
  obtain ⟨C,_,good,done⟩ := uniformRows hi sl ready
  have t : Tail α q W := (tailIff power).mpr ⟨plan q L C,good,done⟩
  obtain ⟨_,pr,_,sim,loc⟩ := finish t
  exact ⟨stripSequence hi sl power,t,pr,sim,loc⟩

/-- Outstanding geometric input, at exactly the requested events. -/
def Supply : Prop :=
  ∀ (g : Solver) a, Away a → (¬ ∃ j, j ∈ execute g (serve service) discriminant a) →
    ∀ req : Required g a, Bad req → 4 ≤ dimQ (ask a) → Split req →
      let r := observed req
      letI := r.fld
      ∃ L S, splitList r.α (ask a) L ∧ Schedule (dimQ (ask a)-1) L S ∧
        ReadyFrames r.α (ask a) (grow (ask a) (startRows (ask a) L)
          (S.map (packet (ask a)))) L

theorem remaining (supply : Supply) : R31Arrangement68.Remaining := by
  intro g a aw st req bad large sp r
  let := r.fld
  let := r.nf
  obtain ⟨L,S,sl,sch,ready⟩ := supply g a aw st req bad large sp
  exact ⟨L,S,sl,sch,(scheduledTail r.input sl sch ready).2.1⟩

theorem splitFallback (supply : Supply) : R31Centres67.SplitFallback :=
  (ofTail (remaining supply)).2
end Assembly

end R31Tail69
end
