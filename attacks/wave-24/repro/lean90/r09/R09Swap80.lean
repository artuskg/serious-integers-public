import R09Swap80Freeze

/-! The finite identities below concern only a single three-label permutation or
a pair of such permutations. G, all its subgroups, and the ordinary space are arbitrary. -/
namespace R09Swap80
set_option maxHeartbeats 4000000

theorem coordinates : ∀ u : Fin 3 → F, u 0 + u 1 + u 2 = 0 ↔ ∃! v, u = coord v := by
  intro u
  constructor
  · intro h
    refine ⟨(u 0,u 1), ?_, ?_⟩
    · funext i
      fin_cases i
      · rfl
      · rfl
      · exact (by decide +kernel : ∀ a b c : F, a+b+c = 0 → c = a+b) _ _ _ h
    · intro v e
      rw [e]
      rfl
  · rintro ⟨v,rfl,_⟩
    exact (by decide +kernel : ∀ a, coord a 0 + coord a 1 + coord a 2 = 0) v

theorem coeff : ∀ (b c : F) (s t : W),
    (∀ v, affine b s v = affine c t v) → b = c ∧ s = t := by decide +kernel

theorem affine_iff (u : W → F) : plane u ↔ ∃! z : F × W, u = affine z.1 z.2 := by
  constructor
  · intro h
    let t := (u (0,0) + u (0,1), u (0,0) + u (1,0))
    have he : u = affine (u (0,0)) t := by
      have E : ∀ a b c d : F, a+b+c+d = 0 →
          affine a (a+b,a+c) (0,0) = a ∧ affine a (a+b,a+c) (0,1) = b ∧
          affine a (a+b,a+c) (1,0) = c ∧ affine a (a+b,a+c) (1,1) = d := by decide +kernel
      obtain ⟨e₀,e₁,e₂,e₃⟩ := E _ _ _ _ h
      funext v
      rcases (by decide +kernel : ∀ y : W, y = (0,0) ∨ y = (0,1) ∨ y = (1,0) ∨ y = (1,1)) v with
        rfl | rfl | rfl | rfl
      · exact e₀.symm
      · exact e₁.symm
      · exact e₂.symm
      · exact e₃.symm
    refine ⟨(u (0,0),t), he, ?_⟩
    rintro ⟨c,s⟩ h'
    exact Prod.ext_iff.mpr (coeff c _ s _ (congrFun (h'.symm.trans he)))
  · rintro ⟨⟨b,s⟩,rfl,_⟩
    exact (by unfold plane; decide +kernel : ∀ c y, plane (affine c y)) b s

theorem geometry : Geometry :=
  ⟨coordinates, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, affine_iff⟩

theorem edgesForm {G : Type} (b : G → F) (s : G → W) : Edges (form b s) s := by
  intro g
  exact (by decide +kernel : ∀ c t v i, affine c t v + affine c t (v + edge i) = coord t i)
    (b g) (s g)

section
variable {G : Type} [Group G] {ρ : G →* P} {w x : G → W} {b : G → F}

theorem actLaw (hw : One ρ w) : ActionLaw ρ w := by
  have m : ∀ g h v, move ρ w (g*h) v = move ρ w g (move ρ w h v) := by
    intro g h v
    unfold move
    rw [hw, map_mul]
    exact (by decide +kernel : ∀ (p q : P) (a d y : W),
      a + act p d + act (p*q) y = a + act p (d + act q y)) _ _ _ _ _
  have i : ∀ g v, move ρ w g (back ρ w g v) = v ∧ back ρ w g (move ρ w g v) = v := by
    intro g v
    exact (by decide +kernel : ∀ p a y, a + act p (act p⁻¹ (y+a)) = y ∧
      act p⁻¹ (a + act p y + a) = y) (ρ g) (w g) v
  refine ⟨?_,m,i,?_⟩
  · intro v
    have e := hw 1 1
    rw [one_mul,map_one] at e
    unfold move
    rw [map_one]
    exact (by decide +kernel : ∀ a : W, a = a + act 1 a → ∀ y, a + act 1 y = y) _ e _
  · intro T g h v
    have j : Function.Injective (move ρ w (g*h)) := Function.LeftInverse.injective
      (f := move ρ w (g*h)) (g := back ρ w (g*h)) (fun y => (i _ y).2)
    have e : back ρ w (g*h) v = back ρ w h (back ρ w g v) := by
      apply j
      rw [(i _ _).1, m, (i _ _).1, (i _ _).1]
    unfold delta
    rw [e]
    exact (by decide +kernel : ∀ a d c : F, a + c = a + d + (d+c)) _ _ _

theorem changes (ρ : G →* P) (w : G → W) : ChangeLaw ρ w := by
  constructor
  · intro t g
    refine ⟨delta ρ w (lin t) g 0, funext fun v => ?_⟩
    exact (by decide +kernel : ∀ t p a y, lin t y + lin t (act p⁻¹ (y+a)) =
      affine (lin t 0 + lin t (act p⁻¹ (0+a))) (act p t + t) y) t (ρ g) (w g) v
  · intro g
    refine ⟨delta ρ w ind g 0, funext fun v => ?_⟩
    exact (by decide +kernel : ∀ p a y, ind y + ind (act p⁻¹ (y+a)) =
      affine (ind 0 + ind (act p⁻¹ (0+a))) a y) (ρ g) (w g) v

theorem coc_iff : Coc ρ w (form b x) ↔ BitLaw ρ w x b ∧ One ρ x := by
  have step : ∀ (p : P) a t v, dot t (act p⁻¹ (v+a)) =
      dot a (act p t) + dot (act p t) v := by decide +kernel
  have add : ∀ (c d e : F) (s t v : W), affine c s v + (d + (e + dot t v)) =
      affine (c+d+e) (s+t) v := by decide +kernel
  have e : ∀ g h v, form b x g v + form b x h (back ρ w g v) =
      affine (b g + b h + dot (w g) (act (ρ g) (x h))) (x g + act (ρ g) (x h)) v := by
    intro g h v
    change affine _ _ _ + (b h + dot (x h) (act (ρ g)⁻¹ (v+w g))) = _
    rw [step,add]
  constructor
  · intro h
    have k := fun g l => coeff (b (g*l)) _ (x (g*l)) _
      (fun v => (h g l v).trans (e g l v))
    exact ⟨fun g l => (k g l).1, fun g l => (k g l).2⟩
  · rintro ⟨hb,hx⟩ g h v
    rw [e]
    unfold form
    rw [hb,hx]

theorem align {s : G → W} (hw : One ρ w) (hf : Coc ρ w (form b s))
    (he : ModEdge ρ w s x) : ∃ T b', Aligned ρ w x (form b s) T b' := by
  obtain ⟨t,e,hs⟩ := he
  let T : W → F := fun v => lin t v + e * ind v
  let c := fun g => b g + delta ρ w T g 0
  have h : form c x = form b s + delta ρ w T := by
    funext g v
    have d : ∀ y, delta ρ w T g y = delta ρ w (lin t) g y + e * delta ρ w ind g y := by
      intro y
      simp only [T,delta]
      ring
    obtain ⟨l,hl⟩ := (changes ρ w).1 t g
    obtain ⟨k,hk⟩ := (changes ρ w).2 g
    change affine (b g + delta ρ w T g 0) (x g) v = affine (b g) (s g) v + delta ρ w T g v
    rw [d,d,hl,hk,hs]
    exact (by decide +kernel : ∀ (b l k e : F) (x u w v : W),
      affine (b + (affine l u 0 + e * affine k w 0)) x v =
      affine b (x + u + e • w) v + (affine l u v + e * affine k w v)) _ _ _ _ _ _ _ _
  refine ⟨T,c,h,?_,edgesForm _ _⟩
  rw [h]
  intro g k v
  simp only [Pi.add_apply,hf g k v,(actLaw hw).2.2.2 T g k v]
  abel

theorem raw {f : Co G} (hw : One ρ w) (hc : Coc ρ w f) (he : ∀ g, plane (f g)) :
    RawLaw ρ w f := by
  choose z hz using fun g => ((affine_iff _).mp (he g)).exists
  let b := fun g => (z g).1
  let s := fun g => (z g).2
  have eq : f = form b s := funext hz
  rw [eq] at hc
  refine ⟨b,s,eq,(coc_iff.mp hc).2,eq.symm ▸ edgesForm b s,?_⟩
  intro x _ h
  rw [eq]
  exact align hw hc h

theorem asDiff {g : G} {A : W} (ha : move ρ w g A = A) :
    w g = A + act (ρ g) A := by
  exact (by decide +kernel : ∀ a b c : W, a + b = c → a = c + b) _ _ _ ha

theorem backFix {g : G} {A : W} (ha : move ρ w g A = A) : back ρ w g A = A := by
  unfold back
  rw [asDiff ha]
  exact (by decide +kernel : ∀ p a, act p⁻¹ (a + (a + act p a)) = a) _ _

theorem zeroFix {g : G} {A : W} (ha : move ρ w g A = A) (T : W → F) :
    delta ρ w T g A = 0 := by
  rw [delta,backFix ha]
  exact (by decide +kernel : ∀ a : F, a+a = 0) _

theorem sameValue {g : G} {A B : W} (ha : move ρ w g A = A) (hb : move ρ x g B = B)
    (b : G → F) : form (swapBit w x b) w g B = form b x g A := by
  unfold form swapBit
  rw [asDiff ha,asDiff hb]
  exact (by decide +kernel : ∀ p a d c,
    affine (c + dot (a + act p a) (d + act p d)) (a + act p a) d =
    affine c (d + act p d) a) _ _ _ _

theorem localLaw (ρ : G →* P) (w x : G → W) (b : G → F) : LocalLaw ρ w x b := by
  intro H A B ha hb
  refine ⟨fun g h => ⟨asDiff (ha g h),asDiff (hb g h),sameValue (ha g h) (hb g h) b⟩,?_⟩
  rintro ⟨T,hT⟩ g hg v
  have e := (sameValue (ha g hg) (hb g hg) b).trans ((hT g hg A).trans (zeroFix (ha g hg) T))
  obtain ⟨d,hd⟩ := (changes ρ x).1 A g
  rw [← add_comm A, ← asDiff (ha g hg)] at hd
  have j := zeroFix (hb g hg) (lin A)
  rw [hd] at j
  rw [hd]
  exact (by decide +kernel : ∀ c d t y, affine c t y = 0 → affine d t y = 0 →
    ∀ v, affine c t v = affine d t v) _ _ _ _ e j v

theorem swap (hw : One ρ w) (hx : One ρ x) (hf : Coc ρ w (form b x)) : SwapLaw ρ w x b := by
  have hb := (coc_iff.mp hf).1
  have hs : BitLaw ρ x w (swapBit w x b) := by
    intro g h
    unfold swapBit
    rw [hb,hw,hx]
    have correction : ∀ p a d t y, dot a (act p y) + dot (a + act p t) (d + act p y) =
        dot a d + dot t y + dot d (act p t) := by decide +kernel
    rw [add_assoc (b g + b h),correction]
    abel
  refine ⟨hb,hs,coc_iff.mpr ⟨hs,hw⟩,edgesForm _ _,?_,localLaw _ _ _ _⟩
  funext g
  exact (by decide +kernel : ∀ c a d, c + dot a d + dot d a = c) (b g) (w g) (x g)

theorem calculus : Calculus := by
  intro G _ _ ρ w hw
  exact ⟨actLaw hw,changes ρ w,fun _ => raw hw,fun _ _ => swap hw⟩
end

section
variable {V : Type} [AddCommGroup V] [Module F V]

/-- Split off a hyperbolic plane by its two coordinate functionals. The radical
of the restriction maps onto the original radical, with no new kernel. -/
theorem evenRankAux (n : ℕ) :
    ∀ (U : Type) [AddCommGroup U] [Module F U] [FiniteDimensional F U],
    Module.finrank F U = n → ∀ S : U →ₗ[F] U →ₗ[F] F,
    (∀ a b, S a b = S b a) → (∀ a, S a a = 0) →
    Even (Module.finrank F (LinearMap.range S)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ hn S sym alt
    by_cases h : ∀ a b, S a b = 0
    · have : S = 0 := LinearMap.ext fun a => LinearMap.ext fun b => h a b
      subst S
      rw [LinearMap.range_zero]
      simp
    push Not at h
    obtain ⟨a,b,h⟩ := h
    have ab : S a b = 1 := (by decide +kernel : ∀ z : F, z ≠ 0 → z = 1) _ h
    have ba := (sym b a).trans ab
    let L := (S a).prod (S b)
    let K := LinearMap.ker L
    let R := S.compl₁₂ K.subtype K.subtype
    let sectionMap := fun y : W => y.1 • b + y.2 • a
    have sec : ∀ y, L (sectionMap y) = y := by
      rintro ⟨c,d⟩
      simp [sectionMap,L,alt,ab,ba]
    have dim : 2 + Module.finrank F K = n := by
      have surj : Function.Surjective L := fun y => ⟨_,sec y⟩
      have hdim := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr surj,hn] at hdim
      simpa [K,Module.finrank_prod] using hdim
    have kerEq : (LinearMap.ker R).map K.subtype = LinearMap.ker S := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        have h0 : R z = 0 := hz
        have hk : (S a z.val, S b z.val) = (0,0) := z.property
        have za : S z.val a = 0 := (sym _ _).trans (congrArg Prod.fst hk)
        have zb : S z.val b = 0 := (sym _ _).trans (congrArg Prod.snd hk)
        apply LinearMap.mem_ker.mpr
        apply LinearMap.ext
        intro v
        have mem : v - sectionMap (L v) ∈ K := by
          rw [show K = L.ker from rfl, LinearMap.mem_ker, map_sub, sec, sub_self]
        have e : S z.val (v - sectionMap (L v)) = 0 :=
          DFunLike.congr_fun h0 (⟨_,mem⟩ : K)
        simpa [sectionMap,za,zb] using e
      · intro hy
        have e : S y = 0 := hy
        have mem : y ∈ K := by
          change (S a y, S b y) = (0,0)
          rw [sym a y, sym b y,e]
          rfl
        refine ⟨⟨y,mem⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
        apply LinearMap.ext
        intro z
        exact DFunLike.congr_fun e z.val
    have kd := (Submodule.equivMapOfInjective K.subtype K.subtype_injective
      (LinearMap.ker R)).finrank_eq
    rw [kerEq] at kd
    have ev := ih (Module.finrank F K) (by omega) K rfl R
      (fun u v => sym u.val v.val) (fun u => alt u.val)
    have hr := R.finrank_range_add_finrank_ker
    have hs := S.finrank_range_add_finrank_ker
    rw [Nat.even_iff] at ev ⊢
    omega

theorem countKernel [Fintype V] (S : V →ₗ[F] V →ₗ[F] F) (f : V → V → F)
    (h : ∀ m, m ∈ LinearMap.ker S ↔ ∀ n, f m n = 0) :
    Nat.card {m : V // m ≠ 0 ∧ ∀ n, f m n = 0} = 2 ^ Module.finrank F (LinearMap.ker S) - 1 := by
  classical
  let K := LinearMap.ker S
  let e : {m : V // m ≠ 0 ∧ ∀ n, f m n = 0} ≃ {z : K // z ≠ 0} :=
    { toFun := fun m => ⟨⟨m.val,(h _).mpr m.property.2⟩,fun eq =>
        m.property.1 (congrArg Subtype.val eq)⟩
      invFun := fun z => ⟨z.val.val,fun eq => z.property (Subtype.ext eq),(h _).mp z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun z : K => z = 0)]
  have hk : Fintype.card K = 2 ^ Module.finrank F K := by
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
  rw [hk]
  simp [K]
end

section
variable {V D G : Type} [AddCommGroup V] [Module F V] [AddCommGroup D] [Module F D]
    [Group G] {M : Marks V D} {ρ : G →* P}

theorem descend (L : Bridge M ρ) (m n : V) (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) :
    PairResult L m n := by
  obtain ⟨hc,hp,hi⟩ := L.raw m n hm hn hmn
  obtain ⟨_,s,_,hs,he,hg⟩ := raw (L.one m) hc hp
  obtain ⟨T,b,hd⟩ := hg (L.tr n) (L.one n) (L.restrictKer m n hm hn hmn s hs he)
  have hswap := swap (L.one m) (L.one n) hd.2.1
  let f' := form (swapBit (L.tr m) (L.tr n) b) (L.tr m)
  have finite : ∀ H ∈ L.inertia, On ρ (L.tr n) H f' := by
    intro H hH
    obtain ⟨A,hA⟩ := L.finiteFix H hH m
    obtain ⟨B,hB⟩ := L.finiteFix H hH n
    refine ⟨lin A, (hswap.2.2.2.2.2 H A B hA hB).2 ?_⟩
    obtain ⟨U,hU⟩ := hi H hH
    refine ⟨U+T,?_⟩
    intro g h v
    rw [hd.1,Pi.add_apply,Pi.add_apply,hU g h]
    simp only [delta,Pi.add_apply]
    abel
  obtain ⟨U,hU⟩ := L.inject n m hn hm (Ne.symm hmn) f' hswap.2.2.1 finite hswap.2.2.2.1
  refine ⟨T,b,hd,hswap,finite,⟨U,hU⟩,?_⟩
  intro A B ha hb
  have e := sameValue ha hb b
  change f' L.c B = _ at e
  rw [hU,hd.1] at e
  simpa only [Pi.add_apply,zeroFix ha,zeroFix hb,add_zero] using e.symm

theorem identity (M : Marks V D) (n : V) : sign M 0 n = 0 ∧ sign M n 0 = 0 := by
  simp [sign]

theorem diagonal (M : Marks V D) (m : V) : sign M m m = 0 := by
  by_cases h : m = 0
  · simp [h,sign]
  rw [sign,ite_eq_right h,(M.kernel m h m).mpr (.inr rfl),map_zero]

theorem symmetry (L : Bridge M ρ) (m n : V) : sign M m n = sign M n m := by
  by_cases hm : m = 0
  · subst m
    exact (identity M n).1.trans (identity M n).2.symm
  by_cases hn : n = 0
  · subst n
    exact (identity M m).2.trans (identity M m).1.symm
  by_cases hmn : m = n
  · rw [hmn]
  obtain ⟨A,hA⟩ := L.realFix m
  obtain ⟨B,hB⟩ := L.realFix n
  obtain ⟨_,_,_,_,_,_,e⟩ := descend L m n hm hn hmn
  rw [sign, sign, ite_eq_right hm, ite_eq_right hn,
    ← L.realEval m n hm hn hmn A hA, ← L.realEval n m hn hm (Ne.symm hmn) B hB]
  exact e A B hA hB

theorem signForm [Fintype V] (L : Bridge M ρ) : Result M := by
  have add : ∀ m n t, sign M m (n+t) = sign M m n + sign M m t := by
    intro m n t
    by_cases h : m = 0 <;> simp [sign,h]
  have smul : ∀ (c : F) m n, sign M m (c • n) = c • sign M m n := by
    intro c m n
    by_cases h : m = 0 <;> simp [sign,h]
  let S := LinearMap.mk₂ F (sign M)
    (fun a b c => by rw [symmetry L (a+b),add,symmetry L c a,symmetry L c b])
    (fun r a b => by rw [symmetry L (r • a),smul,symmetry L b a]) add smul
  have ker : ∀ m, m ∈ LinearMap.ker S ↔ ∀ n, sign M m n = 0 :=
    fun _ => LinearMap.mem_ker.trans LinearMap.ext_iff
  have count := countKernel S (sign M) ker
  have ev := evenRankAux _ V rfl S (symmetry L) (diagonal M)
  refine ⟨identity M,S,fun _ _ => rfl,symmetry L,diagonal M,ker,count,ev,?_⟩
  intro odd
  rw [count]
  have eq := S.finrank_range_add_finrank_ker
  rw [Nat.even_iff] at ev
  rw [Nat.odd_iff] at odd
  have k := Nat.one_lt_two_pow (n := Module.finrank F S.ker) (by omega)
  omega

theorem consumer : Consumer := by
  intro V D G _ _ _ _ _ _ _ M ρ L
  exact ⟨descend L,signForm L⟩

theorem construction : Target := ⟨geometry,calculus,consumer⟩
end

end R09Swap80
