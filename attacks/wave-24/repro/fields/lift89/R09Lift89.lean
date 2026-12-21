import R09Lift89Freeze

noncomputable section
namespace R09
universe u v
variable {G : Type u} [AddCommGroup G]

theorem twice_eval (x : G) : twice G x = x + x := rfl
theorem binary (a : K) : a + a = 0 := (show ∀ t : K, t + t = 0 by decide) a
theorem parity (a : K) : a = 0 ∨ a = 1 := (show ∀ t : K, t = 0 ∨ t = 1 by decide) a
theorem reduce {b : X G} (p : Lift b) (x : G) : red (p.val x) = b x :=
  DFunLike.congr_fun p.property x

theorem necessary {b : X G} (p : Lift b) : vanishes b := by
  intro t
  rw [← reduce p]
  apply (show ∀ a : W, a + a = 0 → red a = 0 by decide)
  rw [← map_add, show t.val + t.val = 0 from t.property, map_zero]

theorem cyclic_ext {n : ℕ} [NeZero n] {b c : X (ZMod n)} (h : b 1 = c 1) : b = c := by
  apply AddMonoidHom.ext
  intro x
  rw [← ZMod.natCast_zmod_val x, ← Nat.smul_one_eq_cast, map_nsmul, map_nsmul, h]

theorem cyclic {n : ℕ} [NeZero n] (b : X (ZMod n)) (h : vanishes b) :
    Nonempty (Lift b) := by
  rcases parity (b 1) with h0|h1
  · exact ⟨⟨0, cyclic_ext ((map_zero red).trans h0.symm)⟩⟩
  have div : ∀ m : ℕ, b (m • (1 : ZMod n)) = 0 → 2 ∣ m := by
    intro m hm
    rw [map_nsmul, h1, Nat.smul_one_eq_cast] at hm
    exact (CharP.cast_eq_zero_iff K 2 m).mp hm
  have hn : n • (1 : ZMod n) = 0 := by rw [Nat.smul_one_eq_cast, ZMod.natCast_self]
  obtain ⟨d,hd⟩ := div n (by rw [hn, map_zero])
  have ht : d • (1 : ZMod n) ∈ T (ZMod n) := by
    change d • (1 : ZMod n) + d • (1 : ZMod n) = 0
    rw [← add_smul, ← two_mul, ← hd, hn]
  have he := div d (h ⟨_,ht⟩)
  have h4 : 4 ∣ n := by
    rw [hd]
    exact Nat.mul_dvd_mul_left 2 he
  refine ⟨⟨(ZMod.castHom h4 W).toAddMonoidHom, cyclic_ext ?_⟩⟩
  change red (ZMod.castHom h4 W 1) = b 1
  rw [map_one,h1]
  decide

theorem criterion [Finite G] (b : X G) : Nonempty (Lift b) ↔ vanishes b := by
  classical
  refine ⟨fun ⟨p⟩ => necessary p, ?_⟩
  intro h
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let D := fun i => ZMod (n i)
  let c := b.comp e.symm.toAddMonoidHom
  have pieces : ∀ i, Nonempty (Lift (c.comp (DirectSum.of D i))) := by
    intro i
    have : NeZero (n i) := ⟨(lt_of_le_of_lt (by decide : 0 ≤ 1) (hn i)).ne'⟩
    apply cyclic
    intro x
    apply h ⟨e.symm (DirectSum.of D i x.val), ?_⟩
    change e.symm _ + e.symm _ = 0
    rw [← map_add, ← map_add, show x.val + x.val = 0 from x.property, map_zero, map_zero]
  let f := fun i => (Classical.choice (pieces i)).val
  have eq : red.comp (DirectSum.toAddMonoid f) = c := by
    apply DirectSum.addHom_ext
    intro i x
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
    exact reduce (Classical.choice (pieces i)) x
  refine ⟨⟨(DirectSum.toAddMonoid f).comp e.toAddMonoidHom, ?_⟩⟩
  rw [← AddMonoidHom.comp_assoc, eq]
  apply AddMonoidHom.ext
  intro g
  exact congrArg b (e.symm_apply_apply g)

theorem stable {b : X G} (p : Lift b) (x : X G) : red.comp (p.val + dbl.comp x) = b := by
  apply AddMonoidHom.ext
  intro g
  change red (p.val g + dbl (x g)) = b g
  rw [map_add, reduce p, (show ∀ t : K, red (dbl t) = 0 by decide), add_zero]

def shift {b : X G} (p : Lift b) (x : X G) : Lift b := ⟨_,stable p x⟩
theorem dbl_inj : Function.Injective dbl := by
  intro a b
  exact (show ∀ a b : K, dbl a = dbl b → a = b by decide) _ _

theorem regular {b : X G} (p q : Lift b) : ∃! x : X G, p.val + dbl.comp x = q.val := by
  let d := q.val - p.val
  have pre : ∀ g, ∃ t, dbl t = d g := by
    intro g
    apply (show ∀ a : W, red a = 0 → ∃ t, dbl t = a by decide)
    change red (q.val g - p.val g) = 0
    rw [map_sub,reduce q,reduce p,sub_self]
  choose x hx using pre
  let f : X G := {
    toFun := x
    map_zero' := dbl_inj (by rw [hx, map_zero, map_zero])
    map_add' := fun a c => dbl_inj (by rw [hx, map_add dbl,hx,hx,map_add]) }
  have eq : dbl.comp f = d := AddMonoidHom.ext hx
  refine ⟨f, by change p.val + dbl.comp f = q.val; rw [eq]; dsimp [d]; abel, ?_⟩
  intro y hy
  have e : dbl.comp y = dbl.comp f := by
    rw [eq,show d = q.val - p.val from rfl, ← hy, add_sub_cancel_left]
  exact AddMonoidHom.ext fun g => dbl_inj (DFunLike.congr_fun e g)

theorem has_one {b : X G} (hb : b ≠ 0) : ∃ g, b g = 1 := by
  by_contra! h
  exact hb (AddMonoidHom.ext fun g => (parity (b g)).resolve_right (h g))

theorem onto {b : X G} (hb : b ≠ 0) (p : Lift b) : Function.Surjective p.val := by
  obtain ⟨g,hg⟩ := has_one hb
  intro a
  have h : ∀ z : W, red z = 1 → ∀ y : W, y = 0 ∨ y = z ∨ y = z + z ∨ y = -z := by decide
  rcases h _ ((reduce p g).trans hg) a with rfl|rfl|rfl|rfl
  · exact ⟨0,map_zero _⟩
  · exact ⟨g,rfl⟩
  · exact ⟨g+g,map_add _ _ _⟩
  · exact ⟨-g,map_neg _ _⟩

theorem zeroNotOnto (p : Lift (0 : X G)) : ¬ Function.Surjective p.val := by
  intro h
  obtain ⟨g,hg⟩ := h 1
  have e := reduce p g
  rw [hg] at e
  exact (show red 1 ≠ 0 by decide) e

theorem binary_factor (x b : X G) (h : ∀ g, b g = 0 → x g = 0) : x = 0 ∨ x = b := by
  by_cases hx : x = 0
  · exact Or.inl hx
  obtain ⟨g,hg⟩ := has_one hx
  have hbg : b g = 1 := (parity _).resolve_left fun e =>
    (show (1 : K) ≠ 0 by decide) (hg.symm.trans (h _ e))
  right
  apply AddMonoidHom.ext
  intro t
  rcases parity (b t) with ht|ht
  · exact (h t ht).trans ht.symm
  have e := h (t-g) (by rw [map_sub,ht,hbg,sub_self])
  rw [map_sub,sub_eq_zero] at e
  exact e.trans (hg.trans ht.symm)

theorem sameKernel {b : X G} (p q : Lift b) :
    p.val.ker = q.val.ker ↔ ∃ x : X G, (x = 0 ∨ x = b) ∧ q.val - p.val = dbl.comp x := by
  constructor
  · intro he
    obtain ⟨x,hx,_⟩ := regular p q
    have d : q.val - p.val = dbl.comp x := by rw [← hx,add_sub_cancel_left]
    refine ⟨x, binary_factor x b ?_, d⟩
    intro g hg
    have iff0 : p.val g = 0 ↔ q.val g = 0 := by
      rw [← AddMonoidHom.mem_ker,← AddMonoidHom.mem_ker,he]
    have pair : ∀ a c : W, red a = 0 → red c = 0 → (a = 0 ↔ c = 0) → c - a = 0 := by decide
    apply dbl_inj
    rw [map_zero]
    exact (DFunLike.congr_fun d g).symm.trans
      (pair _ _ ((reduce p g).trans hg) ((reduce q g).trans hg) iff0)
  · rintro ⟨x,hx,d⟩
    apply AddSubgroup.ext
    intro g
    change p.val g = 0 ↔ q.val g = 0
    have e : q.val g - p.val g = dbl (x g) := DFunLike.congr_fun d g
    rcases hx with rfl|rfl
    · change q.val g - p.val g = dbl 0 at e
      rw [map_zero,sub_eq_zero] at e
      rw [e]
    · rw [← reduce p g] at e
      exact (show ∀ a c : W, c - a = dbl (red a) → (a = 0 ↔ c = 0) by decide) _ _ e

def color (z : W) : K := if z = 1 then 0 else 1

theorem paired {b : X G} (g : G) (hg : b g = 1) :
    Nonempty (Lift b ≃ K × ↥(kernels b)) := by
  let code : Lift b → K × ↥(kernels b) := fun p => (color (p.val g), ⟨_,p,rfl⟩)
  refine ⟨Equiv.ofBijective code ⟨?_,?_⟩⟩
  · intro p q e
    have he : p.val.ker = q.val.ker := congrArg (fun z => z.2.val) e
    have hc : color (p.val g) = color (q.val g) := congrArg Prod.fst e
    obtain ⟨x,hx,d⟩ := (sameKernel p q).mp he
    rcases hx with rfl|rfl
    · rw [AddMonoidHom.comp_zero,sub_eq_zero] at d
      exact Subtype.ext d.symm
    · have diff : q.val g - p.val g = dbl (x g) := DFunLike.congr_fun d g
      rw [hg] at diff
      exact False.elim ((show ∀ a c : W, red a = 1 → c - a = dbl 1 → color a ≠ color c
        by decide) _ _ ((reduce p g).trans hg) diff hc)
  · rintro ⟨t,⟨_,p,rfl⟩⟩
    by_cases he : color (p.val g) = t
    · exact ⟨p,Prod.ext he rfl⟩
    let q := shift p b
    have d : q.val - p.val = dbl.comp b := add_sub_cancel_left _ _
    have ker := (sameKernel p q).mpr ⟨b,Or.inr rfl,d⟩
    refine ⟨q,Prod.ext ?_ (Subtype.ext ker.symm)⟩
    change color (p.val g + dbl (b g)) = t
    rw [hg]
    exact (show ∀ a : W, ∀ k : K, red a = 1 → color a ≠ k → color (a + dbl 1) = k
      by decide) _ _ ((reduce p g).trans hg) he

theorem pairCount {b : X G} (hb : b ≠ 0) (h : Nonempty (Lift b)) :
    2 * Nat.card (kernels b) = Nat.card (X G) := by
  obtain ⟨p⟩ := h
  obtain ⟨g,hg⟩ := has_one hb
  obtain ⟨e⟩ := paired g hg
  have eq : Function.Bijective (shift p) := by
    constructor
    · intro x y hxy
      have d : p.val + dbl.comp x = p.val + dbl.comp y := congrArg Subtype.val hxy
      exact AddMonoidHom.ext fun t => dbl_inj (DFunLike.congr_fun (add_left_cancel d) t)
    · intro q
      obtain ⟨x,hx,_⟩ := regular p q
      exact ⟨x,Subtype.ext hx⟩
  have count := Nat.card_congr ((Equiv.ofBijective _ eq).trans e)
  rw [Nat.card_prod,show Nat.card K = 2 from Nat.card_zmod 2] at count
  exact count.symm

theorem obstructed {b : X G} (h : ¬ vanishes b) : Nat.card (kernels b) = 0 := by
  have he : kernels b = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨p,rfl⟩
    exact h (necessary p)
  rw [he]
  simp

theorem characterCount (H : Type u) [AddCommGroup H] [Finite H] :
    Nat.card (X H) = Nat.card (T H) := by
  let D := doubles H
  let f := QuotientAddGroup.mk' D
  have kills : ∀ b : X H, f.ker ≤ b.ker := by
    intro b
    rw [show f.ker = D from QuotientAddGroup.ker_mk' D]
    rintro _ ⟨x,rfl⟩
    change b (x + x) = 0
    rw [map_add, binary]
  let e : X H ≃ X (H ⧸ D) :=
    (Equiv.subtypeUnivEquiv kills).symm.trans
      (f.liftOfSurjective (QuotientAddGroup.mk'_surjective D))
  let : Module K (H ⧸ D) := QuotientAddGroup.zmodModule (fun x => by
    rw [two_smul]
    exact ⟨x,rfl⟩)
  have : Module.Finite K (H ⧸ D) := Module.Finite.of_finite
  let l : X (H ⧸ D) ≃ Module.Dual K (H ⧸ D) :=
    (AddMonoidHom.toZModLinearMapEquiv 2).toEquiv
  calc
    _ = Nat.card (H ⧸ D) := Nat.card_congr
      ((e.trans l).trans (Module.finBasis K (H ⧸ D)).toDualEquiv.symm.toEquiv)
    _ = D.index := (AddSubgroup.index_eq_card D).symm
    _ = Nat.card (T H) := AddSubgroup.index_range (f := twice H)

def intersection (H : Type u) [AddCommGroup H] :
    ↥(T (doubles H)) ≃ ↥(doubles H ⊓ T H) where
  toFun x := ⟨x.val.val, x.val.property, congrArg Subtype.val
    (show x.val + x.val = 0 from x.property)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩, Subtype.ext (show x.val + x.val = 0 from x.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem total (H : Type u) [AddCommGroup H] [Finite H] :
    Nat.card (liftable H) = Nat.card ↥(doubles H ⊓ T H) := by
  let f := (twice H).rangeRestrict
  have iffKer : ∀ b : X H, Nonempty (Lift b) ↔ f.ker ≤ b.ker := by
    intro b
    rw [criterion, show f.ker = T H from (twice H).ker_rangeRestrict]
    exact ⟨fun h x hx => h ⟨x,hx⟩, fun h t => h t.property⟩
  let e : liftable H ≃ X (doubles H) :=
    (Equiv.subtypeEquivRight iffKer).trans (f.liftOfSurjective (twice H).rangeRestrict_surjective)
  exact (Nat.card_congr e).trans ((characterCount (doubles H)).trans
    (Nat.card_congr (intersection H)))

theorem groupLaw (H : Type u) [AddCommGroup H] [Finite H] : GroupLaw H where
  criterion := criterion
  stable _ := stable
  actionZero _ p := by rw [AddMonoidHom.comp_zero,add_zero]
  actionAdd _ p x y := by rw [AddMonoidHom.comp_add,add_assoc]
  regular _ := regular
  onto _ := onto
  zeroNotOnto := zeroNotOnto
  sameKernel _ := sameKernel
  pairCount _ := pairCount
  obstructed _ := obstructed
  total := total H

variable {S : Type v} [AddCommGroup S] [Module K S]
variable (π : S →ₗ[K] T G) (i : X G →ₗ[K] S)

theorem forward (b : X G) (h : Nonempty (Lift b)) (s : S) : L π b s = 0 := by
  obtain ⟨p⟩ := h
  exact necessary p (π s)

theorem reverse [Finite G] (hs : Function.Surjective π) (b : X G)
    (h : ∀ s, L π b s = 0) : Nonempty (Lift b) := by
  apply (criterion b).mpr
  intro t
  obtain ⟨s,rfl⟩ := hs t
  exact h s

theorem translation (b : X G) : b ∈ rad π i ↔
    ∀ c, Q π i (b+c) = Q π i b + Q π i c := by
  have aux : ∀ a x y : K, a + x + y = 0 ↔ a = x + y := by decide
  exact forall_congr' fun c => aux _ _ _

theorem spaceLaw [Finite G] : SpaceLaw π i where
  forward := forward π
  reverse := reverse π
  full hs b := ⟨fun h => LinearMap.ext (forward π b h),
    fun h => reverse π hs b fun s => DFunLike.congr_fun h s⟩
  radicalZero := by
    apply (translation π i 0).mpr
    intro c
    rw [zero_add, show Q π i 0 = 0 from rfl,zero_add]
  radicalAdd b hb c hc := by
    have fb := (translation π i b).mp hb
    have fc := (translation π i c).mp hc
    apply (translation π i (b+c)).mpr
    intro d
    rw [add_assoc,fb,fc,fb,add_assoc]
  character b hb c _ := (translation π i b).mp hb c
  detects b h p := (show (1 : K) ≠ 0 by decide) (h.symm.trans (forward π b p (i b)))

theorem result : Goal.{u,v} :=
  ⟨fun H _ _ => groupLaw H, fun _ _ _ _ _ _ _ π i => spaceLaw π i⟩

end R09
