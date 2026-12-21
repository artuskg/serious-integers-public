import R09Descent84Freeze

/-! Stabilizer descent and rigidity for destination cocycles. -/
namespace R09Descent84
open R09Swap80
set_option maxHeartbeats 4000000

section
variable {G : Type} [Group G] {ρ : G →* P} {w s x : G → W}

theorem inverseAt : ∀ (p : P) i, p 0 = i → p⁻¹ i = 0 := by decide +kernel

def stab (ρ : G →* P) : Subgroup G where
  carrier := {g | ρ g 0 = 0}
  one_mem' := by change ρ 1 0 = 0; rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb
    change ρ a 0 = 0 at ha
    change ρ b 0 = 0 at hb
    change ρ (a*b) 0 = 0
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' := by
    intro g hg
    change ρ g⁻¹ 0 = 0
    rw [map_inv]
    exact inverseAt _ _ hg

theorem addCoord : ∀ a b i, coord (a+b) i = coord a i + coord b i := by decide +kernel

theorem stepCoord (hw : One ρ w) (g h : G) (i : Fin 3) :
    coord (w (g*h)) i = coord (w g) i + coord (w h) ((ρ g)⁻¹ i) := by
  rw [hw, addCoord, geometry.2.2.2.2.1]

def bit (ρ : G →* P) (w : G → W) (g : stab ρ) : F := coord (w g) 0

theorem bitAdd (hw : One ρ w) : AddBit (bit ρ w) := by
  intro a b
  change coord (w (a.val*b.val)) 0 = _
  rw [stepCoord hw, inverseAt (ρ a.val) 0 a.property]
  rfl

theorem factorBits {a b : G → F} (ha : AddBit a) (hb : AddBit b)
    (hk : ∀ g, a g = 0 → b g = 0) : ∃ e : F, ∀ g, b g = e * a g := by
  by_cases hz : ∀ g, a g = 0
  · exact ⟨0, fun g => (hk g (hz g)).trans (zero_mul _).symm⟩
  obtain ⟨u,hu⟩ := not_forall.mp hz
  have hu' := (by decide +kernel : ∀ c : F, c ≠ 0 → c = 1) _ hu
  refine ⟨b u, fun g => ?_⟩
  rcases (by decide +kernel : ∀ c : F, c = 0 ∨ c = 1) (a g) with hg|hg
  · rw [hg, hk g hg, mul_zero]
  · have e := hk (u*g) (by rw [ha,hu',hg]; decide +kernel)
    rw [hb] at e
    rw [hg,mul_one]
    exact (by decide +kernel : ∀ p q : F, p+q = 0 → q = p) _ _ e

theorem factor (hw : One ρ w) (hs : One ρ s) (hx : One ρ x)
    (ht : Test ρ w s x) : Factor ρ w s x := by
  let b : stab ρ → F := fun g => bit ρ s g + bit ρ x g
  have hb : AddBit b := by
    intro g h
    dsimp [b]
    rw [bitAdd hs, bitAdd hx]
    abel
  have hk : ∀ g, bit ρ w g = 0 → b g = 0 := by
    intro g hg
    change coord (s g) 0 + coord (x g) 0 = 0
    rw [ht g g.property hg]
    exact (by decide +kernel : ∀ c : F, c+c = 0) _
  obtain ⟨e,he⟩ := factorBits (bitAdd hw) hb hk
  exact ⟨e, fun g hg => he ⟨g,hg⟩⟩

def residual (s x w : G → W) (e : F) (g : G) := s g + x g + e • w g

theorem residualOne (hw : One ρ w) (hs : One ρ s) (hx : One ρ x) (e : F) :
    One ρ (residual s x w e) := by
  have add : ∀ p a b, act p (a+b) = act p a + act p b := by decide +kernel
  have smul : ∀ p (c : F) a, act p (c • a) = c • act p a := by decide +kernel
  intro g h
  unfold residual
  rw [hs, hx, hw, smul_add, add, add, smul]
  abel

/-- Compare the two arrows from 0 to i by right multiplication by one stabilizer element. -/
theorem transport {d : G → W} (hd : One ρ d)
    (hz : ∀ g, ρ g 0 = 0 → coord (d g) 0 = 0)
    (a : Fin 3 → G) (ha : ∀ i, ρ (a i) 0 = i) (g : G) (i : Fin 3) :
    coord (d g) i = coord (d (a i)) i +
      coord (d (a ((ρ g)⁻¹ i))) ((ρ g)⁻¹ i) := by
  let j := (ρ g)⁻¹ i
  let h := (a i)⁻¹ * (g * a j)
  have h0 : ρ h 0 = 0 := by
    unfold h
    rw [map_mul, map_inv, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha]
    have hij : ρ g j = i := (by decide +kernel : ∀ (p : P) k, p (p⁻¹ k) = k) _ _
    rw [hij, inverseAt _ _ (ha i)]
  have eq : g * a j = a i * h := by simp [h]
  have z := congrArg (fun k => coord (d k) i) eq
  change coord (d (g*a j)) i = coord (d (a i*h)) i at z
  rw [stepCoord hd, stepCoord hd, inverseAt _ _ (ha i), hz h h0, add_zero] at z
  exact (by decide +kernel : ∀ p q r : F, p+q = r → p = r+q) _ _ _ z

theorem coboundary {d : G → W} (ht : Trans ρ) (hd : One ρ d)
    (hz : ∀ g, ρ g 0 = 0 → coord (d g) 0 = 0) :
    ∃ t, ∀ g, d g = act (ρ g) t + t := by
  choose a ha using ht
  let u := fun i => coord (d (a i)) i
  let c := u 0 + u 1 + u 2
  let v := fun i => u i + c
  have even : v 0 + v 1 + v 2 = 0 := by
    exact (by decide +kernel : ∀ x y z : F,
      x+(x+y+z) + (y+(x+y+z)) + (z+(x+y+z)) = 0) (u 0) (u 1) (u 2)
  obtain ⟨t,he,_⟩ := (coordinates v).mp even
  refine ⟨t, fun g => ?_⟩
  have e : ∀ i, coord (d g) i = coord (act (ρ g) t + t) i := by
    intro i
    rw [transport hd hz a ha, addCoord, geometry.2.2.2.2.1, ← he]
    exact (by decide +kernel : ∀ x y z : F, x+y = y+z+(x+z)) (u i) (u ((ρ g)⁻¹ i)) c
  exact Prod.ext (e 0) (e 1)

theorem fromTest (ht : Trans ρ) (hw : One ρ w) (hs : One ρ s) (hx : One ρ x)
    (test : Test ρ w s x) : ModEdge ρ w s x := by
  obtain ⟨e,he⟩ := factor hw hs hx test
  have hz : ∀ g, ρ g 0 = 0 → coord (residual s x w e g) 0 = 0 := by
    intro g hg
    exact (by decide +kernel : ∀ (a b c : W) (k : F),
      coord a 0 + coord b 0 = k * coord c 0 → coord (a+b+k • c) 0 = 0)
      _ _ _ _ (he g hg)
  obtain ⟨t,ht'⟩ := coboundary ht (residualOne hw hs hx e) hz
  exact ⟨t,e,fun g => (by decide +kernel : ∀ a b c d : W, a+b+c = d → a = b+d+c)
    (s g) (x g) (e • w g) _ (ht' g)⟩

theorem toTest (h : ModEdge ρ w s x) : Test ρ w s x := by
  obtain ⟨t,e,he⟩ := h
  intro g hg hw
  rw [he, addCoord, addCoord, addCoord, geometry.2.2.2.2.1, inverseAt _ _ hg]
  exact (by decide +kernel : ∀ (a b : F) (k : F) (y : W),
    coord y 0 = 0 → a + (b+b) + coord (k • y) 0 = a) _ _ _ _ hw

theorem equivalence (ht : Trans ρ) (hw : One ρ w) (hs : One ρ s) (hx : One ρ x) :
    ModEdge ρ w s x ↔ Test ρ w s x := ⟨toTest, fromTest ht hw hs hx⟩

theorem normalSuffices (I : Set (Subgroup G))
    (hn : Subgroup.normalClosure (ram I) = ⊤) : Detects I := by
  intro χ hχ hz g
  have h1 : χ 1 = 0 := by
    have e := hχ 1 1
    rw [one_mul] at e
    exact (by decide +kernel : ∀ a : F, a = a+a → a = 0) _ e
  let φ : G →* Multiplicative F :=
    { toFun := fun k => Multiplicative.ofAdd (χ k)
      map_one' := congrArg Multiplicative.ofAdd h1
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (hχ a b) }
  have sub : ram I ⊆ (φ.ker : Set G) :=
    fun k hk => MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd (hz k hk))
  have all : Subgroup.normalClosure (ram I) ≤ φ.ker := Subgroup.normalClosure_le_normal sub
  rw [hn] at all
  have hg : g ∈ φ.ker := all (Subgroup.mem_top _)
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hg)

variable {f k : Co G}

omit [Group G] in
theorem edgeConstant (ef : Edges f x) (ek : Edges k x) (g : G) (v : W) :
    f g v + k g v = f g 0 + k g 0 := by
  rcases (by decide +kernel : ∀ y : W, y = 0 ∨ ∃ i, y = 0 + edge i) v with rfl | ⟨i,rfl⟩
  · rfl
  · exact (by decide +kernel : ∀ a b c d : F, a+b = c+d → b+d = a+c)
      _ _ _ _ ((ef g 0 i).trans (ek g 0 i).symm)

theorem difference (hf : Coc ρ w f) (hk : Coc ρ w k)
    (ef : Edges f x) (ek : Edges k x) : Difference f k := by
  let χ := fun g => f g 0 + k g 0
  have h : AddBit χ := by
    intro g u
    dsimp [χ]
    rw [hf,hk, ← edgeConstant ef ek u (back ρ w g 0)]
    abel
  refine ⟨χ, ⟨h,edgeConstant ef ek⟩, ?_⟩
  intro ψ hψ
  exact funext fun g => (hψ.2 g 0).symm

theorem rigid (hf : Coc ρ w f) (hk : Coc ρ w k)
    (ef : Edges f x) (ek : Edges k x) (I : Set (Subgroup G)) (hi : Detects I)
    (fixed : ∀ H ∈ I, ∃ A, Fixed ρ w H A) (lof : ∀ H ∈ I, On ρ w H f)
    (lok : ∀ H ∈ I, On ρ w H k) : f = k := by
  obtain ⟨χ,⟨hχ,hval⟩,_⟩ := difference hf hk ef ek
  have ramZero : ∀ g ∈ ram I, χ g = 0 := by
    rintro g ⟨H,hH,hg⟩
    obtain ⟨A,hA⟩ := fixed H hH
    obtain ⟨T,hT⟩ := lof H hH
    obtain ⟨U,hU⟩ := lok H hH
    rw [← hval g A, hT g hg, hU g hg, zeroFix (hA g hg) T, zeroFix (hA g hg) U, add_zero]
  have z := hi χ hχ ramZero
  funext g v
  exact (by decide +kernel : ∀ a b : F, a+b = 0 → a = b) _ _ ((hval g v).trans (z g))

theorem onDelta {H : Subgroup G} (T : W → F) (h : On ρ w H f) :
    On ρ w H (f + delta ρ w T) := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U+T, fun g hg v => ?_⟩
  simp only [Pi.add_apply, hU g hg, delta]
  abel

theorem laws (ρ : G →* P) : Laws ρ :=
  ⟨fun ht _ _ _ hw hs hx => ⟨factor hw hs hx, equivalence ht hw hs hx⟩,
    normalSuffices, fun _ _ _ _ hf hk ef ek =>
      ⟨difference hf hk ef ek, rigid hf hk ef ek⟩, fun _ _ _ T => onDelta T⟩
end

section
variable {V D G : Type} [AddCommGroup V] [Module F V] [AddCommGroup D] [Module F D]
  [Group G] {M : Marks V D} {ρ : G →* P}

theorem restrictKer (N : Input M ρ) (m n : V) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m ≠ n) (s : G → W) (hs : One ρ s) (he : Edges (N.rep m n) s) :
    ModEdge ρ (N.tr m) s (N.tr n) :=
  fromTest N.trans (N.one m) hs (N.one n) (N.test m n hm hn hmn s hs he)

theorem alignRaw (N : Input M ρ) (m n : V) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m ≠ n) : ∃ T b, Aligned ρ (N.tr m) (N.tr n) (N.rep m n) T b ∧
      ∀ H ∈ N.inertia, On ρ (N.tr m) H (form b (N.tr n)) := by
  obtain ⟨hc,hp,ho⟩ := N.raw m n hm hn hmn
  have law : RawLaw ρ (N.tr m) (N.rep m n) := raw (N.one m) hc hp
  obtain ⟨_,s,_,hs,he,changeRoots⟩ := law
  obtain ⟨T,b,hal⟩ := changeRoots (N.tr n) (N.one n) (restrictKer N m n hm hn hmn s hs he)
  refine ⟨T,b,hal, fun H hH => ?_⟩
  rw [hal.1]
  exact onDelta T (ho H hH)

theorem inject (N : Input M ρ) (m n : V) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m ≠ n) (f : Co G) (hf : Coc ρ (N.tr m) f)
    (ho : ∀ H ∈ N.inertia, On ρ (N.tr m) H f) (he : Edges f (N.tr n)) :
    ∃ T, f = N.rep m n + delta ρ (N.tr m) T := by
  obtain ⟨T,b,hal,loc⟩ := alignRaw N m n hm hn hmn
  have eq : f = form b (N.tr n) :=
    rigid hf hal.2.1 he hal.2.2 N.inertia N.detects (fun H hH => N.finiteFix H hH m) ho loc
  exact ⟨T, eq.trans hal.1⟩

theorem fields (N : Input M ρ) : Fields N := ⟨restrictKer N, inject N⟩

def upgrade (N : Input M ρ) : Bridge M ρ := pack N (fields N)

theorem unchanged (N : Input M ρ) : Same N (upgrade N) := projections N (fields N)

def fromBridge (L : Bridge M ρ) (ht : Trans ρ) (hi : Detects L.inertia) : Input M ρ :=
  ⟨L.tr,L.rep,L.inertia,L.c,L.invol,L.one,L.finiteFix,L.realFix,L.raw,L.realEval,ht,hi,
    fun m n hm hn hmn s hs he => toTest (L.restrictKer m n hm hn hmn s hs he)⟩

theorem oldRoundTrip (L : Bridge M ρ) (ht : Trans ρ) (hi : Detects L.inertia) :
    upgrade (fromBridge L ht hi) = L := rfl

theorem newRoundTrip (N : Input M ρ) :
    fromBridge (upgrade N) N.trans N.detects = N := rfl

theorem recovery (M : Marks V D) (ρ : G →* P) : Recovery M ρ := by
  refine ⟨fields, fun L ht hi => ?_⟩
  let N := fromBridge L ht hi
  exact ⟨N, fields N, unchanged N, oldRoundTrip L ht hi⟩
end

theorem construction : Target := by
  refine ⟨fun _ _ _ ρ => laws ρ, ?_⟩
  intro V D G _ _ _ _ _ _ M ρ
  exact recovery M ρ

end R09Descent84
