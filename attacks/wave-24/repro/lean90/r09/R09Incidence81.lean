import R09Incidence81Freeze

noncomputable section
namespace R09Incidence81
open R09 Finset

/- The coordinates are kept in their original order, over the integers. -/
theorem unpackPack (v : R09Cover72.Vec) : unpack (pack v) = v := rfl

theorem packUnpack (z : Z) : pack (unpack z) = z := by
  funext i
  fin_cases i <;> rfl

def coord : R09Cover72.Vec ≃ Z := ⟨pack,unpack,unpackPack,packUnpack⟩

def integralCoord : R09Cover72.Vec ≃ₗ[ℤ] Z where
  toEquiv := coord
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' t x := by funext i; fin_cases i <;> rfl

theorem noIndex :
    LinearMap.ker integralCoord.toLinearMap = ⊥ ∧
    LinearMap.range integralCoord.toLinearMap = ⊤ :=
  ⟨LinearMap.ker_eq_bot.mpr integralCoord.injective,
    LinearMap.range_eq_top.mpr integralCoord.surjective⟩

theorem coordZero : coord 0 = 0 := integralCoord.map_zero

theorem coordDot (a v : R09Cover72.Vec) :
    dot (coord a) (coord v) = R09Cover72.dot a v := by
  rw [dot,Fin.sum_univ_three]
  rfl

theorem coordPrimitive (a : R09Cover72.Vec) :
    primitive (coord a) ↔ a ≠ 0 ∧ R09Cover72.primitive a := by
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨fun e => hne (e ▸ coordZero),?_⟩
    intro k hx hy hz
    have hu := h k (by
      intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz)
    rcases Int.isUnit_iff.mp hu with e | e <;> norm_num [e]
  · rintro ⟨hne,h⟩
    refine ⟨fun e => hne (coord.injective (e.trans coordZero.symm)),?_⟩
    intro k hk
    have hk0 : k ≠ 0 := by
      intro ek
      subst k
      rcases (R09Cover72.coords_ne a).mp hne with hx | hy | hz
      · exact hx (zero_dvd_iff.mp (hk 0))
      · exact hy (zero_dvd_iff.mp (hk 1))
      · exact hz (zero_dvd_iff.mp (hk 2))
    have hl := abs_le.mp (h k (hk 0) (hk 1) (hk 2))
    exact Int.isUnit_iff.mpr (by omega)

theorem widthsNonneg (A : E) (ho : orderedBox A) : ∀ i, 0 ≤ A i := by
  obtain ⟨h,k,l⟩ := ho
  intro i
  fin_cases i
  · exact (le_trans (by norm_num : (0:ℝ) ≤ 9) l).trans (k.trans h)
  · exact (le_trans (by norm_num : (0:ℝ) ≤ 9) l).trans k
  · exact le_trans (by norm_num : (0:ℝ) ≤ 9) l

theorem weightNonneg (A : E) (ho : orderedBox A) : 0 ≤ weight A :=
  let p := widthsNonneg A ho
  mul_nonneg (mul_nonneg (p 0) (p 1)) (p 2)

theorem sideExact (r : ℝ) (hr : 0 ≤ r) : R09Cover72.side r = side r := by
  ext z
  rw [R09Cover72.side_iff,memSide r hr]

def sourceBox (A : E) := R09Cover72.box (A 0) (A 1) (A 2)

theorem memCoord (A : E) (h : ∀ i, 0 ≤ A i) (v : R09Cover72.Vec) :
    coord v ∈ box A ↔ v ∈ sourceBox A := by
  rw [sourceBox,R09Cover72.box,mem_product,mem_product,sideExact _ (h 0),
    sideExact _ (h 1),sideExact _ (h 2),R09.box,Fintype.mem_piFinset]
  constructor
  · exact fun t => ⟨t 0,t 1,t 2⟩
  · rintro ⟨x,y,z⟩ i
    fin_cases i
    · exact x
    · exact y
    · exact z

theorem memInverse (A : E) (h : ∀ i, 0 ≤ A i) (z : Z) :
    coord.symm z ∈ sourceBox A ↔ z ∈ box A := by
  rw [← memCoord A h,Equiv.apply_symm_apply]

theorem mapBox (A : E) (h : ∀ i, 0 ≤ A i) :
    (sourceBox A).map coord.toEmbedding = box A := by
  ext z
  obtain ⟨v,rfl⟩ := coord.surjective z
  rw [memCoord A h,mem_map]
  exact ⟨fun ⟨w,hw,e⟩ => (coord.injective e : w = v) ▸ hw,fun hv => ⟨v,hv,rfl⟩⟩

theorem sectionImage (A : E) (h : ∀ i, 0 ≤ A i) (a : R09Cover72.Vec) :
    (R09Cover72.plane (sourceBox A) a).map coord.toEmbedding =
      (box A).filter (fun z => dot (coord a) (id z) = 0) := by
  rw [← mapBox A h,filter_map]
  simp only [Function.comp_apply,id_eq,Equiv.toEmbedding_apply,coordDot,R09Cover72.plane]

theorem sectionExact (A : E) (h : ∀ i, 0 ≤ A i) (a : R09Cover72.Vec) :
    sectionSize (box A) id (coord a) = (R09Cover72.plane (sourceBox A) a).card := by
  rw [sectionSize,← sectionImage A h,card_map]

theorem totals (A : E) (h : ∀ i, 0 ≤ A i) (F : Finset R09Cover72.Vec) :
    let N := F.map coord.toEmbedding
    N.card = F.card ∧
    (∑ a ∈ N, (sectionSize (box A) id a : ℝ)) =
      (R09Cover72.incidences (sourceBox A) F : ℝ) ∧
    (∑ a ∈ N, Real.sqrt (sectionSize (box A) id a)) = R09Cover72.cost (sourceBox A) F := by
  dsimp only
  refine ⟨card_map _,?_,?_⟩ <;>
    simp only [sum_map,Equiv.toEmbedding_apply,sectionExact A h,R09Cover72.incidences,
      R09Cover72.cost,Nat.cast_sum]

theorem transport (A : E) (D : ℕ) (ho : orderedBox A) (F : Finset R09Cover72.Vec)
    (hf : R09Cover72.Improved (A 0) (A 1) (A 2) D F)
    (hs : R09Cover72.cost (sourceBox A) F ≤
      242 * (D:ℝ)^(3/2:ℝ) * weight A^(3/4:ℝ)) :
    Family A D (F.map coord.toEmbedding) := by
  have h := widthsNonneg A ho
  obtain ⟨⟨legal,covers,hc,hi,thin⟩,hc',hi'⟩ := hf
  obtain ⟨card,inc,root⟩ := totals A h F
  refine ⟨⟨?_,?_,by rw [card]; exact hc,by rw [inc]; exact hi⟩,?_,
    by rw [card]; exact hc',by rw [inc]; exact hi',by rw [root]; exact hs,?_⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    exact (coordPrimitive u).mpr ⟨(legal u hu).1,(legal u hu).2.1⟩
  · intro z hz
    have hv := (memInverse A h z).mpr hz
    obtain ⟨u,hu,e⟩ := covers _ ((R09Cover72.box_iff _ _ _ _).mp hv)
    refine ⟨coord u,mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
    rw [← coordDot,Equiv.apply_symm_apply] at e
    exact e
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    exact (legal u hu).2.2
  · intro he
    rw [card,inc]
    exact thin he

theorem simultaneousCover : Strong := by
  intro A D ho hd
  obtain ⟨F,hF,hs⟩ := R09Cover72.strongest (A 0) (A 1) (A 2) D
    ⟨ho.2.2,ho.2.1,ho.1⟩ hd
  exact ⟨_,transport A D ho F hF hs⟩

theorem incidence : R09.Incidence := by
  intro A D ho hd
  obtain ⟨N,h⟩ := simultaneousCover A D ho hd
  exact ⟨N,h.1⟩

end R09Incidence81
