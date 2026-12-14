import row19_core.Grid
import row19_core.Reciprocal

/-! Reindexing fibres and interpreting both finite certificates as product counts. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Row19

theorem tail_equiv {α β γ δ : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    {f : α → γ} {g : β → δ} (e : α → β) (he : Set.InjOn e ↑S) (ht : S.image e = T)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g (e x) = g (e y)) (k : ℕ) :
    tail S f k = tail T g k := by
  subst T
  have rep (a : γ) (ha : a ∈ S.image f) : ∃ x ∈ S, f x = a := mem_image.mp ha
  choose r hr hfr using rep
  unfold tail
  apply sum_bij (fun a ha => g (e (r a ha)))
  · intro a ha
    exact mem_image_of_mem _ (mem_image_of_mem e (hr a ha))
  · intro a ha b hb eq
    exact (hfr a ha).symm.trans (((h _ (hr _ ha) _ (hr _ hb)).mpr eq).trans (hfr _ hb))
  · intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have ha := mem_image_of_mem f hx
    exact ⟨_,ha,(h _ (hr _ ha) x hx).mp (hfr _ ha)⟩
  · intro a ha
    have eq : (S.filter (fun x => f x = a)).image e =
        (S.image e).filter (fun u => g u = g (e (r a ha))) := by
      ext u
      constructor
      · intro hu
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        obtain ⟨hs,hfx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem e hs,
          (h _ hs _ (hr _ ha)).mp (hfx.trans (hfr _ ha).symm)⟩
      · intro hu
        obtain ⟨hu,heq⟩ := mem_filter.mp hu
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
        exact mem_image_of_mem e (mem_filter.mpr ⟨hx,
          ((h _ hx _ (hr _ ha)).mpr heq).trans (hfr _ ha)⟩)
    have hcard := card_image_of_injOn (s := S.filter (fun x => f x = a))
      (he.mono (show ↑(S.filter (fun x => f x = a)) ⊆ (↑S : Set α) from fun _ hx =>
        (mem_filter.mp hx).1))
    rw [eq] at hcard
    exact congrArg (· - k) hcard.symm

namespace Grid
set_option maxRecDepth 8000 in
theorem rational_excess :
    tail (A ×ˢ A) (fun p => (p.1 : ℚ)/p.2) 2 = 2362 := by
  apply Eq.trans _ grid_tail
  refine tail_equiv id (Set.injOn_id _) image_id ?_ _
  exact fun _ hp _ hq => (ratio_key hp hq).symm
end Grid

namespace Recip
variable {F : Type} [Field F] [CharZero F]

def interval (α : F) (m : ℕ) := (Icc (1 : ℤ) m).image (fun i : ℤ => α+i)

theorem interval_card (α : F) (m : ℕ) : #(interval α m) = m := by
  unfold interval
  rw [card_image_of_injective _ (by
    intro a b h
    exact Int.cast_injective (add_left_cancel h))]
  simp [Int.card_Icc]

omit [CharZero F] in
theorem interval_pairs (α : F) (m : ℕ) :
    (box m).image (fun p => (α + p.1, (α + p.2)⁻¹)) =
      interval α m ×ˢ (interval α m)⁻¹ := by
  ext ⟨a,b⟩
  simp [box,interval,inv_eq_iff_eq_inv]
  grind

theorem interval_tail (α : F) (m k : ℕ) :
    tail (box m) (ratio α) k =
    tail (interval α m ×ˢ (interval α m)⁻¹) (fun q => q.1*q.2) k := by
  refine tail_equiv _ ?_ (interval_pairs α m) ?_ _
  · intro p _ q _ h
    simpa [Prod.ext_iff] using h
  · intro p _ q _
    simp [ratio,div_eq_mul_inv]

theorem interval_bounds {α : F} {m : ℕ} (hm : 0 < m) (hz : Valid α m) :
    8 * tail (interval α m ×ˢ (interval α m)⁻¹) (fun q => q.1*q.2) 17 < m^2 ∧
      m^2 < 10 * #(interval α m * (interval α m)⁻¹) := by
  have he : (box m).image (ratio α) = interval α m * (interval α m)⁻¹ := by
    have eq : interval α m * (interval α m)⁻¹ =
        (interval α m ×ˢ (interval α m)⁻¹).image (fun q => q.1*q.2) := by
      ext x
      simp [mem_mul]
      grind
    rw [eq, ← interval_pairs,image_image]
    unfold ratio
    simp [Function.comp_def,div_eq_mul_inv]
  rw [← interval_tail, ← he]
  exact reciprocal_bounds hm hz
end Recip
end Row19
