import row19_core.GridCount
import row19_core.Trim

/-! The two-prime grid, with no modular hashing or floating point comparisons. -/
open Finset
open scoped Pointwise
namespace Row19.Grid
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem code_iff {x y u v : ℕ} (hx : 0 < x) (hu : 0 < u) :
    code x y = code u v ↔ x*v = u*y := by
  let a := x / x.gcd y
  let b := y / x.gcd y
  let c := u / u.gcd v
  let d := v / u.gcd v
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ hx
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx)
  have hcd : c.Coprime d := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hu)
  have H : a*d = c*b ↔ x*v = u*y := by
    have hp := Nat.mul_pos (Nat.gcd_pos_of_pos_left y hx) (Nat.gcd_pos_of_pos_left v hu)
    rw [← Nat.mul_right_cancel_iff hp]
    rw [show a*d*(x.gcd y * u.gcd v) = (a*x.gcd y)*(d*u.gcd v) by ring,
        show c*b*(x.gcd y * u.gcd v) = (c*u.gcd v)*(b*x.gcd y) by ring]
    unfold a b c d
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  rw [← H, code, code, Nat.pair_eq_pair]
  change a = c ∧ b = d ↔ _
  constructor
  · rintro ⟨e,f⟩; rw [e,f]
  · intro h
    have e : a = c := Nat.dvd_antisymm
      (hab.dvd_of_dvd_mul_right (h ▸ dvd_mul_right a d))
      (hcd.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right c b))
    exact ⟨e, Nat.eq_of_mul_eq_mul_left ha (by rw [h,e])⟩

theorem mapped_tail (l : List (ℕ × ℕ)) (hn : l.Nodup) (f : ℕ × ℕ → ℕ) :
    tail l.toFinset f 2 = excess (l.map f) := by
  unfold tail excess
  refine sum_congr ?_ ?_
  · ext; simp
  intro y _
  have hc : load l.toFinset f y = (l.map f).count y := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
    unfold load
    congr 1
    ext
    simp
  rw [hc]

def A := points.toFinset
def B := Icc 1 128

theorem centers_ok : centers.Nodup ∧ centers.length = 32 ∧
    (∀ c ∈ centers, 133 ∣ c ∧ 133 ≤ c) := by decide +kernel

theorem gaps {c d : ℕ} (hc : c ∈ centers) (hd : d ∈ centers) (h : c < d) :
    c + 128 + 4 < d := by
  obtain ⟨k,he⟩ := (centers_ok.2.2 c hc).1
  obtain ⟨l,hf⟩ := (centers_ok.2.2 d hd).1
  omega

theorem sum_size_general (cs : List ℕ) (hcs : cs.Nodup) (hsize : cs.length = 32)
    (sep : ∀ {c d}, c ∈ cs → d ∈ cs → c < d → c + 128 + 4 < d) :
    #((cs.flatMap fun x => (List.range 4).map (x + ·)).toFinset + Icc 1 128) = 4192 := by
  let S := cs.toFinset ×ˢ Icc 1 131
  have eq : (cs.flatMap fun x => (List.range 4).map (x + ·)).toFinset + Icc 1 128 = S.image (fun p => p.1 + p.2) := by
    ext x
    rw [mem_add, mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range] at ha
      simp only [mem_Icc] at hb
      obtain ⟨c,hc,i,hi,rfl⟩ := ha
      exact ⟨(c,i+b), by simp [S,hc]; omega, by simp [add_assoc]⟩
    · rintro ⟨⟨c,i⟩, hp, rfl⟩
      simp only [S, mem_product, List.mem_toFinset, mem_Icc] at hp
      refine ⟨c + (i-128), ?_, min i 128, ?_, ?_⟩
      · simp only [List.mem_toFinset,List.mem_flatMap,List.mem_map,List.mem_range]
        exact ⟨c,hp.1, i-128,by omega,rfl⟩
      · simp only [mem_Icc]; omega
      · dsimp; omega
  have hi : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) ↑S := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    simp only [S, mem_coe, mem_product, List.mem_toFinset, mem_Icc] at ha hb
    dsimp at he
    rcases lt_trichotomy a b with h|h|h
    · have := sep ha.1 hb.1 h; omega
    · exact Prod.ext h (by dsimp; omega)
    · have := sep hb.1 ha.1 h; omega
  rw [eq, card_image_of_injOn hi]
  simp [S, List.toFinset_card_of_nodup hcs, hsize, Nat.card_Icc]

theorem sum_size : #(A+B) = 4192 :=
  sum_size_general centers centers_ok.1 centers_ok.2.1 gaps

theorem grid_tail : tail (A ×ˢ A) (fun p => code p.1 p.2) 2 = 2362 := by
  have he : A ×ˢ A = (points ×ˢ points).toFinset := by ext ⟨x,y⟩; simp [A, List.mem_product]
  rw [he, mapped_tail _ (points_ok.1.product points_ok.1)]
  exact exact_excess

/-- Equality of keys on the actual pairs is exactly equality in the rational ratio set. -/
theorem ratio_key {p q : ℕ × ℕ} (hp : p ∈ A ×ˢ A) (hq : q ∈ A ×ˢ A) :
    code p.1 p.2 = code q.1 q.2 ↔ (p.1 : ℚ)/p.2 = (q.1 : ℚ)/q.2 := by
  have pos (x : ℕ) (h : x ∈ A) : 0 < x := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact points_ok.2.2 (List.mem_toFinset.mp h)
  have hp₁ : p.1 ∈ A := (mem_product.mp hp).1
  have hp₂ : p.2 ∈ A := (mem_product.mp hp).2
  have hq₁ : q.1 ∈ A := (mem_product.mp hq).1
  have hq₂ : q.2 ∈ A := (mem_product.mp hq).2
  rw [code_iff (pos _ hp₁) (pos _ hq₁),
    div_eq_div_iff (by exact_mod_cast (pos _ hp₂).ne') (by exact_mod_cast (pos _ hq₂).ne')]
  norm_cast

theorem grid_refutation : #A = 2^7 ∧ #B = 128 ∧ 0 ∉ A ∧ #(A+B) < #A * #B / 2 ∧
    2048 = #A * #A / 8 ∧ #A * #A / 8 < tail (A ×ˢ A) (fun p => code p.1 p.2) 2 := by
  have hA : #A = 128 := (List.toFinset_card_of_nodup points_ok.1).trans points_ok.2.1
  have hB : #B = 128 := by simp [B, Nat.card_Icc]
  have hz : 0 ∉ A := fun h => points_ok.2.2 (List.mem_toFinset.mp h)
  rw [hA,hB,sum_size,grid_tail]
  exact ⟨rfl,rfl,hz,by decide,rfl,by decide⟩
end Row19.Grid
