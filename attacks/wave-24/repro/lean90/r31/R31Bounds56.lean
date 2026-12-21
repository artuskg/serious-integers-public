import R31Plane56
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta
open NumberField IsDedekindDomain
open R31Effective
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace R31Plane56
namespace Bounds
open scoped Classical
variable {E : Type} [Field E] [NumberField E]

theorem prod_mem (a : 𝓞 E) (S : Finset (FinPlace E)) (h : ∀ v ∈ S, a ∈ v.asIdeal) :
    a ∈ ∏ v ∈ S, v.asIdeal := by
  induction S using Finset.induction with
  | empty => simp
  | @insert v S hv ih =>
    have hc : IsCoprime v.asIdeal (∏ w ∈ S, w.asIdeal) := by
      refine IsCoprime.prod_right fun w hw => ?_
      exact Ideal.isCoprime_of_isMaximal (fun e => hv (HeightOneSpectrum.ext e ▸ hw))
    rw [Finset.prod_insert hv,Ideal.mul_eq_inf_of_isCoprime hc]
    exact Ideal.mem_inf.mpr ⟨h _ (Finset.mem_insert_self _ _),
      ih fun w hw => h _ (Finset.mem_insert_of_mem hw)⟩

theorem abs_prod (a : 𝓞 E) :
    (↑(Algebra.norm ℤ a).natAbs : ℝ) = ∏ w : InfinitePlace E, w (a:E) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm,← Algebra.coe_norm_int]
  simp

theorem mass (a : 𝓞 E) (ha : a ≠ 0) (hit : FinPlace E → Prop)
    (h : ∀ v, hit v → a ∈ v.asIdeal) :
    (∑ᶠ v : FinPlace E, if hit v then Real.log v.asIdeal.absNorm else 0) ≤
    Real.log (∏ w : InfinitePlace E, w (a:E) ^ w.mult) := by
  have hn : 0 < (Algebra.norm ℤ a).natAbs := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr ha)
  rw [← abs_prod,finsum_def]
  split
  · rename_i hf
    let S := Set.Finite.toFinset hf
    have hs (v : FinPlace E) (hv : v ∈ S) : hit v := by
      have he := (Set.Finite.mem_toFinset hf).mp hv
      by_contra hz
      exact he (by simp [hz])
    have hd := Int.natAbs_dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem
      (prod_mem a S (fun v hv => h v (hs v hv))))
    have hp := Nat.le_of_dvd hn hd
    simp only [Int.natAbs_natCast,map_prod] at hp
    have hh (v : FinPlace E) (_ : v ∈ S) : (v.asIdeal.absNorm : ℝ) ≠ 0 := by
      exact_mod_cast (Ideal.absNorm_ne_zero_iff v.asIdeal).mpr inferInstance
    refine le_trans (b := Real.log (∏ v ∈ S, (v.asIdeal.absNorm : ℝ))) ?_ ?_
    · rw [Real.log_prod hh]
      exact le_of_eq (Finset.sum_congr rfl fun v hv => by simp [hs v hv])
    · apply Real.log_le_log
      · exact Finset.prod_pos fun v hv => lt_of_le_of_ne (Nat.cast_nonneg _) (hh v hv).symm
      · exact_mod_cast hp
  · exact Real.log_nonneg (by exact_mod_cast hn)

theorem log_lower {ι : Type} [Finite ι] (x : ι → E) (j k : ι) (hc : x k ≠ 0)
    (D i : ℕ) (hi : 0 < i) (hd : i ≤ D) (he : x j * i = x k * D) :
    (Real.log D - Real.log i) * Module.finrank ℚ E ≤ Height.logHeight x := by
  let y : ι → E := (x k)⁻¹ • x
  have hk : y k = 1 := inv_mul_cancel₀ hc
  have hj : y j = (D:E)/i := by
    change (x k)⁻¹ * x j = _
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hi.ne'),mul_assoc,he,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have ht : y ≠ 0 := fun h => one_ne_zero (hk.symm.trans (congrFun h k))
  have hz : (0:ℝ) < D := by exact_mod_cast hi.trans_le hd
  have hq : (0:ℝ) < i := by positivity
  have h₁ : ((D:ℝ)/i)^Module.finrank ℚ E ≤ Height.mulHeight y := by
    rw [NumberField.mulHeight_eq ht,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
    refine le_trans ?_ (le_mul_of_one_le_right (Finset.prod_nonneg fun v _ => pow_nonneg
      (le_trans (show (0:ℝ) ≤ v (y k) by rw [hk,map_one]; exact zero_le_one)
        (le_ciSup (Finite.bddAbove_range fun m => v (y m)) k)) _) ?_)
    · apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro v _
      apply pow_le_pow_left₀ (by positivity)
      have h := le_ciSup (Finite.bddAbove_range fun m => v (y m)) j
      rwa [hj,map_div₀,InfinitePlace.map_natCast,InfinitePlace.map_natCast] at h
    · exact one_le_finprod fun v => by
        have h := le_ciSup (Finite.bddAbove_range fun m => v (y m)) k
        rwa [hk,map_one] at h
  have hh := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Real.log_div hz.ne' hq.ne',mul_comm] at hh
  rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hc),Height.logHeight_eq_log_mulHeight]
  exact hh

theorem log_upper {ι : Type} [Finite ι] [Nonempty ι] (x : ι → E) (hx : x ≠ 0)
    (D : ℕ) (hint : ∀ i, IsIntegral ℤ (x i))
    (har : ∀ (w : InfinitePlace E) i, w (x i) ≤ (D:ℝ)) :
    Height.logHeight x ≤ Real.log D * Module.finrank ℚ E := by
  have hf (w : FinitePlace E) (i : ι) : w (x i) ≤ 1 := by
    obtain ⟨v,rfl⟩ := FinitePlace.equivHeightOneSpectrum.symm.surjective w
    exact FinitePlace.norm_le_one E v (⟨x i,hint i⟩ : 𝓞 E)
  have hh : Height.mulHeight x ≤ (D:ℝ)^Module.finrank ℚ E := by
    rw [NumberField.mulHeight_eq hx,← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
    refine le_trans (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg ?_ _) ?_) ?_
    · let i := Classical.arbitrary ι
      exact le_trans (apply_nonneg v (x i)) (le_ciSup (Finite.bddAbove_range fun m => v (x m)) i)
    · rw [finprod_def]
      split
      · exact Finset.prod_le_one₀ (fun w _ =>
          le_trans (apply_nonneg w (x (Classical.arbitrary ι)))
            (le_ciSup (Finite.bddAbove_range fun m => w (x m)) (Classical.arbitrary ι))) (fun w _ => ciSup_le (hf w))
      · exact le_rfl
    · apply Finset.prod_le_prod₀ (fun w _ => pow_nonneg (le_trans (apply_nonneg w (x (Classical.arbitrary ι)))
          (le_ciSup (Finite.bddAbove_range fun m => w (x m)) (Classical.arbitrary ι))) _)
      exact fun w _ => pow_le_pow_left₀ (le_trans (apply_nonneg w (x (Classical.arbitrary ι)))
        (le_ciSup (Finite.bddAbove_range fun m => w (x m)) (Classical.arbitrary ι))) (ciSup_le (har w)) _
  have he := Real.log_le_log (Height.mulHeight_pos x) hh
  rw [Real.log_pow,mul_comm] at he
  rwa [Height.logHeight_eq_log_mulHeight]

open OAI.NumberTheory.Transcendence.Arith

section Lists
variable {T : Type} [Field T] [CharZero T] [Algebra.IsAlgebraic ℚ T]

theorem finite_field {ι : Type} [Finite ι] (x : ι → T) :
    (Set.range x).Finite ∧ NumberField (IntermediateField.adjoin ℚ (Set.range x)) := by
  let := Algebra.IsAlgebraic.isIntegral (K := ℚ) (A := T)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (fun a _ => Algebra.IsIntegral.isIntegral a)
  exact ⟨Set.finite_range x,NumberField.of_module_finite ℚ _⟩

theorem lower (c z t g : T) (hc : c ≠ 0)
    (D i : ℕ) (hi : 0 < i) (hd : i ≤ D) (he : (D:T)*t = i) :
    Real.log D - Real.log i ≤ coordHeight [c,c*z,c*t,c*g] := by
  let x := ([c,c*z,c*t,c*g] : List T).get
  let F := IntermediateField.adjoin ℚ (Set.range x)
  have hh := finite_field x
  let : NumberField F := hh.2
  let y : Fin 4 → F := fun r => ⟨x r,IntermediateField.subset_adjoin ℚ _ ⟨r,rfl⟩⟩
  have hk : y 2 ≠ 0 := by
    have ht : t ≠ 0 := by
      intro e
      rw [e,mul_zero] at he
      exact (Nat.cast_ne_zero.mpr hi.ne') he.symm
    exact fun e => mul_ne_zero hc ht (congrArg Subtype.val e)
  have he' : y 0 * i = y 2 * D := by
    apply Subtype.ext
    change c * (i:T) = c * t * (D:T)
    rw [← he]; ring
  have h := log_lower y 0 2 hk D i hi hd he'
  unfold coordHeight projectiveHeight
  dsimp only
  split
  case isFalse h => exact (h hh).elim
  exact (le_div_iff₀ (show (0:ℝ) < Module.finrank ℚ F by exact_mod_cast Module.finrank_pos)).mpr h

theorem upper (c z t : T) (hc : c ≠ 0)
    (D i : ℕ) (hD : 0 < D) (hd : i ≤ D) (he : (D:T)*t = i)
    (hint : IsIntegral ℤ ((D:T)*z)) (har : ∀ f : T →+* ℂ, ‖f z‖ = 1) :
    coordHeight [c,c*z,c*t] ≤ Real.log D := by
  let x := ([c,c*z,c*t] : List T).get
  let F := IntermediateField.adjoin ℚ (Set.range x)
  have hh := finite_field x
  let : NumberField F := hh.2
  let y : Fin 3 → F := fun r => ⟨x r,IntermediateField.subset_adjoin ℚ _ ⟨r,rfl⟩⟩
  have hc' : y 0 ≠ 0 := fun e => hc (congrArg Subtype.val e)
  let a := (D:F) / y 0
  have ha : a ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hc'
  let u := a • y
  have h0 : u 0 = D := div_mul_cancel₀ _ hc'
  have h1 : algebraMap F T (u 1) = D * z := by
    change (D:T) / c * (c * z) = _
    rw [← mul_assoc,div_mul_cancel₀ _ hc]
  have h2 : u 2 = i := by
    apply Subtype.ext
    change (D:T) / c * (c * t) = (i:T)
    rw [← mul_assoc,div_mul_cancel₀ _ hc,he]
  have hnu : u ≠ 0 := fun h => (Nat.cast_ne_zero.mpr hD.ne') (h0.symm.trans (congrFun h 0))
  have hui (r : Fin 3) : IsIntegral ℤ (u r) := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · rw [h0]; exact isIntegral_natCast _
    · apply (isIntegral_algebraMap_iff (B := T)).mp
      rw [h1]; exact hint
    · rw [h2]; exact isIntegral_natCast _
  have hua (w : InfinitePlace F) (r : Fin 3) : w (u r) ≤ (D:ℝ) := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · rw [h0,InfinitePlace.map_natCast]
    · let : Algebra F ℂ := w.embedding.toAlgebra
      have : Algebra.IsAlgebraic F T := Algebra.IsAlgebraic.tower_top (K := ℚ) _
      let f : T →ₐ[F] ℂ := IsAlgClosed.lift
      have hw : f (algebraMap F T (u 1)) = w.embedding (u 1) := f.commutes _
      rw [← w.norm_embedding_eq,← hw,h1,map_mul,map_natCast,norm_mul,Complex.norm_natCast,
        show ‖f z‖ = 1 from har f.toRingHom,mul_one]
    · rw [h2,InfinitePlace.map_natCast]; exact_mod_cast hd
  have hl := log_upper u hnu D hui hua
  rw [show u = a • y from rfl,Height.logHeight_smul_eq_logHeight y ha] at hl
  unfold coordHeight projectiveHeight
  dsimp only
  split
  case isFalse h => exact (h hh).elim
  exact (div_le_iff₀ (show (0:ℝ) < Module.finrank ℚ F by exact_mod_cast Module.finrank_pos)).mpr hl
end Lists

omit [NumberField E] in
theorem integral_root [CharZero E] (a : E) (ha : a^2-a+2=0) : IsIntegral ℤ a := by
  refine ⟨Polynomial.X^2-Polynomial.X+2,by monicity!,?_⟩
  simpa [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_pow] using ha

omit [NumberField E] in
theorem integral_scaled [CharZero E] (a : E) (ha : a^2-a+2=0) (n : ℕ) :
    IsIntegral ℤ (((4^n:ℕ):E) * -((a/(1-a))^n)) := by
  have hp : a * (1-a) = 2 := by linear_combination -ha
  have hn : 1-a ≠ 0 := by intro h; rw [h,mul_zero] at hp; norm_num at hp
  have h4 : 4 * (a/(1-a)) = 2*a^2 := by
    rw [← mul_div_assoc,div_eq_iff hn]
    linear_combination -2*a*hp
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_neg,← mul_pow,h4]
  have h2 : IsIntegral ℤ (2:E) := by exact_mod_cast (isIntegral_natCast (R := ℤ) (B := E) 2)
  exact ((h2.mul ((integral_root a ha).pow 2)).pow _).neg

omit [NumberField E] in
theorem t_clear [CharZero E] (n i : ℕ) :
    ((4^n:ℕ):E) * ((4:E)⁻¹ ^ n * i) = i := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow,mul_inv_cancel₀ (by norm_num),one_pow,one_mul]

theorem phase_same (a b : ℂ) (ha : a^2-a+2=0) (hb : b^2-b+2=0) (n : ℕ) :
    ‖1 + -((a/(1-a))^n)‖ = ‖1 + -((b/(1-b))^n)‖ := by
  have e : (b-a)*(b-(1-a)) = 0 := by linear_combination hb - ha
  rcases mul_eq_zero.mp e with h | h
  · rw [sub_eq_zero.mp h]
  rw [sub_eq_zero.mp h,sub_sub_cancel,show (1-a)/a=(a/(1-a))⁻¹ by rw [inv_div],inv_pow]
  let z := (a/(1-a))^n
  have hn : ‖z‖ = 1 := by rw [show z = _ from rfl,norm_pow,unit_root_ratio a ha,one_pow]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have h : z * (1 + -z⁻¹) = -(1 + -z) := by
    rw [mul_add,mul_one,mul_neg,mul_inv_cancel₀ hz]; ring
  have he := congrArg norm h
  rw [norm_mul,hn,one_mul,norm_neg] at he
  exact he.symm

theorem phase_map {T : Type} [Field T] [NumberField T]
    (a : E) (ha : a^2-a+2=0) (b : T) (hb : b^2-b+2=0)
    (v : InfinitePlace E) (w : InfinitePlace T) (n : ℕ) :
    v (1 + -((a/(1-a))^n)) = w (1 + -((b/(1-b))^n)) := by
  rw [← v.norm_embedding_eq,← w.norm_embedding_eq]
  simp only [map_add,map_neg,map_pow,map_div₀,map_sub,map_one]
  apply phase_same
  · simpa [map_ofNat] using congrArg v.embedding ha
  · simpa [map_ofNat] using congrArg w.embedding hb

theorem good_two {K : Type} [Field K] [NumberField K] (g : K →+* E) (w : FinPlace E)
    (h : w.comap g ∉ bad K) : w.valuation E 2 = 1 := by
  have h' : (2 : 𝓞 K) ∉ (w.comap g).asIdeal := fun e => h ((bad_ideal K _).mpr e)
  let : Algebra K E := g.toAlgebra
  change (2 : 𝓞 K) ∉ (HeightOneSpectrum.under (𝓞 K) w).asIdeal at h'
  rw [HeightOneSpectrum.under_asIdeal,Ideal.mem_under,map_ofNat] at h'
  have e := le_antisymm (w.valuation_le_one (K := E) 2)
    (not_lt.mp fun hv => h' ((w.valuation_lt_one_iff_mem (K := E) 2).mp hv))
  simpa [RingOfIntegers.coe_eq_algebraMap,map_ofNat] using e

theorem units (a : E) (ha : a^2-a+2=0) (n : ℕ) (w : FinPlace E)
    (h : w.valuation E 2 = 1) :
    w.valuation E (-((a/(1-a))^n)) = 1 ∧ w.valuation E ((4^n:ℕ):E) = 1 := by
  let v := w.valuation E
  have ht : v a ≤ 1 := w.valuation_le_one (⟨a,integral_root a ha⟩ : 𝓞 E)
  have hu : v (1-a) ≤ 1 :=
    w.valuation_le_one (⟨1-a,(isIntegral_one.sub (integral_root a ha))⟩ : 𝓞 E)
  have he : v a * v (1-a) = 1 := by
    rw [← map_mul,show a*(1-a)=2 by linear_combination -ha]; exact h
  have hv : v a = 1 := le_antisymm ht (he.symm.trans_le (mul_le_of_le_one_right' hu))
  have hw : v (1-a) = 1 := by rwa [hv,one_mul] at he
  change v _ = 1 ∧ v _ = 1
  rw [Valuation.map_neg,map_pow,map_div₀,hv,hw,div_one,one_pow,Nat.cast_pow,Nat.cast_ofNat,
    show (4:E) = 2*2 by norm_num,map_pow,map_mul,show v 2 = 1 from h,one_mul,one_pow]
  exact ⟨rfl,rfl⟩

variable {K : Type} [Field K] [NumberField K]

theorem contact_bound (a : E) (ha : a^2-a+2=0) (n i : ℕ)
    (hi : 1 ≤ i) (hin : i ≤ n) (hn : 59 ≤ n)
    (hs : ∀ w : InfinitePlace E, w (1 + -((a/(1-a))^n)) * (5/4:ℝ)^n ≤ 1)
    (x : (Space K).pt E) (hx : x.support ∈ torus K)
    (hz : vector K x hx 1 = -((a/(1-a))^n))
    (ht : vector K x hx 2 = (4:E)⁻¹ ^ n * i) :
    (contact K).count x + (n:ℝ)/30 < Real.log ((4^n:ℕ):ℝ) + Real.log i := by
  let D := (4^n:ℕ)
  let z := -((a/(1-a))^n)
  let t := (4:E)⁻¹ ^ n * i
  let g := 1+z+t
  have hD : 0 < D := by unfold D; positivity
  have hip : 0 < i := hi
  have hG : IsIntegral ℤ ((D:E)*g) := by
    unfold g
    rw [mul_add,mul_add,mul_one,t_clear]
    exact ((isIntegral_natCast D).add (integral_scaled a ha n)).add (isIntegral_natCast i)
  let G : 𝓞 E := ⟨(D:E)*g,hG⟩
  let B := G * (i : 𝓞 E)
  have he : (B:E) = (D:E)*g*i := by
    change (algebraMap (𝓞 E) E) (G*i) = _
    rw [map_mul,map_natCast]; rfl
  have h₀ : g ≠ 0 := (target E (Classical.arbitrary (InfinitePlace E)) a ha hi hin hn).2.1
  have hB : B ≠ 0 := by
    intro h
    have he' : (D:E)*g*i ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') h₀) (Nat.cast_ne_zero.mpr hip.ne')
    exact he' (he.symm.trans (by rw [h]; rfl))
  have hits (w : FinPlace E) (hw : (contact K).hit x w) : B ∈ w.asIdeal := by
    by_cases h : (i : 𝓞 E) ∈ w.asIdeal
    · exact w.asIdeal.mul_mem_left _ h
    have hu : w.valuation E (i:E) = 1 := by
      have ee := le_antisymm (w.valuation_le_one (K := E) i)
        (not_lt.mp fun hv => h ((w.valuation_lt_one_iff_mem (K := E) i).mp hv))
      simpa [RingOfIntegers.coe_eq_algebraMap] using ee
    obtain ⟨hv,hd⟩ := units a ha n w (good_two ((π K).pt x).toRingHom w hw.1)
    have h1 : w.valuation E (vector K x hx 1) = 1 := hz.symm ▸ hv
    have h2 : w.valuation E (vector K x hx 2) = 1 := by
      rw [ht]
      have ee := congrArg (w.valuation E) (t_clear (E := E) n i)
      rwa [map_mul,hd,one_mul,hu] at ee
    have hg := ((hit_torus K x hx w h1 h2).mp hw).2
    rw [hz,ht] at hg
    apply w.asIdeal.mul_mem_right
    apply (w.valuation_lt_one_iff_mem (K := E) G).mp
    change w.valuation E ((D:E)*g) < 1
    rw [map_mul,hd,one_mul]
    exact hg
  have hm := mass B hB ((contact K).hit x) hits
  have hfin (v : InfinitePlace E) : v (B:E) ≠ 0 := by
    rw [← v.norm_embedding_eq,norm_ne_zero_iff,map_ne_zero_iff _ v.embedding.injective]
    rw [he]; exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') h₀) (Nat.cast_ne_zero.mpr hip.ne')
  have hv (v : InfinitePlace E) :
      Real.log (v (B:E)) < Real.log D + Real.log i - (n:ℝ)/30 := by
    obtain ⟨hZ,_,hp⟩ := target E v a ha hi hin hn
    have hh := hp (hs v)
    change (n:ℝ)/60 < Real.log (v (z / g)) / 2 at hh
    rw [map_div₀,hZ,one_div,Real.log_inv] at hh
    have hg : v g ≠ 0 := by
      rw [← v.norm_embedding_eq,norm_ne_zero_iff,map_ne_zero_iff _ v.embedding.injective]; exact h₀
    rw [he,map_mul,map_mul,InfinitePlace.map_natCast,InfinitePlace.map_natCast,
      Real.log_mul (mul_ne_zero (by positivity) hg) (by positivity),Real.log_mul (by positivity) hg]
    linarith
  rw [Real.log_prod (fun v _ => pow_ne_zero _ (hfin v))] at hm
  simp only [Real.log_pow] at hm
  have hp := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun (v : InfinitePlace E) _ => mul_lt_mul_of_pos_left (hv v)
      (show 0 < (v.mult:ℝ) by exact_mod_cast InfinitePlace.mult_pos))
  rw [← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq] at hp
  unfold Contact.count
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E))),mul_comm]
  exact hm.trans_lt hp

open R31Plane56.Differential

omit [NumberField K] in
theorem extended {T : Type} [Field T] [Algebra K T] (a : K) (n i : ℕ)
    (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)) (hx : x.support ∈ torus K)
    (hu : (embedding K).HasCoordinates x ![1,-((a/(1-a))^n),(4:K)⁻¹ ^ n * i]) :
    let y : (Space K).pt T := ⟨(basePoint K x h).val⟩
    let b := algebraMap K T a
    ∃ hy : y.support ∈ torus K,
      vector K y hy 1 = -((b/(1-b))^n) ∧ vector K y hy 2 = (4:T)⁻¹ ^ n * i := by
  intro y b
  have hy : y.support ∈ torus K := by
    change supp (basePoint K x h (T := T)).val ∈ _
    rwa [base_support]
  have hz : vector K x hx 1 = -((a/(1-a))^n) := by
    have he := chart_coords K x _ hu 0 1 (atChart K x hx 0)
    exact (one_mul _).symm.trans he
  have ht : vector K x hx 2 = (4:K)⁻¹ ^ n * i := by
    have he := chart_coords K x _ hu 0 2 (atChart K x hx 0)
    exact (one_mul _).symm.trans he
  refine ⟨hy,?_,?_⟩
  · rw [base_vector K x h hx 1 hy,hz,map_neg,map_pow,map_div₀,map_sub,map_one]
  · rw [base_vector K x h hx 2 hy,ht,map_mul,map_natCast,map_pow,map_inv₀,map_ofNat]

theorem actual_count (a : K) (ha : a^2-a+2=0) (n i : ℕ)
    (hi : 1 ≤ i) (hin : i ≤ n) (hn : 59 ≤ n)
    (v : InfinitePlace K) (hs : v (1 + -((a/(1-a))^n)) * (5/4:ℝ)^n ≤ 1)
    (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)) (hx : x.support ∈ torus K)
    (hu : (embedding K).HasCoordinates x ![1,-((a/(1-a))^n),(4:K)⁻¹ ^ n * i]) :
    let F₀ := definedOver K x h
    (contact K).count ⟨F₀.desc.val⟩ + (n:ℝ)/30 < Real.log ((4^n:ℕ):ℝ) + Real.log i := by
  intro F₀
  let b := algebraMap K F₀.F a
  have hb : b^2-b+2=0 := by simpa [b,map_ofNat] using congrArg (algebraMap K F₀.F) ha
  obtain ⟨hy,hz,ht⟩ := extended (T := F₀.F) a n i x h hx hu
  refine contact_bound b hb n i hi hin hn (fun w => ?_) _ hy hz ht
  rw [phase_map b hb a ha w v]; exact hs

theorem actual_heights (a : K) (ha : a^2-a+2=0) (n i : ℕ)
    (hi : 1 ≤ i) (hin : i ≤ n)
    (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)) (hx : x.support ∈ torus K)
    (hu : (embedding K).HasCoordinates x ![1,-((a/(1-a))^n),(4:K)⁻¹ ^ n * i]) :
    let y : (Space K).pt (AlgebraicClosure K) := ⟨(basePoint K x h).val⟩
    Real.log ((4^n:ℕ):ℝ) - Real.log i ≤ (logP K (logIso K)).height y ∧
    (errP K).height y ≤ Real.log ((4^n:ℕ):ℝ) := by
  intro y
  let T := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ T := Algebra.IsAlgebraic.trans ℚ K T
  let b := algebraMap K T a
  have hb : b^2-b+2=0 := by simpa [b,map_ofNat] using congrArg (algebraMap K T) ha
  obtain ⟨hy,hz,ht⟩ := extended (T := T) a n i x h hx hu
  have he : (π K).pt y = Sp.pt (algebraMap K T) := congrArg Scheme.pt.mk (basePoint K x h (T := T)).property
  obtain ⟨c,d,hc,hd,hkd,ha'⟩ := heights K y he hy
  have hle : i ≤ 4^n := hin.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
  rw [hkd,ha',hz,ht]
  refine ⟨lower _ _ _ _ hc _ _ hi hle (t_clear n i),
    upper _ _ _ hd _ _ (by positivity) hle (t_clear n i) (integral_scaled b hb n) ?_⟩
  intro f
  rw [map_neg,map_pow,map_div₀,map_sub,map_one,norm_neg,norm_pow,unit_root_ratio (f b),one_pow]
  simpa [map_ofNat] using congrArg f hb

/-- There is a single complex target. The norm already contains its full multiplicity.
Keep half for the requested saving and spend the rest on the possible factor i. -/
theorem estimates (a : K) (ha : a^2-a+2=0) {n i b N C : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ N) (hn : limitN b N C < n)
    (v : InfinitePlace K) (hs : v (1 + -((a/(1-a))^n)) * (5/4:ℝ)^n ≤ 1)
    (x : (Space K).pt K) (h : (π K).pt x = Sp.pt (RingHom.id K)) (hx : x.support ∈ torus K)
    (hu : (embedding K).HasCoordinates x ![1,-((a/(1-a))^n),(4:K)⁻¹ ^ n * i]) :
    let y : (Space K).pt (AlgebraicClosure K) := ⟨(basePoint K x h).val⟩
    let F₀ := definedOver K x h
    (contact K).count ⟨F₀.desc.val⟩ + (n:ℝ)/60 < (logP K (logIso K)).height y + Real.log N ∧
      (errP K).height y ≤ 4 * (n:ℝ) + Real.log N := by
  have hN := hi.trans hin
  obtain ⟨_,hn',hn'',hpay⟩ := paid hN hn
  have hcnt := actual_count a ha n i hi (hin.trans hn') hn'' v hs x h hx hu
  obtain ⟨hl,hr⟩ := actual_heights a ha n i hi (hin.trans hn') x h hx hu
  have hnlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hilog := Real.log_le_log (show (0:ℝ) < i by exact_mod_cast hi)
    (show (i:ℝ) ≤ N by exact_mod_cast hin)
  have h₀ : Real.log ((4^n:ℕ):ℝ) ≤ 4 * (n:ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
      (Nat.cast_nonneg _)
  dsimp only
  constructor
  · linarith only [hcnt,hl,hilog,hnlog,hpay,Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) C]
  · linarith only [hr,h₀,hnlog]

/-- A certificate consists solely of a polynomial clearing and strict tests on its top row. -/
def Cert (a : K) (v : FinPlace K) (p : Poly) (d : ℕ) (H : Bi K) (b : ℕ) : Prop :=
  Clears K (p.val a 3) d H ∧ H ≠ 0 ∧
    ∀ j < H.leadingCoeff.natDegree, v.valuation K (H.leadingCoeff.coeff j /
      H.leadingCoeff.leadingCoeff) < v.valuation K (a / (1-a)) ^ b

theorem cert_exists (a : K) (v : FinPlace K) (hv : 1 < v.valuation K (a/(1-a)))
    (p : Poly) (ho : ((atlas K).outside a p : Set (Space K)).Nonempty) :
    ∃ d H b, Cert a v p d H b := by
  obtain ⟨d,H,hH,hn⟩ := proper_cut K a p ho
  obtain ⟨b,hb,_⟩ := avoid_lead K (v.valuation K) _ hv H.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hn)
  exact ⟨d,H,b,hH,hn,hb⟩

omit [NumberField K] in
theorem strict_lead (v : Valuation K Value) (l : K) (hl : 1 < v l)
    (q : Polynomial K) (hq : q ≠ 0) (b : ℕ)
    (h : ∀ j < q.natDegree, v (q.coeff j / q.leadingCoeff) < v l ^ b) :
    ∀ n ≥ b, q.eval (-(l^n)) ≠ 0 := by
  let d := q.natDegree
  intro n hn he
  have hl' : 0 < v l := lt_trans zero_lt_one hl
  have hd : 0 < v q.leadingCoeff := v.pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
  let a := -(l ^ n)
  have ha : v a = v l ^ n := by rw [show a = _ from rfl,v.map_neg,map_pow]
  have hn' : 1 ≤ v a := ha ▸ one_le_pow₀ hl.le
  have ha' : 0 < v a := lt_of_lt_of_le zero_lt_one hn'
  have ht : 0 < v (q.leadingCoeff * a^d) := by
    rw [map_mul,map_pow]
    exact mul_pos hd (pow_pos ha' _)
  have hlower : v (∑ i ∈ Finset.range d, q.coeff i * a^i) < v (q.leadingCoeff * a^d) := by
    apply v.map_sum_lt ht.ne'
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hlt := (h i hi').trans_le (pow_le_pow_right₀ hl.le hn)
    rw [← ha,map_div₀,div_lt_iff₀ hd] at hlt
    rw [map_mul,map_mul,map_pow,map_pow]
    refine (mul_lt_mul_of_pos_right hlt (pow_pos ha' i)).trans_le ?_
    rw [mul_comm (v a) _,mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' hi') hd.le
  rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ,Polynomial.coeff_natDegree] at he
  rw [eq_neg_of_add_eq_zero_left he,v.map_neg] at hlower
  exact lt_irrefl _ hlower


open MvPolynomial

theorem cert_escape (α : K) (w : FinPlace K) (hw : 1 < w.valuation K (α/(1-α)))
    (p : Poly) (d : ℕ) (H : Bi K) (b : ℕ) (hc : Cert α w p d H b) :
    let l := α/(1-α)
    ∀ n ≥ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ H.natDegree + 2 ∧
      ∃ x : (Space K).pt K, (π K).pt x = Sp.pt (RingHom.id K) ∧
        x.support ∈ (atlas K).outside α p ∧ x.support ∉ (boundary K).support ∧
        (embedding K).HasCoordinates x ![1,-(l^n),(4:K)⁻¹ ^ n * i] := by
  intro l n hnb
  let v := w.valuation K
  have hv : 1 < v l := hw
  obtain ⟨hH,hn,hb₀⟩ := hc
  have hb := strict_lead v l hv H.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hn) b hb₀
  have hl := v.pos_iff.mp (lt_trans zero_lt_one hv)
  let a := -(l ^ n)
  let e := Polynomial.evalRingHom a
  have hne : H.map e ≠ 0 := by
    intro he
    apply hb n hnb
    have hg := congrArg (fun q : Polynomial K => q.coeff H.natDegree) he
    simp only [Polynomial.coeff_map,Polynomial.coeff_natDegree,Polynomial.coeff_zero] at hg
    exact hg
  let c := (4:K)⁻¹ ^ n
  have hc : c ≠ 0 := pow_ne_zero _ (inv_ne_zero (by norm_num))
  obtain ⟨i,hi,hi',hp,hg⟩ := grid _ hne (1+a) c hc
  have hN := hi'.trans (Nat.add_le_add_right Polynomial.natDegree_map_le 2)
  let t := c * (i:K)
  have hat : a * t ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n hl)) (mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi)))
  have h := hH K (RingHom.id K) ![a,t,(a*t)⁻¹] (mul_inv_cancel₀ hat)
  have hu : plug K (RingHom.id K) a t H ≠ 0 := by
    rw [Polynomial.eval_map] at hp
    exact hp
  have hp' : eval₂Hom (RingHom.id K) ![a,t,(a*t)⁻¹] (p.val α 3) ≠ 0 := by
    intro hz
    apply hu
    exact h.trans (by rw [show eval₂Hom (RingHom.id K) ![a,t,(a*t)⁻¹] (p.val α 3) = 0 from hz,
      mul_zero])
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero n (v.pos_iff.mp (lt_trans zero_lt_one hv)))
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero n (inv_ne_zero (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi))
  have hw : ∀ k : I, (![1,a,t] : I → K) k ≠ 0 := by
    intro k
    fin_cases k
    · exact one_ne_zero
    · exact ha
    · exact ht
  obtain ⟨x,he,hx,hv'⟩ := lift_vector K _ rfl hw
  have hc : (fun k => x.eval (z K k)) = ![a,t,(a*t)⁻¹] := by
    apply List.ofFn_injective
    change tuple K x = _
    rw [tuple_eq K x hx,hv']
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  refine ⟨i,hi,hN,x,he,pass K α p x hx he (by rw [hc]; exact hp'),?_,?_⟩
  · rw [support_eq K x hx,hv']
    exact hg
  · change (embedding K).HasCoordinates x ![1,a,t]
    rw [← hv']
    exact coords K x hx


/-- The same cutoff works for every admissible clearing and strict threshold. -/
theorem cutoff (a : K) (ha : a^2-a+2=0) (hdeg : Module.finrank ℚ K = 2)
    (hD : NumberField.discr K = -7) (v : FinPlace K) (hv : 1 < v.valuation K (a/(1-a)))
    (e : Cut) (C : ℤ) (hp : 0 < C) (hs : (problem K).Solved a e C) :
    e.1 = 0 ∧ (∃ d H b, Cert a v e.2 d H b) ∧
    ∀ d H b, Cert a v e.2 d H b →
      ∀ n > limitN b (H.natDegree+2) C.toNat, ∀ w : InfinitePlace K,
        1 < w (1 + -((a/(1-a))^n)) * (5/4:ℝ)^n := by
  obtain ⟨he,ho,hc⟩ := answer K ⟨logIso K⟩ a e C hs
  refine ⟨he,cert_exists a v hv _ ho,?_⟩
  intro d H b hcert n hn w
  by_contra! hsmall
  obtain ⟨hb,_,_,hpay⟩ := paid (N := H.natDegree+2) (by omega) hn
  obtain ⟨i,hi,hin,x,h,hx,hg,hu⟩ := cert_escape a v hv e.2 d H b hcert n hb
  obtain ⟨h1,h2⟩ := estimates a ha hi hin hn w hsmall x h hx.1 hu
  have hcost := hc x h hx hg
  dsimp only [cost] at hcost
  have hdisc : normalizedLogDiscriminant K ≤ 7 := by
    unfold normalizedLogDiscriminant
    rw [hdeg,hD]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 7 by norm_num)]
  have heq : (C.toNat:ℝ) = C := by exact_mod_cast Int.toNat_of_nonneg hp.le
  rw [heq] at hpay
  linarith only [h1,h2,hdisc,hpay,hcost]

/-- A literal realization, with a conditional quantitative guarantee for all answers.
No premise of solver existence or of a particular returned value is used. -/
theorem all_answers :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (a : E),
      (problem E).Encoded a R31Effective.Plane.query ∧
      a^2 - a + 2 = 0 ∧ Module.finrank ℚ E = 2 ∧ NumberField.discr E = -7 ∧
      ∃ (r : 𝓞 E) (u v : FinPlace E), (r:E) = a ∧ u ≠ v ∧
        u.asIdeal = Ideal.span {r} ∧ v.asIdeal = Ideal.span {1-r} ∧
        u.asIdeal.absNorm = 2 ∧ v.asIdeal.absNorm = 2 ∧
        (∀ w, w ∈ bad E ↔ w = u ∨ w = v) ∧
        1 < v.valuation E (a / (1-a)) ∧
        ∀ (e : Cut) (C : ℤ), 0 < C → (problem E).Solved a e C →
          e.1 = 0 ∧ (∃ d H b, Cert a v e.2 d H b) ∧
          ∀ d H b, Cert a v e.2 d H b →
            ∀ n > limitN b (H.natDegree+2) C.toNat, ∀ w : InfinitePlace E,
              1 < w (1 + -((a/(1-a))^n)) * (5/4:ℝ)^n := by
  obtain ⟨E,hf,hn,a,he,ha,hd,hD,r,u,v,hr,hne,hu,hv,nu,nv,hw,hg,_⟩ := with_answers
  exact ⟨E,hf,hn,a,he,ha,hd,hD,r,u,v,hr,hne,hu,hv,nu,nv,hw,hg,cutoff a ha hd hD v hg⟩

end Bounds
end R31Plane56
