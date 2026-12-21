import R27Prepare63
import R27Count62
import R27Point62
import R27Division62

noncomputable section
namespace Orbits63
open Polynomial Blowup60 Origin62 Jets
open scoped nonZeroDivisors
set_option maxHeartbeats 1500000
variable {E : Type} [Field E]
variable {k L : ℕ} {p f z q w : A E}

abbrev J (f z : A E) (D : ℕ) : Ideal (A E) := Ideal.span {f,z} ⊔ M E ^ D
abbrev subChart (E : Type) [Field E] : A E →+* A E := Polynomial.compRingHom (s E * Polynomial.X)

/-- Old triangular neighbourhood and exceptional rectangular neighbourhood.
The source map is substitution, not an isomorphism. -/
theorem subPower (D : ℕ) : Ideal.map (subChart E) (M E ^ D) = cut (s E) D := by
  have e : Ideal.map (subChart E) (M E) = Ideal.span {s E} := by
    rw [M,centre,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      show subChart E (C PowerSeries.X) = s E from C_comp,
      show subChart E X = s E * X from X_comp]
    rw [Ideal.span_insert,sup_eq_left.mpr]
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  rw [Ideal.map_pow,e,Ideal.span_singleton_pow]

theorem mappedPair (a : chart PowerSeries.X p = C (PowerSeries.X ^ k) * q)
    (b : chart PowerSeries.X z = C (PowerSeries.X ^ k) * w) :
    Ideal.map (subChart E) (Ideal.span {p,z}) =
      undivided (s E) k (Ideal.span {q,w}) := by
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    show subChart E p = _ from a,show subChart E z = _ from b,map_pow,
    undivided,cut,Ideal.span_insert q,Ideal.mul_sup,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_insert]

/-- The extra power in the pre-division cut is essential. Membership is
computed in the saturated chart, before cancelling the exceptional factor. -/
abbrev divided (f z : A E) (k L : ℕ) : Ideal (A E) :=
  Submodule.colon (Ideal.map (subChart E) (J f z (L+1))) {s E ^ k}

theorem colonCancel {R : Type} [CommRing R] (u : R) (reg : u ∈ R⁰)
    (I : Ideal R) (k : ℕ) :
    Submodule.colon (undivided u k I) {u ^ k} = I := by
  ext a
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,undivided,cut,Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨b,hb,e⟩ => ((mul_cancel_left_mem_nonZeroDivisors (pow_mem reg k)).mp e) ▸ hb,
    fun h => ⟨_,h,rfl⟩⟩

theorem congrPair (h : Ideal.span {p} ⊔ M E ^ (L+1) = Ideal.span {f} ⊔ M E ^ (L+1))
    (t : A E) : J p t (L+1) = J f t (L+1) := by
  unfold J
  rw [Ideal.span_insert p,Ideal.span_insert f,sup_right_comm,h,sup_right_comm]

theorem entire (hp : p.Monic) (deg : p.natDegree = k)
    (ord : p ∈ M E ^ k) (cutoff : M E ^ L ≤ J f z (L+1))
    (eq : J p z (L+1) = J f z (L+1))
    (a : chart PowerSeries.X p = C (PowerSeries.X ^ k) * q)
    (b : chart PowerSeries.X z = C (PowerSeries.X ^ k) * w) :
    J f z (L+1) = Ideal.span {p,z} ∧
    Ideal.map (subChart E) (J f z (L+1)) = undivided (s E) k (Ideal.span {q,w}) ∧
    divided f z k L = Ideal.span {q,w} := by
  have cc := Jets.preparedCut hp deg ord (cutoff.trans eq.ge)
  have old : J f z (L+1) = Ideal.span {p,z} :=
    eq.symm.trans (sup_eq_left.mpr ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans cc))
  have both := congrArg (Ideal.map (subChart E)) old |>.trans (mappedPair a b)
  refine ⟨old,both,?_⟩
  rw [divided,both,colonCancel _ (mem_nonZeroDivisors_of_ne_zero
    (C_ne_zero.mpr PowerSeries.X_ne_zero))]

/-- A chart quotient can equally be computed by first dividing the raw
ordered pair, then imposing the residual exceptional power. -/
theorem raw (h : k ≤ L)
    (a : chart PowerSeries.X f = C (PowerSeries.X ^ k) * q)
    (b : chart PowerSeries.X z = C (PowerSeries.X ^ k) * w) :
    divided f z k L = Ideal.span {q,w} ⊔ cut (s E) (L+1-k) := by
  rw [divided,J,Ideal.map_sup,subPower,mappedPair a b]
  have e : cut (s E) (L+1) = cut (s E) k * cut (s E) (L+1-k) := by
    rw [cut,cut,cut,Ideal.span_singleton_mul_span_singleton,← pow_add,Nat.add_sub_of_le (by omega)]
  rw [e,undivided,← Ideal.mul_sup]
  exact colonCancel _ (mem_nonZeroDivisors_of_ne_zero (C_ne_zero.mpr PowerSeries.X_ne_zero)) _ _

/-- No branch supported at the direction omitted by v=st. This formula
holds before specialization, even with nonreduced coefficient rings. -/
theorem opposite (hp : p.Monic) (deg : p.natDegree = k)
    (ord : p ∈ M E ^ k) (oz : z ∈ M E ^ k)
    {B : Type} [CommRing B] (ρ : PowerSeries E →+* B) (v t : B)
    (rel : ρ PowerSeries.X = v*t) :
    ∃ r d : B, eval₂ ρ v p = v^k * (1+t*r) ∧ eval₂ ρ v z = v^k*d ∧
      Ideal.span {t,1+t*r} = ⊤ := by
  obtain ⟨r,hr⟩ := secondChart PowerSeries.X_ne_zero hp deg (divide ord) ρ v t rel
  obtain ⟨d,hd⟩ := secondDivide oz ρ v t rel
  exact ⟨r,d,hr,hd,(Ideal.eq_top_iff_one _).mpr
    (Ideal.mem_span_pair.mpr ⟨-r,1,by ring⟩)⟩
end Orbits63
end

noncomputable section
namespace Orbits63
open Polynomial Blowup60 Origin62 Jets
open scoped nonZeroDivisors
set_option maxHeartbeats 1400000
variable {E O R : Type} [Field E] [CommRing O] [CommRing R]
variable {u : R} {I N : Ideal O} {H : Ideal R} {k L D : ℕ} {f z : A E}

def restrictChart (E : Type) [Field E] (D : ℕ) :
    (A E ⧸ M E ^ D) →+* (A E ⧸ cut (s E) D) :=
  Ideal.Quotient.lift _ ((trunc (s E) D).comp (subChart E)) (by
    change M E ^ D ≤ Ideal.comap (subChart E) (RingHom.ker (trunc (s E) D))
    rw [trunc,Ideal.mk_ker,← Ideal.map_le_iff_le_comap,subPower])

theorem restrict_eq :
    (restrictChart E D).comp (Ideal.Quotient.mk _) = (trunc (s E) D).comp (subChart E) := by
  apply RingHom.ext; intro a; rfl

/-- The square concerns ambient coordinates only. No assumption about the
divided quotient or its length appears in it. -/
structure Coordinates (N : Ideal O) (u : R) (E : Type) [Field E] (D : ℕ) where
  π : O →+* R
  regular : u ∈ R⁰
  exceptional : Ideal.map π N = Ideal.span {u}
  old : (O ⧸ N^D) ≃+* (A E ⧸ M E ^ D)
  centreMap : Ideal.map old.toRingHom (Ideal.map (Ideal.Quotient.mk _) N) =
    Ideal.map (Ideal.Quotient.mk _) (M E)
  edge : (R ⧸ cut u D) ≃+* (A E ⧸ cut (s E) D)
  parameter : edge (trunc u D u) = trunc (s E) D (s E)
  square : edge.toRingHom.comp ((trunc u D).comp π) =
    (restrictChart E D).comp (old.toRingHom.comp (Ideal.Quotient.mk _))

theorem liftCut {B : Type} [CommRing B] (π : O →+* B) (g : A E →+* B)
    (cutoff : N^L ≤ I) (maximal : Ideal.map π N = Ideal.map g (M E))
    (values : Ideal.map π I = Ideal.map g (Ideal.span {f,z})) :
    Ideal.map g (M E ^ L) ≤ Ideal.map g (Ideal.span {f,z}) := by
  rw [Ideal.map_pow,← maximal,← Ideal.map_pow,← values]
  exact Ideal.map_mono cutoff

theorem chartComparison [Algebra ℚ E] (c : Coordinates N u E (L+1)) (le : k ≤ L)
    (first : f ∈ M E ^ k) (second : z ∈ M E ^ k)
    (top : PowerSeries.constantCoeff (f.coeff k) ≠ 0)
    (cutoff : N ^ L ≤ I)
    (orig : Ideal.map c.old.toRingHom (Ideal.map (Ideal.Quotient.mk _) I) =
      Ideal.map (Ideal.Quotient.mk _) (Ideal.span {f,z}))
    (transform : Ideal.map c.π I = undivided u k H) :
    Nonempty ((O ⧸ I) ≃+* (A E ⧸ J f z (L+1))) ∧
    Nonempty ((R ⧸ H) ≃+* (A E ⧸ divided f z k L)) := by
  obtain ⟨p,hp,dp,op,eq⟩ := prepare le first top
  obtain ⟨q,a⟩ := divide op
  obtain ⟨w,b⟩ := divide second
  have jet : M E ^ L ≤ J f z (L+1) := by
    have h := liftCut (B := A E ⧸ M E^(L+1)) (E := E) (c.old.toRingHom.comp (Ideal.Quotient.mk (N^(L+1))))
      (Ideal.Quotient.mk (M E ^ (L+1))) (f := f) (z := z) cutoff
      (by rw [← Ideal.map_map]; exact c.centreMap) (by rw [← Ideal.map_map]; exact orig)
    rw [Ideal.map_le_iff_le_comap,Ideal.comap_map_quotientMk,sup_comm] at h
    exact h
  obtain ⟨ho,hu,hn⟩ := entire hp dp op jet (congrPair eq z) a b
  have oldeq : Ideal.map (Ideal.Quotient.mk (M E ^ (L+1))) (Ideal.span {p,z}) =
      Ideal.map c.old.toRingHom (Ideal.map (Ideal.Quotient.mk _) I) := by
    rw [orig,← ho,J,Ideal.map_sup,Ideal.map_quotient_self,sup_bot_eq]
  have pc : u^L ∈ undivided u k H := by
    have h := Ideal.map_mono (f := c.π) cutoff
    rw [transform,Ideal.map_pow,c.exceptional,Ideal.span_singleton_pow] at h
    exact (Ideal.span_singleton_le_iff_mem _).mp h
  have paireq : Jets.image (s E) (L+1) (undivided (s E) k (Ideal.span {q,w})) =
      Ideal.map c.edge.toRingHom (Jets.image u (L+1) (undivided u k H)) := by
    rw [Jets.image,Jets.image,← transform,← hu,Ideal.map_map c.π,Ideal.map_map _ c.edge.toRingHom,
      c.square,← Ideal.map_map _ (restrictChart E _),← Ideal.map_map _ c.old.toRingHom,orig,
      Ideal.map_map _ (restrictChart E _),restrict_eq,← Ideal.map_map (subChart E),J,Ideal.map_sup,
      subPower,Ideal.map_sup,trunc,Ideal.map_quotient_self,sup_bot_eq]
  have jet' := jet.trans (congrPair eq z).ge
  exact ⟨⟨(Jets.before hp dp op jet' cutoff c.old oldeq).trans
    (Ideal.quotEquivOfEq ho.symm)⟩,⟨(Jets.after hp dp op jet' a b c.regular le pc c.edge
    c.parameter paireq).trans (Ideal.quotEquivOfEq hn.symm)⟩⟩
end Orbits63
end

noncomputable section
namespace Orbits63
open Polynomial Blowup60 Origin62 Jets
set_option maxHeartbeats 1800000

/- A construction of the exceptional jet isomorphism. A presentation of
the chart is required only by a surjective polynomial evaluation and its
kernel. The inverse is induced by the old jet coefficients and the slope. -/
variable {E O R : Type} [Field E] [CommRing O] [CommRing R]
variable {N : Ideal O} {D : ℕ} {u v : O}

theorem exceptionalJet (e : (O ⧸ N^D) ≃+* (A E ⧸ M E ^ D))
    (eu : e (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (s E))
    (ev : e (Ideal.Quotient.mk _ v) = Ideal.Quotient.mk _ X)
    (π : O →+* R) (t : R) (ne : Ideal.map π N = Ideal.span {π u})
    (sur : Function.Surjective (eval₂RingHom π t))
    (ker : RingHom.ker (eval₂RingHom π t) = Ideal.span {C u * X - C v}) :
    ∃ edge : (R ⧸ cut (π u) D) ≃+* (A E ⧸ cut (s E) D),
      edge (trunc (π u) D (π u)) = trunc (s E) D (s E) ∧
      edge.toRingHom.comp ((trunc (π u) D).comp π) =
        (restrictChart E D).comp (e.toRingHom.comp (Ideal.Quotient.mk _)) := by
  let m := Ideal.Quotient.mk (M E ^ D)
  let n := Ideal.Quotient.mk (N^D)
  let b := trunc (s E) D
  let r := trunc (π u) D
  let ϕ := eval₂RingHom π t
  let F := (restrictChart E D).comp (e.toRingHom.comp n)
  have res (p : A E) : restrictChart E D (m p) = b (subChart E p) :=
    DFunLike.congr_fun restrict_eq p
  have fu : F u = b (s E) := by
    change restrictChart E D (e (n u)) = _
    rw [eu,res,show subChart E (s E) = s E from C_comp]
  have fv : F v = b (s E * X) := by
    change restrictChart E D (e (n v)) = _
    rw [ev,res,show subChart E X = s E * X from X_comp]
  have rel : π u * t = π v := by
    have h : C u * X - C v ∈ RingHom.ker ϕ := by
      rw [ker]; exact Ideal.subset_span (by simp)
    simpa [ϕ,eval₂_mul,sub_eq_zero] using RingHom.mem_ker.mp h
  let ψ := eval₂RingHom F (b X)
  have sub : RingHom.ker ϕ ≤ RingHom.ker ψ := by
    rw [ker,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    simp [ψ,eval₂_mul,fu,fv]
  let U := (Ideal.Quotient.lift _ ψ sub).comp
    (RingHom.quotientKerEquivOfSurjective sur).symm.toRingHom
  have up (p : O[X]) : U (ϕ p) = ψ p := by
    have hu : (RingHom.quotientKerEquivOfSurjective sur).symm (ϕ p) =
        Ideal.Quotient.mk _ p :=
      (RingEquiv.symm_apply_eq _).mpr (RingHom.quotientKerEquivOfSurjective_apply_mk _ _).symm
    exact (congrArg (Ideal.Quotient.lift _ ψ sub) hu).trans (Ideal.Quotient.lift_mk _ _ _)
  have uc (a : O) : U (π a) = F a := by simpa [ϕ,ψ] using up (C a)
  have ux : U t = b X := by simpa [ϕ,ψ] using up X
  have cutU : cut (π u) D ≤ RingHom.ker U := by
    rw [cut,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow,uc,fu,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let forward := Ideal.Quotient.lift _ U cutU
  have cutN : N^D ≤ RingHom.ker (r.comp π) := by
    change N^D ≤ Ideal.comap π (RingHom.ker r)
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow,ne,Ideal.span_singleton_pow]
    unfold r trunc; rw [Ideal.mk_ker]
  let G := (Ideal.Quotient.lift _ (r.comp π) cutN).comp e.symm.toRingHom
  have eg (a : O) : G (e (n a)) = r (π a) := by
    change (Ideal.Quotient.lift _ (r.comp π) cutN) (e.symm (e (n a))) = _
    erw [e.symm_apply_apply]
    rfl
  let H := G.comp (m.comp C)
  let V := eval₂RingHom H (r t)
  have vc (a : PowerSeries E) : V (C a) = G (m (C a)) := eval₂_C ..
  have vx : V X = r t := eval₂_X ..
  have vu : V (s E) = r (π u) := by rw [s,vc,← eu,eg]
  have cutV : cut (s E) D ≤ RingHom.ker V := by
    rw [cut,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow,vu,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let back := Ideal.Quotient.lift _ V cutV
  have vb (a : A E) : back (b a) = V a := Ideal.Quotient.lift_mk _ _ _
  have fr (a : R) : forward (r a) = U a := Ideal.Quotient.lift_mk _ _ _
  have vs : V.comp (subChart E) = G.comp m := by
    apply Polynomial.ringHom_ext
    · intro a; rw [RingHom.comp_apply,RingHom.comp_apply,show subChart E (C a) = C a from C_comp,vc]
    rw [RingHom.comp_apply,RingHom.comp_apply,show subChart E X = s E * X from X_comp,
      map_mul,vu,vx,← map_mul,rel,← ev,eg]
  have bg (a : O) : back (F a) = r (π a) := by
    change back (restrictChart E D (e (n a))) = _
    obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (e (n a))
    change m p = _ at hp
    rw [← hp,res,vb,← RingHom.comp_apply,vs,RingHom.comp_apply,hp,eg]
  have left : Function.LeftInverse back forward := by
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p,rfl⟩ := sur a
    have l : (back.comp forward).comp (r.comp ϕ) = r.comp ϕ := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply,show ϕ (C a) = π a from eval₂_C ..,fr,uc,bg]
      simp only [RingHom.comp_apply,show ϕ X = t from eval₂_X ..,fr,ux,vb,vx]
    exact DFunLike.congr_fun l p
  have right : Function.RightInverse back forward := by
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    have l : forward.comp V = b := by
      apply Polynomial.ringHom_ext
      · intro a
        obtain ⟨o,ho⟩ := Ideal.Quotient.mk_surjective (e.symm (m (C a)))
        have eq : e (n o) = m (C a) := (e.eq_symm_apply).mp ho
        rw [RingHom.comp_apply,vc,← eq,eg,fr,uc]
        change restrictChart E D (e (n o)) = _
        rw [eq,res,show subChart E (C a) = C a from C_comp]
      rw [RingHom.comp_apply,vx,fr,ux]
    change forward (back (b p)) = _
    rw [vb]; exact DFunLike.congr_fun l p
  let edge := RingEquiv.ofBijective forward ⟨left.injective,right.surjective⟩
  exact ⟨edge,(fr (π u)).trans ((uc u).trans fu),
    RingHom.ext fun a => (fr (π a)).trans (uc a)⟩
end Orbits63
end

noncomputable section
namespace Orbits63
open Polynomial Blowup60 Origin62 Count62 Module
open scoped nonZeroDivisors
set_option maxHeartbeats 1800000

/-- The input consists of *raw* jets, with no prepared polynomial, successor,
length, or freeness assumption. E is the field of the incidence. -/
structure Incidence where
  E : Type
  [field : Field E]
  [alg : Algebra ℚ E]
  [fin : Module.Finite ℚ E]
  k : ℕ
  L : ℕ
  pos : 0 < k
  le : k ≤ L
  f : A E
  z : A E
  first : f ∈ M E ^ k
  second : z ∈ M E ^ k
  top : PowerSeries.constantCoeff (f.coeff k) ≠ 0
  cutoff : M E ^ L ≤ J f z (L+1)
attribute [instance] Incidence.field Incidence.alg Incidence.fin

namespace Incidence
variable (i : Incidence)
abbrev Old := A i.E ⧸ J i.f i.z (i.L+1)
abbrev New := A i.E ⧸ divided i.f i.z i.k i.L

theorem localBlock :
    ∃ b : Block, b.k = i.k ∧ b.loss = finrank ℚ i.E * i.k^2 ∧
      Nonempty (i.Old ≃ₗ[ℚ] Common b.p b.z) ∧ Nonempty (i.New ≃ₗ[ℚ] Common b.q b.w) ∧
      Nonempty (i.Old ≃ₐ[ℚ] pairRing b.p b.z) ∧ Nonempty (i.New ≃ₐ[ℚ] pairRing b.q b.w) := by
  obtain ⟨p,hp,dp,op,eq⟩ := prepare i.le i.first i.top
  obtain ⟨q,a⟩ := divide op
  obtain ⟨w,b⟩ := divide i.second
  obtain ⟨ho,_,hn⟩ := entire hp dp op i.cutoff (congrPair eq i.z) a b
  let e := (Ideal.quotEquivOfEq ho).toRatAlgEquiv
  let d := (Ideal.quotEquivOfEq hn).toRatAlgEquiv
  have sub : Ideal.span {p,C (PowerSeries.X ^ i.L)} ≤ Ideal.span {p,i.z} := by
    apply Ideal.span_le.mpr
    rintro t (rfl|ht)
    · exact Ideal.subset_span (by simp)
    change t = C (PowerSeries.X ^ i.L) at ht
    rw [ht,map_pow,← ho]
    exact i.cutoff (Ideal.pow_mem_pow memS _)
  have h : Module.Finite ℚ (Common p (C (PowerSeries.X ^ i.L))) :=
    (horizontal (series i.E) hp dp i.L).1
  have c := Module.Finite.equiv (commonEquiv p (C (PowerSeries.X ^ i.L))).symm
  have fin := Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℚ sub).toLinearMap
    (Ideal.Quotient.factor_surjective sub)
  have ff := Module.Finite.equiv (commonEquiv p i.z)
  exact ⟨⟨i.E,i.k,p,i.z,q,w,hp,dp,a,b,ff⟩,rfl,rfl,
    ⟨e.toLinearEquiv.trans (commonEquiv _ _)⟩,⟨d.toLinearEquiv.trans (commonEquiv _ _)⟩,⟨e⟩,⟨d⟩⟩

def block := Classical.choose i.localBlock

theorem spec :
    i.block.k = i.k ∧ i.block.loss = finrank ℚ i.E * i.k^2 ∧
      Nonempty (i.Old ≃ₗ[ℚ] Common i.block.p i.block.z) ∧
      Nonempty (i.New ≃ₗ[ℚ] Common i.block.q i.block.w) ∧
      Nonempty (i.Old ≃ₐ[ℚ] pairRing i.block.p i.block.z) ∧
      Nonempty (i.New ≃ₐ[ℚ] pairRing i.block.q i.block.w) := Classical.choose_spec i.localBlock

instance oldFinite : Module.Finite ℚ i.Old := by
  have := i.block.finite
  exact Module.Finite.equiv (Classical.choice i.spec.2.2.1).symm

instance newFinite : Module.Finite ℚ i.New := by
  have := (closedDrop (series i.block.E) i.block.monic i.block.deg i.block.first
    i.block.second i.block.finite).1
  exact Module.Finite.equiv (Classical.choice i.spec.2.2.2.1).symm

theorem drop :
    finrank ℚ i.New + finrank ℚ i.E * i.k^2 = finrank ℚ i.Old := by
  rw [(Classical.choice i.spec.2.2.1).finrank_eq,(Classical.choice i.spec.2.2.2.1).finrank_eq,
    ← i.spec.2.1]
  exact i.block.drop
end Incidence

/-- One integer works for all incidences, including incidences with
different residue fields or tangent cones. -/
theorem commonDirection {ι : Type*} [Finite ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, CharZero (K i)] (p : ∀ i, (K i)[X]) (h : ∀ i, p i ≠ 0) :
    ∃ n : ℕ, ∀ i, (p i).eval (n : K i) ≠ 0 := by
  classical
  let bad := fun i => {n : ℕ | (p i).eval (n : K i) = 0}
  have hb (i : ι) : (bad i).Finite := by
    apply (((p i).roots.finite_toSet).preimage
      (show Set.InjOn (fun n : ℕ => (n : K i)) _ from (Nat.cast_injective (R := K i)).injOn)).subset
    exact fun _ hn => (Polynomial.mem_roots (h i)).mpr hn
  obtain ⟨n,hn⟩ := (Set.finite_iUnion hb).exists_notMem
  exact ⟨n,fun i e => hn (Set.mem_iUnion.mpr ⟨i,e⟩)⟩
end Orbits63
end

noncomputable section
namespace Orbits63
open Polynomial Origin62
set_option maxHeartbeats 1000000
variable {E : Type} [Field E]
def tangentPoly (p : Bi E) (k : ℕ) : E[X] :=
  ∑ d ∈ p.support, if d 0 + d 1 = k then C (p.coeff d) * X^(d 0) else 0

theorem tangentNe {p : Bi E} {k : ℕ}
    (sharp : ∃ d ∈ p.support, d 0 + d 1 = k) : tangentPoly p k ≠ 0 := by
  obtain ⟨d,hd,hk⟩ := sharp
  have h : (tangentPoly p k).coeff (d 0) = p.coeff d := by
    rw [tangentPoly,finsetSum_coeff,Finset.sum_eq_single_of_mem d hd]
    · simp [hk]
    intro j _ hne
    split_ifs with hj
    · rw [coeff_C_mul_X_pow,ite_eq_right]
      intro h
      apply hne
      ext i
      fin_cases i <;> simp <;> omega
    simp
  intro h0
  rw [h0,coeff_zero] at h
  exact MvPolynomial.mem_support_iff.mp hd h.symm

def shear (p : Bi E) (c : E) : A E :=
  ∑ d ∈ p.support, C (PowerSeries.C (p.coeff d)) *
    ((s E + C (PowerSeries.C c)*X)^(d 0) * X^(d 1))

theorem tangentCoeff (p : Bi E) (k : ℕ) (c : E) :
    PowerSeries.constantCoeff ((shear p c).coeff k) = (tangentPoly p k).eval c := by
  rw [← coeff_map,shear,Polynomial.map_sum,finsetSum_coeff,tangentPoly,eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,s,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,
    map_zero,zero_add,mul_pow,← map_pow,← mul_assoc,← map_mul]
  rw [mul_assoc,← pow_add,coeff_C_mul_X_pow]
  split_ifs <;> simp_all [eq_comm]

theorem transverse {ι : Type*} [Finite ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, CharZero (K i)] (p : ∀ i, Bi (K i)) (k : ι → ℕ)
    (sharp : ∀ i, ∃ d ∈ (p i).support, d 0 + d 1 = k i) :
    ∃ c : ℕ, ∀ i, PowerSeries.constantCoeff ((shear (p i) (c : K i)).coeff (k i)) ≠ 0 := by
  obtain ⟨c,h⟩ := commonDirection K (fun i => tangentPoly (p i) (k i)) (fun i => tangentNe (sharp i))
  exact ⟨c,fun i => by rw [tangentCoeff]; exact h i⟩
end Orbits63
end

noncomputable section
namespace Orbits63
open Origin62 Blowup60 Polynomial AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Centre.field Centre.alg Centre.fin
attribute [local instance] FiniteRing.ring FiniteRing.alg FiniteRing.fin
set_option maxHeartbeats 1500000

/-- Change variables on a triangular neighbourhood by an arbitrary
invertible truncated substitution. The pair is transported by its two
values. The quotient isomorphism is proved, not supplied. -/
theorem triangular {E F : Type} [Field E] [Field F] {D : ℕ}
    (p : Fin 2 → Bi F) (f z : A E)
    (ρ : Bi F →+* (A E ⧸ M E ^ D)) (sur : Function.Surjective ρ)
    (ker : RingHom.ker ρ = Residue.vars F (Fin 2) ^ D)
    (h₀ : ρ (p 0) = Ideal.Quotient.mk _ f)
    (h₁ : ρ (p 1) = Ideal.Quotient.mk _ z) :
    Nonempty ((Bi F ⧸ (Residue.vars F (Fin 2) ^ D ⊔ Ideal.span (Set.range p))) ≃+*
      (A E ⧸ J f z D)) := by
  let K := J f z D
  have b : M E ^ D ≤ K := le_sup_right
  let l := (Ideal.Quotient.factor b).comp ρ
  have hl := (Ideal.Quotient.factor_surjective b).comp sur
  have img : Ideal.map (Ideal.Quotient.mk (M E ^ D)) K =
      Ideal.map ρ (Ideal.span (Set.range p)) := by
    have pair : Set.range p = {p 0,p 1} := by
      ext x
      rw [Set.mem_range,Fin.exists_fin_two]
      simp [eq_comm]
    unfold K
    rw [pair,J,Ideal.map_sup,Ideal.map_quotient_self,sup_bot_eq,Ideal.map_span,
      Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
      Set.image_singleton,h₀,h₁]
  have eq : RingHom.ker l = Residue.vars F (Fin 2) ^ D ⊔ Ideal.span (Set.range p) := by
    change Ideal.comap ρ (RingHom.ker (Ideal.Quotient.factor b)) = _
    rw [Ideal.Quotient.factor_ker,img,Ideal.comap_map_of_surjective ρ sur,
      ← RingHom.ker_eq_comap_bot,ker,sup_comm]
  exact ⟨(Ideal.quotEquivOfEq eq.symm).trans (RingHom.quotientKerEquivOfSurjective hl)⟩

/-- Specialization to the actual old rational plane calculation.
The representatives precede the change of coordinates and the prepared
block. This uses no successor or terminal witness. -/
theorem actualOld {g : BinaryPolynomial} {x : Blowup60.State g} (a : Centre x) :
    ∃ L : ℕ, a.k ≤ L ∧ Residue.M a ^ L ≤ Residue.I a ∧
      ∀ b : stalk x.L a.pt ≃ₗ[O a.pt] O a.pt,
      ∃ (u : Fin 2 → O a.pt) (p : Fin 2 → Bi a.K),
        (∀ i, Residue.evaluate a u (L+1) (Nat.succ_pos _) (p i) =
          Ideal.Quotient.mk _ (b (germ x.L (x.s i) _ trivial))) ∧
        ∀ (j : Incidence)
          (ρ : Bi a.K →+* (A j.E ⧸ M j.E ^ (L+1))), j.L = L →
          Function.Surjective ρ → RingHom.ker ρ = Residue.vars a.K (Fin 2) ^ (L+1) →
          ρ (p 0) = Ideal.Quotient.mk _ j.f → ρ (p 1) = Ideal.Quotient.mk _ j.z →
          Nonempty (x.base.A ≃ₐ[ℚ] pairRing j.block.p j.block.z × (Successor.untouched a).A) := by
  obtain ⟨L,u,le,cut,_,_,all⟩ := Point.affected a
  refine ⟨L,le,cut,fun b => ?_⟩
  obtain ⟨p,hp,_,_,_,_,⟨old⟩⟩ := all b
  refine ⟨u,p,hp,?_⟩
  intro j ρ eq sur ker h₀ h₁
  subst L
  obtain ⟨e⟩ := triangular p j.f j.z ρ sur ker h₀ h₁
  obtain ⟨v⟩ := j.spec.2.2.2.2.1
  exact ⟨old.trans (AlgEquiv.prodCongr (e.toRatAlgEquiv.trans v) AlgEquiv.refl)⟩
end Orbits63
end

noncomputable section
namespace Orbits63
open Count62 Module Polynomial
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open PolynomialValues.Arithmetic.Deduction.BinaryValues
open Row27 Seat54 Seat56 Seat57 Seat58 Seat59
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] Blowup60.FiniteRing.ring Blowup60.FiniteRing.alg Blowup60.FiniteRing.fin
set_option maxHeartbeats 1800000

abbrev FR := Blowup60.FiniteRing
def size (B : FR) := finrank ℚ B.A

/-- Field of definition with conjugates indexed by *embeddings*. -/
structure Label where
  F : Type
  [field : Field F]
  [alg : Algebra ℚ F]
  [finite : Module.Finite ℚ F]
  Q : MvPolynomial (Fin 2) F
attribute [instance] Label.field Label.alg Label.finite

structure Catalogue (T : Finset CP) where
  n : ℕ
  label : Fin n → Label
  index : (Σ i, Fin (finrank ℚ (label i).F)) ≃ ↥T
  embeddings : ∀ i, Fin (finrank ℚ (label i).F) ≃ ((label i).F →ₐ[ℚ] ℂ)
  read : ∀ i j, (index ⟨i,j⟩).val = MvPolynomial.map (embeddings i j).toRingHom (label i).Q

theorem budget {T : Finset CP} (C : Catalogue T) :
    ∑ i, finrank ℚ (C.label i).F * (C.label i).Q.totalDegree^2 =
      ∑ Q ∈ T, Q.totalDegree^2 := by
  classical
  rw [← Finset.sum_attach T]
  change _ = ∑ Q : ↥T, Q.val.totalDegree^2
  rw [← Equiv.sum_comp C.index, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have d (j) : (C.index ⟨i,j⟩).val.totalDegree = (C.label i).Q.totalDegree := by
    rw [C.read,MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (C.embeddings i j).toRingHom.injective]
    rfl
  simp only [d,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

/-- Common surface, one finite base scheme on each scalar extension.
The section ideal is required at every stalk of that extension. -/
structure Transform (G : IntegralPlane) (l : Label) where
  X : Scheme.{0}
  down : X ⟶ G.X
  fieldMap : X ⟶ sp l.F
  square : IsPullback down fieldMap G.π (spMap (algebraMap ℚ l.F))
  line : X.Modules
  bundle : IsLine line
  pair : Fin 2 → Γ(line,⊤)
  Z : X.IdealSheafData
  ideal : ∀ x : X, ∃ b : stalk line x ≃ₗ[O x] O x,
    idealAt Z x = Ideal.span (Set.range fun i => b (germ line (pair i) x trivial))
  infinity : ∀ x ∈ Z.support, down x ∉ Set.range G.base.ι
  affine : IsAffine Z.subscheme
  base : FR
  coordinate : base.A ≃+* Γ(Z.subscheme,⊤)
  plane : sp (Origin62.Bi l.F) ⟶ X
  opened : IsOpenImmersion plane
  affineSquare : plane ≫ down =
    spMap (MvPolynomial.map (algebraMap ℚ l.F)) ≫ G.base.ι
  ratio : ∀ z : sp (Origin62.Bi l.F),
    ∃ b : stalk line (plane z) ≃ₗ[O (plane z)] O (plane z),
      let read := fun i => (plane.stalkMap z).hom (b (germ line (pair i) (plane z) trivial))
      IsUnit (read 1) ∧ read 0 =
        ((sp (Origin62.Bi l.F)).presheaf.germ ⊤ z trivial).hom
          ((Scheme.ΓSpecIso (.of (Origin62.Bi l.F))).inv.hom l.Q) * read 1

variable {T : Finset CP}
structure State (C : Catalogue T) where
  G : IntegralPlane
  allPrimes : G.B = 1
  snc : HasSimpleNormalCrossings (bd G)
  dim : topologicalKrullDim G.X = 2
  projection : G.X ⟶ Origin62.model.X
  plane : G.base.ι ≫ projection = Origin62.model.base.ι
  system : ∀ i, Transform G (C.label i)

variable {C : Catalogue T}
def State.total (x : State C) : FR :=
  ⟨(i : Fin C.n) → (x.system i).base.A,inferInstance,inferInstance,inferInstance⟩
def State.free (x : State C) := ∀ i, ((x.system i).Z.support : Set (x.system i).X) = ∅

/-- On Y−cX=1 these are the unscaled readings of Qʰ. -/
def originReading (l : Label) (c : ℕ) : A l.F :=
  ∑ d ∈ l.Q.support, Polynomial.C (PowerSeries.C (l.Q.coeff d)) *
    (X^(d 0) * (1 + Polynomial.C (PowerSeries.C (c : l.F))*X)^(d 1) *
      s l.F^(l.Q.totalDegree - (d 0 + d 1)))

/-- Raw input for the origin chart, including degree zero where the
second generator is 1. The quotient is unaffected by completion in s. -/
structure Start (x : State C) where
  startX : x.G = Origin62.model
  p : ∀ i, A (C.label i).F
  monic : ∀ i, (p i).Monic
  degree : ∀ i, (p i).natDegree = (C.label i).Q.totalDegree
  direction : ℕ
  normalized : ∀ i, 0 < (C.label i).Q.totalDegree →
    ∃ u : (C.label i).F, u ≠ 0 ∧
      Polynomial.C (PowerSeries.C u) * p i = originReading (C.label i) direction
  old : ∀ i, (x.system i).base.A ≃+*
    Blowup60.pairRing (p i) (Polynomial.C (PowerSeries.X ^ (C.label i).Q.totalDegree))

theorem initial {x : State C} (a : Start x) :
    size x.total = ∑ Q ∈ T, Q.totalDegree^2 := by
  rw [← budget C]
  change finrank ℚ ((i : Fin C.n) → (x.system i).base.A) = _
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := (a.old i).toRatAlgEquiv.toLinearEquiv.trans (Blowup60.commonEquiv _ _)
  refine e.finrank_eq.trans (((Blowup60.horizontal (Blowup60.series (C.label i).F)
    (a.monic i) (a.degree i) (C.label i).Q.totalDegree).2).trans ?_)
  rw [pow_two,mul_assoc]

/-- One actual scalar-extended point, for the incidence field rather than
the point on the rational surface. -/
abbrev Above (x : State C) (c : x.G.X) :=
  Σ i : Fin C.n, {t : (x.system i).X // t ∈ (x.system i).Z.support ∧ (x.system i).down t = c}

abbrev localIdeal {x : State C} {c : x.G.X} (t : Above x c) :=
  idealAt (x.system t.1).Z t.2.val
abbrev maxIdeal {x : State C} {c : x.G.X} (t : Above x c) :=
  IsLocalRing.maximalIdeal (O t.2.val)

structure Local {x : State C} {c : x.G.X} (t : Above x c) where
  jet : Orbits63.Incidence
  residue : jet.E ≃+* (x.system t.1).X.residueField t.2.val
  R : Type
  [ring : CommRing R]
  H : Ideal R
  u : O t.2.val
  v : O t.2.val
  π : O t.2.val →+* R
  slope : R
  regular : π u ∈ nonZeroDivisors R
  exceptional : Ideal.map π (maxIdeal t) = Ideal.span {π u}
  old : (O t.2.val ⧸ maxIdeal t ^ (jet.L+1)) ≃+* (A jet.E ⧸ M jet.E ^ (jet.L+1))
  centreMap : Ideal.map old.toRingHom (Ideal.map (Ideal.Quotient.mk _) (maxIdeal t)) =
    Ideal.map (Ideal.Quotient.mk _) (M jet.E)
  left : old (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (s jet.E)
  right : old (Ideal.Quotient.mk _ v) = Ideal.Quotient.mk _ X
  sur : Function.Surjective (eval₂RingHom π slope)
  ker : RingHom.ker (eval₂RingHom π slope) = Ideal.span {Polynomial.C u * X - Polynomial.C v}
  cutoff : maxIdeal t ^ jet.L ≤ localIdeal t
  readings : Ideal.map old.toRingHom (Ideal.map (Ideal.Quotient.mk _) (localIdeal t)) =
    Ideal.map (Ideal.Quotient.mk _) (Ideal.span {jet.f,jet.z})
  pull : Ideal.map π (localIdeal t) = Origin62.Jets.undivided (π u) jet.k H
attribute [instance] Local.ring

namespace Local
variable {x : State C} {c : x.G.X} {t : Above x c} (p : Local t)
abbrev source := O t.2.val ⧸ localIdeal t
abbrev target := p.R ⧸ p.H
theorem ident : Nonempty (source (t := t) ≃+* p.jet.Old) ∧ Nonempty (p.target ≃+* p.jet.New) :=
  by
    obtain ⟨edge,parameter,square⟩ :=
      exceptionalJet p.old p.left p.right p.π p.slope p.exceptional p.sur p.ker
    let coords : Coordinates (maxIdeal t) (p.π p.u) p.jet.E (p.jet.L+1) :=
      ⟨p.π,p.regular,p.exceptional,p.old,p.centreMap,edge,parameter,square⟩
    exact chartComparison coords p.jet.le p.jet.first p.jet.second p.jet.top p.cutoff p.readings p.pull
end Local

def prodRight (W : Type) [CommRing W] {B D : Type} [CommRing B] [CommRing D]
    (e : B ≃+* D) : W × B ≃+* W × D := RingEquiv.prodCongr (RingEquiv.refl W) e

theorem splitRank {ι : Type} [Fintype ι] (B W : FR) (D : ι → FR)
    (e : B.A ≃+* W.A × ((i : ι) → (D i).A)) :
    size B = size W + ∑ i, size (D i) := by
  let l := RingEquiv.toRatAlgEquiv (R := B.A) (S := W.A × ((i : ι) → (D i).A)) e
  unfold size
  rw [l.toLinearEquiv.finrank_eq,Module.finrank_prod,Module.finrank_pi_fintype]

/-- The substitutions and maps are local, the two products global.
Both use the same geometric index, with no reindexing by geometric
embeddings and no multiplicity-free approximation. -/
theorem jointProducts {x y : State C} {c : x.G.X} [Fintype (Above x c)]
    (active : Nonempty (Above x c)) (a : ∀ t : Above x c, Local t) (W : FR)
    (left : x.total.A ≃+* W.A × ((t : Above x c) → Local.source (t := t)))
    (right : y.total.A ≃+* W.A × ((t : Above x c) → (a t).target)) :
    ∃ bs : List Block, (∃ b ∈ bs, 0 < b.k) ∧
      size x.total = size W + (bs.map Block.old).sum ∧
      size y.total = size W + (bs.map Block.next).sum ∧
      (bs.map Block.loss).sum =
        ∑ t : Above x c, finrank ℚ (a t).jet.E * (a t).jet.k^2 := by
  classical
  let F := fun t => (a t).jet.block
  let leq : ((t : Above x c) → Local.source (t := t)) ≃+* ((t : Above x c) → (a t).jet.Old) :=
    RingEquiv.piCongrRight fun t => Classical.choice (a t).ident.1
  let req : ((t : Above x c) → (a t).target) ≃+* ((t : Above x c) → (a t).jet.New) :=
    RingEquiv.piCongrRight fun t => Classical.choice (a t).ident.2
  let l := left.trans (prodRight W.A (B := (t : Above x c) → Local.source (t := t)) (D := (t : Above x c) → (a t).jet.Old) leq)
  let r := right.trans (prodRight W.A (B := (t : Above x c) → (a t).target) (D := (t : Above x c) → (a t).jet.New) req)
  obtain ⟨t⟩ := active
  refine ⟨Finset.univ.toList.map F,⟨F t,List.mem_map_of_mem (by simp),?_⟩,?_,?_,?_⟩
  · exact ((a t).jet.spec.1.symm ▸ (a t).jet.pos : 0 < (a t).jet.block.k)
  · let D : Above x c → FR := fun i => ⟨(a i).jet.Old,inferInstance,inferInstance,inferInstance⟩
    rw [splitRank x.total W D l,List.map_map,Finset.sum_map_toList]
    exact congrArg (size W + ·) (Finset.sum_congr rfl fun i _ =>
      (Classical.choice (a i).jet.spec.2.2.1).finrank_eq)
  · let D : Above x c → FR := fun i => ⟨(a i).jet.New,inferInstance,inferInstance,inferInstance⟩
    rw [splitRank y.total W D r,List.map_map,Finset.sum_map_toList]
    exact congrArg (size W + ·) (Finset.sum_congr rfl fun i _ =>
      (Classical.choice (a i).jet.spec.2.2.2.1).finrank_eq)
  rw [List.map_map,Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun i _ => (a i).jet.spec.2.1

/-- Simultaneous move along the one rational blowup. The off-centre
ring is shared. No lengths or assumed loss in these data. -/
structure Move (x y : State C) where
  centre : x.G.X
  closed : IsClosed ({centre} : Set x.G.X)
  active : ∃ i, ∃ t ∈ (x.system i).Z.support, (x.system i).down t = centre
  g : y.G.X ⟶ x.G.X
  blow : Blowup60.Blows (vanishing {centre}) g
  projects : g ≫ x.projection = y.projection
  integral : y.G.Y ⟶ x.G.Y
  closure : Blowup60.Blows (vanishing {x.G.j centre}) integral
  fibre : IsPullback y.G.j g integral x.G.j
  lifts : ∀ i, (y.system i).X ⟶ (x.system i).X
  squares : ∀ i, IsPullback (lifts i) (y.system i).down (x.system i).down g
  W : FR
  points : Fintype (Above x centre)
  charts : ∀ t : Above x centre, Local t
  ordered : ∀ i, ∀ z : (y.system i).X,
    let t := lifts i z
    let k := open scoped Classical in
      if h : t ∈ (x.system i).Z.support ∧ (x.system i).down t = centre then
        (charts ⟨i,t,h⟩).jet.k else 0
    ∃ (e : O z) (b : stalk (x.system i).line t ≃ₗ[O t] O t)
      (d : stalk (y.system i).line z ≃ₗ[O z] O z),
      idealAt ((vanishing {centre}).comap ((y.system i).down ≫ g)) z = Ideal.span {e} ∧
      ∀ j, ((lifts i).stalkMap z).hom
        (b (germ (x.system i).line ((x.system i).pair j) t trivial)) =
        e^k * d (germ (y.system i).line ((y.system i).pair j) z trivial)
  old : x.total.A ≃+* W.A × ((t : Above x centre) → Local.source (t := t))
  new : y.total.A ≃+* W.A × ((t : Above x centre) → (charts t).target)

/-- Restrict to a supplied class of geometric states closed under actual
centre moves. This records the remaining realization separately from finish. -/
structure History (C : Catalogue T) where
  valid : State C → Prop
  start : State C
  origin : Start start
  begins : valid start
  advance : ∀ x, valid x → ¬ x.free → ∃ y, valid y ∧ Nonempty (Move x y)

def Finish (L : Family) (h : History C) :=
  ∀ x, h.valid x → x.free → ∃ S : Surface, S.base = x.G ∧
    S.projectivePlane = Origin62.model.X ∧ HEq S.projection x.projection ∧ Nonempty (LogCharts S L)

def tower {L : Family} (h : History C) (endgame : Finish L h) : Count62.Tower L T where
  State := {x // h.valid x}
  mass x := size x.val.total
  start := ⟨h.start,h.begins⟩
  initial := initial h.origin
  free x := x.val.free
  step x hn := by
    obtain ⟨y,hy,⟨m⟩⟩ := h.advance x.val x.property hn
    obtain ⟨i,t,ht,eq⟩ := m.active
    let _ := m.points
    obtain ⟨bs,p,l,r,_⟩ := jointProducts (x := x.val) (y := y) (c := m.centre)
      ⟨⟨i,t,ht,eq⟩⟩ m.charts m.W m.old m.new
    exact ⟨⟨y,hy⟩,size m.W,bs,p,l,r⟩
  finish x hx := by
    obtain ⟨S,_,_,_,a⟩ := endgame x.val x.property hx
    exact ⟨S,a⟩

def Realization := ∀ L T, Orbit L T → Σ C : Catalogue T, History C
def Endgame (r : Realization) : Prop := ∀ L T o, Finish L (r L T o).2

theorem construct (r : Realization) (h : Endgame r) : Count62.Construction :=
  fun L T o => ⟨tower (r L T o).2 (h L T o)⟩

theorem oneCut (cap : Capture) (r : Realization) (h : Endgame r) : Simultaneous :=
  Count62.simultaneous cap (construct r h)

theorem application (tv : TVSpec) (geo : Geometry) (r : Realization) (h : Endgame r)
    (tail : ArithmeticTail) : PolynomialValues.Statement :=
  Count62.application tv geo (construct r h) tail
end Orbits63
end

noncomputable section
namespace Orbits63
open Count62 Polynomial Blowup60 Origin62
set_option maxHeartbeats 1000000

/-- A pair [v+a s,s] for any affine translate. Every conjugate has
the same reduced centre, independent of a. -/
def affineForm {E : Type} [Field E] (a : E) : A E := X + s E * C (PowerSeries.C a)

theorem shared {E : Type} [Field E] (a : E) :
    Ideal.span {affineForm a,s E} = M E := by
  have t : s E * C (PowerSeries.C a) ∈ M E := Ideal.mul_mem_right _ _ memS
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl|rfl)
    · exact (M E).add_mem memV t
    exact memS
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl)
  · exact Ideal.subset_span (by simp [s])
  exact Ideal.mem_span_pair.mpr ⟨1,-C (PowerSeries.C a),by unfold affineForm; ring⟩

def simple {E : Type} [Field E] [Algebra ℚ E] [Module.Finite ℚ E] (a : E) : Incidence where
  E := E
  k := 1
  L := 1
  pos := Nat.zero_lt_one
  le := le_rfl
  f := affineForm a
  z := s E
  first := (pow_one (M E)).ge (by rw [← shared a]; exact Ideal.subset_span (by simp))
  second := (pow_one (M E)).ge memS
  top := by simp [affineForm,s,← map_mul]
  cutoff := by rw [J,shared]; exact (pow_one (M E)).le.trans le_sup_left

theorem wholeExceptional {E : Type} [Field E] (a : E) :
    J (affineForm a) (s E) 2 = M E ∧ divided (affineForm a) (s E) 1 1 = ⊤ := by
  have h : J (affineForm a) (s E) 2 = M E := by
    rw [J,shared,sup_eq_left.mpr (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0))]
  refine ⟨h,?_⟩
  rw [divided,h,Ideal.eq_top_iff_one,Submodule.mem_colon_singleton,one_smul,pow_one]
  exact (show subChart E (s E) = s E from C_comp) ▸ Ideal.mem_map_of_mem (subChart E) memS

theorem simpleMass {E : Type} [Field E] [Algebra ℚ E] [Module.Finite ℚ E] (a : E) :
    (simple a).block.old = Module.finrank ℚ E ∧ (simple a).block.next = 0 := by
  let i := simple a
  have ss : Subsingleton i.New := by
    change Subsingleton (A E ⧸ divided (affineForm a) (s E) 1 1)
    rw [(wholeExceptional a).2]
    infer_instance
  have hn : i.block.next = 0 :=
    (Classical.choice i.spec.2.2.2.1).finrank_eq.symm.trans (Module.finrank_zero_of_subsingleton)
  have hl : i.block.loss = Module.finrank ℚ E := by rw [i.spec.2.1]; change Module.finrank ℚ E * (1:ℕ)^2 = _; simp
  exact ⟨by change i.block.old = _; rw [← i.block.drop,hn,hl,zero_add],hn⟩

local instance : Fact (Irreducible Blowup60.quadratic) := ⟨Blowup60.irreducible⟩

theorem collision :
    let a := AdjoinRoot.root Blowup60.quadratic
    Ideal.span {affineForm a,s QI} = Ideal.span {affineForm (-a),s QI} ∧
    (simple a).block.old = 2 ∧ (simple a).block.next = 0 ∧
    (simple a).block.next + 1 ≠ (simple a).block.old ∧
    (simple a).block.next + 2*2 ≠ (simple a).block.old := by
  intro a
  obtain ⟨m,n⟩ := simpleMass a
  rw [Blowup60.degreeTwo] at m
  exact ⟨(shared a).trans (shared (-a)).symm,m,n,by omega,by omega⟩

theorem emptyOrbit : Orbit [] ∅ := by simp [Orbit,member]

theorem repeatedZero : Orbit [(0,0),(0,0)] {0} := by
  let σ : Count62.K →ₐ[ℚ] ℂ :=
    Complex.ofRealHom.toRatAlgHom.comp (algebraicClosure ℚ ℝ).val
  intro Q
  simp only [Finset.mem_singleton,member,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false,or_self]
  constructor
  · rintro rfl
    exact ⟨0,rfl,σ,map_zero _⟩
  rintro ⟨_,rfl,τ,rfl⟩
  exact map_zero _
end Orbits63
end

noncomputable section
namespace Orbits63
open Count62 Origin62 AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1600000

theorem actualBoundary (G : Seat59.IntegralPlane) :
    bd G = vanishing (X := G.X) (Set.range G.base.ι)ᶜ := by
  let _ := G.base.openPlane
  have e : (bd G).radical = bd G := Seat59.reduced _ _ _
  rw [← Scheme.IdealSheafData.vanishingIdeal_support] at e
  refine e.symm.trans ?_
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  apply SetLike.coe_injective
  exact (boundaryOnly G).trans (by
    change _ = closure _
    exact (show IsClosed (Set.range G.base.ι)ᶜ from
      (G.base.ι.isOpenEmbedding.isOpen_range).isClosed_compl).closure_eq.symm)

def emptyCatalogue : Catalogue ∅ where
  n := 0
  label i := Fin.elim0 i
  index := Equiv.equivOfIsEmpty _ _
  embeddings i := Fin.elim0 i
  read i := Fin.elim0 i

def emptyState : State emptyCatalogue where
  G := model
  allPrimes := rfl
  snc := by rw [actualBoundary]; exact Origin62.snc
  dim := projectiveDim
  projection := 𝟙 _
  plane := Category.comp_id _
  system i := Fin.elim0 i

def emptyHistory : History emptyCatalogue where
  valid x := x = emptyState
  start := emptyState
  origin := ⟨rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  begins := rfl
  advance _ _ h := False.elim (h (fun i => Fin.elim0 i))

/-- For constant lists there is no remaining Archimedean hypothesis. -/
theorem constants (S : Surface) (L : Family)
    (h : ∀ P, member L P → ∃ a, P = MvPolynomial.C a) :
    Nonempty (LogCharts S L) := by
  refine ⟨⟨Unit,1,0,0,0,0,0,?_⟩⟩
  intro z
  refine ⟨(S.omega.W z,0),(0,1),(),?_,?_⟩
  · have hp : 0 < S.omega.W z := Real.exp_pos _
    simp [abs_of_pos hp]
  intro P hp v _
  obtain ⟨a,rfl⟩ := h P hp
  refine ⟨(),Or.inl ?_⟩
  unfold along
  simpa using hasDerivAt_const (0:ℝ) (algebraMap K ℝ a)

theorem emptyTower (S : Surface) (base : S.base = model)
    (plane : S.projectivePlane = model.X) (proj : HEq S.projection emptyState.projection) :
    Nonempty (Count62.Tower [] ∅) := by
  refine ⟨tower emptyHistory ?_⟩
  intro x hx _
  change x = emptyState at hx
  subst x
  exact ⟨S,base,plane,proj,constants S [] (by simp [member])⟩
end Orbits63
end
