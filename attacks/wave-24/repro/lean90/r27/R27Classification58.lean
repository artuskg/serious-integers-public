import Split55
import R27Sieve57
import R27Surface57

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace R27Classification58
open Polynomial Polynomial.Bivariate Row27 Seat54 Split55
open PolynomialValues.Arithmetic.Deduction.BinaryValues

abbrev R := BinaryPolynomial

def atBase (v : R) : ℚ[X] →+* R := eval₂RingHom MvPolynomial.C v
def atPair (v w : R) : Bi →+* R := eval₂RingHom (atBase v) w

@[simp] theorem baseC (v : R) (c : ℚ) : atBase v (C c) = MvPolynomial.C c :=
  eval₂_C _ _
@[simp] theorem baseX (v : R) : atBase v X = v := eval₂_X _ _
@[simp] theorem pairC (v w : R) (p : ℚ[X]) : atPair v w (C p) = atBase v p :=
  eval₂_C _ _
@[simp] theorem pairX (v w : R) : atPair v w X = w := eval₂_X _ _

theorem baseEval (v : R) (z : ℚ × ℚ) (p : ℚ[X]) :
    evaluation (atBase v p) z = p.eval (evaluation v z) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [evaluation,map_add,eval_add] at *; rw [a,b]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial,evaluation]

theorem pairEval (v w : R) (z : ℚ × ℚ) (p : Bi) :
    evaluation (atPair v w p) z = evalEval (evaluation v z) (evaluation w z) p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [evaluation,map_add,evalEval_add] at *; rw [a,b]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,evalEval_mul,evalEval_pow,evalEval_X,evalEval_C,
      map_mul,map_pow,pairX,pairC,← baseEval]
    simp [evaluation]

/-- The residue of any element algebraic over the base residue field
    already comes from that field. Only primes of the denominator are needed. -/
def Fibre (v : R) (h : ℚ[X]) : Prop :=
  atBase v h ≠ 0 ∧ ¬IsUnit (atBase v h) ∧
    ∀ w : R, ∀ P : Bi, atBase v h ∣ atPair v w P → ¬ C h ∣ P →
      ∃ b : ℚ[X], atBase v h ∣ w - atBase v b

def Generates (v u : R) (d : ℚ[X]) : Prop :=
  ∀ i : Fin 2, ∃ P : Bi, atPair v u P = atBase v d * MvPolynomial.X i

/-- A presentation after inverting a base polynomial, together with
    relative algebraic closure of constants at its irreducible factors. -/
def Line (v u : R) : Prop :=
  ∃ d : ℚ[X], d ≠ 0 ∧ Generates v u d ∧ ∀ h, Irreducible h → h ∣ d → Fibre v h

theorem pullDvd {v : R} {h b : ℚ[X]} (hh : Irreducible h) (good : Fibre v h)
    (he : atBase v h ∣ atBase v b) : h ∣ b := by
  by_contra bad
  obtain ⟨x,y,e⟩ := hh.coprime_iff_not_dvd.mpr bad
  apply good.2.1
  apply isUnit_of_dvd_one
  rw [← map_one (atBase v),← e,map_add,map_mul,map_mul]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right he _)

theorem substituteDvd {v w : R} {h b : ℚ[X]} (hh : Irreducible h)
    (good : Fibre v h) (hw : atBase v h ∣ w - atBase v b)
    {P : Bi} (hp : atBase v h ∣ atPair v w P) :
    C h ∣ P.comp (C h * X + C b) := by
  obtain ⟨G,e⟩ := (X_sub_C_dvd_sub_C_eval (p := P) (a := b))
  have he := congrArg (atPair v w) e
  rw [map_sub,pairC,map_mul,map_sub,pairX,pairC] at he
  have hq := pullDvd hh good (show atBase v h ∣ atBase v (P.eval b) from by
    rw [← sub_sub_cancel (atPair v w P) (atBase v (P.eval b)),he]
    exact dvd_sub hp (dvd_mul_of_dvd_left hw _))
  have eq := congrArg (fun F : Bi => F.comp (C h * X + C b)) e
  simp only [sub_comp,C_comp,mul_comp,X_comp,add_sub_cancel_right] at eq
  rw [← sub_add_cancel (P.comp _) (C (P.eval b)),eq]
  obtain ⟨a,ha⟩ := hq
  rw [ha,map_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)

theorem shrink {v w : R} {h d : ℚ[X]} (hh : Irreducible h) (good : Fibre v h)
    (gen : Generates v w (h*d)) :
    ∃ (u : R) (a b : ℚ[X]), a ≠ 0 ∧ w = atBase v a * u + atBase v b ∧ Generates v u d := by
  by_cases lift : ∃ b : ℚ[X], atBase v h ∣ w - atBase v b
  · obtain ⟨b,u,hu⟩ := lift
    refine ⟨u,h,b,hh.ne_zero,sub_eq_iff_eq_add.mp hu,fun i => ?_⟩
    obtain ⟨P,hp⟩ := gen i
    rw [map_mul,mul_assoc] at hp
    obtain ⟨Q,hq⟩ := substituteDvd hh good (show atBase v h ∣ w - atBase v b from
      ⟨u,hu⟩) (show atBase v h ∣ atPair v w P from ⟨_,hp⟩)
    have e := congrArg (atPair v u) hq
    rw [map_mul,pairC] at e
    have E : atPair v u (P.comp (C h * X + C b)) = atPair v w P := by
      unfold atPair
      rw [coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,
        ← sub_eq_iff_eq_add.mp hu]
      rfl
    rw [E,hp] at e
    exact ⟨Q,mul_left_cancel₀ good.1 e.symm⟩
  refine ⟨w,1,0,one_ne_zero,by simp,fun i => ?_⟩
  obtain ⟨P,hp⟩ := gen i
  rw [map_mul,mul_assoc] at hp
  have dv : C h ∣ P := by
    by_contra bad
    exact lift (good.2.2 w P ⟨_,hp⟩ bad)
  obtain ⟨Q,rfl⟩ := dv
  rw [map_mul,pairC] at hp
  exact ⟨Q,mul_left_cancel₀ good.1 hp⟩

theorem clearLine {v w : R} (line : Line v w) :
    ∃ (u : R) (a b : ℚ[X]), a ≠ 0 ∧ w = atBase v a * u + atBase v b ∧ Generates v u 1 := by
  obtain ⟨d,hd,gen,F⟩ := line
  induction d using WellFounded.induction (measure (fun p : ℚ[X] => p.natDegree)).wf generalizing w with
  | h d ih =>
    by_cases h : IsUnit d
    · obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp h
      refine ⟨w,1,0,one_ne_zero,by simp,fun i => ?_⟩
      obtain ⟨P,hp⟩ := gen i
      refine ⟨C e * P,?_⟩
      rw [map_mul,pairC,hp,← mul_assoc,← map_mul,mul_comm e,he]
    obtain ⟨g,hg,e,rfl⟩ := WfDvdMonoid.exists_irreducible_factor h hd
    have he : e ≠ 0 := right_ne_zero_of_mul hd
    have lt : e.natDegree < (g*e).natDegree := by
      rw [natDegree_mul hg.ne_zero he]; exact Nat.lt_add_of_pos_left hg.natDegree_pos
    obtain ⟨u,a,b,ha,hw,gu⟩ := shrink hg (F _ hg (dvd_mul_right _ _)) gen
    obtain ⟨t,A,B,hA,hu,gt⟩ := ih e lt he gu (fun p hp hpe => F p hp (dvd_mul_of_dvd_right hpe _))
    exact ⟨t,a*A,a*B+b,mul_ne_zero ha hA,by rw [hw,hu,map_add,map_mul,map_mul]; ring,gt⟩

theorem hopfian {S : Type} [CommRing S] [IsNoetherianRing S] (φ : S →+* S)
    (surj : Function.Surjective φ) : Function.Injective φ := by
  let T : ℕ → S →+* S := Nat.rec (RingHom.id S) fun _ t => φ.comp t
  have step (n : ℕ) (x : S) : T (n+1) x = φ (T n x) := rfl
  let I : ℕ →o Ideal S := ⟨fun n => RingHom.ker (T n),monotone_nat_of_le_succ fun n x hx =>
    RingHom.mem_ker.mpr (by rw [step,RingHom.mem_ker.mp hx,map_zero])⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian S S) I
  have onto (m : ℕ) : Function.Surjective (T m) := by
    induction m with
    | zero => exact fun x => ⟨x,rfl⟩
    | succ k ih => exact surj.comp ih
  intro x y e
  obtain ⟨a,ha⟩ := onto n (x-y)
  have mem : a ∈ I (n+1) := RingHom.mem_ker.mpr (by rw [step,ha,map_sub,e,sub_self])
  rw [← hn _ (Nat.le_succ n)] at mem
  exact sub_eq_zero.mp (ha.symm.trans (RingHom.mem_ker.mp mem))

theorem coordinates {v u : R} (gen : Generates v u 1) :
    ∃ P Q : R, ∀ z : ℚ × ℚ,
      (evaluation P (evaluation v z,evaluation u z),evaluation Q (evaluation v z,evaluation u z)) = z ∧
      (evaluation v (evaluation P z,evaluation Q z),evaluation u (evaluation P z,evaluation Q z)) = z := by
  have onto : Function.Surjective (atPair v u) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨C (C c),by simp⟩
    | add p q a b =>
      obtain ⟨A,rfl⟩ := a
      obtain ⟨B,rfl⟩ := b
      exact ⟨A+B,map_add ..⟩
    | mul_X p i a =>
      obtain ⟨A,rfl⟩ := a
      obtain ⟨B,hB⟩ := gen i
      exact ⟨A*B,by simp [hB]⟩
  let θ := (atPair v u).comp (equivMvPolynomial ℚ).symm.toRingEquiv.toRingHom
  have onto' : Function.Surjective θ := onto.comp (equivMvPolynomial ℚ).symm.surjective
  have inj := hopfian θ onto'
  obtain ⟨P,hP⟩ := onto' (MvPolynomial.X 0)
  obtain ⟨Q,hQ⟩ := onto' (MvPolynomial.X 1)
  have ev (F : R) (z : ℚ × ℚ) :
      evaluation (θ F) z = evaluation F (evaluation v z,evaluation u z) := by
    exact (pairEval v u z ((equivMvPolynomial ℚ).symm F)).trans (evBinary F _ _)
  have rev (F : R) : θ (MvPolynomial.bind₁ ![P,Q] F) = F := by
    induction F using MvPolynomial.induction_on with
    | C c =>
      change atPair v u ((equivMvPolynomial ℚ).symm _) = _
      simp
    | add p q a b => rw [map_add,map_add,a,b]
    | mul_X p i a =>
      rw [map_mul,map_mul,a,MvPolynomial.bind₁_X_right]
      fin_cases i <;> simp [hP,hQ]
  have fix (F : R) : MvPolynomial.bind₁ ![P,Q] (θ F) = F := inj (rev (θ F))
  have ev' (F : R) (z : ℚ × ℚ) :
      evaluation (MvPolynomial.bind₁ ![P,Q] F) z = evaluation F (evaluation P z,evaluation Q z) := by
    induction F using MvPolynomial.induction_on with
    | C c => simp [evaluation]
    | add p q a b => simp only [evaluation,map_add] at *; rw [a,b]
    | mul_X p i a =>
      unfold evaluation at *
      rw [map_mul,map_mul,map_mul,a,MvPolynomial.bind₁_X_right,MvPolynomial.eval_X]
      fin_cases i <;> simp
  have tv : θ (MvPolynomial.X 0) = v := by
    change atPair v u ((equivMvPolynomial ℚ).symm _) = _
    simp
  have tu : θ (MvPolynomial.X 1) = u := by
    change atPair v u ((equivMvPolynomial ℚ).symm _) = _
    simp
  refine ⟨P,Q,fun z => ⟨?_,?_⟩⟩
  · rw [← ev,← ev,hP,hQ]
    simp [evaluation]
  · rw [← ev',← ev',← tv,← tu,fix,fix]
    simp [evaluation]

theorem lineChart {v w : R} (line : Line v w) :
    ∃ (a b : ℚ[X]) (P Q : R) (s t : ℚ), a ≠ 0 ∧
      evaluation P (s,t) = 0 ∧ evaluation Q (s,t) = 0 ∧
      ∀ x y : ℚ, evaluation v (evaluation P (x,y),evaluation Q (x,y)) = x ∧
        evaluation w (evaluation P (x,y),evaluation Q (x,y)) = a.eval x * y + b.eval x := by
  obtain ⟨u,a,b,ha,hw,gu⟩ := clearLine line
  obtain ⟨P,Q,H⟩ := coordinates gu
  refine ⟨a,b,P,Q,evaluation v (0,0),evaluation u (0,0),ha,
    congrArg Prod.fst (H (0,0)).1,congrArg Prod.snd (H (0,0)).1,fun x y => ?_⟩
  have h := (H (x,y)).2
  have hv : evaluation v _ = x := congrArg Prod.fst h
  have hu : evaluation u _ = y := congrArg Prod.snd h
  refine ⟨hv,?_⟩
  rw [hw]
  let z := (evaluation P (x,y),evaluation Q (x,y))
  have e (p : ℚ[X]) : evaluation (atBase v p) z = p.eval x :=
    (baseEval v z p).trans (congrArg (fun q => p.eval q) hv)
  unfold evaluation
  rw [map_add,map_mul]
  change evaluation (atBase v a) z * evaluation u z + evaluation (atBase v b) z = _
  rw [e,e,hu]

def Regular (f : R) : Prop :=
  (∀ c : ℚ, f ≠ MvPolynomial.C c) ∧
  ∀ (v : R) (p : ℚ[X]), 2 ≤ p.natDegree → f ≠ atBase v p

theorem composite (v : R) (p : ℚ[X]) (hp : 2 ≤ p.natDegree) :
    SingleParameter Set.univ (value (liftRat (atBase v p))) := by
  obtain ⟨d,hd,h⟩ := clearBinary v
  have hd' : (d:ℝ) ≠ 0 := by positivity
  refine ⟨(p.map (algebraMap ℚ ℝ)).comp (C (d:ℝ)⁻¹ * X),?_,fun z _ => ?_⟩
  · rw [natDegree_comp,natDegree_map,natDegree_C_mul_X _ (inv_ne_zero hd'),mul_one]
    exact hp
  obtain ⟨a,ha⟩ := h z
  have e : (d:ℝ)⁻¹ * (a:ℝ) = (integerEvaluation v z : ℝ) := by
    have he : (d:ℝ) * (integerEvaluation v z : ℝ) = a := by exact_mod_cast ha
    rw [← he,inv_mul_cancel_left₀ hd']
  refine ⟨a,?_⟩
  rw [lifted_value,eval_comp,eval_mul,eval_C,eval_X,e]
  have eq : integerEvaluation (atBase v p) z = p.eval (integerEvaluation v z) :=
    baseEval v _ p
  rw [eq]
  exact (p.eval_map_apply (algebraMap ℚ ℝ) (integerEvaluation v z)).symm

theorem regular {f : R} (ns : ¬SingleParameter Set.univ (value (liftRat f))) :
    Regular f := by
  constructor
  · intro c e
    apply ns
    rw [e]
    refine ⟨X^2+C (c:ℝ),by simp [natDegree_add_C],fun z _ => ⟨0,?_⟩⟩
    simp [lifted_value,integerEvaluation,evaluation]
  intro v p hp e
  exact ns (e.symm ▸ composite v p hp : SingleParameter _ (value (liftRat f)))

def product (β c : ℚ) (v w : R) (i j : ℕ) : R :=
  MvPolynomial.C β + MvPolynomial.C c * v^i * w^j

theorem noRepeat {f : R} (reg : Regular f) {β c : ℚ} (hc : c ≠ 0)
    {v w : R} {i j : ℕ} (hj : 0 < j) (eq : f = product β c v w i j) :
    Nat.Coprime i j := by
  let g := i.gcd j
  have hg : 0 < g := Nat.gcd_pos_of_pos_right i hj
  by_contra fail
  have big : 2 ≤ g := by
    have ne : g ≠ 1 := fail
    omega
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left i j
  obtain ⟨l,hl⟩ := Nat.gcd_dvd_right i j
  apply reg.2 (v^k*w^l) (C (β:ℚ) + C c * X^g) (by
    rw [natDegree_C_add,natDegree_C_mul hc,natDegree_X_pow]; exact big)
  rw [eq,product,map_add,map_mul,map_pow,baseC,baseC,baseX,mul_pow,← pow_mul,← pow_mul,
    mul_comm k g,mul_comm l g,← (show i = g*k from hk),← (show j = g*l from hl),mul_assoc]

theorem lower {f : R} (hf : ∀ z, 0 ≤ integerEvaluation f z) :
    BddBelow (Set.range (integerEvaluation f)) :=
  ⟨0,by rintro _ ⟨z,rfl⟩; exact hf z⟩

theorem noAffine {f v : R} (hf : ∀ z, 0 ≤ integerEvaluation f z) (line : Line v f) :
    False := by
  obtain ⟨a,b,P,Q,s,t,ha,hp,hq,H⟩ := lineChart line
  exact R27Sieve57.affine_unbounded ha b ⟨P,Q,s,t,hp,hq,fun x y => (H x y).2⟩ (lower hf)

theorem noCoordinate {f w : R} (hf : ∀ z, 0 ≤ integerEvaluation f z) (line : Line f w) :
    False := by
  obtain ⟨a,b,P,Q,s,t,_,hp,hq,H⟩ := lineChart line
  apply R27Sieve57.affine_unbounded (one_ne_zero : (1 : ℚ[X]) ≠ 0) 0 _ (lower hf)
  refine ⟨MvPolynomial.rename (fun i : Fin 2 => if i = 0 then 1 else 0) P,
    MvPolynomial.rename (fun i : Fin 2 => if i = 0 then 1 else 0) Q,t,s,?_,?_,?_⟩
  all_goals
    have sw (p : R) (x y : ℚ) :
        evaluation (MvPolynomial.rename (fun i : Fin 2 => if i = 0 then 1 else 0) p) (x,y) =
          evaluation p (y,x) := by
      simp only [evaluation,MvPolynomial.eval_rename]
      congr 2
      funext i
      fin_cases i <;> simp
  · rwa [sw]
  · rwa [sw]
  intro x y
  rw [sw,sw,(H y x).1]
  simp

theorem noSplit {f v w : R} (hf : ∀ z, 0 ≤ integerEvaluation f z) (reg : Regular f)
    (line : Line v w) {β c : ℚ} (hc : c ≠ 0) {i j : ℕ} (hj : 0 < j)
    (he : f = product β c v w i j) : False := by
  obtain ⟨a,b,P,Q,s,t,ha,hp,hq,H⟩ := lineChart line
  apply R27Sieve57.split_unbounded ha b β hc i j hj (noRepeat reg hc hj he) _ (lower hf)
  refine ⟨P,Q,s,t,hp,hq,fun x y => ?_⟩
  obtain ⟨hv,hw⟩ := H x y
  rw [he]
  simp only [product,evaluation,map_add,map_mul,map_pow,MvPolynomial.eval_C] at *
  rw [hv,hw]

theorem squareClass (q : ℚ) (nonsq : ∀ r : ℚ, q ≠ r^2) :
    ∃ (d : ℤ) (s : ℚ), Squarefree d ∧ d ≠ 1 ∧ q = d*s^2 := by
  let n := q.num * (q.den : ℤ)
  obtain ⟨b,a,e,ha⟩ := exists_sq_mul_squarefree n.natAbs
  have signed : ∃ d : ℤ, Squarefree d ∧ n = d*(b:ℤ)^2 := by
    rcases Int.natAbs_eq n with h|h
    · exact ⟨a,Int.squarefree_natAbs.mp (by simpa),by rw [h,← e]; push_cast; ring⟩
    · exact ⟨-(a:ℤ),Int.squarefree_natAbs.mp (by simpa),by rw [h,← e]; push_cast; ring⟩
  obtain ⟨d,hd,he⟩ := signed
  have he' : (q.num:ℚ)*q.den = (d:ℚ)*b^2 := by exact_mod_cast he
  have hq : q = (d:ℚ)*((b:ℚ)/q.den)^2 := by
    rw [div_pow,← mul_div_assoc,← he']
    have hn : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
    exact (eq_div_iff hn).mp q.num_div_den.symm
  refine ⟨d,_,hd,?_,hq⟩
  intro bad
  apply nonsq ((b:ℚ)/q.den)
  simpa [bad] using hq

/-- The norm of U+θV in the basis with θ²−tθ+n=0. -/
def quadratic (β c t n : ℚ) (U V : R) : R :=
  MvPolynomial.C β + MvPolynomial.C c *
    (U^2 + MvPolynomial.C t * U * V + MvPolynomial.C n * V^2)

theorem sameNorm (β c t n : ℚ) (U V : R)
    (nonsq : ∀ r : ℚ, t^2 - 4*n ≠ r^2) :
    ∃ (d : ℤ) (A B : R), Squarefree d ∧ d ≠ 1 ∧
      quadratic β c t n U V = R27Sieve57.normForm d β c A B := by
  obtain ⟨d,s,hs,hn,h⟩ := squareClass _ nonsq
  refine ⟨d,U + MvPolynomial.C (t/2) * V,MvPolynomial.C (s/2) * V,hs,hn,?_⟩
  have he : n = (t/2)^2 - (d:ℚ)*(s/2)^2 := by linarith
  have ht : t = t/2 + t/2 := by ring
  unfold quadratic R27Sieve57.normForm
  rw [he,map_sub,map_pow,map_mul,map_pow,show MvPolynomial.C t =
    (MvPolynomial.C (t/2) + MvPolynomial.C (t/2) : R) from by rw [← map_add,← ht]]
  ring

theorem noTwist {f : R} (np : ¬ParityLevels f) {β c t n : ℚ} (hc : c ≠ 0)
    (ns : ∀ r : ℚ, t^2 - 4*n ≠ r^2) {U V : R} (eq : f = quadratic β c t n U V) :
    False := by
  obtain ⟨d,A,B,hs,hn,h⟩ := sameNorm β c t n U V ns
  apply np
  rw [eq,h]
  exact (R27Sieve57.conjugate hs hn β hc A B).1

section Divisors
open scoped Classical

/-- The column of a component in the free divisor group. -/
def column {I : Type} (i : I) (a : ℤ) (k : I) : ℤ := if k = i then a else 0

/-- What the valuation on the generic Laurent ring says about relations
    on at most two components. The kernel consists of whole fibre divisors. -/
structure Orders (I K : Type) where
  base : I → K
  mult : I → ℕ
  pos : ∀ i, 0 < mult i
  ord : I → ℤ
  nonzero : ∃ i, ord i ≠ 0
  kernel : ∀ (i j : I) (a b : ℤ), a * ord i + b * ord j = 0 ↔
    ∀ l : I, ∃ q : ℤ, ∀ k, base k = base l →
      column i a k + column j b k = mult k * q

variable {I K : Type} (D : Orders I K)

theorem inactive (i : I) (zero : D.ord i = 0) :
    D.mult i = 1 ∧ ∀ j, D.base j = D.base i → j = i := by
  obtain ⟨q,hq⟩ := (D.kernel i i 1 0).mp (by simp [zero]) i
  have eq : 1 = (D.mult i:ℤ)*q := by simpa [column] using hq i rfl
  have hm : D.mult i ∣ 1 := Int.natCast_dvd_natCast.mp (by
    rw [Nat.cast_one]; exact ⟨q,eq⟩)
  refine ⟨Nat.dvd_one.mp hm,fun j hj => ?_⟩
  by_contra h
  have hn : (D.mult j:ℤ) ≠ 0 := by exact_mod_cast (D.pos j).ne'
  have hq0 : q ≠ 0 := by intro e; simp [e] at eq
  exact mul_ne_zero hn hq0 (by simpa [column,h] using (hq j hj).symm)

theorem neighbour (i : I) (hi : D.ord i ≠ 0) :
    ∃ j, D.base j = D.base i ∧ j ≠ i := by
  by_contra! only
  have e : (D.mult i:ℤ)*D.ord i + 0*D.ord i = 0 := by
    apply (D.kernel _ _ _ _).mpr
    intro l
    by_cases h : D.base l = D.base i
    · refine ⟨1,fun k hk => ?_⟩
      rw [only k (hk.trans h)]
      simp [column]
    refine ⟨0,fun k hk => ?_⟩
    have ne : k ≠ i := fun e => h (hk.symm.trans (congrArg D.base e))
    simp [column,ne]
  have hn : (D.mult i:ℤ) ≠ 0 := by exact_mod_cast (D.pos i).ne'
  exact mul_ne_zero hn hi (by simpa using e)

theorem onlyTwo {i j : I} (_hi : D.ord i ≠ 0) (hj : D.base j = D.base i) (ne : j ≠ i)
    (k : I) (hk : D.ord k ≠ 0) : k = i ∨ k = j := by
  by_contra! fail
  obtain ⟨q,hq⟩ := (D.kernel i k (D.ord k) (-D.ord i)).mp (by ring) i
  have hn : (D.mult j:ℤ) ≠ 0 := by exact_mod_cast (D.pos j).ne'
  have eq : (D.mult j:ℤ)*q = 0 := by simpa [column,ne,fail.2.symm] using (hq j hj).symm
  have hz := (mul_eq_zero.mp eq).resolve_left hn
  exact hk (by simpa [column,fail.1.symm,hz] using hq i rfl)

theorem primitivePair {i j : I} (hj : D.base j = D.base i) (ne : j ≠ i)
    (two : ∀ k, D.base k = D.base i → k = i ∨ k = j) :
    Nat.Coprime (D.mult i) (D.mult j) := by
  have rel : (D.mult i:ℤ) * D.ord i + D.mult j * D.ord j = 0 := by
    apply (D.kernel i j _ _).mpr
    intro l
    by_cases h : D.base l = D.base i
    · refine ⟨1,fun k hk => ?_⟩
      rcases two k (hk.trans h) with rfl|rfl <;> simp [column,ne,ne.symm]
    refine ⟨0,fun k hk => ?_⟩
    have a : k ≠ i := fun e => h (hk.symm.trans (congrArg D.base e))
    have b : k ≠ j := fun e => h (hk.symm.trans ((congrArg D.base e).trans hj))
    simp [column,a,b]
  let g := Nat.gcd (D.mult i) (D.mult j)
  obtain ⟨a,ha⟩ : g ∣ D.mult i := Nat.gcd_dvd_left ..
  obtain ⟨b,hb⟩ : g ∣ D.mult j := Nat.gcd_dvd_right ..
  have hg : (g:ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right _ (D.pos j)).ne'
  have h : (a:ℤ) * D.ord i + b * D.ord j = 0 := by
    apply mul_left_cancel₀ hg
    rw [mul_zero,mul_add,← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← ha,← hb]
    exact rel
  obtain ⟨q,hq⟩ := (D.kernel i j a b).mp h i
  have aq : (a:ℤ) = (g:ℤ)*a*q := by simpa [column,ne.symm,ha] using hq i rfl
  have anz : (a:ℤ) ≠ 0 := by
    have hia := D.pos i
    rw [ha] at hia
    exact_mod_cast (Nat.pos_of_mul_pos_left hia).ne'
  have gu : 1 = (g:ℤ)*q := mul_left_cancel₀ anz (by rw [mul_one,← mul_assoc,mul_comm (a:ℤ)]; exact aq)
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by rw [Nat.cast_one]; exact ⟨q,gu⟩))

theorem vertical :
    ∃ i j, j ≠ i ∧ D.base j = D.base i ∧ Nat.Coprime (D.mult i) (D.mult j) ∧
      (∀ k, D.base k = D.base i → k = i ∨ k = j) ∧
      ∀ k, D.base k ≠ D.base i → D.mult k = 1 ∧ ∀ l, D.base l = D.base k → l = k := by
  obtain ⟨i,hi⟩ := D.nonzero
  obtain ⟨j,hj,ne⟩ := neighbour D i hi
  have all (k : I) (hk : D.base k = D.base i) : k = i ∨ k = j := by
    by_cases h : D.ord k = 0
    · exact Or.inl ((inactive D k h).2 i hk.symm).symm
    exact onlyTwo D hi hj ne k h
  refine ⟨i,j,ne,hj,primitivePair D hj ne all,all,fun k hk => inactive D k ?_⟩
  by_contra hn
  rcases onlyTwo D hi hj ne k hn with rfl|rfl
  · exact hk rfl
  exact hk hj

end Divisors

/-- Intrinsic exclusions in the polynomial ring. The last condition also
    excludes a ruling on which the given function has degree one. -/
structure OpenPencil (f : R) : Prop where
  primitive : Regular f
  puncture : ∀ w, ¬Line f w
  split : ∀ v w, Line v w → ∀ β c : ℚ, c ≠ 0 → ∀ i j : ℕ, 0 < j →
    f ≠ product β c v w i j
  twisted : ∀ β c t n : ℚ, c ≠ 0 → (∀ r : ℚ, t^2-4*n ≠ r^2) → ∀ U V, f ≠ quadratic β c t n U V
  ruling : ∀ v, ¬Line v f

theorem classify {f : R} (hf : ∀ z, 0 ≤ integerEvaluation f z)
    (ns : ¬SingleParameter Set.univ (value (liftRat f))) (np : ¬ParityLevels f) :
    OpenPencil f :=
  ⟨regular ns,fun _ => noCoordinate hf,
    fun _ _ l _ _ hc _ _ hj => noSplit hf (regular ns) l hc hj,
    fun _ _ _ _ hc hn _ _ => noTwist np hc hn,fun _ => noAffine hf⟩

/-- A test for a Laurent presentation. Descent is required only on a unique
    double support and may exchange the two components. -/
theorem noLaurent {f : R} (op : OpenPencil f) {I K : Type} (D : Orders I K)
    (descend : ∀ i j, j ≠ i → D.base j = D.base i →
      (∀ k, D.base k = D.base i → k = i ∨ k = j) →
      (∀ k, D.base k ≠ D.base i → D.mult k = 1 ∧ ∀ l, D.base l = D.base k → l = k) →
      (∃ (v w : R) (β c : ℚ), c ≠ 0 ∧ f = product β c v w (D.mult i) (D.mult j) ∧
        (Line v w ∨ Line w v)) ∨
      (D.mult i = D.mult j ∧ ∃ (β c t n : ℚ) (U V : R), c ≠ 0 ∧
        (∀ r : ℚ, t^2-4*n ≠ r^2) ∧
        f = MvPolynomial.C β + MvPolynomial.C c * (quadratic 0 1 t n U V)^(D.mult i))) :
    False := by
  obtain ⟨i,j,ne,hj,cop,two,other⟩ := vertical D
  rcases descend i j ne hj two other with ⟨v,w,β,c,hc,e,l⟩ | ⟨eq,β,c,t,n,U,V,hc,hn,e⟩
  · rcases l with a|a
    · exact op.split v w a β c hc _ _ (D.pos j) e
    apply op.split w v a β c hc (D.mult j) (D.mult i) (D.pos i)
    rw [e,product,product]; ring
  rw [← eq,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at cop
  apply op.twisted β c t n hc hn U V
  simpa [cop,quadratic] using e

open Filter

def radius : R := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

def logRadius (z : Plane) : ℝ := Real.log (max 1 |value (liftRat radius) z|)

def boundedLevels (g : R) (j : ℕ) : Set ℕ :=
  {n | ∃ z, integerEvaluation g z = n ∧ logRadius z < 4 * (j:ℝ) * Real.log n}

section Height
open Seat56 CategoryTheory AlgebraicGeometry NumberField UniqueFactorizationMonoid
open OAI.NumberTheory.Vojta
open scoped Classical nonZeroDivisors TensorProduct
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] OAI.NumberTheory.Vojta.FieldOfDefinition.num
attribute [local instance high] ValuationRing.isLocalRing EuclideanDomain.toNontrivial
local instance : NumberField ground := ⟨⟩

/-- The model for g is fixed before any level is chosen. The section ratio
    is the squared Euclidean radius, independent of the value map g. -/
def RadiusModel (g : R) (j : ℕ) : Prop :=
  ∃ (X : Scheme.{0}) (π : X ⟶ sp ℚ) (_ : Smooth π) (_ : IsProper π) (_ : IsIntegral X)
    (ι : sp R ⟶ X) (hι : ι ≫ π = spMap (algebraMap ℚ R)) (_ : DenseRange ι)
    (Δ : X.IdealSheafData) (_ : HasNormalCrossings Δ) (_ : IsLine (logCanonicalBundle π Δ))
    (_ : Big π (logCanonicalBundle π Δ)) (M : CountingModel π) (B r : ℕ) (_ : B ≠ 0)
    (A : Type) (_ : CommRing A) (_ : Algebra Seat57.ZPlane A)
    (_ : IsLocalization.Away (B : Seat57.ZPlane) A) (_ : Seat57.Chart M ι Δ.support g r A)
    (m : Model π (logCanonicalBundle π Δ)) (b : StalkCoordinates (logCanonicalBundle π Δ))
    (H : Hermitian π b), Nonempty (Seat57.Sections m b H ι hι radius j)

theorem heightExcess {j n r B d : ℕ} {C H T : ℝ} (hj : 0 < j) (hn : r < n)
    (low : 4*(j:ℝ)*Real.log n ≤ j*H+C)
    (up : T ≤ Real.log (radical B : ℕ) + Real.log (radical d : ℕ) + Real.log (↑(n-r) : ℝ)) :
    1*Real.log n - error C B d j ≤ H - (0+T+(1/2)*H) := by
  have jp : (0:ℝ) < j := by positivity
  have hp : (0:ℝ) < ↑(n-r) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have cmp := Real.log_le_log hp (Nat.cast_le.mpr (Nat.sub_le n r))
  have h : 2 * Real.log n ≤ H/2+C/(2*(j:ℝ)) := by
    field_simp
    linarith
  unfold error
  linarith

theorem highEligible {g : R} {j : ℕ} (hj : 0 < j) (data : RadiusModel g j) :
    ∃ H₀ : R, H₀ ≠ 0 ∧ Eligible g (boundedLevels g j ∪ cutLevels g H₀) := by
  obtain ⟨X,π,_,_,_,ι,hι,dense,Δ,nc,line,big,M,B,r,hB,A,_,_,_,chart,m,b,H,⟨S⟩⟩ := data
  obtain ⟨d,hd,hit⟩ := Seat57.allHits (B := B) chart hι
  obtain ⟨H₀,h₀,h,C,wh,low⟩ := Seat57.sectionHeight dense S
  have pick : ∀ n : ℕ, ∃ z, n ∈ attained g → integerEvaluation g z = n := by
    intro n
    by_cases hn : n ∈ attained g
    · obtain ⟨z,hz⟩ := hn
      exact ⟨z,fun _ => hz⟩
    exact ⟨(0,0),fun a => (hn a).elim⟩
  choose z hz using pick
  refine ⟨H₀,h₀,ℚ,inferInstance,inferInstance,X,π,inferInstance,inferInstance,inferInstance,
    Δ,nc,logCanonicalBundle π Δ,line,big,M,1/2,by norm_num,h,h,wh,wh,1,error C B d j,
    one_pos,fun n => geometric (point ι hι (z n)),z,?_,?_⟩
  · filter_upwards [eventually_gt_atTop r] with n hn
    intro hn' he
    have eq := hz n hn'
    have bigZ : 4*(j:ℝ)*Real.log n ≤ logRadius (z n) :=
      le_of_not_gt fun small => he (Or.inl ⟨z n,eq,small⟩)
    have off : integerEvaluation H₀ (z n) ≠ 0 :=
      fun zero => he (Or.inr ⟨z n,eq,zero⟩)
    have val : Row27.value (liftRat g) (z n) = (r:ℝ) + (↑(n-r) : ℝ) := by
      rw [lifted_value,eq,Rat.cast_natCast,Nat.cast_sub hn.le]
      ring
    have pos := Nat.sub_pos_of_lt hn
    have up := truncated M Δ.support (point ι hι (z n)) hB hd pos (e := 1)
      (by rw [pow_one]; exact hit _ _ pos val)
    refine ⟨eq,minimal (point ι hι (z n)),degreeOne.le,?_⟩
    rw [show normalizedLogDiscriminant (minimal (point ι hι (z n))).F = 0 from noDisc]
    exact heightExcess hj hn (bigZ.trans (low _ off)) up
  intro Z cl pr _
  obtain ⟨P,hP,pull⟩ := planeEquation ι hι dense cl pr
  exact ⟨P,hP,Eventually.of_forall fun n _ _ hp => pull (z n) hp⟩

end Height

theorem confine {g : R} {j : ℕ} (cap : Capture) (hj : 0 < j) (data : RadiusModel g j) :
    ∃ H₀ H : R, H₀ ≠ 0 ∧ H ≠ 0 ∧ ∀ᶠ n in atTop, n ∈ attained g →
      n ∈ (boundedLevels g j ∪ cutLevels g H₀) ∪ cutLevels g H := by
  obtain ⟨H₀,h₀,e⟩ := highEligible hj data
  obtain ⟨H,hH,h⟩ := eligibleCut cap e
  exact ⟨H₀,H,h₀,hH,h⟩

theorem save {f : R} (cap : Capture) (hf : ∀ z, 0 ≤ integerEvaluation f z)
    {D j : ℕ} (cl : Clears f D) (hj : 0 < j) (data : RadiusModel (scaledForm D f) j)
    (small : Thin (boundedLevels (scaledForm D f) j)) : Saving f := by
  obtain ⟨H₀,H,h₀,hH,tail⟩ := confine cap hj data
  have nn := scaledThin hf D
  have t := thinTail (thinUnion (thinUnion small (cutThin _ _ nn h₀)) (cutThin _ _ nn hH)) tail
  have b := transfer hf (U := Set.univ) cl (thinTail t
    (Eventually.of_forall fun _ ⟨z,_,hz⟩ => ⟨z,hz⟩))
  obtain ⟨K,δ,hδ,h⟩ := b
  refine ⟨K,δ,hδ,h.mono fun N u T ht => u T fun r hr => ?_⟩
  obtain ⟨⟨z,hz⟩,hu⟩ := ht r hr
  exact ⟨⟨z,Set.mem_univ _,hz⟩,hu⟩

def HyperbolicInput : Prop :=
  Capture → ∀ f : R, (∀ z, 0 ≤ integerEvaluation f z) →
    ¬SingleParameter Set.univ (value (liftRat f)) →
    (∀ g h : R, f ≠ g^2+h^4) → ¬ParityLevels f →
    ¬BoxesOnly f → ¬Mixed f → OpenPencil f →
    ∃ D j : ℕ, Clears f D ∧ 0 < j ∧ RadiusModel (scaledForm D f) j ∧
      Thin (boundedLevels (scaledForm D f) j)

theorem openCounts (hyp : HyperbolicInput) : OpenCounts := by
  intro cap f hf ns ng np nb nm
  obtain ⟨D,j,cl,hj,data,small⟩ := hyp cap f hf ns ng np nb nm (classify hf ns np)
  exact save cap hf cl hj data small

theorem remaining (hyp : HyperbolicInput) : RemainingCounts :=
  reducedCounts (openCounts hyp)


/-- Escape of *all* representatives, with the proper cut fixed first. -/
def Escapes (f : R) : Prop :=
  ∀ D, Clears f D → ∀ H : R, H ≠ 0 → ∀ᶠ N : ℝ in atTop, ∃ n : ℕ,
    n ∈ attained (scaledForm D f) ∧ (n:ℝ) ≤ N ∧
    n ∉ cutLevels (scaledForm D f) H ∧
    ∀ z : Plane, integerEvaluation (scaledForm D f) z = n → N < |(z.2:ℝ)|

theorem escaping {f : R} (cap : Capture) (esc : Escapes f) : ¬BoxesOnly f ∧ ¬Mixed f := by
  have block (D : ℕ) (cl : Clears f D) (E : Set ℕ) (box : Boxed (scaledForm D f) E)
      (H : R) (nh : H ≠ 0)
      (tail : ∀ᶠ n in atTop, n ∈ attained (scaledForm D f) →
        n ∈ E ∪ cutLevels (scaledForm D f) H) : False := by
    obtain ⟨K,a,b,_,ha,_,hab,bound⟩ := box
    have pow := (tendsto_rpow_atTop (show 0 < 1-b by linarith)).eventually (eventually_ge_atTop K)
    obtain ⟨m,hm⟩ := eventually_atTop.mp tail
    have head : ∀ n ∈ Finset.range m, ∃ T : ℝ, ∀ N : ℝ, T ≤ N →
        n ∈ attained (scaledForm D f) → ∃ z : Plane, integerEvaluation (scaledForm D f) z = n ∧
        |(z.2:ℝ)| ≤ N := by
      intro n _
      by_cases h : n ∈ attained (scaledForm D f)
      · obtain ⟨z,hz⟩ := h
        exact ⟨_,fun _ hy _ => ⟨z,hz,hy⟩⟩
      exact ⟨0,fun _ _ u => (h u).elim⟩
    have pre := (eventually_all_finset (I := Finset.range m) (p := fun n N =>
        n ∈ attained (scaledForm D f) → ∃ z : Plane, integerEvaluation (scaledForm D f) z = n ∧
        |(z.2:ℝ)| ≤ N)).mpr (fun n hn => eventually_atTop.mpr (head n hn))
    obtain ⟨N,⟨w,hw⟩,hk,hpre,hN,n,hn,le,off,all⟩ :=
      (bound.and (pow.and (pre.and ((eventually_gt_atTop 0).and (esc D cl H nh))))).exists
    rcases lt_or_ge n m with small|large
    · obtain ⟨z,hz,low⟩ := hpre n (Finset.mem_range.mpr small) hn
      exact (all z hz).not_ge low
    obtain ⟨x,y,_,hy,e⟩ := hw n ((hm n large hn).resolve_right off) le
    apply (all (x,y) e).not_ge
    refine hy.trans ((mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hN.le b)).trans ?_)
    rw [← Real.rpow_add hN,sub_add_cancel,Real.rpow_one]
  constructor
  · rintro ⟨D,cl,b⟩
    exact block D cl _ b 1 one_ne_zero (Eventually.of_forall fun _ h => Or.inl h)
  rintro ⟨D,E,cl,b,el⟩
  obtain ⟨H,nh,t⟩ := eligibleCut cap el
  exact block D cl E b H nh t

section Examples

def restrictAxis : R →+* ℚ[X] :=
  (mapRingHom (evalRingHom 0)).comp (equivMvPolynomial ℚ).symm.toRingEquiv.toRingHom

theorem axisKernel (P : Bi) :
    P.map (evalRingHom 0) = 0 ↔ C (X : ℚ[X]) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,← coe_evalRingHom,← coeff_map,h,coeff_zero]
  intro h
  ext i
  rw [coeff_map,coeff_zero,coe_evalRingHom,← coeff_zero_eq_eval_zero]
  exact X_dvd_iff.mp (h i)

theorem axisDvd (w : R) : restrictAxis w = 0 ↔ MvPolynomial.X 0 ∣ w := by
  change ((equivMvPolynomial ℚ).symm w).map _ = _ ↔ _
  rw [axisKernel]
  constructor
  · rintro ⟨P,hp⟩
    have he := congrArg (equivMvPolynomial ℚ) hp
    rw [AlgEquiv.apply_symm_apply,map_mul,equivMvPolynomial_C_X] at he
    exact ⟨_,he⟩
  rintro ⟨P,rfl⟩
  rw [map_mul]
  exact dvd_mul_of_dvd_left (by simp) _

theorem axisFibre : Fibre (MvPolynomial.X 0) X := by
  have c (q : ℚ) : restrictAxis (MvPolynomial.C q) = C q := by
    change ((equivMvPolynomial ℚ).symm (MvPolynomial.C q)).map _ = _
    simp
  have px : restrictAxis (MvPolynomial.X 0) = 0 := (axisDvd _).mpr dvd_rfl
  have hom : restrictAxis.comp (atBase (MvPolynomial.X 0)) = C.comp (evalRingHom 0) := by
    ext
    · simp [c]
    · simp [px]
  unfold Fibre
  rw [baseX]
  refine ⟨MvPolynomial.X_ne_zero _,MvPolynomial.X_prime.not_isUnit,fun w P rel nz => ?_⟩
  have h := (axisDvd _).mpr rel
  unfold atPair at h
  rw [coe_eval₂RingHom,hom_eval₂,hom] at h
  have ev : (P.map (evalRingHom 0)).comp (restrictAxis w) = 0 := by
    rw [comp,eval₂_map]
    exact h
  have ne := mt (axisKernel P).mp nz
  have deg : (restrictAxis w).natDegree = 0 := by
    have de := congrArg natDegree ev
    rw [natDegree_comp,natDegree_zero] at de
    rcases mul_eq_zero.mp de with z|z
    · rw [eq_C_of_natDegree_eq_zero z,C_comp] at ev
      exact (ne ((eq_C_of_natDegree_eq_zero z).trans ev)).elim
    exact z
  refine ⟨C ((restrictAxis w).coeff 0),(axisDvd _).mp ?_⟩
  rw [map_sub,baseC,c,sub_eq_zero]
  exact eq_C_of_natDegree_eq_zero deg

theorem testLine (m : ℕ) :
    Line (MvPolynomial.X 0) ((MvPolynomial.X 0)^m * MvPolynomial.X 1 + MvPolynomial.X 0) := by
  refine ⟨X^m,pow_ne_zero _ X_ne_zero,fun i => ?_,fun h hh dvd => ?_⟩
  · fin_cases i
    · exact ⟨C (X^m*X),by simp⟩
    exact ⟨X-C X,by simp⟩
  have assoc := hh.associated_of_dvd irreducible_X (hh.prime.dvd_of_dvd_pow dvd)
  have ha := Associated.map (atBase (MvPolynomial.X 0 : R)) assoc
  exact ⟨ha.ne_zero_iff.mpr axisFibre.1,mt ha.isUnit_iff.mp axisFibre.2.1,
    fun w P rel nz => by
      obtain ⟨b,hb⟩ := axisFibre.2.2 w P (ha.dvd_iff_dvd_left.mp rel)
        (mt (Associated.map C assoc).dvd_iff_dvd_left.mpr nz)
      exact ⟨b,ha.dvd_iff_dvd_left.mpr hb⟩⟩

theorem testSplit (m : ℕ) :
    ¬ BddBelow (Set.range (integerEvaluation
      (product 0 1 (MvPolynomial.X 0)
        ((MvPolynomial.X 0)^m * MvPolynomial.X 1 + MvPolynomial.X 0) 3 2))) := by
  obtain ⟨a,b,P,Q,s,t,ha,hp,hq,H⟩ := lineChart (testLine m)
  apply R27Sieve57.split_unbounded ha b 0 (one_ne_zero : (1:ℚ) ≠ 0) 3 2
    (by decide) (by decide)
  refine ⟨P,Q,s,t,hp,hq,fun x y => ?_⟩
  obtain ⟨hv,hw⟩ := H x y
  simp only [product,evaluation,map_add,map_mul,map_pow,MvPolynomial.eval_C] at *
  rw [hw,hv]

theorem testRepeat (v w : R) :
    SingleParameter Set.univ (value (liftRat (product 0 1 v w 2 2))) := by
  have e : product 0 1 v w 2 2 = atBase (v*w) (X^2) := by simp [product,mul_pow]
  rw [e]
  exact composite _ _ (by simp)

theorem testQuadratic (v w : R) :
    ParityLevels (quadratic 1 2 1 1 v w) := by
  obtain ⟨d,A,B,hs,hn,h⟩ := sameNorm 1 2 1 1 v w (fun q e => by nlinarith [sq_nonneg q])
  rw [h]
  exact (R27Sieve57.conjugate hs hn _ (by norm_num : (2:ℚ) ≠ 0) A B).1

theorem testUnitSquare : ¬ (∀ r : ℚ, 1^2 - 4*0 ≠ r^2) :=
  fun h => h 1 (by norm_num)

end Examples
theorem conditional (tv : TVSpec) (geo : Geometry) (hyp : HyperbolicInput) :
    PolynomialValues.Statement :=
  Split55.conditional tv geo (remaining hyp)

end R27Classification58
end
