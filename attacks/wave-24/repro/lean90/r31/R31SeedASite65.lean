import R31SeedAGraph65
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31SeedA65
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63 R31Transport64
variable {K F A B : Type} [Field K] [Field F] [CommRing A] [CommRing B]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ r : RingP K →+* F} {l : Site}

open R31Pivots63 (vars bounded get_map Uval tor_vals)
open Kind
variable {e : Kind}

open R31Model59 TrivSqZeroExt Matrix
open R31Pivots63 (Mat ix vector bt act actLog bottom)

def Xv (e : Kind) (i j : A) : A :=
  match e with
  | ar _ _ => 1+i | s0 | s1 => 1+i*j | u0 | u1 => i
def H (e : Kind) (j k : A) : A :=
  match e with
  | s0 => 1 | u1 => k*j | _ => k
def Y (e : Kind) (j k : A) : A :=
  match e with
  | s0 | u1 => k | u0 => k*j | _ => 1
def Zt (e : Kind) (i j : A) : A :=
  match e with
  | ar _ _ => i*j | s0 | s1 => i | u0 | u1 => 1
def G (e : Kind) (p i j k : A) :=
  match e with
  | ar _ _ => j+p*(1+k)
  | s0 | s1 => 1+p*j*(1+k)
  | u0 | u1 => 1+p*k*(i-1)*(1+j)
def D (e : Kind) (p i j k : A) :=
  let g := G e p i j k
  match e with
  | ar a b => (if a then i else 1+i)*(if b then j else g)
  | s0 | s1 => (1+i*j)*g
  | u0 | u1 => g
def branches (e : Kind) (p i j k : A) :=
  match e with
  | ar a b => [if a then 1+i else i,if b then G e p i j k else j,k]
  | s0 | s1 => [i,k]
  | u0 | u1 => [i,j,k]
def fill (e : Kind) (j : A) : List A :=
  match e with | s0 | s1 => [j] | _ => []
def E (e : Kind) (p i j k : A) := (branches e p i j k).prod
def allB (e : Kind) (p i j k : A) :=
  match e with
  | ar _ _ => i*(1+i)*k*j*G e p i j k
  | s0 | s1 => i*(1+i*j)*k*G e p i j k
  | u0 | u1 => i*j*k*G e p i j k

theorem columns {x : ℕ → A} (h : Sol e x) :
    let i := I e x
    let j := J e x
    let k := T e x
    x (off e+0) = H e j k ∧ x (off e+1) = Xv e i j*H e j k ∧
    x (off e+2) = Y e j k ∧ x (off e+3) = Zt e i j := by
  intro i j k
  have he := solve h
  rw [he _ (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide),he (off e+1) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide),
      he (off e+2) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide),he (off e+3) (by cases e with | ar aa gg => cases aa <;> cases gg <;> decide | _ => decide)]
  cases e <;> norm_num [off,V,form,seg,fac,Xv,H,Y,Zt,i,j,k]

def Bnd (e : Kind) (p i j k : A) :=
  contact8 p (H e j k) (Xv e i j * H e j k) (Y e j k) (Zt e i j)
theorem bnd (e : Kind) (p i j k : A) :
    Bnd e p i j k = allB e p i j k *
      (match e with
      | ar _ _ | s1 => i*k^4
      | s0 => i
      | u0 => k^5
      | u1 => j^4*k^5) := by
  cases e <;> norm_num [Bnd,contact8,Xv,H,Y,Zt,G,allB] <;> ring

theorem splitB (e : Kind) (p i j k : A) :
    E e p i j k * D e p i j k = allB e p i j k := by
  cases e
  case' ar aa gg => cases aa <;> cases gg
  all_goals simp only [E,branches,D,allB,List.prod_cons,List.prod_nil,ite_true,
    Bool.false_eq_true,ite_false]; ring

theorem divides (e : Kind) (p i j k u : A) (hu : D e p i j k*u = 1) :
    E e p i j k ∣ Bnd e p i j k ∧ Bnd e p i j k ∣ E e p i j k ^ 6 := by
  have hb : Bnd e p i j k ∣ (allB e p i j k)^6 := by
    rw [bnd]
    let g := G e p i j k
    refine ⟨match e with
      | ar _ _ => i^4*(1+i)^5*k*j^5*g^5
      | s0 => i^4*(1+i*j)^5*k^5*g^5
      | s1 => i^4*(1+i*j)^5*k*g^5
      | u0 => i^5*j^5*g^5
      | u1 => i^5*j*g^5,?_⟩
    cases e <;> simp only [g,allB] <;> ring
  have hD : allB e p i j k ∣ E e p i j k := by
    refine ⟨u,?_⟩
    rw [← splitB,mul_assoc,hu,mul_one]
  refine ⟨?_,hb.trans (pow_dvd_pow_of_dvd hD 6)⟩
  rw [bnd,← splitB]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

def siteP (e : Kind) (p : A) (x : ℕ → A) := D e p (I e x) (J e x) (T e x)
def br (e : Kind) (p : A) (x : ℕ → A) := branches e p (I e x) (J e x) (T e x)
def pars (e : Kind) (p : A) (x : ℕ → A) := br e p x ++ fill e (J e x)
def params (l : Site) := l.2.1.1 ++ l.2.1.2
structure Cut (α : K) (e : Kind) (p : K) (l : Site) : Prop where
  eqs : l.1.2.map (readP α) = (dep e).map (rows e X)
  branch : l.2.1.1.map (readP α) = br e (C p) X
  filler : l.2.1.2.map (readP α) = fill e (J e X)
  site : readP α l.1.1 = siteP e (C p) X
  fits : ∀ a ∈ l.1.1 :: (l.1.2 ++ (l.2.1.1 ++ l.2.1.2)), Fits 48 a
theorem Cut.par (h : Cut α e p l) : (params l).map (readP α) = pars e (C p) X := by
  rw [params,List.map_append,h.branch,h.filler];rfl
theorem Cut.len (h : Cut α e p l) : l.1.2.length = 45 ∧ (params l).length = 3 := by
  have ha := congrArg List.length h.eqs
  have hb := congrArg List.length h.par
  simp only [List.length_map,dep_len] at ha hb
  refine ⟨ha,hb.trans ?_⟩
  cases e <;> rfl
theorem map_br (f : A →+* B) (e : Kind) (p : A) (x : ℕ → A) :
    (br e p x).map f = br e (f p) (fun z => f (x z)) := by
  cases e
  case' ar aa gg => cases aa <;> cases gg
  all_goals simp [br,branches,I,J,T,shift,G]
theorem map_fill (f : A →+* B) (e : Kind) (j : A) :
    (fill e j).map f = fill e (f j) := by cases e <;> simp [fill]
theorem map_pars (f : A →+* B) (e : Kind) (p : A) (x : ℕ → A) :
    (pars e p x).map f = pars e (f p) (fun z => f (x z)) := by
  rw [pars,List.map_append,map_br,map_fill];rfl
theorem map_site (f : A →+* B) (e : Kind) (p : A) (x : ℕ → A) :
    f (siteP e p x) = siteP e (f p) (fun z => f (x z)) := by
  cases e
  case' ar aa gg => cases aa <;> cases gg
  all_goals simp [siteP,D,I,J,T,shift,G]

theorem makeCut [NumberField K] (hi : InputData σ α q) (e : Kind) (p : K) :
    ∃ l, Cut α e p l := by
  let f := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  let x : ℕ → RingP K := fun z => f (vars K z)
  have hx (z) (hz : z < 48) : x z = X z := bounded hz
  obtain ⟨h1,h2,h3⟩ := same x X hx e
  choose a hf he using fun z => write_small hi.isolated hi.primitive.2 (rows e (vars K) z)
  choose b fb eb using fun z : Small K 48 => write_small hi.isolated hi.primitive.2 z
  let r := br e (C p) (vars K)
  let t := fill e (J e (vars K))
  let d := siteP e (C p) (vars K)
  let l : Site := ((b d,(dep e).map a),(r.map b,t.map b),[])
  have hr : r.map f = br e (C p) X := by
    rw [show r = _ from rfl,map_br,show f (C p) = C p by simp [f]]
    change br _ _ x = _
    rw [br,br,h1,h2,h3]
  have ht : t.map f = fill e (J e X) := by
    rw [show t = _ from rfl,map_fill]
    change fill e (J e x) = _
    rw [h2]
  refine ⟨l,?_,?_,?_,?_,?_⟩
  · change ((dep e).map a).map (readP α) = _
    rw [List.map_map]
    exact List.map_congr_left (fun z hz => (he z).trans (inc_rows (dep_lt hz)))
  · change (r.map b).map (readP α) = _
    rw [List.map_map,← hr]
    exact List.map_congr_left (fun z _ => eb z)
  · change (t.map b).map (readP α) = _
    rw [List.map_map,← ht]
    exact List.map_congr_left (fun z _ => eb z)
  · change readP α (b d) = _
    rw [eb]
    change f (siteP _ _ _) = _
    rw [map_site,show f (C p) = C p by simp [f]]
    change siteP _ _ x = _
    rw [siteP,siteP,h1,h2,h3]
  intro z hz
  simp only [l,List.mem_cons,List.mem_append] at hz
  rcases hz with rfl|hz|hz|hz
  · exact fb _
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact hf w
  all_goals obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz;exact fb w

theorem Cut.ideal_eq [NumberField K] (cut : Cut α e p l)
    (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)) (cl : Closure α q s) :
    ideal α l.1.2 = ideal α (baseI q s (V e)) := by
  have hc {B : Type} [CommRing B] (r : RingP K →+* B) :
      ideal α l.1.2 ≤ RingHom.ker r ↔ Sol e (fun z => r (X z)) := by
    rw [below_ideal]
    constructor
    · intro h z hz
      obtain ⟨w,hw,he⟩ := List.mem_map.mp (show rows e (X : ℕ → RingP K) z ∈
        l.1.2.map (readP α) by rw [cut.eqs];exact List.mem_map.mpr ⟨z,hz,rfl⟩)
      rw [← map_rows r e X,← he]; exact h _ hw
    intro hs w hw
    obtain ⟨z,hz,he⟩ := List.mem_map.mp (show readP α w ∈ (dep e).map (rows e X) by
      rw [← cut.eqs];exact List.mem_map.mpr ⟨w,hw,rfl⟩)
    rw [RingHom.mem_ker,← he,map_rows]
    exact hs z hz
  have aux (Q : Ideal (RingP K)) :
      ideal α l.1.2 ≤ Q ↔ ideal α (baseI q s (V e)) ≤ Q := by
    have hq : RingHom.ker (Ideal.Quotient.mk Q) = Q := by
      ext;rw [RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem]
    conv_lhs => rhs; rw [← hq]
    conv_rhs => rhs; rw [← hq]
    rw [hc,equations hi hd ha cl]
  exact le_antisymm ((aux _).mpr le_rfl) ((aux _).mp le_rfl)

theorem Cut.reduced (cut : Cut α e p l) (hc : Isolates (fieldQ q) (σ α))
    (r : RingP K →+* A) :
    let x := fun z => r (X z)
    r (readP α (reducedP q l)) = E e (r (C p)) (I e x) (J e x) (T e x) := by
  intro x
  rw [reducedP,read_prod hc,cut.branch,map_list_prod,map_br];rfl

theorem boundary_value (hc : Isolates (fieldQ q) (σ α)) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (hl : degreeP (graphP q) = 4)
    (hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2)
    (r : RingP K →+* A) (hs : Sol e (fun z => r (X z))) :
    let x := fun z => r (X z)
    r (readP α (boundary q (V e))) = Bnd e (r (C p)) (I e x) (J e x) (T e x) := by
  intro x
  obtain ⟨a,b,c,d⟩ := columns hs
  rw [exact_contact hc hd hl p hg]
  simp only [(width hc hd ha e).2.2.1,contact8,map_mul,map_sub,map_add,map_pow,a,b,c,d]
  rfl

end R31SeedA65
end
