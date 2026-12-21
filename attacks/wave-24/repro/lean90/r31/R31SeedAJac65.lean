import R31SeedASite65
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

theorem dual_sol [Algebra K A] (cut : Cut α e p l) (x y : ℕ → A)
    (h : Sol e x) (hy : ∀ a ∈ l.1.2, (ev α (tangent x y) a).snd = 0) :
    Sol e (tangent x y) := by
  intro z hz
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (show rows e (X : ℕ → RingP K) z ∈ l.1.2.map (readP α)
    by rw [cut.eqs];exact List.mem_map.mpr ⟨z,hz,rfl⟩)
  have eq (w : ℕ → DualNumber A) : ev α w a = rows e w z := by
    rw [← Ar.word_map,he]
    let f := (aeval w : RingP K →ₐ[K] DualNumber A).toRingHom
    change f _ = _
    rw [map_rows]
    simp [f]
  rw [← eq]
  apply TrivSqZeroExt.ext
  · rw [tangent_base,← Ar.word_map,he]
    let f := (aeval x : RingP K →ₐ[K] A).toRingHom
    change f _ = 0
    rw [map_rows]
    simpa [f] using h z hz
  · exact hy _ ha


def Pmat (e : Kind) (p : A) : Mat A :=
  match e with
  | ar _ true => !![1,0,0;0,1,p;0,0,1]
  | s0 | s1 => !![1,0,0;0,0,1;0,1,0]
  | _ => 1
def M (e : Kind) : A :=
  match e with | s0 | s1 => -1 | _ => 1
theorem Pdet (e : Kind) (p : A) : (Pmat e p).det = M e := by
  cases e
  case' ar aa gg => cases aa <;> cases gg
  all_goals simp [Pmat,M,Matrix.det_fin_three]
theorem Mne [Nontrivial A] (e : Kind) : (M e : A) ≠ 0 := by
  cases e <;> simp [M]
def vel (e : Kind) (w : ℕ → DualNumber A) : Fin 3 → A :=
  ![(I e w).snd,(J e w).snd,(T e w).snd]
theorem fstIJT (e : Kind) (x y : ℕ → A) :
    (I e (tangent x y)).fst = I e x ∧ (J e (tangent x y)).fst = J e x ∧
      (T e (tangent x y)).fst = T e x := by cases e <;> simp [I,J,T,shift]

theorem par_diff (e : Kind) (p : A) (x y : ℕ → A) :
    let w := tangent x y
    let H := Pmat e p
    let r := pars e (inl p) w
    ∀ a : Fin 3, ((r[a.val]?.getD 0) : DualNumber A).snd = (H *ᵥ vel e w) a := by
  intro w H r a
  cases e
  case' ar aa gg => cases aa <;> cases gg
  all_goals fin_cases a <;>
    norm_num [H,r,pars,br,branches,fill,Pmat,G,snd_mul,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ,vel,Matrix.one_apply]

theorem etale [IsDomain A] [Algebra K A] (hc : Isolates (fieldQ q) (σ α))
    (cut : Cut α e p l) (x : ℕ → A) (hs : Sol e x) :
    ev α x (detP (fieldQ q) ((l.1.2 ++ params l).map (jac 48))) ≠ 0 := by
  intro hz
  obtain ⟨y,⟨z,hz,hn⟩,he⟩ := Ar.jac_zero hc x _ (m := 48)
    (by rw [List.length_append,cut.len.1,cut.len.2]) hz
  have he' (a) (ha : a ∈ l.1.2 ++ (params l)) : (ev α (tangent x y) a).snd = 0 := by
    have h := he _ ha
    rw [Ar.word_map,Ar.word_map] at h
    rw [h,differential α x (fun _ => 0) (m := 48) (fun _ _ => rfl)]
    simp
  have hy := dual_sol cut x y hs (fun a ha => he' a (List.mem_append_left _ ha))
  have h0 : Sol e (tangent x (fun _ => 0)) := by
    apply dual_sol cut x _ hs
    intro a _
    rw [differential α x _ (m := 48) (fun _ _ => rfl)]
    simp
  have hv : vel e (tangent x y) = 0 := by
    by_contra hv
    apply Mne (A := A) e
    rw [← Pdet e (algebraMap K A p)]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨_,hv,funext fun a => ?_⟩
    rw [← par_diff]
    let f := (aeval (tangent x y) : RingP K →ₐ[K] DualNumber A).toRingHom
    have hp : pars e (inl (algebraMap K A p)) (tangent x y) =
        ((params l).map (readP α)).map f := by
      rw [cut.par,map_pars]
      simp [f,IsScalarTower.algebraMap_apply K A (DualNumber A),TrivSqZeroExt.algebraMap_eq_inl]
    rw [hp,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (show a.val < (params l).length by
      rw [cut.len.2];exact a.isLt)]
    change (aeval (tangent x y) (readP α _)).snd = 0
    rw [Ar.word_map]
    exact he' _ (List.mem_append_right _ (List.getElem_mem _))
  have hsol := unique hy h0
  obtain ⟨a,b,c⟩ := fstIJT e x y
  obtain ⟨d,f,g⟩ := fstIJT e x (fun _ => 0)
  have ht0 : (T e (tangent x (fun _ => 0))).snd = 0 := by
    cases e <;> simp [T]
  have hv' := hsol (TrivSqZeroExt.ext (a.trans d.symm) (by
      cases e <;> simpa [vel,I,shift] using congrFun hv 0))
    (TrivSqZeroExt.ext (b.trans f.symm) (by cases e <;> simpa [vel,J] using congrFun hv 1))
    (TrivSqZeroExt.ext (c.trans g.symm) (by rw [ht0];exact congrFun hv 2)) z hz
  exact hn (by simpa using congrArg TrivSqZeroExt.snd hv')

def Log (e : Kind) (i j k : A) : Mat A :=
  match e with
  | ar _ _ => !![k^2,0,0;0,0,-1;k*j,k*i,-(i*j)]
  | s0 => !![j,i,0;0,0,1;1,0,0]
  | s1 => !![k^2*j,k^2*i,0;0,0,-1;k,0,-i]
  | u0 => !![k^2,0,0;0,k^2,0;0,0,-1]
  | u1 => !![(k*j)^2,0,0;0,-k^2,0;0,-k,-j]

theorem log_diff (x y : ℕ → A) (h : Sol e (tangent x y)) (a : Fin 3) :
    x (off e + 0) * y (off e + (a.val+1)) - x (off e + (a.val+1)) * y (off e + 0) =
    (Log e (I e x) (J e x) (T e x) *ᵥ vel e (tangent x y)) a := by
  obtain ⟨u,v,w,z⟩ := columns h
  obtain ⟨hi,hj,hk⟩ := fstIJT e x y
  have pair (r : ℕ) (d : DualNumber A) (h : tangent x y r = d) :
      x r = d.fst ∧ y r = d.snd := ⟨by simpa using congrArg TrivSqZeroExt.fst h,
        by simpa using congrArg TrivSqZeroExt.snd h⟩
  obtain ⟨u1,u2⟩ := pair _ _ u
  obtain ⟨v1,v2⟩ := pair _ _ v
  obtain ⟨w1,w2⟩ := pair _ _ w
  obtain ⟨z1,z2⟩ := pair _ _ z
  fin_cases a
  · change x _ * y (off e + 1) - x (off e + 1) * y _ = _
    rw [u1,u2,v1,v2]
    cases e <;> simp [Log,H,Xv,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring
  · change x _ * y (off e + 2) - x (off e + 2) * y _ = _
    rw [u1,u2,w1,w2]
    cases e <;> simp [Log,H,Y,snd_mul,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring
  · change x _ * y (off e + 3) - x (off e + 3) * y _ = _
    rw [u1,u2,z1,z2]
    cases e <;> simp [Log,H,Zt,snd_mul,hi,hj,hk,Matrix.mulVec,dotProduct,vel,Fin.sum_univ_succ] <;> ring


section
variable [Algebra K F]
theorem ordered (hc : Isolates (fieldQ q) (σ α))
    (cut : Cut α e p l) (x : ℕ → F) (hs : Sol e x) :
    let pp := l.1.2.map (jac 48) ++
      ((List.range 3).map fun a => atom (off e + (a+1))).map
        (logRow (fieldQ q) 48 (atom (off e + 0)))
    let ff := (l.1.2 ++ (params l)).map (jac 48)
    (M e : F) * ev α x (detP (fieldQ q) pp) =
      (Log e (I e x) (J e x) (T e x)).det * ev α x (detP (fieldQ q) ff) := by
  intro pp ff
  let N := Ar.full α x pp
  let B := Ar.full α x ff
  have hlen : (l.1.2.map (jac 48)).length = 45 := by rw [List.length_map,cut.len.1]
  have hF : ev α x (detP (fieldQ q) ff) = B.det :=
    eval_det hc _ _ 48 (by simp [ff,cut.len.1,cut.len.2])
  have hN : ev α x (detP (fieldQ q) pp) = N.det :=
    eval_det hc _ _ 48 (by simp [pp,cut.len.1])
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hF ▸ etale hc cut x hs)
  let R := B⁻¹
  have hr : B * R = 1 := Matrix.mul_nonsing_inv B hu
  let y := vector R
  let C0 : Mat F := Matrix.of fun i a => vel e (tangent x (y a)) i
  let H := Pmat e (algebraMap K F p)
  let A0 := Log e (I e x) (J e x) (T e x)
  have top (i : ix) (hi : i.val < 45) (j : ix) : (N*R) i j = (1 : Ar.Sq F) i j := by
    rw [← hr,mul_apply,mul_apply]
    have hi' : i.val < (l.1.2.map (jac 48)).length := by omega
    simp only [N,B,Ar.full,pp,ff,Matrix.of_apply,List.map_append,List.getElem?_append_left hi']
  have hsol (a : Fin 3) : Sol e (tangent x (y a)) := by
    apply dual_sol cut x _ hs
    intro w hw
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
    have ht := (List.getElem?_eq_some_iff.mp hi).choose
    have hlt : i < 45 := cut.len.1 ▸ ht
    let j : ix := ⟨i,by omega⟩
    have hj : ff[j.val]? = some (jac 48 w) := by
      rw [show ff = _ from rfl,List.getElem?_map,List.getElem?_append_left ht,hi];rfl
    have hne : j ≠ bt a := by simp [j,bt,Fin.ext_iff];omega
    rw [show y = _ from rfl,← R31Pivots63.act x ff j w hj R,show Ar.full α x ff = B from rfl,hr,
      Matrix.one_apply,ite_eq_right hne]
  have hp : (B*R).submatrix bt bt = H*C0 := by
    ext i a
    have hpar : pars e (inl (algebraMap K F p)) (tangent x (y a)) =
        ((params l).map (readP α)).map
          (aeval (tangent x (y a)) : RingP K →ₐ[K] DualNumber F).toRingHom := by
      rw [cut.par,map_pars]
      simp [IsScalarTower.algebraMap_apply K F (DualNumber F),TrivSqZeroExt.algebraMap_eq_inl]
    have hlt : i.val < (params l).length := by rw [cut.len.2];exact i.isLt
    have hj : ff[(bt i).val]? = some (jac 48 ((params l)[i.val])) := by
      simp [ff,bt,cut.len.1,hlt]
    rw [submatrix_apply,show B = _ from rfl,R31Pivots63.act _ _ _ _ hj]
    change _ = (H *ᵥ vel e (tangent x (y a))) i
    rw [show H = _ from rfl,← par_diff,hpar,List.getElem?_map,List.getElem?_map,
      List.getElem?_eq_getElem hlt,← Ar.word_map]
    rfl
  have hn : (N*R).submatrix bt bt = A0*C0 := by
    ext i a
    have hj : pp[(bt i).val]? = some (logRow (fieldQ q) 48 (atom (off e+0))
        (atom (off e+(i.val+1)))) := by
      simp [pp,bt,List.getElem?_append_right (by rw [hlen];omega :
        (l.1.2.map (jac 48)).length ≤ 45+i.val),hlen,i.isLt]
    rw [submatrix_apply,show N = _ from rfl,actLog hc _ _ _ _ _ hj]
    exact log_diff x (y a) (hsol a) i
  have a := bottom (N*R) top
  have b := bottom (B*R) (by rw [hr];intros;rfl)
  rw [hn,Matrix.det_mul,Matrix.det_mul] at a
  rw [hp,Matrix.det_mul,Matrix.det_mul,show H = _ from rfl,Pdet] at b
  have hu' : R.det ≠ 0 := by
    have hh := congrArg Matrix.det hr
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact right_ne_zero_of_mul (hh.symm ▸ one_ne_zero)
  rw [hF,hN]
  apply mul_right_cancel₀ hu'
  rw [mul_assoc,mul_assoc _ B.det,a,b]
  change _ = A0.det * _
  ring
end

end R31SeedA65
end
