import R31T64Freeze

/-! Rings -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

structure Data [NumberField K] (σ : K →+* ℂ) (α p : K) (q : Request) (s : Spec) : Prop where
  hi : InputData σ α q
  hd : dimQ q = 3
  ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2)
  cl : Closure α q s
  hl : degreeP (graphP q) = 4
  hg : readP α (graphP q) = C p * (X 0 - 1) * (1 + X 1) + X 2

theorem Data.hw [NumberField K] (h : Data σ α p q s) : widthQ q s = 48 :=
  (Ar.coordinates h.hi.isolated h.hd h.ha).1

abbrev Z (α : K) (r : RingP K →+* A) (ps : Polys) := ideal α ps ≤ RingHom.ker r

theorem zeros {r : RingP K →+* A} {ps : Polys} :
    Z α r ps ↔ ∀ u ∈ ps, r (readP α u) = 0 :=
  below_ideal _ _ _

theorem splitBase (r : RingP K →+* A) :
    Z α r (baseI q s v) ↔ r (X (slot q v)) = 1 ∧ Z α r s.1.2 := by
  simp only [zeros,baseI,List.forall_mem_cons,read_sub,read_atom,read_one,map_sub,map_one,sub_eq_zero]

def norm (r : RingP K →+* A) (d : A) := eval₂Hom (r.comp C) (fun i : ℕ => r (X i)*d)

theorem scaleHom (r : RingP K →+* A) (d : A) (f : Poly)
    (hf : ∀ t ∈ f, t.1.length = degreeP f) :
    norm r d (readP α f) = r (readP α f) * d ^ degreeP f := by
  rw [R31Atlas59.readP,map_list_sum,map_list_sum,← List.sum_map_mul_right]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def,word_eval,map_mul,map_list_prod,List.map_map,norm,
    eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,List.prod_map_mul,List.map_const',
    List.prod_replicate,hf t ht,mul_assoc]

theorem pad (r : RingP K →+* A) (d : A) {k : ℕ} (hu : r (X k)*d = 1) (f : Poly) :
    norm r d (readP α f) = r (readP α (padAt k f)) * d ^ degreeP f := by
  rw [R31Atlas59.readP,R31Atlas59.readP,padAt,map_list_sum,map_list_sum,← List.sum_map_mul_right]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have h := degree_ge ht
  have e : r (X k)^(degreeP f-t.1.length)*d^degreeP f = d^t.1.length := by
    calc
      _ = (r (X k)*d)^(degreeP f-t.1.length)*d^t.1.length := by
        rw [mul_pow,mul_assoc,← pow_add,Nat.sub_add_cancel h]
      _ = _ := by rw [hu,one_pow,one_mul]
  simp only [Function.comp_def,word_eval,map_mul,map_list_prod,List.map_map,norm,eval₂Hom_C,
    eval₂Hom_X',RingHom.comp_apply,List.prod_map_mul,List.map_const',List.prod_replicate,
    List.map_append,List.map_replicate,List.prod_append,map_pow]
  rw [← e];ring

theorem moveBase (cl : Closure α q s) (r : RingP K →+* A) (d : A)
    (hu : r (X (slot q w))*d = 1) :
    Z α (norm r d) (baseI q s w) ↔ Z α r s.1.2 := by
  rw [splitBase,show norm r d (X (slot q w)) = 1 by simpa [norm] using hu,eq_self,true_and,zeros,zeros]
  have hd := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hu)
  exact forall_congr' fun f => forall_congr' fun hf => by
    rw [scaleHom r d f (cl.1 _ hf).1.2]
    exact (hd.pow _).mul_left_eq_zero

theorem extend (hc : Isolates (fieldQ q) (σ α)) (r : RingP K →+* A)
    {n : ℕ} {ps : Polys} {u : Poly} (fu : Fits n u) (fp : ∀ t ∈ ps, Fits n t)
    (hz : Z α r ps) (hu : IsUnit (r (readP α u))) :
    ∃ t : RingP K →+* A, Z α t (inverseEq (fieldQ q) u n :: ps) ∧
      (∀ c, t (C c) = r (C c)) ∧ ∀ j < n, t (X j) = r (X j) := by
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  let t := eval₂Hom (r.comp C) (fun j : ℕ => if j = n then a else r (X j))
  have co (c) : t (C c) = r (C c) := by simp [t]
  have xx (j) (hj : j < n) : t (X j) = r (X j) := by simp [t,hj.ne]
  refine ⟨t,zeros.mpr ?_,co,xx⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl|h
  · rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,
      read_congr t r co xx fu,show t (X n) = a by simp [t],ha,sub_self]
  rw [read_congr t r co xx (fp f h)]
  exact zeros.mp hz f h

theorem fitRows (h : Frame α q s w l) : ∀ f ∈ l.1.2, Fits (widthQ q s) f :=
  fun _ hf => h.ambient _ (List.mem_cons_of_mem _ (List.mem_append_left _ hf))

theorem fitH (h : Frame α q s w l) : Fits (widthQ q s) l.1.1 :=
  h.ambient _ List.mem_cons_self

theorem fitPar (h : Frame α q s w l) : ∀ f ∈ l.2.1.1 ++ l.2.1.2, Fits (widthQ q s) f :=
  fun _ hf => h.ambient _ (List.mem_cons_of_mem _ (List.mem_append_right _ hf))

theorem frameEq (hc : Isolates (fieldQ q) (σ α)) (cl : Closure α q s)
    (hw : w ∈ pivots q s) (h : Frame α q s w l)
    (r : RingP K →+* A) (hu : IsUnit (r (readP α l.1.1))) :
    Z α r l.1.2 ↔ Z α r (baseI q s w) := by
  constructor
  · intro hz
    obtain ⟨t,ht,co,xx⟩ := extend hc r (fitH h) (fitRows h) hz hu
    apply zeros.mpr
    intro f hf
    rw [← read_congr t r co xx (base_fits cl hw f hf)]
    exact ht (ideal_zero (h.defineChart f hf))
  intro hz
  obtain ⟨t,ht,co,xx⟩ := extend hc r (fitH h) (base_fits cl hw) hz hu
  apply zeros.mpr
  intro f hf
  rw [← read_congr t r co xx (fitRows h f hf)]
  exact ht (ideal_zero (h.restrict f hf))

def rebase (q : Request) (v w : Pivot) (rs : Polys) :=
  subP (atom (slot q v)) unitP :: rs.map (padAt (slot q w))

structure Strip (α : K) (q : Request) (w : Pivot) (l : Site) (rs : Polys) : Prop where
  piece : ∃ a c : Polys, ∃ f : Poly, l.1.2 = a ++ f :: c ∧
    readP α f = X (slot q w) - 1 ∧ rs = a ++ c

theorem strip {rs : Polys} (hs : Strip α q w l rs) (r : RingP K →+* A)
    (d : A) (hu : r (X (slot q w))*d = 1) :
    Z α r (rebase q v w rs) ↔ r (X (slot q v)) = 1 ∧ Z α (norm r d) l.1.2 := by
  have hd := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hu)
  obtain ⟨a,c,f,eq,hf,rfl⟩ := hs.piece
  have h (g : Poly) : norm r d (readP α g) = 0 ↔ r (readP α (padAt (slot q w) g)) = 0 := by
    rw [pad r d hu]; exact (hd.pow _).mul_left_eq_zero
  have z : norm r d (readP α f) = 0 := by rw [hf,map_sub,map_one,sub_eq_zero];simpa [norm] using hu
  simp only [zeros,rebase,eq,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    read_sub,read_atom,read_one,map_sub,map_one,sub_eq_zero,(h f).mp z,true_and,h]

theorem rebaseEq [NumberField K] {rs : Polys} (h : Data σ α p q s) (hw : w ∈ pivots q s)
    (hf : Frame α q s w l) (hs : Strip α q w l rs)
    (r : RingP K →+* A) (d : A) (hu : r (X (slot q w))*d = 1)
    (hn : IsUnit (norm r d (readP α l.1.1))) :
    Z α r (rebase q v w rs) ↔ Z α r (baseI q s v) := by
  rw [strip hs r d hu,frameEq h.hi.isolated h.cl hw hf _ hn,moveBase h.cl r d hu,splitBase]

theorem reset (r : RingP K →+* A) {ps : Polys} {a : Poly} {f : RingP K}
    (hz : Z α r ps) (hf : f ∈ ideal α (a :: ps)) : r (readP α a) ∣ r f := by
  obtain ⟨x,y,hy,he⟩ := (cons_ideal _ _ _ _).mp hf
  exact ⟨r x,by rw [he,map_add,map_mul,RingHom.mem_ker.mp (hz hy),add_zero,mul_comm]⟩

theorem liftDvd {ps : Polys} {a : Poly} {f : RingP K}
    (hf : Ideal.Quotient.mk (ideal α ps) (readP α a) ∣ Ideal.Quotient.mk (ideal α ps) f) :
    f ∈ ideal α (a :: ps) := by
  obtain ⟨z,hz⟩ := hf
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine (cons_ideal _ _ _ _).mpr ⟨x,_,?_,show f = x*readP α a + (f-x*readP α a) by ring⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,hz,mul_comm,sub_self]

end R31Transport64
end

/-! Contact -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

theorem minor [NumberField K] (h : Data σ α p q s)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (av : Ar.available τ α q s v)
    (r : RingP K →+* A) (hz : Z α r (baseI q s v))
    {a b c : ℕ} (ha : a < widthQ q s) (hb : b < widthQ q s) (hc : c < widthQ q s)
    (e : U τ α q s a * U τ α q s b = U τ α q s c * U τ α q s (slot q v)) :
    r (X a)*r (X b) = r (X c) := by
  rcases av with he|⟨t,pt,_⟩
  · have e1 : (1:A) = 0 := (map_one r).symm.trans (hz he)
    let := subsingleton_of_zero_eq_one e1.symm
    exact Subsingleton.elim _ _
  let z := (X ⟨a,ha⟩ * X ⟨b,hb⟩ - X ⟨c,hc⟩ : Small K (widthQ q s))
  have ez : inc z = X a * X b - X c := by simp [z,inc]
  have nz : finiteMap t _ z = 0 := by
    change t (inc z) = 0
    rw [ez,map_sub,map_mul,sub_eq_zero]
    apply mul_right_cancel₀ (pow_ne_zero 2 pt.hu)
    rw [sq,mul_mul_mul_comm,pt.norm a ha,pt.norm b hb,mul_assoc (t (X c)) _ _ |>.symm,
      pt.norm c hc,e]
  have h0 := RingHom.mem_ker.mp (hz ((saturated h.hi ht h.cl pt.valid pt.hu pt.co pt.norm).2 z nz))
  rwa [ez,map_sub,map_mul,sub_eq_zero] at h0

def Mut (a b : A) : Prop := a ∣ b ∧ b ∣ a

theorem Mut.mul {a b c d : A} (x : Mut a b) (y : Mut c d) : Mut (a*c) (b*d) :=
  ⟨mul_dvd_mul x.1 y.1,mul_dvd_mul x.2 y.2⟩

theorem times {a : A} (b : A) (ha : IsUnit a) : Mut (a*b) b :=
  ⟨by obtain ⟨c,hc⟩ := ha.exists_right_inv;exact ⟨c,by rw [mul_right_comm,hc,one_mul]⟩,
    dvd_mul_left _ _⟩

theorem contact [NumberField K] (h : Data σ α p q s)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (av : Ar.available τ α q s v)
    (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (r t : RingP K →+* A) (d : A) (hu : r (X (slot q w))*d = 1)
    (hz : Z α r (baseI q s v)) (co : ∀ c, t (C c) = r (C c))
    (xx : ∀ k < widthQ q s, t (X k) = r (X k)*d) :
    Mut (t (readP α (boundary q w))) (r (readP α (boundary q v))) := by
  obtain ⟨va,vb⟩ := pivot_bound hv
  obtain ⟨wa,wb⟩ := pivot_bound hw
  have m (i) (hi : i < dimQ q+1) :
      r (X (slot q (w.1,v.2)))*r (X (slot q (v.1,i))) = r (X (slot q (w.1,i))) := by
    apply minor h ht av r hz (slot_lt wa vb) (slot_lt va hi) (slot_lt wa hi)
    rw [show slot q v = slot q (v.1,v.2) from rfl]
    simp only [U,atT,column h.hi.isolated wa vb,column h.hi.isolated va hi,
      column h.hi.isolated wa hi,column h.hi.isolated va vb,map_mul]
    ring
  let y := r (X (slot q (w.1,v.2)))*d
  have uy : IsUnit y := IsUnit.of_mul_eq_one (r (X (slot q (v.1,w.2)))) (by
    rw [show y = _ from rfl,mul_right_comm,m _ wb];exact hu)
  have eq (i) (hi : i < 4) :
      t (X (slot q (w.1,i))) = y*r (X (slot q (v.1,i))) := by
    have h1 : i < dimQ q+1 := h.hd.symm ▸ hi
    rw [xx _ (slot_lt wa h1),← m _ h1,mul_right_comm]
  simp only [exact_contact h.hi.isolated h.hd h.hl p h.hg,contact8,map_mul,map_pow,map_add,
    map_sub,co,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  exact (show Mut (contact8 (r (C p)) (y*r (X (slot q (v.1,0)))) (y*r (X (slot q (v.1,1))))
    (y*r (X (slot q (v.1,2)))) (y*r (X (slot q (v.1,3)))))
    (contact8 (r (C p)) (r (X (slot q (v.1,0)))) (r (X (slot q (v.1,1))))
    (r (X (slot q (v.1,2)))) (r (X (slot q (v.1,3))))) from by
      rw [common_scalar];exact times _ (uy.pow 8))

def guard (q : Request) (w : Pivot) (l : Site) (u : Poly) :=
  mulP (fieldQ q) (atom (slot q w)) (mulP (fieldQ q) (padAt (slot q w) l.1.1) u)

structure Lift (α : K) (q : Request) (s : Spec) (v w : Pivot) (l b : Site) (u : Poly) : Prop where
  rows : ∃ rs, Strip α q w l rs ∧ b.1.2 = rebase q v w rs
  codim : b.1.2.length + dimQ q = widthQ q s
  params : (b.2.1.1 ++ b.2.1.2).length = dimQ q
  ambient : ∀ f ∈ b.1.1 :: (b.1.2 ++ (b.2.1.1 ++ b.2.1.2)), Fits (widthQ q s) f
  site : readP α b.1.1 = readP α (guard q w l u) * readP α (frameJ q s b)
  branches : ∀ {R : Type} [CommRing R] (r : RingP K →+* R) (d : R),
    r (X (slot q w))*d = 1 → IsUnit (r (readP α u)) →
    Mut (r (readP α (reducedP q b))) (norm r d (readP α (reducedP q l)))

theorem guards {u : Poly} (hc : Isolates (fieldQ q) (σ α)) (z : Lift α q s v w l b u)
    (r : RingP K →+* A) {rs : Polys} (hz : Z α r (inverseEq (fieldQ q) b.1.1 (widthQ q s)::rs)) :
    IsUnit (r (X (slot q w))) ∧ IsUnit (r (readP α (padAt (slot q w) l.1.1))) ∧
    IsUnit (r (readP α u)) ∧ IsUnit (r (readP α (frameJ q s b))) := by
  have h := zeros.mp hz _ List.mem_cons_self
  rw [inverseEq,read_sub,read_mul hc,read_one,read_atom,map_sub,map_mul,map_one,sub_eq_zero] at h
  have us := IsUnit.of_mul_eq_one _ h
  rw [z.site,guard,read_mul hc,read_atom,read_mul hc,map_mul,map_mul,map_mul,
    IsUnit.mul_iff,IsUnit.mul_iff,IsUnit.mul_iff] at us
  exact ⟨us.1.1,us.1.2.1,us.1.2.2,us.2⟩

theorem liftEq [NumberField K] {u : Poly} (h : Data σ α p q s)
    (hw : w ∈ pivots q s) (hf : Frame α q s w l) (z : Lift α q s v w l b u)
    (r : RingP K →+* A) {ps : Polys} (hz : Z α r (inverseEq (fieldQ q) b.1.1 (widthQ q s)::ps)) :
    Z α r b.1.2 ↔ Z α r (baseI q s v) := by
  obtain ⟨ud,uh,_⟩ := guards h.hi.isolated z r hz
  obtain ⟨d,hd⟩ := ud.exists_right_inv
  obtain ⟨rs,hs,he⟩ := z.rows
  rw [he]
  exact rebaseEq h hw hf hs r d hd (by rw [pad r d hd];exact uh.mul ((IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hd)).pow _))

theorem frame [NumberField K] {u : Poly} (h : Data σ α p q s)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (av : Ar.available τ α q s v)
    (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (hf : Strong α q s w l) (z : Lift α q s v w l b u) :
    Frame α q s v b ∧ readP α (reducedP q b)^6 ∈ ideal α (boundary q v :: siteI q s v b) := by
  have hc := h.hi.isolated
  let R := ideal α (siteI q s v b)
  let r := Ideal.Quotient.mk R
  have hz : Z α r (siteI q s v b) := fun _ e => Ideal.Quotient.eq_zero_iff_mem.mpr e
  have hb : Z α r (baseI q s v) := zeros.mpr fun _ e => zeros.mp hz _ (List.mem_cons_of_mem _ e)
  obtain ⟨ud,uh,uu,_⟩ := guards hc z r hz
  obtain ⟨d,hd⟩ := ud.exists_right_inv
  have hn : IsUnit (norm r d (readP α l.1.1)) := by
    rw [pad r d hd];exact uh.mul ((IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hd)).pow _)
  have bs := (moveBase h.cl r d hd).mpr ((splitBase r).mp hb).2
  obtain ⟨t,ts,co,xx⟩ := extend hc _ (fitH hf.1.frame) (base_fits h.cl hw) bs hn
  have cb := contact h ht av hv hw r t d hd hb (fun c => by simp [co,norm])
    (fun k hk => by rw [xx k hk];simp [norm])
  have br := z.branches r d hd uu
  have ee : t (readP α (reducedP q l)) = norm r d (readP α (reducedP q l)) := by
    rw [reducedP,read_prod hc,map_list_prod,map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun _ e =>
      read_congr t _ co xx (fitPar hf.1.frame _ (List.mem_append_left _ e)) _)
  rw [← ee] at br
  have e1 := reset _ ts (ideal_zero hf.1.frame.divides)
  have e6 := reset _ ts hf.2
  rw [map_pow] at e6
  have pow6 : readP α (reducedP q b)^6 ∈ ideal α (boundary q v :: siteI q s v b) :=
    liftDvd (by rw [map_pow];exact cb.2.trans (e6.trans (pow_dvd_pow_of_dvd br.2 6)))
  refine ⟨⟨z.codim,z.params,z.ambient,?_,?_,?_,Ideal.Quotient.eq_zero_iff_mem.mpr
    (liftDvd (br.1.trans (e1.trans cb.1))),fun _ hp hs => hp.mem_of_pow_mem 6 (hs pow6)⟩,pow6⟩
  · exact zeros.mp ((liftEq h hw hf.1.frame z r hz).mpr hb)
  · let t' := Ideal.Quotient.mk (ideal α (inverseEq (fieldQ q) b.1.1 (widthQ q s)::b.1.2))
    have hh : Z α t' (inverseEq (fieldQ q) b.1.1 (widthQ q s)::b.1.2) :=
      fun _ e => Ideal.Quotient.eq_zero_iff_mem.mpr e
    exact zeros.mp ((liftEq h hw hf.1.frame z t' hh).mp
      (zeros.mpr fun _ e => zeros.mp hh _ (List.mem_cons_of_mem _ e)))
  intro Q hQ hsub
  have hh : Z α (Ideal.Quotient.mk Q) (siteI q s v b) :=
    fun _ e => Ideal.Quotient.eq_zero_iff_mem.mpr (hsub e)
  exact ⟨_,List.mem_cons_self,fun e => (guards hc z _ hh).2.2.2.ne_zero
    (Ideal.Quotient.eq_zero_iff_mem.mpr e)⟩
end R31Transport64
end

/-! Sections -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

open R31Glue63.LocalRows

theorem jacChange (hc : Isolates (fieldQ q) (σ α))
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (a : Chart τ α q s w l i) (c : LocalRows τ α q s v b j) :
    a.J.det * c.J.det⁻¹ ∈ away j.R (tag i j) := by
  let S := away j.R (tag i j)
  have normalized : Inside j.R (c.D * c.J⁻¹) := by
    obtain ⟨hu,hv⟩ := c.etale hc cl
    have eq : c.D * c.J⁻¹ = c.M⁻¹ * Matrix.fromRows 0 (1 : Matrix (Fin (dimQ q)) _ F) := by
      rw [← Matrix.mul_nonsing_inv c.J (c.j_unit hc ht cl)]
      have e := congrArg (· * c.J⁻¹) (c.projected hc ht cl)
      rw [Matrix.fromRows_mul,Matrix.zero_mul] at e
      rw [← e]
      exact (by rw [Matrix.mul_assoc c.M c.D,← Matrix.mul_assoc c.M⁻¹ c.M,Matrix.nonsing_inv_mul c.M hu,Matrix.one_mul] :
        c.D * c.J⁻¹ = c.M⁻¹ * ((c.M * c.D) * c.J⁻¹))
    rw [eq]
    apply (c.inM.inv hv).mul
    rintro (x|x) y
    · exact j.R.zero_mem
    change (1 : Matrix (Fin (dimQ q)) (Fin (dimQ q)) F) x y ∈ j.R
    rw [Matrix.one_apply]; split <;> simp
  have change : Inside S (a.D * c.J⁻¹) := by
    let f (t) (u) := ∑ k, c.velocity t k * c.J⁻¹ k u
    have mem (t) (ht' : t < widthQ q s) (u) : f t u ∈ S := by
      let e := R31Lines60.Conormal.both (q := q) (l := b) c.frame.codim
      obtain ⟨x,hx⟩ := e.surjective ⟨t,ht'⟩
      have he : (finSumFinEquiv x).val = t := congrArg Fin.val hx
      have H := normalized x u
      rw [Matrix.mul_apply] at H
      simp only [D,Matrix.of_apply,he] at H
      exact incl _ _ H
    intro x u
    let t := (finSumFinEquiv x).val
    have hx := a.ix x
    have e : (a.D * c.J⁻¹) x u =
        (j.u/i.u) * (f t u - a.ρ (X t) * f (slot q w) u) := by
      rw [Matrix.mul_apply]
      simp only [D,Matrix.of_apply,a.vel_change c _ hx,mul_assoc,sub_mul,Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rfl
    rw [e]
    exact S.mul_mem (a.reciprocal c) (S.sub_mem (mem _ hx _)
      (S.mul_mem (a.across hc c (a.atX t hx)) (mem _ a.bound _)))
  have h := (a.inM.mono (a.across hc c)).mul change
  rw [← Matrix.mul_assoc,a.projected hc ht cl,Matrix.fromRows_mul] at h
  have g : Inside S (a.J * c.J⁻¹) := fun x y => h (.inr x) y
  simpa only [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv] using g.det

theorem sections [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (a : Chart τ α q s w l i) (c : LocalRows τ α q s v b j)
    (ha : (tag i j)⁻¹ ∈ j.R) : Test α q s v b := by
  have hc := hi.isolated
  have sub := leAway (le_refl j.R) ha
  obtain ⟨z,hz,he⟩ := a.branches hi cl c (a.reduced hi ht cl)
  have hM := jacChange hc ht cl a c
  let δ := z * (a.J.det * c.J.det⁻¹) * i.δ
  have eq : c.E = c.J.det * atT τ α (graphP q) * δ := by
    rw [he,a.oriented hi ht cl]
    unfold δ
    field_simp [(c.j_unit hc ht cl).ne_zero]
  have jac : c.ρ (readP α (factorLeft q s v b)) = c.ρ (readP α (denom q s v b))*δ := by
    rw [factorLeft,denom,read_prod hc,read_prod hc]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,read_pow hc,map_mul,
      map_pow,mul_one,c.evalP hc,c.evalM hc,c.graph hi c.point.co (fun _ _ => rfl)]
    rw [← show c.E = c.ρ (readP α (reducedP q b)) from rfl,eq]
    have e := c.quotient hc ht cl
    rw [c.detW hc] at e
    rw [y0,read_atom]
    unfold y at *
    linear_combination (atT τ α (graphP q) * δ * c.ρ (X (slot q (v.1,0))) ^ degreeP (graphP q)) * e
  refine ⟨c.frame,?_⟩
  intro f hf
  have hr : δ * atT τ α f ∈ j.R := by
    rw [show δ = _ from rfl,mul_assoc]
    exact j.R.mul_mem (j.R.mul_mem (sub hz) (sub hM)) (sub (a.across hc c (a.logRegular f hf)))
  rw [c.ringEq] at hr
  obtain ⟨x,hx⟩ := hr
  change c.ρ (inc x) = _ at hx
  exact ⟨x,by rw [← c.kernel,RingHom.mem_ker,map_sub,map_mul,map_mul,hx,jac,
    read_back hc (basic_fit hi f hf) c.point.co (c.point.backEq hc),mul_assoc,sub_self]⟩

theorem inverseTag {u : Poly} (hc : Isolates (fieldQ q) (σ α))
    (cl : Closure α q s) (a : Chart τ α q s w l i) (c : LocalRows τ α q s v b j)
    (z : Lift α q s v w l b u) : (tag i j)⁻¹ ∈ j.R := by
  obtain ⟨ud,uh,_⟩ := guards hc z c.cut (c.cut_site hc cl)
  obtain ⟨d,hd⟩ := ud.exists_right_inv
  have hD : c.cut (X (slot q w)) = i.u / j.u := by
    rw [c.cutX _ a.bound.le,c.norm _ a.bound,a.coord]
  have din : d ∈ j.R := by
    have h := c.cut_mem (X (widthQ q s))
    have h1 := zeros.mp (c.cut_site hc cl) _ List.mem_cons_self
    rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,sub_eq_zero,
      z.site,guard,read_mul hc,read_atom,read_mul hc,map_mul,map_mul,map_mul] at h1
    rw [mul_assoc,mul_assoc] at h1
    rw [ud.mul_left_cancel (hd.trans h1.symm)]
    exact j.R.mul_mem (j.R.mul_mem (c.cut_mem _) (c.cut_mem _))
      (j.R.mul_mem (c.cut_mem _) h)
  have pin : (c.cut (readP α (padAt (slot q w) l.1.1)))⁻¹ ∈ j.R := by
    have h := zeros.mp (c.cut_site hc cl) _ List.mem_cons_self
    rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,map_sub,map_mul,map_one,sub_eq_zero,
      z.site,guard,read_mul hc,read_atom,read_mul hc,map_mul,map_mul,map_mul] at h
    rw [mul_assoc,mul_assoc,mul_left_comm,mul_assoc] at h
    rw [← eq_inv_of_mul_eq_one_right h]
    exact j.R.mul_mem (c.cut_mem _) (j.R.mul_mem (c.cut_mem _) (j.R.mul_mem (c.cut_mem _) (c.cut_mem _)))
  have hc' : a.ρ (readP α l.1.1) = norm c.cut d (readP α l.1.1) := by
    apply read_congr _ _ _ _ (fitH a.frame)
    · intro x; simp [norm,c.cutC,a.point.co]
    intro k hk
    have he := hd
    rw [hD] at he
    simp only [norm,eval₂Hom_X',c.cutX k hk.le,c.norm _ hk,a.norm _ hk]
    rw [eq_inv_of_mul_eq_one_right he];field_simp [i.hu,j.hu]
  have q1 : (tag i i)⁻¹ ∈ j.R := by
    rw [a.principal,hc',pad _ d hd,mul_inv_rev,← inv_pow,← eq_inv_of_mul_eq_one_left hd]
    exact j.R.mul_mem (j.R.pow_mem (c.cut_mem _) _) pin
  have eq : (tag i j)⁻¹ = (tag i i)⁻¹ * d^i.d := by
    rw [eq_inv_of_mul_eq_one_right hd,hD,R31Resolve60.tag,R31Resolve60.tag,inv_div,inv_div,inv_div,
      div_pow];field_simp [i.hu,i.hh,j.hu]
  rw [eq]
  exact j.R.mul_mem q1 (j.R.pow_mem din _)

end R31Transport64
end

/-! Det -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

open Matrix R31Model59
abbrev Ix48 := Fin 48
abbrev Vec (F : Type) := Ix48 → F
abbrev Sq (F : Type) := Matrix Ix48 Ix48 F

def stack (T : Sq F) (x y z : Vec F) :=
  ((T.updateRow 45 x).updateRow 46 y).updateRow 47 z

theorem expansion (T : Sq F) (x y z d : Vec F) (a b c : F) :
    (stack T (x - a • d) (y - b • d) (z - c • d)).det =
    (stack T x y z).det - a * (stack T d y z).det -
      b * (stack T x d z).det - c * (stack T x y d).det := by
  have lin45 (x y z : Vec F) (k : F) :
      (stack T (x - k • d) y z).det =
        (stack T x y z).det - k * (stack T d y z).det := by
    have g (u : Vec F) : stack T u y z = (stack T x y z).updateRow 45 u := by
      ext m n;by_cases h : m = 45 <;> simp [stack,updateRow_apply,h]
    rw [g,sub_eq_add_neg,← neg_smul,det_updateRow_add,det_updateRow_smul,← g,← g,neg_mul,sub_eq_add_neg]
  have lin46 (x y z : Vec F) (k : F) :
      (stack T x (y - k • d) z).det =
        (stack T x y z).det - k * (stack T x d z).det := by
    have g (u : Vec F) : stack T x u z = (stack T x y z).updateRow 46 u := by
      ext m n;by_cases h : m = 46 <;> simp [stack,updateRow_apply,h]
    rw [g,sub_eq_add_neg,← neg_smul,det_updateRow_add,det_updateRow_smul,← g,← g,neg_mul,sub_eq_add_neg]
  have lin47 (x y z : Vec F) (k : F) :
      (stack T x y (z - k • d)).det =
        (stack T x y z).det - k * (stack T x y d).det := by
    have g (u : Vec F) : stack T x y u = (stack T x y z).updateRow 47 u := by
      ext m n;by_cases h : m = 47 <;> simp [stack,updateRow_apply,h]
    rw [g,sub_eq_add_neg,← neg_smul,det_updateRow_add,det_updateRow_smul,← g,← g,neg_mul,sub_eq_add_neg]

  have z1 (u : Vec F) : (stack T d d u).det = 0 :=
    det_zero_of_row_eq (i := 45) (j := 46) (by decide) (by simp [stack])
  have z2 (u : Vec F) : (stack T d u d).det = 0 :=
    det_zero_of_row_eq (i := 45) (j := 47) (by decide) (by simp [stack])
  have z3 (u : Vec F) : (stack T u d d).det = 0 :=
    det_zero_of_row_eq (i := 46) (j := 47) (by decide) (by simp [stack])
  simp only [lin45,lin46,lin47,z1,z2,z3,mul_zero,sub_zero]
  ring

variable [Algebra K F]

def grad (α : K) (x : ℕ → F) (g : Poly) : Vec F :=
  fun i => ev α x (partialP i.val g)

def mat (α : K) (x : ℕ → F) (rs : Polys) : Sq F :=
  Matrix.of fun i => grad α x (getP rs i.val)

theorem det (hc : Isolates (fieldQ q) (σ α)) (x : ℕ → F)
    (rs : Polys) (hn : rs.length = 48) :
    ev α x (detP (fieldQ q) (rs.map (jac 48))) = (mat α x rs).det := by
  rw [eval_det hc _ _ 48 (by simp [hn])]
  congr 1;ext i j
  simp [mat,grad,R31Model59.row,jac,getP,show i.val < rs.length by rw [hn];exact i.isLt]

theorem three (x : ℕ → F) (rs : Polys) (hn : rs.length = 45) (g h k : Poly) :
    mat α x (rs ++ [g,h,k]) = stack (mat α x rs) (grad α x g) (grad α x h) (grad α x k) := by
  ext i j
  by_cases he : i.val < 45
  · have lt : i.val < rs.length := by omega
    simp [mat,getP,stack,updateRow_apply,List.getElem?_append_left lt,show i ≠ 45 by intro h;subst i;contradiction,
      show i ≠ 46 by intro h;subst i;contradiction,show i ≠ 47 by intro h;subst i;contradiction]
  have : i = 45 ∨ i = 46 ∨ i = 47 := by
    have h : i.val = 45 ∨ i.val = 46 ∨ i.val = 47 := by omega
    exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  rcases this with rfl|rfl|rfl <;>
    simp [mat,stack,updateRow_apply,getP,hn]

def coeff (α : K) (x : ℕ → F) (k : ℕ) (f : Poly) :=
  (degreeP f : F)*ev α x (padAt k f)*(x k)⁻¹

def adj (α : K) (x : ℕ → F) (k : ℕ) (f : Poly) :=
  grad α x (padAt k f) - coeff α x k f • grad α x (atom k)

open TrivSqZeroExt

theorem act (x y : ℕ → F) (hy : ∀ j, 48 ≤ j → y j = 0) (f : Poly) :
    dotProduct (grad α x f) (fun i => y i.val) = (ev α (tangent x y) f).snd :=
  (differential α x y hy f).symm

def jetInv (a b : F) : DualNumber F := ⟨a⁻¹,-(a⁻¹*a⁻¹*b)⟩

theorem jetOne (x y : ℕ → F) {k : ℕ} (hk : x k ≠ 0) :
    tangent x y k * jetInv (x k) (y k) = 1 := by
  apply TrivSqZeroExt.ext
  · change (tangent x y k).fst * (x k)⁻¹ = 1
    rw [tangent_fst,mul_inv_cancel₀ hk]
  rw [snd_mul,tangent_fst,tangent_snd,smul_eq_mul,op_smul_eq_mul]
  change _ * (-((x k)⁻¹ * (x k)⁻¹ * y k)) + y k * (x k)⁻¹ = 0
  field_simp;ring

theorem adjZero (x y : ℕ → F) (hy : ∀ j, 48 ≤ j → y j = 0) {k : ℕ}
    (hk : x k ≠ 0) (f : Poly)
    (ha : dotProduct (adj α x k f) (fun i => y i.val) = 0) :
    (norm (aeval (tangent x y) : RingP K →ₐ[K] DualNumber F).toRingHom
      (jetInv (x k) (y k)) (readP α f)).snd = 0 := by
  have hu : (aeval (tangent x y) : RingP K →ₐ[K] DualNumber F).toRingHom (X k) *
      jetInv (x k) (y k) = 1 := by simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        aeval_X,jetOne x y hk]
  rw [adj,sub_dotProduct,smul_dotProduct,act x y hy,act x y hy,smul_eq_mul,sub_eq_zero,
    ev_atom,tangent_snd] at ha
  rw [pad _ _ hu,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Ar.word_map,snd_mul,ha,
    tangent_base,fst_pow,snd_pow]
  rw [show (jetInv (x k) (y k)).fst = (x k)⁻¹ from rfl,
    show (jetInv (x k) (y k)).snd = -((x k)⁻¹*(x k)⁻¹*y k) from rfl]
  simp only [coeff,smul_eq_mul,op_smul_eq_mul,nsmul_eq_mul]
  generalize degreeP f = n
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.pred_succ,pow_succ]
    ring

theorem kill (x : ℕ → F) (rs : Polys) (hn : rs.length = 48)
    (hc : Isolates (fieldQ q) (σ α))
    (hu : ev α x (detP (fieldQ q) (rs.map (jac 48))) ≠ 0)
    (y : ℕ → F) (hy : ∀ j, 48 ≤ j → y j = 0)
    (hz : ∀ f ∈ rs, (ev α (tangent x y) f).snd = 0) :
    ∀ i < 48, y i = 0 := by
  rw [det hc x rs hn] at hu
  intro k hk
  by_contra h
  apply hu
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i => y i.val,fun e => h (congrFun e ⟨k,hk⟩),funext fun i => ?_⟩
  change dotProduct (grad α x (getP rs i.val)) _ = 0
  rw [act x y hy]
  exact hz _ (by simp [getP,show i.val < rs.length by rw [hn];exact i.isLt])

theorem flat (x y : ℕ → F) {k : ℕ} (hk : x k ≠ 0) {f : Poly}
    (hf : ev α x (padAt k f) = 0) (hs : (ev α (tangent x y) (padAt k f)).snd = 0) :
    norm (aeval (tangent x y) : RingP K →ₐ[K] DualNumber F).toRingHom
      (jetInv (x k) (y k)) (readP α f) = 0 := by
  have hu : (aeval (tangent x y) : RingP K →ₐ[K] DualNumber F).toRingHom (X k) *
      jetInv (x k) (y k) = 1 := by simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        aeval_X,jetOne x y hk]
  rw [pad _ _ hu,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Ar.word_map,
    show ev α (tangent x y) (padAt k f) = 0 from TrivSqZeroExt.ext
      ((tangent_base _ _ _).trans hf) hs,zero_mul]

theorem nonsing [NumberField K] {rs : Polys} {a b' c : Poly} (h : Data σ α p q s)
    (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (fr : Frame α q s w l) (st : Strip α q w l rs)
    (pars : l.2.1.1 ++ l.2.1.2 = [a,b',c])
    (hn : (rebase q v w rs).length = 45)
    (x : ℕ → F) (hx : x (slot q w) ≠ 0)
    (hz : Z α (aeval x : RingP K →ₐ[K] F).toRingHom (baseI q s v))
    (hs : IsUnit (norm (aeval x : RingP K →ₐ[K] F).toRingHom (x (slot q w))⁻¹ (readP α l.1.1))) :
    let k := slot q w
    (stack (mat α x (rebase q v w rs)) (adj α x k a) (adj α x k b') (adj α x k c)).det ≠ 0 := by
  intro k he
  let R := rebase q v w rs
  let r := (aeval x : RingP K →ₐ[K] F).toRingHom
  have hr (f) : r (readP α f) = ev α x f := Ar.word_map _ _
  have hd : r (X k)*(x k)⁻¹=1 := by simp [r,k,hx]
  have hR : Z α r R := (rebaseEq h hw fr st r _ hd hs).mpr hz
  have hb := (moveBase h.cl r _ hd).mpr ((splitBase _).mp hz).2
  obtain ⟨t,ht,co,xx⟩ := extend h.hi.isolated _ (fitH fr) (base_fits h.cl hw) hb hs
  let z := fun n : ℕ => t (X n)
  have tz : (aeval z : RingP K →ₐ[K] F).toRingHom = t := by
    apply MvPolynomial.ringHom_ext
    · intro u; simp [co,norm,r]
    intro n;simp [z]
  have hs0 := fr.etale (RingHom.ker t) (RingHom.ker_isPrime _) ht
  obtain ⟨f,hf,hu⟩ := hs0
  obtain rfl := List.mem_singleton.mp hf
  rw [RingHom.mem_ker,← tz,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Ar.word_map,
    frameJ,List.append_assoc,h.hw] at hu
  obtain ⟨Y,ny,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let y := fun n => if h : n < 48 then Y ⟨n,h⟩ else 0
  have hy (n) (h : 48 ≤ n) : y n = 0 := by simp [y,Nat.not_lt.mpr h]
  have yy : (fun i : Ix48 => y i.val) = Y := by funext i;simp [y]
  have zero (g) (hg : g ∈ R) : (ev α (tangent x y) g).snd = 0 := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hg
    have hlt : i < 45 := hn ▸ (List.getElem?_eq_some_iff.mp hi).choose
    let j : Ix48 := ⟨i,by omega⟩
    have e := congrFun eq j
    rw [← act x y hy,yy]
    change (stack _ _ _ _ j) ⬝ᵥ Y = 0 at e
    have ne (n : Ix48) (hh : 45 ≤ n.val) : j ≠ n := fun e => by
      have := congrArg Fin.val e
      change i = _ at this;omega
    rw [stack,updateRow_ne (ne 47 (by decide)),updateRow_ne (ne 46 (by decide)),
      updateRow_ne (ne 45 (by decide))] at e
    change grad α x (getP R i) ⬝ᵥ Y = 0 at e
    rwa [getP,hi,Option.getD_some] at e
  let D := jetInv (x k) (y k)
  let t' := norm (aeval (tangent x y) : RingP K →ₐ[K] DualNumber F).toRingHom D
  have top : Z α t' l.1.2 := by
    have hu' : (aeval (tangent x y) : RingP K →ₐ[K] DualNumber F).toRingHom (X k)*D = 1 :=
      by simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X];exact jetOne _ _ hx
    apply ((strip (v := v) st _ D hu').mp _).2
    apply zeros.mpr
    intro f hf
    rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Ar.word_map]
    exact TrivSqZeroExt.ext ((tangent_base _ _ _).trans ((hr f).symm.trans (zeros.mp hR f hf)))
      (zero f hf)
  have bot (g) (hg : g ∈ l.2.1.1 ++ l.2.1.2) : (t' (readP α g)).snd = 0 := by
    apply adjZero x y hy hx
    rw [yy]
    rw [pars] at hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl
    · simpa [Matrix.mulVec,stack,updateRow_apply] using congrFun eq 45
    · simpa [Matrix.mulVec,stack,updateRow_apply] using congrFun eq 46
    · simpa [Matrix.mulVec,stack,updateRow_apply] using congrFun eq 47
  let y' := fun n => if n < 48 then (t' (X n)).snd else 0
  have zero' (f) (hf : f ∈ l.1.2 ++ (l.2.1.1 ++ l.2.1.2)) :
      (ev α (tangent z y') f).snd = 0 := by
    have e : ev α (tangent z y') f = t' (readP α f) := by
      rw [← Ar.word_map]
      apply read_congr (aeval (tangent z y')).toRingHom _ _ _
        (fr.ambient _ (List.mem_cons_of_mem _ hf))
      · intro u; simp [t',norm]
      intro n hl
      rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
      apply TrivSqZeroExt.ext
      · rw [tangent_fst,show z n = _ from xx n hl]
        simp only [t',norm,r,eval₂Hom_X',AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          aeval_X,fst_mul,tangent_fst];rfl
      rw [tangent_snd];simp [y',h.hw ▸ hl]
    rw [e]
    rcases List.mem_append.mp hf with hf|hf
    · rw [zeros.mp top _ hf];rfl
    exact bot _ hf
  have all := kill z _ (by rw [List.length_append,fr.params,fr.codim,h.hw]) h.hi.isolated hu y'
    (fun n hn => by simp [y',Nat.not_lt.mpr hn]) zero'
  have van (n) (hlt : n < 48) : x n * (-(x k)⁻¹ * (x k)⁻¹ * y k) + y n * (x k)⁻¹ = 0 := by
    have hh := all n hlt
    simp only [y',hlt,↓reduceIte,t',norm,eval₂Hom_X',AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,aeval_X] at hh
    change (tangent x y n * D).snd = 0 at hh
    rw [snd_mul,tangent_fst,tangent_snd,smul_eq_mul,op_smul_eq_mul] at hh
    rw [neg_mul,neg_mul]
    exact hh
  have pv := zero _ (show subP (atom (slot q v)) unitP ∈ R from List.mem_cons_self)
  rw [ev_sub,ev_atom,ev_unit,snd_sub,tangent_snd,snd_one,sub_zero] at pv
  have vx : x (slot q v)=1 := by simpa [r] using (splitBase _).mp hz |>.1
  have hlt := at_slot hv
  rw [R31Resolve60.embed_len,h.hw] at hlt
  have vk := van _ hlt
  have hk : x k ≠ 0 := hx
  rw [vx,pv] at vk
  have yk : y k = 0 := by simpa [hk] using vk
  apply ny
  rw [← yy]
  funext i
  simpa [yk,hk] using van i.val i.isLt

end R31Transport64
end

/-! Select -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

open Matrix R31Model59

theorem fitDet {m : ℕ} (hc : Isolates (fieldQ q) (σ α)) (ps : Polys)
    (hf : ∀ f ∈ ps, Fits m f) : Fits m (detP (fieldQ q) (ps.map (jac m))) := by
  have step (g : Poly) (hg : Fits m g) (n : ℕ) : Fits m (getP (jac m g) n) := by
    by_cases hn : n < m
    · simp only [getP,jac,List.getElem?_map,List.getElem?_range hn,Option.map_some,Option.getD_some]
      intro x h
      obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hh
      refine ⟨?_,(hg a ha).2⟩
      rw [cut_eq (List.mem_range.mp (List.mem_filter.mp hk).1)]
      exact fun i hi => (hg a ha).1 _ (List.mem_of_mem_eraseIdx hi)
    simp [getP,jac,List.getElem?_eq_none (show (List.range m).length ≤ n by simp;omega),Fits]
  let op := fun (l : List Minor) (a : Polys) => l.flatMap (R31Recipes58.expansion (fieldQ q) a)
  have go (xs : Polys) (hh : ∀ g ∈ xs, Fits m g) (ys : List Minor) (hy : ∀ y ∈ ys, Fits m y.1) :
      ∀ y ∈ (xs.map (jac m)).foldl op ys, Fits m y.1 := by
    induction xs generalizing ys with
    | nil => exact hy
    | cons g gs ih =>
      apply ih (fun _ h => hh _ (List.mem_cons_of_mem _ h))
      intro t ht
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp ht
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact prod_fits hc (hy _ ha) (prod_fits hc (by simp [Fits]) (step g (hh _ List.mem_cons_self) _))
  intro t ht
  obtain ⟨y,hy,ht⟩ := List.mem_flatMap.mp ht
  exact go ps hf [(unitP,List.range (ps.map (jac m)).length)] (by simp [unitP,Fits]) y hy t ht

def vals (α : K) (r : RingP K →+* A) (ps : Polys) :=
  ((ps.map (readP α)).map r).prod

inductive Four (k : ℕ) : Polys → Polys → Poly → Prop where
  | plain (a b c : Poly) : Four k [a,b,c] [padAt k a,padAt k b,padAt k c] unitP
  | one (a b c : Poly) : Four k [a,b,c] [atom k,padAt k b,padAt k c] (padAt k a)
  | two (a b c : Poly) : Four k [a,b,c] [padAt k a,atom k,padAt k c] (padAt k b)
  | three (a b c : Poly) : Four k [a,b,c] [padAt k a,padAt k b,atom k] (padAt k c)

structure Option3 (α : K) (q : Request) (s : Spec) (w : Pivot)
    (rs src out : Polys) (u : Poly) (r : RingP K →+* F) : Prop where
  recipe : Four (slot q w) src out u
  len : out.length = 3
  clean : ∀ f ∈ u :: out, Fits (widthQ q s) f
  unit : r (readP α u) ≠ 0
  good : r (readP α (detP (fieldQ q) ((rs ++ out).map (jac 48)))) ≠ 0
  eq : ∀ {R : Type} [CommRing R] (t : RingP K →+* R) (d : R),
    t (X (slot q w))*d = 1 → IsUnit (t (readP α u)) →
      ∀ n, Mut (vals α t (out.take n)) (vals α (norm t d) (src.take n))

theorem triple {R : Type} [CommRing R] (t r : RingP K →+* R)
    (a b c x y z : Poly)
    (ax : Mut (t (readP α a)) (r (readP α x)))
    (by' : Mut (t (readP α b)) (r (readP α y)))
    (cz : Mut (t (readP α c)) (r (readP α z))) (n : ℕ) :
    Mut (vals α t ([a,b,c].take n)) (vals α r ([x,y,z].take n)) := by
  match n with
  | 0 => exact ⟨dvd_refl _,dvd_refl _⟩
  | 1 => simpa [vals] using ax
  | 2 => simpa [vals] using ax.mul by'
  | _+3 => simpa [vals] using ax.mul (by'.mul cz)

theorem unchanged (r : RingP K →+* A) (d : A) {k : ℕ} (hd : r (X k)*d = 1) (a : Poly) :
    Mut (r (readP α (padAt k a))) (norm r d (readP α a)) := by
  have hu := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hd)
  rw [pad r d hd,mul_comm _ (d ^ _)]
  exact ⟨(times _ (hu.pow _)).2,(times _ (hu.pow _)).1⟩

theorem swapped (r : RingP K →+* A) (d : A) {k : ℕ} (hd : r (X k)*d = 1) (a : Poly)
    (hu : IsUnit (r (readP α (padAt k a)))) :
    Mut (r (readP α (atom k))) (norm r d (readP α a)) := by
  rw [read_atom,pad r d hd]
  exact ⟨(IsUnit.of_mul_eq_one _ hd).dvd,(hu.mul
    ((IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hd)).pow _)).dvd⟩

theorem select [NumberField K] {rs : Polys} (h : Data σ α p q s) (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (fr : Frame α q s w l) (st : Strip α q w l rs)
    (hn : (rebase q v w rs).length = 45)
    (r : RingP K →+* F) (hx : r (X (slot q w)) ≠ 0)
    (hz : Z α r (baseI q s v))
    (hs : IsUnit (norm r (r (X (slot q w)))⁻¹ (readP α l.1.1))) :
    ∃ out u, Option3 α q s w (rebase q v w rs) (l.2.1.1 ++ l.2.1.2) out u r := by
  let : Algebra K F := (r.comp C).toAlgebra
  let x := fun n : ℕ => r (X n)
  have ex : (aeval x : RingP K →ₐ[K] F).toRingHom = r := by
    apply MvPolynomial.ringHom_ext
    · intro a; change aeval x (C a) = _;rw [aeval_C];rfl
    intro n; change aeval x (X n) = _;rw [aeval_X]
  have evr (f : Poly) : r (readP α f) = ev α x f :=
    (DFunLike.congr_fun ex _).symm.trans (Ar.word_map _ _)
  obtain ⟨a,b',c,pars⟩ : ∃ a b' c, l.2.1.1 ++ l.2.1.2 = [a,b',c] := by
    have len := fr.params.trans h.hd
    generalize l.2.1.1 ++ l.2.1.2 = L at *
    match L with
    | [a,b',c] => exact ⟨a,b',c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  let k := slot q w
  let R := rebase q v w rs
  have hk := at_slot hw
  rw [R31Resolve60.embed_len] at hk
  have fp := fitPar fr
  rw [pars] at fp
  have fa := (pad_shape hk (fp a (by simp))).1
  have fb := (pad_shape hk (fp b' (by simp))).1
  have fc := (pad_shape hk (fp c (by simp))).1
  have fd : Fits (widthQ q s) (atom k) := by simp [Fits,atom,k,hk]
  let P := padAt k
  let D := atom k
  let B := fun u v w => r (readP α (detP (fieldQ q) ((R ++ [u,v,w]).map (jac 48))))
  have eb (u v w) : B u v w = (stack (mat α x R) (grad α x u) (grad α x v) (grad α x w)).det := by
    unfold B
    rw [evr,det h.hi.isolated x _ (by simp [R,hn]),three x R hn]
  have non := nonsing h hv hw fr st pars hn x hx (by rw [ex];exact hz) (by rw [ex];exact hs)
  dsimp only [adj] at non
  rw [expansion,← eb,← eb,← eb,← eb] at non
  have nz (f : Poly) {z : F} (e : coeff α x k f * z ≠ 0) :
      r (readP α (P f)) ≠ 0 ∧ z ≠ 0 := by
    rw [evr]
    exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul e)),right_ne_zero_of_mul e⟩
  rw [pars]
  by_cases h0 : B (P a) (P b') (P c) = 0
  · by_cases h1 : coeff α x k a * B D (P b') (P c) = 0
    · by_cases h2 : coeff α x k b' * B (P a) D (P c) = 0
      · have h3 : coeff α x k c * B (P a) (P b') D ≠ 0 := by
          intro e;exact non (by rw [h0,h1,h2,e];ring)
        obtain ⟨hu,hj⟩ := nz _ h3
        refine ⟨[P a,P b',D],P c,.three _ _ _,rfl,?_,hu,hj,fun t d hd un => triple t _ _ _ _ _ _ _
          (unchanged _ _ hd _) (unchanged _ _ hd _) (swapped _ _ hd _ un)⟩
        simp only [List.forall_mem_cons]
        exact ⟨fc,fa,fb,fd,by simp⟩
      obtain ⟨hu,hj⟩ := nz _ h2
      refine ⟨[P a,D,P c],P b',.two _ _ _,rfl,?_,hu,hj,fun t d hd un => triple t _ _ _ _ _ _ _
        (unchanged _ _ hd _) (swapped _ _ hd _ un) (unchanged _ _ hd _)⟩
      simp only [List.forall_mem_cons]
      exact ⟨fb,fa,fd,fc,by simp⟩
    obtain ⟨hu,hj⟩ := nz _ h1
    refine ⟨[D,P b',P c],P a,.one _ _ _,rfl,?_,hu,hj,fun t d hd un => triple t _ _ _ _ _ _ _
      (swapped _ _ hd _ un) (unchanged _ _ hd _) (unchanged _ _ hd _)⟩
    simp only [List.forall_mem_cons]
    exact ⟨fa,fd,fb,fc,by simp⟩
  refine ⟨[P a,P b',P c],unitP,.plain _ _ _,rfl,?_,by rw [read_one,map_one];exact one_ne_zero,h0,
    fun t d hd _ => triple t _ _ _ _ _ _ _ (unchanged _ _ hd _) (unchanged _ _ hd _) (unchanged _ _ hd _)⟩
  simp only [List.forall_mem_cons]
  exact ⟨by simp [unitP,Fits],fa,fb,fc,by simp⟩

end R31Transport64
end

/-! Move -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

theorem prepareAt [NumberField K] {rs : Polys} (h : Data σ α p q s) (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (seed : Seed α q s w l) (r : RingP K →+* F) (hx : r (X (slot q w)) ≠ 0)
    (hz : Z α r (baseI q s v))
    (hs : norm r (r (X (slot q w)))⁻¹ (readP α l.1.1) ≠ 0) :
    Strip α q w l rs → ∃ b u, Lift α q s v w l b u ∧ r (readP α b.1.1) ≠ 0 ∧
      b.1.2 = rebase q v w rs ∧
      Four (slot q w) (l.2.1.1 ++ l.2.1.2) (b.2.1.1 ++ b.2.1.2) u := by
  intro st
  have fr := seed.1.1.frame
  obtain ⟨g,t,f,et,ef,rfl⟩ := st.piece
  let rs := g ++ t
  let R := rebase q v w rs
  have hn : R.length = 45 := by
    have e := fr.codim
    rw [et,h.hd,h.hw] at e
    simp only [List.length_append,List.length_cons] at e
    simp only [R,rebase,rs,List.length_cons,List.length_map,List.length_append];omega
  obtain ⟨out,u,o⟩ := select h hv hw fr st hn r hx hz (isUnit_iff_ne_zero.mpr hs)
  let n := l.2.1.1.length
  let J := detP (fieldQ q) ((R ++ out).map (jac 48))
  let H := mulP (fieldQ q) (guard q w l u) J
  let b : Site := ((H,R),(out.take n,out.drop n),[])
  have eq : b.2.1.1 ++ b.2.1.2 = out := List.take_append_drop _ _
  have eJ : frameJ q s b = J := by
    rw [frameJ,List.append_assoc,eq,h.hw]
  have hc := h.hi.isolated
  have er : readP α b.1.1 = readP α (guard q w l u) * readP α (frameJ q s b) := by
    rw [eJ];exact read_mul hc _ _
  have hk := at_slot hw
  rw [R31Resolve60.embed_len] at hk
  have fg : ∀ a ∈ R ++ out, Fits (widthQ q s) a := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · rcases List.mem_cons.mp ha with rfl|ha
      · exact base_fits h.cl hv _ List.mem_cons_self
      obtain ⟨c,he,rfl⟩ := List.mem_map.mp ha
      exact (pad_shape hk (fitRows fr _ (by
        rw [et];rcases List.mem_append.mp he with e|e
        · exact List.mem_append_left _ e
        exact List.mem_append_right _ (List.mem_cons_of_mem _ e)))).1
    exact o.clean _ (List.mem_cons_of_mem _ ha)
  refine ⟨b,u,⟨⟨rs,st,rfl⟩,by change R.length + _ = _;rw [hn,h.hd,h.hw],
    by rw [eq,o.len,h.hd],?_,er,?_⟩,?_,rfl,by rw [eq];exact o.recipe⟩
  · rw [eq]
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · have fJ : Fits (widthQ q s) J := by
        unfold J; rw [h.hw] at fg ⊢;exact fitDet hc _ fg
      exact prod_fits hc (prod_fits hc (by simp [Fits,atom,hk])
        (prod_fits hc (pad_shape hk (fitH fr)).1 (o.clean _ List.mem_cons_self))) fJ
    exact fg _ ha
  · intro A _ t' d hd hu
    have hh := o.eq t' d hd hu n
    rw [show n = _ from rfl,List.take_left] at hh
    rw [reducedP,reducedP,read_prod hc,read_prod hc,map_list_prod,map_list_prod]
    exact hh
  rw [er,eJ,guard,read_mul hc,read_atom,read_mul hc,map_mul,map_mul,map_mul]
  rw [pad r _ (mul_inv_cancel₀ hx)] at hs
  exact mul_ne_zero (mul_ne_zero hx (mul_ne_zero (left_ne_zero_of_mul hs) o.unit)) o.good

theorem prepare [NumberField K] (h : Data σ α p q s) (hv : v ∈ pivots q s) (hw : w ∈ pivots q s)
    (seed : Seed α q s w l) (r : RingP K →+* F) (hx : r (X (slot q w)) ≠ 0)
    (hz : Z α r (baseI q s v))
    (hs : norm r (r (X (slot q w)))⁻¹ (readP α l.1.1) ≠ 0) :
    ∃ b u, Lift α q s v w l b u ∧ r (readP α b.1.1) ≠ 0 := by
  obtain ⟨f,hf,ef⟩ := List.mem_map.mp seed.2
  obtain ⟨g,t,et⟩ := List.append_of_mem hf
  obtain ⟨b,u,z,ne,_⟩ := prepareAt (rs := g ++ t) h hv hw seed r hx hz hs ⟨g,t,f,et,ef,rfl⟩
  exact ⟨b,u,z,ne⟩

theorem localRows [NumberField K] (hi : InputData σ α q)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (cl : Closure α q s)
    (av : Ar.available τ α q s v) (fr : Frame α q s v b)
    (Q : Ideal (RingP K)) (hq : Q.IsPrime) (sub : ideal α (baseI q s v) ≤ Q)
    (hn : readP α b.1.1 ∉ Q) : ∃ j, Nonempty (LocalRows τ α q s v b j) := by
  rcases av with he|⟨r,pt,_,pick⟩
  · exact ((Ideal.ne_top_iff_one Q).mp hq.ne_top (sub he)).elim
  have hs : r (readP α b.1.1) ≠ 0 := by
    obtain ⟨y,hy⟩ := on_width (α := α) (fitH fr)
    rw [← hy] at hn ⊢
    exact fun e => hn (sub ((saturated hi ht cl pt.valid pt.hu pt.co pt.norm).2 y e))
  obtain ⟨ψ,a,hk,_,inv⟩ := pick b (fitH fr) hs
  have ne := right_ne_zero_of_mul_eq_one inv
  let u := U τ α q s (slot q v)
  let n := degreeP b.1.1 + 1
  let j : Patch F := ⟨reg ψ (widthQ q s+1),u,1,ψ (readP α b.1.1)*u^n,n,a.hu,
    one_ne_zero,mul_ne_zero ne (pow_ne_zero _ a.hu)⟩
  exact ⟨j,⟨⟨ψ,a,fr,rfl,rfl,mul_div_cancel_right₀ _ (pow_ne_zero _ a.hu),hk,Nat.lt_succ_self _⟩⟩⟩

theorem transport [NumberField K] (h : Data σ α p q s)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v) : Move α q s := by
  intro v hv Q hQ sub w hw hn seeds
  let G := FractionRing (RingP K ⧸ Q)
  let a := algebraMap (RingP K ⧸ Q) G
  let r := a.comp (Ideal.Quotient.mk Q)
  have ker : RingHom.ker r = Q := by
    ext x
    rw [RingHom.mem_ker,show r = _ from rfl,RingHom.comp_apply,
      map_eq_zero_iff a (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  have hx : r (X (slot q w)) ≠ 0 := by rw [Ne,← RingHom.mem_ker,ker];exact hn
  have hz : Z α r (baseI q s v) := by rw [Z,ker];exact sub
  let t := norm r (r (X (slot q w)))⁻¹
  have bs : Z α t (baseI q s w) := (moveBase h.cl r _ (mul_inv_cancel₀ hx)).mpr ((splitBase r).mp hz).2
  obtain ⟨l,sd,hs⟩ := seeds (RingHom.ker t) (RingHom.ker_isPrime _) bs
  obtain ⟨b,u,z,ne⟩ := prepare h hv hw sd r hx hz hs
  have nb : readP α b.1.1 ∉ Q := by rw [← ker];exact ne
  obtain ⟨fr,pow6⟩ := frame h ht (av v hv) hv hw sd.1 z
  obtain ⟨i,⟨src⟩⟩ := realize h.hi ht h.cl (av w hw) sd.1.1 (RingHom.ker_isPrime t) bs hs
  obtain ⟨j,⟨dst⟩⟩ := localRows h.hi ht h.cl (av v hv) fr Q hQ sub nb
  exact ⟨b,⟨sections h.hi ht h.cl src dst (inverseTag h.hi.isolated h.cl src dst z),pow6⟩,nb⟩

end R31Transport64
end

/-! Apply -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

theorem arSix [NumberField K] (h : Data σ α p q s)
    {a : Bool} {k : R31Corner63.Omit} (o : R31Corner63.OrderedSite α p a k l) :
    readP α (reducedP q l)^6 ∈ ideal α (boundary q (1,0) :: siteI q s (1,0) l) := by
  let Q := ideal α (siteI q s (1,0) l)
  let r := Ideal.Quotient.mk Q
  have hc := h.hi.isolated
  have hsite : Z α r (siteI q s (1,0) l) := fun _ he => Ideal.Quotient.eq_zero_iff_mem.mpr he
  have hb : Z α r (baseI q s (1,0)) :=
    zeros.mpr fun _ he => zeros.mp hsite _ (List.mem_cons_of_mem _ he)
  have he := RingHom.mem_ker.mp (hb (R31Corner63.contact h.hi h.hd h.ha h.cl p h.hl h.hg a k))
  have inv := zeros.mp hsite _ List.mem_cons_self
  rw [inverseEq,read_sub,read_mul hc,read_atom,read_one,o.site,map_sub,map_one,map_mul,sub_eq_zero] at inv
  let E := readP α (reducedP q l)
  let T := R31Corner63.cut a k (C p) (X 5) (X 6) (X 0)
  let x := r (X (widthQ q s))
  have e : E = (R31Corner63.params a k (C p) (X 5) (X 6) (X 0)).prod := by
    unfold E
    rw [reducedP,read_prod hc,o.pars]
  rw [← e,map_sub,sub_eq_zero,map_mul,map_mul] at he
  have dv : r (X 5-1) ∣ r E := by
    cases a
    · have u : IsUnit (r T) := IsUnit.of_mul_eq_one x inv
      unfold T at u
      simp only [R31Corner63.cut,Bool.false_eq_true,ite_false,map_mul] at u
      exact (IsUnit.mul_iff.mp u).1.dvd
    rw [e,R31Corner63.params,List.prod_cons,map_mul]
    exact dvd_mul_right _ _
  obtain ⟨y,hy⟩ := dv
  apply liftDvd
  change r (readP α (boundary q (1,0))) ∣ r (E^6)
  rw [map_pow,he]
  refine ⟨x*y*(r E)^4,?_⟩
  change _ = r E * (r (X 5-1)*r T) * _
  calc
    _ = (r E)^4*r E*(r (X 5-1)*y)*(r T*x) := by rw [← hy,show r T*x=1 from inv];ring
    _ = _ := by ring

theorem seedsAr [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : Ar.available τ α q s (1,0)) :
    Avoid α (baseI q s (1,0)) (Seed α q s (1,0)) := by
  intro Q hQ _
  obtain ⟨a,k,hn⟩ := R31Corner63.choose_open hp Q hQ
  obtain ⟨l,o,_,i,_,z,hk,_⟩ :=
    R31Corner63.localFrame h.hi h.hd h.ha h.cl p hp h.hl h.hg hj ht av a k
  obtain ⟨c⟩ := repad z hk (degreeP l.1.1+1) (by omega)
  refine ⟨l,⟨⟨c.test h.hi,arSix h o⟩,?_⟩,by rw [o.site];exact hn⟩
  rw [o.rows,(Ar.coordinates h.hi.isolated h.hd h.ha).2.2.1]
  refine List.mem_map.mpr ⟨4,by decide,?_⟩
  rw [Ar.on_head (by decide)]
  simp [Ar.entry,Ar.row12,Ar.z4]

open R31Pivots63 in
theorem seedsB [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (e : Bool)
    (av : Ar.available τ α q s (R31Pivots63.V e)) :
    Avoid α (baseI q s (R31Pivots63.V e)) (Seed α q s (R31Pivots63.V e)) := by
  intro Q hQ hsub
  let r := Ideal.Quotient.mk Q
  let x := fun i : ℕ => r (X i)
  have hsol : Sol e x := (equations h.hi h.hd h.ha h.cl e r).mp fun _ he =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hsub he)
  have hw := (solve hsol).2.2
  have hp' : r (C p) ≠ 0 := (map_ne_zero_iff (r.comp C) (r.comp C).injective).mpr hp
  obtain ⟨m,hm⟩ := choose_open e (r (C p)) (I e x) (J e x) (T e x) hp'
    (left_ne_zero_of_mul (hw.symm ▸ one_ne_zero))
  obtain ⟨l,cut⟩ := makeCut h.hi e m p
  have hn : readP α l.1.1 ∉ Q := by
    intro hz
    have hh : r (readP α l.1.1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [cut.site,map_site] at hh
    exact hm hh
  rcases av with he|⟨t,pt,_,pick⟩
  · exact ((Ideal.ne_top_iff_one Q).mp hQ.ne_top (hsub he)).elim
  obtain ⟨fr,pow6⟩ := cut.frame h.hi h.hd h.ha h.cl h.hl h.hg
  have hs : t (readP α l.1.1) ≠ 0 := by
    obtain ⟨y,hy⟩ := on_width (α := α) (fitH fr)
    rw [← hy] at hn ⊢
    exact fun e => hn (hsub ((saturated h.hi ht h.cl pt.valid pt.hu pt.co pt.norm).2 y e))
  obtain ⟨ψ,b,hk,_,inv⟩ := pick l (fitH fr) hs
  rw [h.hw] at inv
  have sol := (equations h.hi h.hd h.ha h.cl e ψ).mp
    (saturated h.hi ht h.cl b.valid b.hu b.co b.norm).1
  have jac := cut.jac h.hi.isolated h.hd h.ha h.hl h.hg sol inv
  obtain ⟨_,_,_,ax,ay,at'⟩ := point_values h.hi.isolated h.hd h.ha ht b
  have test : Test α q s (R31Pivots63.V e) l := by
    refine ⟨fr,?_⟩
    intro f hf
    have hr := regular h.hd b h.hg hj ax ay at' f hf
    rw [← show widthQ q s + 1 = 49 by rw [h.hw]] at hr
    obtain ⟨z,hz⟩ := hr
    change ψ (inc z) = _ at hz
    exact ⟨z,by rw [← hk,RingHom.mem_ker,map_sub,map_mul,map_mul,hz,jac,
      read_back h.hi.isolated (basic_fit h.hi f hf) b.co (b.backEq h.hi.isolated),mul_assoc,sub_self]⟩
  refine ⟨l,⟨⟨test,pow6⟩,?_⟩,hn⟩
  rw [cut.eqs,(width h.hi.isolated h.hd h.ha e).2.2.2]
  refine List.mem_map.mpr ⟨off e+3,by cases e <;> decide,?_⟩
  cases e <;> norm_num [off,R31Pivots63.rows,R31Pivots63.form,seg,fac,L]

def More : List ℕ := [10,18,20,21,34,42,44,7,11,19]

theorem force [NumberField K] (h : Data σ α p q s)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (av : Ar.available τ α q s v)
    {Q : Ideal (RingP K)} (hQ : Q.IsPrime) (sub : ideal α (baseI q s v) ≤ Q)
    (n a b c : ℕ) (hn : n<48) (ha : a<48) (hb : b<48) (hc : c<48)
    (e : U τ α q s n ^ 2 = U τ α q s a * (U τ α q s b - (if c=0 then 0 else U τ α q s c))) :
    X n ∉ Q → X a ∉ Q := by
  intro ne he
  rcases av with empty|⟨r,pt,_⟩
  · exact ((Ideal.ne_top_iff_one Q).mp hQ.ne_top (sub empty)).elim
  let y := fun i : ℕ => R31Pivots63.vars K i
  let z := y n^2-y a*(y b - (if c=0 then 0 else y c))
  have ez : inc z = X n^2-X a*(X b-(if c=0 then 0 else X c)) := by
    by_cases h0 : c = 0 <;> simp [z,y,inc,R31Pivots63.vars,Ar.idx,min_eq_left (by omega : n ≤ 47),min_eq_left (by omega : a ≤ 47),
      min_eq_left (by omega : b ≤ 47),min_eq_left (by omega : c ≤ 47),h0]
  have zz : r (inc z) = 0 := by
    rw [ez,map_sub,map_pow,map_mul,map_sub,sub_eq_zero]
    apply mul_right_cancel₀ (pow_ne_zero 2 pt.hu)
    rw [← mul_pow,pt.norm n (by rw [h.hw];exact hn),sq (U τ α q s (slot q v)),mul_mul_mul_comm,
      pt.norm a (by rw [h.hw];exact ha),sub_mul,pt.norm b (by rw [h.hw];exact hb),e]
    split <;> simp [pt.norm c (by rw [h.hw];exact hc)]
  have hz : inc z ∈ Q := by
    have sat := (saturated h.hi ht h.cl pt.valid pt.hu pt.co pt.norm).2
    rw [h.hw] at sat
    exact sub (sat z zz)
  rw [ez] at hz
  apply ne
  apply hQ.mem_of_pow_mem 2
  let A : RingP K := X a*(X b-(if c=0 then 0 else X c))
  have hm : A ∈ Q := Q.mul_mem_right _ he
  have H : X n^2-A+A ∈ Q := Q.add_mem hz hm
  rwa [sub_add_cancel] at H

theorem forced [NumberField K] (h : Data σ α p q s)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (av : Ar.available τ α q s v)
    {Q : Ideal (RingP K)} (hQ : Q.IsPrime) (sub : ideal α (baseI q s v) ≤ Q)
    (mem : slot q v ∈ Family ++ More) : X 4 ∉ Q ∨ X 47 ∉ Q := by
  have hv : X (slot q v) ∉ Q := by
    have e := sub (gen α (show subP (atom (slot q v)) unitP ∈ baseI q s v from List.mem_cons_self))
    rw [read_sub,read_atom,read_one] at e
    exact fun z => (Ideal.ne_top_iff_one Q).mp hQ.ne_top (by simpa using Q.sub_mem z e)
  have step := force h ht av hQ sub
  have Uv := R31Pivots63.Uval h.hi.isolated h.hd h.ha τ
  have s5 : X 5 ∉ Q → X 4 ∉ Q := step 5 4 29 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 5 (by decide),Uv 4 (by decide),Uv 29 (by decide),aux12,Ar.z4];ring)
  have s6 : X 6 ∉ Q → X 4 ∉ Q := step 6 4 10 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 6 (by decide),Uv 4 (by decide),Uv 10 (by decide),aux12,Ar.z4];ring)
  have s8 : X 8 ∉ Q → X 4 ∉ Q := step 8 4 10 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 8 (by decide),Uv 4 (by decide),Uv 10 (by decide),aux12,Ar.z4];ring)
  have s9 : X 9 ∉ Q → X 4 ∉ Q := step 9 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 9 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s16 : X 16 ∉ Q → X 4 ∉ Q := step 16 4 10 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 16 (by decide),Uv 4 (by decide),Uv 10 (by decide),aux12,Ar.z4];ring)
  have s17 : X 17 ∉ Q → X 4 ∉ Q := step 17 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 17 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s28 : X 28 ∉ Q → X 4 ∉ Q := step 28 4 29 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 28 (by decide),Uv 4 (by decide),Uv 29 (by decide),aux12,Ar.z4];ring)
  have s30 : X 30 ∉ Q → X 4 ∉ Q := step 30 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 30 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s32 : X 32 ∉ Q → X 4 ∉ Q := step 32 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 32 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s40 : X 40 ∉ Q → X 4 ∉ Q := step 40 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 40 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s35 : X 35 ∉ Q → X 47 ∉ Q := step 35 47 31 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 35 (by decide),Uv 47 (by decide),Uv 31 (by decide),aux12,Ar.z4];ring)
  have s43 : X 43 ∉ Q → X 47 ∉ Q := step 43 47 31 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 43 (by decide),Uv 47 (by decide),Uv 31 (by decide),aux12,Ar.z4];ring)
  have s10 : X 10 ∉ Q → X 6 ∉ Q := step 10 6 22 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 10 (by decide),Uv 6 (by decide),Uv 22 (by decide),aux12,Ar.z4];ring)
  have s18 : X 18 ∉ Q → X 6 ∉ Q := step 18 6 22 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 18 (by decide),Uv 6 (by decide),Uv 22 (by decide),aux12,Ar.z4];ring)
  have s20 : X 20 ∉ Q → X 6 ∉ Q := step 20 6 22 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 20 (by decide),Uv 6 (by decide),Uv 22 (by decide),aux12,Ar.z4];ring)
  have s21 : X 21 ∉ Q → X 9 ∉ Q := step 21 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 21 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s34 : X 34 ∉ Q → X 9 ∉ Q := step 34 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 34 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s42 : X 42 ∉ Q → X 9 ∉ Q := step 42 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 42 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s44 : X 44 ∉ Q → X 9 ∉ Q := step 44 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 44 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s7 : X 7 ∉ Q → X 4 ∉ Q := step 7 4 27 3 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 7 (by decide),Uv 4 (by decide),Uv 27 (by decide),Uv 3 (by decide),aux12,Ar.z4];ring)
  have s11 : X 11 ∉ Q → X 6 ∉ Q := step 11 6 39 15 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 11 (by decide),Uv 6 (by decide),Uv 39 (by decide),Uv 15 (by decide),aux12,Ar.z4];ring)
  have s19 : X 19 ∉ Q → X 6 ∉ Q := step 19 6 39 15 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 19 (by decide),Uv 6 (by decide),Uv 39 (by decide),Uv 15 (by decide),aux12,Ar.z4];ring)
  simp only [Family,More,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (e|e|e|e|e|e|e|e|e|e|e|e)|(e|e|e|e|e|e|e|e|e|e) <;> rw [e] at hv
  · exact Or.inl (s5 hv)
  · exact Or.inl (s6 hv)
  · exact Or.inl (s8 hv)
  · exact Or.inl (s9 hv)
  · exact Or.inl (s16 hv)
  · exact Or.inl (s17 hv)
  · exact Or.inl (s28 hv)
  · exact Or.inl (s30 hv)
  · exact Or.inl (s32 hv)
  · exact Or.inl (s40 hv)
  · exact Or.inr (s35 hv)
  · exact Or.inr (s43 hv)
  · exact Or.inl (s6 (s10 hv))
  · exact Or.inl (s6 (s18 hv))
  · exact Or.inl (s6 (s20 hv))
  · exact Or.inl (s9 (s21 hv))
  · exact Or.inl (s9 (s34 hv))
  · exact Or.inl (s9 (s42 hv))
  · exact Or.inl (s9 (s44 hv))
  · exact Or.inl (s7 hv)
  · exact Or.inl (s6 (s11 hv))
  · exact Or.inl (s6 (s19 hv))

theorem fromTwelve [NumberField K] (h : Data σ α p q s) (move : Move α q s)
    (seeds : ∀ w ∈ pivots q s, slot q w ∈ R31Pivots63.Inc.sites →
      Avoid α (baseI q s w) (Seed α q s w)) (v) (hv : v ∈ pivots q s) :
    Avoid α (baseI q s v) (Strong α q s v) := by
  intro Q hQ sub
  obtain ⟨n,hn,ne⟩ := R31Pivots63.Inc.twelve h.hi h.hd h.ha h.cl hv Q hQ sub
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length h.ha
  have lt : n < 48 := by
    have bound : ∀ i ∈ R31Pivots63.Inc.sites, i < 48 := by decide
    exact bound n hn
  let w := (n/4,n%4)
  have hw : w ∈ pivots q s := by
    rw [pivots,h.hd,len]
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show n/4 < 12 by omega),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (show n%4 < 3+1 by omega),rfl⟩⟩
  have e : slot q w = n := by simp only [slot,w,h.hd];omega
  exact move _ hv Q hQ sub w hw (by rw [e];exact ne) (seeds w hw (by rwa [e]))

def Wider (α : K) (q : Request) := ∀ s : Spec,
  (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
  s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) → Closure α q s → Move α q s ∧
  (∀ v ∈ pivots q s, slot q v ∈ Family ++ More ++ [4,39,47] →
    Avoid α (baseI q s v) (Strong α q s v)) ∧
  ((∀ w ∈ pivots q s, slot q w ∈ R31Pivots63.Inc.sites →
      Avoid α (baseI q s w) (Seed α q s w)) →
    ∀ v ∈ pivots q s, Avoid α (baseI q s v) (Strong α q s v))

theorem wide [NumberField K] (hi : InputData σ α (movingQ 1)) : Wider α (movingQ 1) := by
  let q := movingQ 1
  let p := (Moving.P : K)
  have hp : p ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  obtain ⟨F,k,t,ht,g⟩ := pivot_fields hi
  intro s fit ha cl
  have h : Data σ α p q s := ⟨hi,hd,ha,cl,hl,hg⟩
  have av := g s fit cl
  have move := transport h ht av
  have va := (Ar.coordinates hi.isolated hd ha).2.1
  have vb := fun e => (R31Pivots63.width hi.isolated hd ha e).2.1
  have sa := seedsAr h hp hj ht (av _ va)
  have sb := fun e => seedsB h hp hj ht e (av _ (vb e))
  refine ⟨move,?_,fromTwelve h move⟩
  intro v hv mem Q hQ sub
  have choose (w) (hw : w ∈ pivots q s) (hs : Avoid α (baseI q s w) (Seed α q s w))
      (e : slot q v = slot q w) : ∃ b, Strong α q s v b ∧ readP α b.1.1 ∉ Q := by
    have ne : X (slot q w) ∉ Q := by
      have z := sub (gen α (show subP (atom (slot q v)) unitP ∈ baseI q s v from List.mem_cons_self))
      rw [read_sub,read_atom,read_one,e] at z
      exact fun m => (Ideal.ne_top_iff_one Q).mp hQ.ne_top (by simpa using Q.sub_mem m z)
    exact move _ hv _ hQ sub w hw ne hs
  rcases List.mem_append.mp mem with hm|hm
  · rcases forced h ht (av _ hv) hQ sub hm with h4|h47
    · exact move _ hv Q hQ sub _ va (by rwa [(Ar.coordinates hi.isolated hd ha).2.2.1]) sa
    exact move _ hv Q hQ sub _ (vb true) (by
      rw [(R31Pivots63.width hi.isolated hd ha true).2.2.2];exact h47) (sb true)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h4|h39|h47
  · exact choose _ va sa (h4.trans (Ar.coordinates hi.isolated hd ha).2.2.1.symm)
  · exact choose _ (vb false) (sb false) (h39.trans (R31Pivots63.width hi.isolated hd ha false).2.2.2.symm)
  exact choose _ (vb true) (sb true) (h47.trans (R31Pivots63.width hi.isolated hd ha true).2.2.2.symm)

theorem consume [NumberField K] (hi : InputData σ α (movingQ 1)) : Applied α (movingQ 1) := by
  let q := movingQ 1
  obtain ⟨h,fit,eq,e,cl⟩ := one_encoding hi (movingH K q)
  let s : Spec := ((h,e),[],0)
  obtain ⟨len,hm,span⟩ := moving_span hi.isolated (moving_rank hi).1
  obtain ⟨move,cover,all⟩ := wide hi s fit (eq.trans hm) cl
  refine ⟨h,e,fit,eq,cl,move,fun v hv mem => cover _ hv
    (List.mem_append_left _ (List.mem_append_left _ mem)),?_⟩
  intro seeds
  refine ⟨movingH K q,fun z => ?_,span,h,fit,eq,e,cl,?_⟩
  · rw [z] at len;contradiction
  intro v hv Q hQ sub
  obtain ⟨b,hs,hn⟩ := all seeds _ hv Q hQ sub
  exact ⟨b,hs.1,hn⟩

theorem observedWide (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    Wider r.α (movingQ 1) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  exact wide (σ := r.σ) r.input

theorem application : Consumer := by
  intro f
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  exact consume (σ := r.σ) r.input

theorem controls : Controls := by
  refine ⟨fun p hp => ?_,?_,⟨1,0,1,by norm_num⟩,⟨1,2,0,1,0,0,1,0,0,1,1,by norm_num⟩⟩
  · simpa [R31Pivots63.G] using hp
  intro a n h e
  linear_combination -e

end R31Transport64
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}
namespace LinearAr
open R31Corner63 R31Construct62.Ar

def changed := (List.range 48).filter fun n => !(n ∈ ([4,28,16,0,8,5,6,7] : List ℕ))
def prodAt (x : ℕ → A) (n : ℕ) :=
  ([1,x 28][n/24]?.getD 0)*([1,x 16][n/12%2]?.getD 0)*
    ([x 0,1,x 8][n/4%3]?.getD 0)*([1,x 5,x 6,x 7][n%4]?.getD 0)
def pres (x : ℕ → A) :=
  (x 4 - 1) :: (changed.map (fun n => x n - prodAt x n) ++
    [x 28-x 5,x 16-x 6,x 16-x 8,x 0*(x 5-1)-x 7])

theorem count : changed.length = 40 := by decide

theorem natural {B : Type} [CommRing B] (f : A →+* B) (x : ℕ → A) :
    (pres x).map f = pres (fun n => f (x n)) := by
  simp only [pres,List.map_cons,List.map_append,List.map_map,List.map_nil,Function.comp_def,
    prodAt,map_sub,map_mul,map_one,R31Pivots63.get_map]

theorem express (x : ℕ → A) (n : ℕ) (hn : n<48)
    (a : x 28 = x 5) (b : x 16 = x 6) (c : x 16 = x 8) (d : x 0*(x 5-1) = x 7) :
    prodAt x n = Ar.entry (x 5) (x 6) (x 0) n := by
  have eq : ∀ u : Fin 48, ([1,x 5][u.val/24]?.getD 0)*([1,x 6][u.val/12%2]?.getD 0)*
      ([x 0,1,x 6][u.val/4%3]?.getD 0) =
      (row12 (x 5) (x 6) (x 0))[u.val/4]?.getD 0 := by
    intro u
    fin_cases u <;> norm_num [row12]
  rw [prodAt,a,← c,b,← d,mul_comm (x 0),Ar.entry,eq ⟨n,hn⟩]
  rfl

theorem characterize (x : ℕ → A) :
    (∀ t ∈ pres x, t = 0) ↔ ∀ n < 48, x n = Ar.entry (x 5) (x 6) (x 0) n := by
  simp only [pres,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,sub_eq_zero]
  constructor
  · rintro ⟨p,h,a,b,c,d,_⟩ n hn
    by_cases m : n ∈ changed
    · exact (h n m).trans (express x n hn a b c d)
    have m' : n ∈ ([4,28,16,0,8,5,6,7] : List ℕ) := by
      by_contra he
      exact m (List.mem_filter.mpr ⟨List.mem_range.mpr hn,by simp [he]⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m'
    rcases m' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Ar.entry,row12,z4,p,a,← c,b,← d]
    ring
  intro h
  have e : x 4 = 1 ∧ x 28 = x 5 ∧ x 16 = x 6 ∧ x 8 = x 6 ∧ x 7 = (x 5-1)*x 0 := by
    simpa [Ar.entry,row12,z4] using And.intro (h 4 (by decide)) (And.intro (h 28 (by decide))
      (And.intro (h 16 (by decide)) (And.intro (h 8 (by decide)) (h 7 (by decide)))))
  obtain ⟨p,a,b,c,d⟩ := e
  have hh : x 0*(x 5-1) = x 7 := (mul_comm _ _).trans d.symm
  refine ⟨p,?_,a,b,b.trans c.symm,hh,by simp⟩
  intro n hn
  have lt := List.mem_range.mp (List.mem_filter.mp hn).1
  rw [express x n lt a b (b.trans c.symm) hh]
  exact h n lt

theorem sameIdeal {rs : Polys} (eq : rs.map (readP α) = pres X) :
    ideal α rs = RingHom.ker (retract K) := by
  have uniform {B : Type} [CommRing B] (r : RingP K →+* B) :
      Z α r rs ↔ r.comp (retract K) = r := by
    have e : Z α r rs ↔ ∀ t ∈ pres (fun i => r (X i)), t = 0 := by
      rw [← natural r X,← eq,zeros]
      simp only [List.forall_mem_map]
    rw [e,characterize]
    have act (i) (hi : i < 48) :
        r (retract K (X i)) = Ar.entry (r (X 5)) (r (X 6)) (r (X 0)) i := by
      rw [on_head hi,Ar.entry,map_mul,R31Pivots63.get_map,R31Pivots63.get_map]
      simp only [row12,z4,List.map_cons,List.map_nil,map_mul,map_sub,map_one]
      rfl
    constructor
    · intro hs
      apply MvPolynomial.ringHom_ext
      · intro u;simp [retract]
      intro n
      rw [RingHom.comp_apply]
      by_cases lt : n < 48
      · rw [act _ lt,← hs _ lt]
      rw [(fixes K).2.2.2 _ (Nat.le_of_not_lt lt)]
    intro hs n hn
    rw [← act n hn];exact (DFunLike.congr_fun hs _).symm
  have hret : (retract K).comp (retract K) = retract K := by
    apply MvPolynomial.ringHom_ext
    · intro u;simp [retract]
    intro n
    rw [RingHom.comp_apply]
    by_cases hn : n < 48
    · rw [on_head hn,Ar.entry,map_mul,R31Pivots63.get_map,R31Pivots63.get_map]
      obtain ⟨h5,h6,h0,_⟩ := fixes K
      simp only [row12,z4,List.map_cons,List.map_nil,map_mul,map_sub,map_one,h5,h6,h0]
    rw [(fixes K).2.2.2 _ (Nat.le_of_not_lt hn),(fixes K).2.2.2 _ (Nat.le_of_not_lt hn)]
  refine le_antisymm ((uniform _).mpr hret) ?_
  let r := Ideal.Quotient.mk (ideal α rs)
  have e := (uniform r).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change r f = 0
  rw [← e,RingHom.comp_apply,RingHom.mem_ker.mp hf,map_zero]

theorem write [NumberField K] (h : Data σ α p q s) :
    ∃ rs : Polys, rs.map (readP α) = pres X ∧ ∀ f ∈ rs, Fits 48 f := by
  choose b fb eb using fun z : Small K 48 => write_small h.hi.isolated h.hi.primitive.2 z
  let f := (rename (Fin.val : Fin 48 → ℕ) (R := K)).toRingHom
  let x := fun n => f (R31Pivots63.vars K n)
  have hx (n) (hn : n<48) : x n = X n := R31Pivots63.bounded hn
  have e : pres x = pres X := by
    have m : changed.map (fun n => x n - prodAt x n) =
        changed.map (fun n => X n - prodAt X n) := by
      apply List.map_congr_left
      intro n hn
      simp only [prodAt,hx n (List.mem_range.mp (List.mem_filter.mp hn).1),
        hx 28 (by decide),hx 16 (by decide),hx 0 (by decide),hx 8 (by decide),
        hx 5 (by decide),hx 6 (by decide),hx 7 (by decide)]
    rw [pres,m]
    simp only [pres,hx 4 (by decide),hx 28 (by decide),hx 16 (by decide),hx 0 (by decide),
      hx 8 (by decide),hx 5 (by decide),hx 6 (by decide),hx 7 (by decide)]
  refine ⟨(pres (R31Pivots63.vars K)).map b,?_,?_⟩
  · rw [List.map_map,← e,show pres x = _ from (natural f (R31Pivots63.vars K)).symm]
    exact List.map_congr_left fun z _ => eb z
  intro u hu
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
  exact fb z


theorem separate (f g : RingP K →+* A) (eq : ∀ z ∈ pres X, f z = g z)
    (e0 : f (X 0) = g (X 0)) (e5 : f (X 5) = g (X 5)) (e6 : f (X 6) = g (X 6))
    (n) (hn : n < 48) : f (X n) = g (X n) := by
  simp only [pres,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,map_sub,
    map_mul,map_one,e0,e5,e6,sub_left_inj,sub_right_inj] at eq
  obtain ⟨h4,h,h28,h16,h8,h7,_⟩ := eq
  rw [h16,sub_right_inj] at h8
  by_cases m : n ∈ changed
  · have hh := h n m
    simp only [prodAt,map_mul,R31Pivots63.get_map,List.map_cons,List.map_nil,map_one,
      h28,h16,h8,h7,e0,e5,e6,sub_left_inj] at hh
    exact hh
  have m' : n ∈ ([4,28,16,0,8,5,6,7] : List ℕ) := by
    by_contra he
    exact m (List.mem_filter.mpr ⟨List.mem_range.mpr hn,by simp [he]⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m'
  rcases m' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

open R31Model59 TrivSqZeroExt in
theorem triangular (hc : Isolates (fieldQ q) (σ α))
    (a : Bool) (k : Omit) (p : K) (hn : p ≠ 0) (rs : Polys) (hr : rs.length = 48)
    (hu : ∀ w ∈ params a k (C p) (X 5) (X 6) (X 0), w ∈ rs.map (readP α))
    (hd : ∀ z ∈ pres X, z ∈ rs.map (readP α))
    (J : Ideal (RingP K)) (hJ : J.IsPrime) :
    readP α (detP (fieldQ q) (rs.map (jac 48))) ∉ J := by
  intro hj
  let A := RingP K ⧸ J
  let π := Ideal.Quotient.mkₐ K J
  let x := fun i : ℕ => π (X i)
  have hπ : aeval x = π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  have hz : ev α x (detP (fieldQ q) (rs.map (jac 48))) = 0 := by
    rw [← word_map,hπ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hj
  obtain ⟨y,⟨i,hi,hne⟩,he⟩ := jac_zero hc x rs hr hz
  let f : RingP K →ₐ[K] DualNumber A := aeval (tangent x y)
  let g : RingP K →ₐ[K] DualNumber A := aeval (tangent x (fun _ => 0))
  have eq (b) (h : b ∈ rs.map (readP α)) : f b = g b := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact he w hw

  have e5 : f (X 5) = g (X 5) := by
    have he5 := eq _ (hu _ List.mem_cons_self)
    cases a <;> simpa [firstP] using he5
  have eY := eq _ (hu _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have eZ := eq _ (hu _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have cf (c : K) : f (C c) = g (C c) := by simp [f,g]
  have e06 : f (X 0) = g (X 0) ∧ f (X 6) = g (X 6) := by
    cases k with
    | gamma => exact ⟨eZ,eY⟩
    | ell =>
      change f (X 6) = g (X 6) at eY
      change f (X 0+C p*(1+X 6)) = g (X 0+C p*(1+X 6)) at eZ
      rw [map_add,map_mul,map_add,map_one,map_add g,map_mul g,map_add g,map_one g,eY,
        cf,add_left_inj] at eZ
      exact ⟨eZ,eY⟩
    | d =>
      change f (X 0) = g (X 0) at eY
      change f (X 0+C p*(1+X 6)) = g (X 0+C p*(1+X 6)) at eZ
      rw [map_add,map_mul,map_add,map_one,map_add g,map_mul g,map_add g,map_one g,eY,
        add_right_inj,cf] at eZ
      have u : IsUnit (g (C p)) := (isUnit_iff_ne_zero.mpr hn).map (g.toRingHom.comp C)
      exact ⟨eY,add_left_cancel (u.mul_left_cancel eZ)⟩
  obtain ⟨e0,e6'⟩ := e06

  have eqi := LinearAr.separate (K := K) (A := DualNumber A) f.toRingHom g.toRingHom (fun z h => eq z (hd z h)) e0 e5 e6' i hi
  apply hne
  simpa [f,g] using congrArg TrivSqZeroExt.snd eqi

theorem linear [NumberField K] (h : Data σ α p q s) (a : Bool) (k : Omit) :
    ∃ ps : Polys, ps.map (readP α) = params a k (C p) (X 5) (X 6) (X 0) ∧
      ∀ u ∈ ps, Fits 48 u ∧ degreeP u = 1 := by
  obtain ⟨b,hb,eb⟩ := write_coeff h.hi.primitive.2 p
  let G : Poly := atom 0 ++ [([],b),([6],b)]
  have eg : readP α G = X 0 + C p * (1+X 6) := by
    rw [show G = _ from rfl,read_append,read_atom]
    simp only [R31Atlas59.readP,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,word_eval,
      List.prod_cons,List.prod_nil,eb]
    ring
  have hg : Fits 48 G ∧ degreeP G = 1 :=
    ⟨by simp [G,Fits,atom];exact fun i j hj => hb (i,j) hj,rfl⟩
  let B := if a then subP (atom 5) unitP else atom 5
  let Y := match k with | .d => atom 0 | _ => atom 6
  let Z := match k with | .gamma => atom 0 | _ => G
  refine ⟨[B,Y,Z],?_,?_⟩
  · cases a <;> cases k <;>
      simp [B,Y,Z,params,firstP,secondP,thirdP,read_sub,read_one,read_atom,eg]
  have h0 : Fits 48 (atom 0) ∧ degreeP (atom 0) = 1 := ⟨by simp [Fits,atom],rfl⟩
  have h6 : Fits 48 (atom 6) ∧ degreeP (atom 6) = 1 := ⟨by simp [Fits,atom],rfl⟩
  simp only [List.forall_mem_cons]
  refine ⟨?_,?_,?_,by simp⟩
  · cases a <;> exact ⟨by simp [Fits,B,atom,subP,unitP,minusP],rfl⟩
  · cases k <;> first | exact h0 | exact h6
  cases k <;> first | exact h0 | exact hg

def Canon (α p : K) (q : Request) (s : Spec) (b : Site) :=
  Seed α q s (1,0) b ∧ b.1.2.map (readP α) = pres X ∧ b.2.1.2 = [] ∧
    (∀ z ∈ b.2.1.1, degreeP z = 1) ∧ ∃ a k, readP α b.1.1 = cut a k (C p) (X 5) (X 6) (X 0) ∧
      b.2.1.1.map (readP α) = params a k (C p) (X 5) (X 6) (X 0)

theorem canonical [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : Ar.available τ α q s (1,0)) :
    Avoid α (baseI q s (1,0)) (Canon α p q s) := by
  intro Q hQ _
  obtain ⟨a,k,hn⟩ := R31Corner63.choose_open hp Q hQ
  obtain ⟨l,o,_,i,_,z,hk,_⟩ :=
    R31Corner63.localFrame h.hi h.hd h.ha h.cl p hp h.hl h.hg hj ht av a k
  obtain ⟨c⟩ := repad z hk (degreeP l.1.1+1) (by omega)
  obtain ⟨rs,eq,fit⟩ := write h
  obtain ⟨ps,ep,fp⟩ := linear h a k
  let b : Site := ((l.1.1,rs),(ps,[]),[])
  have hI := (sameIdeal eq).trans (chart_kernel h.hi h.hd h.ha h.cl).1.symm
  have lr : rs.length = 45 := by simpa [pres,count] using congrArg List.length eq
  have lp : ps.length = 3 := by simpa [params] using congrArg List.length ep
  have e : readP α (reducedP q b) = readP α (reducedP q l) := by
    rw [reducedP,reducedP,read_prod h.hi.isolated,read_prod h.hi.isolated,o.pars];exact congrArg List.prod ep
  have f : Frame α q s (1,0) b := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change rs.length + _ = _;rw [lr,h.hd,h.hw]
    · change (ps ++ []).length = _;rw [List.append_nil,lp,h.hd]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact fitH (l := l) z.frame
      rw [h.hw]
      change u ∈ rs ++ (ps ++ []) at hu
      rw [List.append_nil] at hu
      exact (List.mem_append.mp hu).elim (fit u) (fun e => (fp u e).1)
    · intro u hu
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((cons_ideal _ _ _ _).mpr ⟨0,_,hI ▸ gen α (show u ∈ rs from hu),by simp⟩)
    · intro u hu
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((cons_ideal _ _ _ _).mpr ⟨0,_,hI.symm ▸ gen α hu,by simp⟩)
    · intro J hJ _
      refine ⟨_,List.mem_cons_self,?_⟩
      rw [frameJ,h.hw]
      change readP α (detP _ ((rs ++ ps ++ []).map (jac 48))) ∉ J
      rw [List.append_nil]
      exact triangular h.hi.isolated a k p hp _ (by simp [lr,lp])
        (by rw [List.map_append,ep];exact fun _ h => List.mem_append_right _ h)
        (by rw [List.map_append,eq];exact fun _ h => List.mem_append_left _ h) J hJ
    · apply Ideal.Quotient.eq_zero_iff_mem.mpr
      obtain ⟨x,y,hy,he⟩ := (cons_ideal _ _ _ _).mp (ideal_zero z.frame.divides)
      exact (cons_ideal _ _ _ _).mpr ⟨x,y,hy,by rw [e];exact he⟩
    intro J hJ hsub
    rw [e];exact z.frame.support J hJ hsub
  let r : LocalRows τ α q s (1,0) b (padPatch i (degreeP l.1.1+1)) :=
    ⟨c.ρ,c.point,f,c.coord,c.ringEq,c.principal,c.kernel,c.pad⟩
  have test := sections h.hi ht h.cl c r (c.selfInv h.hi.isolated)
  have pow6 : readP α (reducedP q b)^6 ∈ ideal α (boundary q (1,0)::siteI q s (1,0) b) :=
    by rw [e];exact arSix h o
  refine ⟨b,⟨⟨⟨test,pow6⟩,?_⟩,eq,rfl,fun z h => (fp z h).2,a,k,o.site,ep⟩,?_⟩
  · rw [(Ar.coordinates h.hi.isolated h.hd h.ha).2.2.1]
    change X 4-1 ∈ rs.map (readP α)
    rw [eq];exact List.mem_cons_self
  change readP α l.1.1 ∉ Q
  rwa [o.site]


def Exact (α p : K) (q : Request) (s : Spec) (v : Pivot) (b : Site) :=
  Strong α q s v b ∧
  ∃ l : Site, Canon α p q s l ∧ ∃ (u f : Poly) (rs : Polys),
    l.1.2 = f :: rs ∧ b.1.2 = rebase q v (1,0) rs ∧ Lift α q s v (1,0) l b u ∧
    Four 4 l.2.1.1 (b.2.1.1 ++ b.2.1.2) u

theorem atPrime [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v)
    (hv : v ∈ pivots q s) (Q : Ideal (RingP K)) (hQ : Q.IsPrime)
    (sub : ideal α (baseI q s v) ≤ Q) (ne : X 4 ∉ Q) :
    ∃ b, Exact α p q s v b ∧ readP α b.1.1 ∉ Q := by
  obtain ⟨_,hw,es,_⟩ := Ar.coordinates h.hi.isolated h.hd h.ha
  let w : Pivot := (1,0)
  let G := FractionRing (RingP K ⧸ Q)
  let a := algebraMap (RingP K ⧸ Q) G
  let r := a.comp (Ideal.Quotient.mk Q)
  have ker : RingHom.ker r = Q := by
    ext x
    rw [RingHom.mem_ker,show r = _ from rfl,RingHom.comp_apply,
      map_eq_zero_iff a (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  have hx : r (X (slot q w)) ≠ 0 := by rw [Ne,← RingHom.mem_ker,ker,show w=(1,0) from rfl,es];exact ne
  have hz : Z α r (baseI q s v) := by rw [Z,ker];exact sub
  let t := norm r (r (X (slot q w)))⁻¹
  have bs : Z α t (baseI q s w) := (moveBase h.cl r _ (mul_inv_cancel₀ hx)).mpr ((splitBase r).mp hz).2
  obtain ⟨l,sd,hs⟩ := canonical h hp hj ht (av _ hw) (RingHom.ker t) (RingHom.ker_isPrime _) bs
  obtain ⟨f,rs,efs,ef⟩ : ∃ f rs, l.1.2 = f::rs ∧ readP α f = X (slot q w) - 1 := by
    have e := sd.2.1
    rw [show w=(1,0) from rfl,es]
    cases he : l.1.2 with
    | nil => rw [he] at e; contradiction
    | cons f rs =>
      rw [he,List.map_cons,pres] at e
      exact ⟨_,_,rfl,(List.cons.inj e).1⟩
  have st : Strip α q w l rs := ⟨[],rs,f,efs,ef,rfl⟩
  obtain ⟨b,u,z,nb,he,four⟩ := prepareAt h hv hw sd.1 r hx hz hs st
  have hn : readP α b.1.1 ∉ Q := by rw [← ker];exact nb
  obtain ⟨fr,pow6⟩ := frame h ht (av v hv) hv hw sd.1.1 z
  obtain ⟨i,⟨src⟩⟩ := realize h.hi ht h.cl (av _ hw) sd.1.1.1 (RingHom.ker_isPrime t) bs hs
  obtain ⟨j,⟨dst⟩⟩ := localRows h.hi ht h.cl (av v hv) fr Q hQ sub hn
  rw [es,sd.2.2.1,List.append_nil] at four
  exact ⟨b,⟨⟨sections h.hi ht h.cl src dst (inverseTag h.hi.isolated h.cl src dst z),pow6⟩,
    l,sd,u,f,rs,efs,he,z,four⟩,hn⟩

def Twenty : List ℕ := [5,6,8,9,16,17,28,30,32,40] ++ More

theorem open4 [NumberField K] (h : Data σ α p q s)
    (ht : RingHom.ker τ = ideal α [torusEq q]) (av : Ar.available τ α q s v)
    {Q : Ideal (RingP K)} (hQ : Q.IsPrime) (sub : ideal α (baseI q s v) ≤ Q)
    (mem : slot q v ∈ Twenty) : X 4 ∉ Q := by
  have hv : X (slot q v) ∉ Q := by
    have e := sub (gen α (show subP (atom (slot q v)) unitP ∈ baseI q s v from List.mem_cons_self))
    rw [read_sub,read_atom,read_one] at e
    exact fun z => (Ideal.ne_top_iff_one Q).mp hQ.ne_top (by simpa using Q.sub_mem z e)
  have step := force h ht av hQ sub
  have Uv := R31Pivots63.Uval h.hi.isolated h.hd h.ha τ
  have s5 : X 5 ∉ Q → X 4 ∉ Q := step 5 4 29 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 5 (by decide),Uv 4 (by decide),Uv 29 (by decide),aux12,Ar.z4];ring)
  have s6 : X 6 ∉ Q → X 4 ∉ Q := step 6 4 10 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 6 (by decide),Uv 4 (by decide),Uv 10 (by decide),aux12,Ar.z4];ring)
  have s8 : X 8 ∉ Q → X 4 ∉ Q := step 8 4 10 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 8 (by decide),Uv 4 (by decide),Uv 10 (by decide),aux12,Ar.z4];ring)
  have s9 : X 9 ∉ Q → X 4 ∉ Q := step 9 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 9 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s16 : X 16 ∉ Q → X 4 ∉ Q := step 16 4 10 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 16 (by decide),Uv 4 (by decide),Uv 10 (by decide),aux12,Ar.z4];ring)
  have s17 : X 17 ∉ Q → X 4 ∉ Q := step 17 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 17 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s28 : X 28 ∉ Q → X 4 ∉ Q := step 28 4 29 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 28 (by decide),Uv 4 (by decide),Uv 29 (by decide),aux12,Ar.z4];ring)
  have s30 : X 30 ∉ Q → X 4 ∉ Q := step 30 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 30 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s32 : X 32 ∉ Q → X 4 ∉ Q := step 32 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 32 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s40 : X 40 ∉ Q → X 4 ∉ Q := step 40 4 45 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 40 (by decide),Uv 4 (by decide),Uv 45 (by decide),aux12,Ar.z4];ring)
  have s10 : X 10 ∉ Q → X 6 ∉ Q := step 10 6 22 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 10 (by decide),Uv 6 (by decide),Uv 22 (by decide),aux12,Ar.z4];ring)
  have s18 : X 18 ∉ Q → X 6 ∉ Q := step 18 6 22 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 18 (by decide),Uv 6 (by decide),Uv 22 (by decide),aux12,Ar.z4];ring)
  have s20 : X 20 ∉ Q → X 6 ∉ Q := step 20 6 22 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 20 (by decide),Uv 6 (by decide),Uv 22 (by decide),aux12,Ar.z4];ring)
  have s21 : X 21 ∉ Q → X 9 ∉ Q := step 21 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 21 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s34 : X 34 ∉ Q → X 9 ∉ Q := step 34 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 34 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s42 : X 42 ∉ Q → X 9 ∉ Q := step 42 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 42 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s44 : X 44 ∉ Q → X 9 ∉ Q := step 44 9 46 0 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 44 (by decide),Uv 9 (by decide),Uv 46 (by decide),aux12,Ar.z4];ring)
  have s7 : X 7 ∉ Q → X 4 ∉ Q := step 7 4 27 3 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 7 (by decide),Uv 4 (by decide),Uv 27 (by decide),Uv 3 (by decide),aux12,Ar.z4];ring)
  have s11 : X 11 ∉ Q → X 6 ∉ Q := step 11 6 39 15 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 11 (by decide),Uv 6 (by decide),Uv 39 (by decide),Uv 15 (by decide),aux12,Ar.z4];ring)
  have s19 : X 19 ∉ Q → X 6 ∉ Q := step 19 6 39 15 (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Uv 19 (by decide),Uv 6 (by decide),Uv 39 (by decide),Uv 15 (by decide),aux12,Ar.z4];ring)
  simp only [Twenty,More,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (e|e|e|e|e|e|e|e|e|e)|(e|e|e|e|e|e|e|e|e|e) <;> rw [e] at hv
  · exact (s5 hv)
  · exact (s6 hv)
  · exact (s8 hv)
  · exact (s9 hv)
  · exact (s16 hv)
  · exact (s17 hv)
  · exact (s28 hv)
  · exact (s30 hv)
  · exact (s32 hv)
  · exact (s40 hv)
  · exact (s6 (s10 hv))
  · exact (s6 (s18 hv))
  · exact (s6 (s20 hv))
  · exact (s9 (s21 hv))
  · exact (s9 (s34 hv))
  · exact (s9 (s42 hv))
  · exact (s9 (s44 hv))
  · exact (s7 hv)
  · exact (s6 (s11 hv))
  · exact (s6 (s19 hv))

def Result (α p : K) (q : Request) := ∀ s : Spec,
    (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
    s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) → Closure α q s →
    (∀ v ∈ pivots q s, ∀ Q : Ideal (RingP K), Q.IsPrime → ideal α (baseI q s v) ≤ Q →
      X 4 ∉ Q → ∃ b, Exact α p q s v b ∧ readP α b.1.1 ∉ Q) ∧
    (∀ v ∈ pivots q s, slot q v ∈ Twenty → Avoid α (baseI q s v) (Exact α p q s v)) ∧
    (∃ (Q : Ideal (RingP K)) (b : Site), Q.IsPrime ∧ ideal α (baseI q s (1,1)) ≤ Q ∧
      X 4 ∉ Q ∧ Exact α p q s (1,1) b ∧ readP α b.1.1 ∉ Q)

theorem deliver [NumberField K] (hi : InputData σ α (movingQ 1)) :
    Result α (Moving.P : K) (movingQ 1) := by
  let q := movingQ 1
  let p := (Moving.P : K)
  have hp : p ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  obtain ⟨F,k,t,ht,g⟩ := pivot_fields hi
  intro s fit ha cl
  have h : Data σ α p q s := ⟨hi,hd,ha,cl,hl,hg⟩
  have av := g s fit cl
  have lift := fun v hv => atPrime (v := v) h hp hj ht av hv
  refine ⟨lift,fun v hv hm Q hQ sub => lift v hv Q hQ sub (open4 h ht (av v hv) hQ sub hm),?_⟩
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length ha
  have hv : (1,1) ∈ pivots q s := by rw [pivots,len,hd];decide
  have hx : U t α q s (slot q (1,1)) ≠ 0 := by
    obtain ⟨x,_,_,u⟩ := R31Pivots63.tor_vals hi.isolated hd ht
    rw [show slot q (1,1) = 5 by simp [q,slot,hd],R31Pivots63.Uval hi.isolated hd ha t _ (by decide)]
    exact mul_ne_zero u x
  let r := eval₂Hom (t.comp C) (fun n => U t α q s n / U t α q s (slot q (1,1)))
  have sub := (saturated hi ht cl hv hx (r := r) (fun _ => by simp [r])
    (fun n _ => by rw [show r (X n) = _ from eval₂Hom_X' _ _ _];exact div_mul_cancel₀ _ hx)).1
  have prime := RingHom.ker_isPrime r
  have n := open4 h ht (av _ hv) prime sub (by rw [slot,hd];decide)
  obtain ⟨b,eb,nb⟩ := lift _ hv _ prime sub n
  exact ⟨_,b,prime,sub,n,eb,nb⟩

theorem observedExact (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    Result r.α (Moving.P : r.K) (movingQ 1) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  exact deliver (σ := r.σ) r.input
end LinearAr

theorem modified (a b c d l m n h i t : A) :
    (b-a)*l*d*i-b*c*n*t =
      b*d*(l*(i-h)-m*t) + l*d*(b*h-a*i) + b*t*(d*m-c*n) := by ring

theorem i11unit (a c l n i j t : A) (u : IsUnit ((1-a)*l))
    (ha : (1-a)*l*i-c*n*t = 0) (hb : l*(1-a)*j-a*n*t = 0) : a*i = c*j := by
  apply u.mul_left_cancel
  linear_combination a * ha - c * hb

theorem i11miss : ∃ a c l n i j t : ℚ, l*t=1 ∧ 1-a=0 ∧
    (1-a)*l*i-c*n*t=0 ∧ l*(1-a)*j-a*n*t=0 ∧ a*i ≠ c*j :=
  ⟨1,0,1,0,1,0,1,by norm_num⟩

theorem plane (p i j : K) (hp : p ≠ 0) :
    R31Pivots63.G true p i j 0 = p ∧
    R31Pivots63.D true .plain p i j 0 ≠ 0 ∧ R31Pivots63.Bnd true p i j 0 = 0 := by
  simp [R31Pivots63.bnd,R31Pivots63.D,R31Pivots63.G,hp]
end R31Transport64
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
noncomputable section
namespace R31Transport64
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open Row31 Row31.Machine Row31.Ladder R31Effective R31Expand56 R31Producer57
open R31Relations57 R31Places57 R31Walk57 R31Query57 R31Target57 R31Recipes58
open R31Atlas59 R31Resolve60 R31Construct62 MvPolynomial R31Glue63
variable {K F A : Type} [Field K] [Field F] [CommRing A]
  {α p : K} {σ : K →+* ℂ} {q : Request} {s : Spec} {v w : Pivot}
  {τ ρ : RingP K →+* F} {l b : Site} {i j : Patch F}

def Outside (Q : Ideal (RingP K)) := X 4 ∈ Q ∧ X 39 ∈ Q ∧ X 47 ∈ Q
def Guard (Q : Ideal (RingP K)) (n : ℕ) := (24 ≤ n → X (n-24) ∈ Q) ∧
  (45 ≤ n → X (n-12) ∈ Q)

open R31Pivots63.Inc in
theorem guarded [NumberField K] (hi : InputData σ α q) (hd : dimQ q = 3)
    (ha : s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2))
    (cl : Closure α q s) (hv : v ∈ pivots q s)
    (Q : Ideal (RingP K)) (hQ : Q.IsPrime) (hsub : ideal α (baseI q s v) ≤ Q) :
    ∃ z ∈ sites, X z ∉ Q ∧ Guard Q z := by
  let r := Ideal.Quotient.mk Q
  let x := fun b => r (X (R31Pivots63.Inc.pos b))
  obtain ⟨w,_,hw,hp,he⟩ := every hi hd ha cl hv r
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hsub h))
  let a := fun i => x {w with a := i}
  let b := fun i => x {w with b := i}
  let c := fun i => x {w with c := i}
  let d := fun i => x {w with d := i}
  have ua : a w.a = 1 := hw
  have ub : b w.b = 1 := hw
  have uc : c w.c = 1 := hw
  have ud : d w.d = 1 := hw
  have nz (u : Fin 2 → RingP K ⧸ Q) (i : Fin 2) (h : u i = 1) : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    fin_cases i
    · exact Or.inl (h.symm ▸ one_ne_zero)
    · exact Or.inr (h.symm ▸ one_ne_zero)
  have nc : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    have : ∀ i, c i = 1 → c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      intro i;fin_cases i <;> simp <;> intro h <;> simp [h]
    exact this _ uc
  have nd : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 ∨ d 3 ≠ 0 := by
    have : ∀ i, d i = 1 → d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 ∨ d 3 ≠ 0 := by
      intro i;fin_cases i <;> simp <;> intro h <;> simp [h]
    exact this _ ud
  simp only [corner,List.cons.injEq] at he
  have H := through _ _ _ _ _ _ _ _ _ _ _ (nz a _ ua) (nz b _ ub) nc nd he.1 he.2.1 he.2.2.1
    he.2.2.2.1 he.2.2.2.2.1

  have give (A B : Fin 2) (C : Fin 3) (D : Fin 4) (hs : R31Pivots63.Inc.pos ⟨A,B,C,D⟩ ∈ sites)
      (hn : a A*b B*c C*d D ≠ 0)
      (ga : 24 ≤ R31Pivots63.Inc.pos ⟨A,B,C,D⟩ → a 0 = 0 ∧ R31Pivots63.Inc.pos ⟨A,B,C,D⟩-24 = R31Pivots63.Inc.pos ⟨0,B,C,D⟩)
      (gb : 45 ≤ R31Pivots63.Inc.pos ⟨A,B,C,D⟩ → b 0 = 0 ∧ R31Pivots63.Inc.pos ⟨A,B,C,D⟩-12 = R31Pivots63.Inc.pos ⟨A,0,C,D⟩) :
      ∃ z ∈ sites, X z ∉ Q ∧ Guard Q z := by
    refine ⟨_,hs,fun h => hn ?_,fun ha => ?_,fun hb => ?_⟩
    · exact (hp ⟨A,B,C,D⟩).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    · rw [(ga ha).2]
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change x ⟨0,B,C,D⟩ = 0
      refine (hp ⟨0,B,C,D⟩).trans ?_
      change a 0*b B*c C*d D = 0
      rw [(ga ha).1];ring
    rw [(gb hb).2]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change x ⟨A,0,C,D⟩ = 0
    refine (hp ⟨A,0,C,D⟩).trans ?_
    change a A*b 0*c C*d D = 0
    rw [(gb hb).1];ring
  rcases H with (h|h|h|h)|⟨h,u⟩|⟨(h|h|h),u,f⟩|(h|h|⟨h,u⟩|⟨h,u⟩)
  · exact give 0 0 0 0 (by decide) h (by norm_num [R31Pivots63.Inc.pos]) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 0 1 0 2 (by decide) h (by norm_num [R31Pivots63.Inc.pos]) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 0 0 1 0 (by decide) h (by norm_num [R31Pivots63.Inc.pos]) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 0 1 2 2 (by decide) h (by norm_num [R31Pivots63.Inc.pos]) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 1 0 1 1 (by decide) h (fun _ => ⟨u,rfl⟩) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 1 1 2 2 (by decide) h (fun _ => ⟨u,rfl⟩) (fun _ => ⟨f,rfl⟩)
  · exact give 1 1 2 1 (by decide) h (fun _ => ⟨u,rfl⟩) (fun _ => ⟨f,rfl⟩)
  · exact give 1 1 2 3 (by decide) h (fun _ => ⟨u,rfl⟩) (fun _ => ⟨f,rfl⟩)
  · exact give 0 0 0 3 (by decide) h (by norm_num [R31Pivots63.Inc.pos]) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 0 1 0 3 (by decide) h (by norm_num [R31Pivots63.Inc.pos]) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 1 0 0 3 (by decide) h (fun _ => ⟨u,rfl⟩) (by norm_num [R31Pivots63.Inc.pos])
  · exact give 1 1 0 3 (by decide) h (fun _ => ⟨u,rfl⟩) (by norm_num [R31Pivots63.Inc.pos])

def Nine (α : K) (q : Request) (s : Spec) :=
  ∀ w ∈ pivots q s, slot q w ∈ ([0,14,22,29,46,45,3,15,27] : List ℕ) →
    ∀ Q : Ideal (RingP K), Q.IsPrime → ideal α (baseI q s w) ≤ Q →
      Outside Q → Guard Q (slot q w) → ∃ l, Seed α q s w l ∧ readP α l.1.1 ∉ Q

theorem suffice [NumberField K] (h : Data σ α p q s) (hp : p ≠ 0)
    (hj : readP α q.2.2.2.1.2 = C p * (X 0-1) * X 1)
    (ht : RingHom.ker τ = ideal α [torusEq q])
    (av : ∀ v ∈ pivots q s, Ar.available τ α q s v) (h9 : Nine α q s)
    (v) (hv : v ∈ pivots q s) : Avoid α (baseI q s v) (Strong α q s v) := by
  intro Q hQ sub
  have va := (Ar.coordinates h.hi.isolated h.hd h.ha).2.1
  have vb := fun e => (R31Pivots63.width h.hi.isolated h.hd h.ha e).2.1
  have m := transport h ht av v hv Q hQ sub
  by_cases a4 : X 4 ∈ Q
  case neg =>
    exact m _ va (by rwa [(Ar.coordinates h.hi.isolated h.hd h.ha).2.2.1])
      (seedsAr h hp hj ht (av _ va))
  by_cases a39 : X 39 ∈ Q
  case neg =>
    exact m _ (vb false) (by rw [(R31Pivots63.width h.hi.isolated h.hd h.ha false).2.2.2];exact a39)
      (seedsB h hp hj ht false (av _ (vb false)))
  by_cases a47 : X 47 ∈ Q
  case neg =>
    exact m _ (vb true) (by rw [(R31Pivots63.width h.hi.isolated h.hd h.ha true).2.2.2];exact a47)
      (seedsB h hp hj ht true (av _ (vb true)))
  obtain ⟨n,hn,ne,gd⟩ := guarded h.hi h.hd h.ha h.cl hv Q hQ sub
  have len : s.1.1.length = 12 := by simpa [aux12] using congrArg List.length h.ha
  have lt : n < 48 := by
    have bound : ∀ i ∈ R31Pivots63.Inc.sites, i < 48 := by decide
    exact bound n hn
  let w := (n/4,n%4)
  have hw : w ∈ pivots q s := by
    rw [pivots,h.hd,len]
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show n/4 < 12 by omega),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (show n%4 < 3+1 by omega),rfl⟩⟩
  have e : slot q w = n := by simp only [slot,w,h.hd];omega
  have hn' : slot q w ∈ ([0,14,22,29,46,45,3,15,27] : List ℕ) := by
    rw [e]
    have hs : ∀ k ∈ R31Pivots63.Inc.sites, k=4 ∨ k=39 ∨ k=47 ∨ k ∈ ([0,14,22,29,46,45,3,15,27] : List ℕ) := by decide
    rcases hs n hn with rfl|rfl|rfl|g <;> first | contradiction | exact g
  have hn : X (slot q w) ∉ Q := e.symm ▸ ne
  let G := FractionRing (RingP K ⧸ Q)
  let a := algebraMap (RingP K ⧸ Q) G
  let r := a.comp (Ideal.Quotient.mk Q)
  have ker : RingHom.ker r = Q := by
    ext x
    rw [RingHom.mem_ker,show r = _ from rfl,RingHom.comp_apply,
      map_eq_zero_iff a (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  have hx : r (X (slot q w)) ≠ 0 := by rw [Ne,← RingHom.mem_ker,ker];exact hn
  have hz : Z α r (baseI q s v) := by rw [Z,ker];exact sub
  let t := norm r (r (X (slot q w)))⁻¹
  have bs : Z α t (baseI q s w) := (moveBase h.cl r _ (mul_inv_cancel₀ hx)).mpr ((splitBase r).mp hz).2
  have keep (k : ℕ) (m : X k ∈ Q) : X k ∈ RingHom.ker t := by
    have z : r (X k) = 0 := RingHom.mem_ker.mp (ker.symm ▸ m)
    rw [RingHom.mem_ker];simp [t,norm,z]
  obtain ⟨l,sd,hs⟩ := h9 w hw hn' _ (RingHom.ker_isPrime t) bs
    ⟨keep _ a4,keep _ a39,keep _ a47⟩ (by rw [e];exact ⟨fun hn => keep _ (gd.1 hn),fun hn => keep _ (gd.2 hn)⟩)
  obtain ⟨b,u,z,ne⟩ := prepare h hv hw sd r hx hz hs
  have nb : readP α b.1.1 ∉ Q := by rw [← ker];exact ne
  obtain ⟨fr,pow6⟩ := frame h ht (av v hv) hv hw sd.1 z
  obtain ⟨i,⟨src⟩⟩ := realize h.hi ht h.cl (av w hw) sd.1.1 (RingHom.ker_isPrime t) bs hs
  obtain ⟨j,⟨dst⟩⟩ := localRows h.hi ht h.cl (av v hv) fr Q hQ sub nb
  exact ⟨b,⟨sections h.hi ht h.cl src dst (inverseTag h.hi.isolated h.cl src dst z),pow6⟩,nb⟩


def NineProblem (α : K) (q : Request) :=
  ∀ s : Spec, (∀ z ∈ s.1.1, Fits (dimQ q+1) z) →
    s.1.1.map (readP α) = aux12 (X 0) (X 1) (X 2) → Closure α q s → Nine α q s

theorem nineReduce [NumberField K] (hi : InputData σ α (movingQ 1))
    (n : NineProblem α (movingQ 1)) : LocalProblem α (movingQ 1) := by
  let q := movingQ 1
  let p := (Moving.P : K)
  have hp : p ≠ 0 := Nat.cast_ne_zero.mpr Moving.pos.ne'
  have hd := (moving_rank hi).1
  obtain ⟨hl,hg,hj⟩ := moving_graph hi
  rw [Nat.cast_one,map_one] at hg hj
  obtain ⟨F,k,t,ht,g⟩ := pivot_fields hi
  obtain ⟨h,fit,eq,e,cl⟩ := one_encoding hi (movingH K q)
  let s : Spec := ((h,e),[],0)
  obtain ⟨len,hm,span⟩ := moving_span hi.isolated (moving_rank hi).1
  have d : Data σ α p q s := ⟨hi,hd,eq.trans hm,cl,hl,hg⟩
  refine ⟨movingH K q,fun z => ?_,span,h,fit,eq,e,cl,?_⟩
  · exact (by decide : (12:ℕ) ≠ 0) (len.symm.trans (congrArg List.length z))
  intro v hv Q hQ sub
  obtain ⟨b,hs,hn⟩ := suffice d hp hj ht (g s fit cl) (n s fit d.ha cl) _ hv Q hQ sub
  exact ⟨b,hs.1,hn⟩

theorem observedNine (f : Solver) :
    let r := observed (live_request f 1)
    letI := r.fld
    NineProblem r.α (movingQ 1) → LocalProblem r.α (movingQ 1) := by
  let r := observed (live_request f 1)
  let := r.fld
  let := r.nf
  exact nineReduce (σ := r.σ) r.input
end R31Transport64
end
