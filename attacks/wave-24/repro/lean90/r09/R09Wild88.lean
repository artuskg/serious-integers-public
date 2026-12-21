import R09Wild88Freeze

namespace Wild88

theorem twiceBit : ∀ u : k, u + u = 0 := by decide
theorem oppBit : ∀ u : k, -u = u := by decide
theorem cancelBit : ∀ u v : k, u + v = 0 → u = v := by decide

theorem normalizeRoot : RootClaim := by
  intro s b B hs hb
  have h : s = B := by omega
  exact ⟨h, congrArg (fun n : ℤ => (n : k)) h⟩

theorem normalizeFactor : FactorClaim := by
  intro a b c A B hc ha hb
  have h : c = A - B := by omega
  refine ⟨h, ?_⟩
  rw [h, Int.cast_sub, sub_eq_add_neg, oppBit]

theorem normEquation : FieldClaim := by
  intro K _ _ x b y c z hb e
  have h : x^2 = b*y^2 + b*c^2*z^2 := by linear_combination e
  rw [div_pow, h]
  field_simp
  ring

theorem normBridge : BridgeClaim := by
  intro K _ _ o x b y c z mul evenN hb hy hc hz e
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h2y := mul_ne_zero h2 hy
  have h2yc := mul_ne_zero h2y hc
  have hprod := mul_ne_zero h2yc hz
  have hn := normEquation K x b y c z hb e
  have he : Even (o (2*y*c*z)) := by
    rw [← hn]
    exact evenN _ _ (hn.symm ▸ hprod)
  refine ⟨hprod, he, ?_⟩
  obtain ⟨n, hn'⟩ := he
  rw [mul _ _ h2yc hz, mul _ _ h2y hc, mul _ _ h2 hy] at hn'
  rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add, hn', Int.cast_add, twiceBit]

section Local
variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem twiceClass (u : V) : u + u = 0 := by
  have h := congrArg (fun a : k => a • u) (twiceBit 1)
  simpa only [add_smul,one_smul,zero_smul] using h

theorem diagnostic : Diagnostic := by
  intro U T _ _ _ _ q p L hξ hc
  unfold eta
  rw [L.wa, L.wa, L.restrict, L.va, hξ, hc]
  have e : p.α + q.v p.z + (p.α + p.β + q.v p.z) =
      p.α + p.α + (q.v p.z + q.v p.z) + p.β := by abel
  rw [e, twiceBit, twiceBit, zero_add, zero_add]

variable {q : Frame V W} {p : Point V W} (L : Laws q)
include L

theorem hRight (u v z : V) : q.h u (v+z) = q.h u v + q.h u z := by
  rw [L.hs, L.ha, L.hs v, L.hs z]

theorem HRight (u v z : W) : q.H u (v+z) = q.H u v + q.H u z := by
  rw [L.Hs, L.Ha, L.Hs v, L.Hs z]

theorem hZero (u : V) : q.h u 0 = 0 := by
  have h := hRight L u 0 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem hb (u : V) : q.h u q.b = q.v u := by rw [L.hs,L.unram]

theorem normEta (ns : q.N p.s = q.m + q.b) (nξ : q.N p.ξ = q.b) :
    q.N (eta q p) = q.m := by
  unfold eta
  rw [L.Na, L.Na, L.Ni, add_zero, ns, nξ, add_left_comm, twiceClass, add_zero]

theorem projectSteinberg (inp : Tests q p) : Cross q p := by
  obtain ⟨ns,nξ,_,_,_,stein⟩ := inp
  have xy : q.H (q.i p.x) (q.i p.y) = 0 := by
    rw [L.proj, L.Ni, hZero L]
  have xs : q.H (q.i p.x) p.s = q.h p.x q.m + q.v p.x := by
    rw [L.proj, ns, hRight L, hb L]
  have xξ : q.H (q.i p.x) p.ξ = q.v p.x := by
    rw [L.proj, nξ, hb L]
  have ξy : q.H p.ξ (q.i p.y) = q.v p.y := by
    rw [L.Hs, L.proj, nξ, hb L]
  have ξξ : q.H p.ξ p.ξ = q.v q.m := by
    rw [L.diag, L.Hs, L.proj, nξ, hb L]
  have ξcz : q.H p.ξ (q.i (p.c+p.z)) = q.v p.c + q.v p.z := by
    rw [L.Hs, L.proj, nξ, hb L, L.va]
  refine ⟨xy,xs,xξ,ξy,ξξ,ξcz,?_⟩
  rw [L.Ha, HRight L, HRight L, HRight L p.ξ, HRight L p.ξ, xy, xs, xξ, ξy, ξξ,
      zero_add, add_assoc (q.h p.x q.m), twiceBit, add_zero] at stein
  apply cancelBit
  calc
    _ = q.h p.x q.m + (q.v p.y + q.H p.ξ p.s + q.v q.m) := by abel
    _ = 0 := stein

theorem symbol (inp : Tests q p) (cross : Cross q p) :
    q.h p.t q.m = q.h p.x q.m + q.v p.y + q.v p.z + q.v p.c := by
  obtain ⟨ns,nξ,_,orth,_,_⟩ := inp
  obtain ⟨_,_,_,_,ξξ,ξcz,ξs⟩ := cross
  rw [L.Ha, L.proj, normEta L ns nξ] at orth
  have h := cancelBit _ _ orth
  rw [h, eta, HRight L, HRight L, ξξ, ξcz, ξs]
  calc
    _ = q.v q.m + q.v q.m + (q.h p.x q.m + q.v p.y + q.v p.z + q.v p.c) := by abel
    _ = _ := by rw [twiceBit,zero_add]

theorem valuationT (inp : Tests q p) : q.v p.t = p.α + q.v p.z := by
  obtain ⟨_,_,hξ,_,ht,_⟩ := inp
  rw [L.wa, L.restrict, hξ] at ht
  exact cancelBit _ _ ht

theorem threeSlots (inp : Core q p) : Slots q p := by
  obtain ⟨tests,hc,parity⟩ := inp
  have symb := symbol L tests (projectSteinberg L tests)
  unfold NormBit at parity
  rw [L.va,L.va,L.va,add_assoc (q.v q.d),add_assoc (q.v q.d)] at parity
  have hd := cancelBit _ _ parity
  have ht := valuationT L tests
  refine ⟨?_,?_,?_⟩
  · rw [symb, L.ha, L.dm, zero_add, hb L, hd]
    abel
  · rw [hb L, hb L, L.va, hd, hc, ht]
    symm
    calc
      _ = q.v p.y + q.v p.y + (p.β + p.β) + (p.α + q.v p.z) := by abel
      _ = _ := by rw [twiceBit, twiceBit, zero_add, zero_add]
  · rw [hb L, hb L, hb L, L.va, ht]
    symm
    calc
      _ = q.v q.d + q.v q.d + (p.α + q.v p.z) := by abel
      _ = _ := by rw [twiceBit, zero_add]
end Local

theorem localBits : LocalClaim := by
  intro V W _ _ _ _ q p L ready
  obtain ⟨core,hs⟩ := ready
  have tests := core.1
  have hc := core.2.1
  have ns := tests.1
  have nξ := tests.2.1
  have hξ := tests.2.2.1
  have cross := projectSteinberg L tests
  have s := symbol L tests cross
  refine ⟨cross,normEta L ns nξ,?_,s,threeSlots L core⟩
  rw [diagnostic V W q p L hξ hc,hs,twiceBit]

theorem adapter : ArithmeticClaim := by
  intro K E V W _ _ _ _ _ _ _ a q p L reads tests
  have jb : a.j a.b ≠ 0 := fun h =>
    a.bn (a.j.injective (h.trans (map_zero a.j).symm))
  have sn : a.s ≠ 0 := by
    intro h
    exact jb (by rw [← a.root,h]; ring)
  have an : a.a ≠ 0 := by
    rw [a.factor]
    exact mul_ne_zero a.bn (pow_ne_zero 2 a.cn)
  have hs : 2 * a.O a.s = a.o a.b := by
    rw [two_mul, ← a.mulE _ _ sn sn, ← pow_two, a.root, a.same a.b a.bn]
  have hc : a.o a.a = a.o a.b + 2 * a.o a.c := by
    rw [a.factor, a.mulK _ _ a.bn (pow_ne_zero 2 a.cn), pow_two, a.mulK _ _ a.cn a.cn, two_mul]
  obtain ⟨sr,sbit⟩ := normalizeRoot (a.O a.s) (a.o a.b) a.B hs a.ob
  obtain ⟨cr,cbit⟩ := normalizeFactor (a.o a.a) (a.o a.b) (a.o a.c) a.A a.B hc a.oa a.ob
  obtain ⟨hα,hβ,ws,vc,vd,vy,vz⟩ := reads
  have nb := (normBridge K a.o a.x a.b a.y a.c a.z a.mulK a.evenN a.bn a.yn a.cn a.zn
    a.conic).2.2
  have ready : Ready q p := by
    refine ⟨⟨tests, ?_, ?_⟩, ?_⟩
    · rw [vc, hα, hβ, cbit]
    · unfold NormBit
      rw [L.va, L.va, L.va, vd, vy, vc, vz]
      exact nb
    · rw [ws,hβ,sbit]
  exact ⟨sn,an,sr,cr,ready,localBits V W q p L ready⟩

theorem wildFrom (loc : LocalClaim) : WildClaim := by
  intro r wr
  cases wr with
  | intro q p laws ready =>
    obtain ⟨a,b,c⟩ := (loc _ _ q p laws ready).2.2.2.2
    refine ⟨⟨a,?_,?_⟩,?_⟩
    · simpa [wildRow,corrA] using b
    · simpa [wildRow,corrB] using c
    · change q.h p.t q.m = q.h p.t q.m + q.h p.t q.b + q.h p.t q.b
      rw [add_assoc, twiceBit, add_zero]

theorem wild : WildClaim := wildFrom localBits

theorem companion : SumClaim := by
  intro ι S r ids plus cols
  obtain ⟨hX,hY,hZ,hD⟩ := cols
  have a : (∑ i ∈ S, (r i).A) = 0 := by
    rw [Finset.sum_congr (s₂ := S) rfl (fun i hi => (ids i hi).1),
      Finset.sum_add_distrib, hX, hD, zero_add]
  have b : (∑ i ∈ S, (r i).B) = ∑ i ∈ S, corrA (r i) := by
    rw [Finset.sum_congr (s₂ := S) rfl (fun i hi => (ids i hi).2.1),
      Finset.sum_add_distrib, hY, zero_add]
  have c : (∑ i ∈ S, (r i).C) = ∑ i ∈ S, corrB (r i) := by
    rw [Finset.sum_congr (s₂ := S) rfl (fun i hi => (ids i hi).2.2),
      Finset.sum_add_distrib, Finset.sum_add_distrib, hZ, hD, zero_add, zero_add]
  refine ⟨a,b,c,?_⟩
  unfold Addition at plus
  rw [Finset.sum_congr (s₂ := S) rfl plus, Finset.sum_add_distrib, Finset.sum_add_distrib,
    a,b,c,zero_add]

theorem mixedFrom (loc : LocalClaim) (global : SumClaim) : MixedClaim := by
  intro ι _ U T r disj wilds others cols
  have rows : ∀ i ∈ U ∪ T, Identities (r i) ∧ Addition (r i) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hu | ht
    · exact wildFrom loc (r i) (wilds i hu)
    · have outside : i ∉ U := fun hu => Finset.disjoint_left.mp disj hu ht
      exact others i ((Finset.mem_union.mp hi).resolve_left outside)
  exact global ι (U ∪ T) r (fun i hi => (rows i hi).1) (fun i hi => (rows i hi).2) cols

theorem mixed : MixedClaim := mixedFrom localBits companion

theorem solution : Contract :=
  ⟨normalizeRoot,normalizeFactor,diagnostic,normEquation,normBridge,localBits,adapter,wild,
   companion,mixed⟩

end Wild88
