import row31_charts.Replies
import row31_charts.Margins
import row31_charts.Narrow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1000

noncomputable section
namespace Row31.Ladder
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num


/-- A geometric object and its raw finite encoding. -/
structure Page where
  P : Solvers.Problem
  α : P.K
  p : Patch P.π
  q : Request
  realizes : Realization q P α p

def Page.locus (a : Page) (r : Reply) := a.P.exception a.α a.p r.1
def Page.allowed (a : Page) (r : Reply) :=
  0 < r.2 ∧ IsClosed (a.locus r) ∧ a.locus r ≠ Set.univ

/-- The instructions need only be defined on reachable tickets. A page
elsewhere is mathematical padding and is never read by the program. -/
structure Atlas where
  budget : Budget
  program : ℕ
  page : Ticket → Page

namespace Atlas

variable (A : Atlas)

def widthAt (t : Ticket) (r : Reply) := (A.budget.quoteAt t r).2.2

inductive Reach : Ticket → Prop
  | root (d : Datum) (hl : live d = true) : Reach (A.budget.root d)
  | child {n : ℕ} {a : Address} {r : Reply} (h : Reach (n+1,a))
      (hr : (A.page (n+1,a)).allowed r)
      (hc : (A.page (n+1,a)).P.Correct ((A.page (n+1,a)).locus r) r.2)
      (i : ℕ) (hi : i < A.widthAt (n+1,a) r) :
      Reach (n,next a r i)

def Effective := ∀ t, A.Reach t →
  Encodable.encode (A.page t).q ∈ Machine.call A.program (Encodable.encode t)

/-- At each possible cut either the index is priced out, one eligible
point witnesses the height margin, or, assuming correctness of this
cut, one of the refinements suffices.
The local comparison sees the full geometric exceptional set. -/
def Handles (t : Ticket) (m : ℕ) (rest : Reply → ℕ → Prop) : Prop :=
  ∀ r : Reply, (A.page t).allowed r →
    let z := A.budget.quoteAt t r
    limit z.1 z.2.1 r.2 ≤ m →
      Margin (A.page t).P ((A.page t).locus r) z.1 z.2.1 m ∨
        ((A.page t).P.Correct ((A.page t).locus r) r.2 → ∃ i < A.widthAt t r, rest r i)

/-- This finite-depth condition quantifies over arbitrary replies at every
level. No solver is run and no unknown validity or hit predicate is an input. -/
def Covers : ℕ → Address → ℕ → Prop :=
  Nat.rec (motive := fun _ => Address → ℕ → Prop)
    (fun a m => A.Handles (0,a) m (fun _ _ => False))
    (fun k prev a m => A.Handles (k+1,a) m (fun r i => prev (next a r i) m))

def hit (n m : ℕ) : Prop := A.Covers (readTicket n).1 (readTicket n).2 m
def valid (n : ℕ) : Prop := ∃ t, A.Reach t ∧ Encodable.encode t = n

lemma preserve {t : Ticket} (h : A.Reach t) {r : Reply} (hr : (A.page t).allowed r)
    (hc : (A.page t).P.Correct ((A.page t).locus r) r.2) :
    ∀ j ∈ (work A.budget t r).2, A.valid j := by
  rintro j hj
  obtain ⟨n,a⟩ := t
  obtain ⟨hn,i,hi,rfl⟩ := mem_children.mp hj
  cases n with
  | zero => omega
  | succ n => exact ⟨_,.child h hr hc i hi,rfl⟩

lemma cover {t : Ticket} {r : Reply} (hr : (A.page t).allowed r) (m : ℕ)
    (hm : (work A.budget t r).1 ≤ m) (hh : A.Covers t.1 t.2 m) :
    (∃ j ∈ (work A.budget t r).2, A.hit j m) ∨ Excess (A.page t).P ((A.page t).locus r) r.2 := by
  by_cases hc : (A.page t).P.Correct ((A.page t).locus r) r.2
  case neg =>
    exact .inr (not_not.mp (mt (correct_iff (A.page t).realizes r.1 r.2).mpr hc))
  obtain ⟨n,a⟩ := t
  cases n with
  | zero =>
    rw [show ((0,a) : Ticket).1 = 0 from rfl,Covers] at hh
    rcases hh r hr hm with hp | hs
    · exact .inr (margin_excess (A.page _).realizes _ hm hp)
    · obtain ⟨_,_,hf⟩ := hs hc
      exact hf.elim
  | succ n =>
    change A.Covers (n+1) a m at hh
    rw [Covers] at hh
    rcases hh r hr hm with hp | hs
    · exact .inr (margin_excess (A.page _).realizes _ hm hp)
    · obtain ⟨i,hi,ht⟩ := hs hc
      exact .inl ⟨Encodable.encode (n,next a r i),
        mem_children.mpr ⟨Nat.succ_pos _,i,hi,rfl⟩,by rw [hit,read_encode]; exact ht⟩

lemma respond_work {n : ℕ} {t : Ticket} (hn : readTicket n = t) (r : Reply) :
    work A.budget t r ∈ respond A.budget n r ∧
    ∀ j ∈ (work A.budget t r).2, rank j < rank n := by
  obtain ⟨w,hw,hd,_⟩ := respond_total A.budget n r
  have he : w = work A.budget t r := (Part.mem_some_iff.mp hw).trans
    (congrArg (fun a => work A.budget a r) hn)
  exact he ▸ And.intro hw hd

/-- The local step uses the full reply as one parameter. -/
lemma reply {n : ℕ} {t : Ticket} (ht : A.Reach t) (hn : readTicket n = t)
    (r : Reply) (hr : (A.page t).allowed r) :
    ∃ w ∈ respond A.budget n r,
      (∀ j ∈ w.2, rank j < rank n) ∧
      ((A.page t).P.Correct ((A.page t).locus r) r.2 → ∀ j ∈ w.2, A.valid j) ∧
      (∀ m, w.1 ≤ m → A.hit n m →
        (∃ j ∈ w.2, A.hit j m) ∨ Excess (A.page t).P ((A.page t).locus r) r.2) := by
  obtain ⟨hw,hd⟩ := A.respond_work hn r
  refine ⟨_,hw,hd,A.preserve ht hr,fun m hm hh => ?_⟩
  rw [hit,hn] at hh
  exact A.cover hr m hm hh

theorem charts (he : A.Effective) :
    Charts A.valid rank A.hit (ask A.program) (respond A.budget) := by
  rintro n ⟨t,ht,hn⟩
  have hrn : readTicket n = t := by rw [← hn,read_encode]
  have hq : (A.page t).q ∈ ask A.program n := by rw [← hn]; exact ask_of_code (he t ht)
  refine ⟨_,hq,_,_,_,(A.page t).realizes,?_⟩
  have localStep := A.reply ht hrn
  unfold Page.allowed Page.locus at localStep
  intro h C hC
  dsimp only
  exact fun hcl hpr => localStep (h,C) ⟨hC,hcl,hpr⟩

def tolerance (d : Datum) := max (scale d) (A.budget.depth d)

def start (d : Datum) : Seed :=
  ((price d,A.tolerance d),(seedWith A.budget.roots d).2)

theorem start_comp : Computable A.start :=
  (price_computable.pair (Primrec.nat_max.to_comp.comp scale_comp A.budget.depth_comp)).pair
    (Computable.snd.comp (seedWith_comp A.budget.roots_comp))

/-- Only persistent real zero fibres remain. The presentation and the
reference may be chosen once, before any visit or reply. -/
def PricesVisits : Prop :=
  ∀ d, live d = true →
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ) (b : Fin s), Presented d β Q →
    b ∈ SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices β →
    (∀ x : ℝ, (exponent d : ℝ) ≤ x → (fibre d β Q b x).Nonempty) →
    ∀ m : ℕ, Narrow d (A.tolerance d) m → Visit d β Q b (exponent d) m →
      A.Covers (A.budget.depth d) (d,[]) m

theorem initial (hp : A.PricesVisits) :
    SeedSpec A.start A.valid A.hit := by
  constructor
  · intro d j hj
    change j ∈ (seedWith A.budget.roots d).2 at hj
    cases hl : live d with
    | false => simp [seedWith,hl] at hj
    | true =>
      simp only [seedWith,hl,Bool.cond_true,Budget.roots,List.mem_singleton] at hj
      exact ⟨_,Reach.root d hl,hj.symm⟩
  · intro d s β Q h
    obtain ⟨w,hw,hc⟩ := narrow_gap h (le_max_left (scale d) (A.budget.depth d))
    refine ⟨w,hw,fun m hm hv => ?_⟩
    have hr := hc m hm hv
    have hl := hr.1.1.live
    obtain ⟨t,γ,R,b,g,hb,ht,he⟩ := persistent hl
    refine ⟨Encodable.encode (A.budget.root d),by simp [start,seedWith,hl,Budget.roots],?_⟩
    rw [hit,read_encode]
    exact hp d hl t γ R b g hb ht m hr (he m hr.1.1)

end Atlas

def PersistentCover : Prop := ∃ A : Atlas, A.Effective ∧ A.PricesVisits

theorem of_cover (h : PersistentCover) : ArithmeticCharts := by
  obtain ⟨A,he,hp⟩ := h
  exact ⟨_,_,_,_,_,_,A.start_comp,ask_partrec A.program,
    respond_partrec A.budget,A.initial hp,A.charts he⟩

end Row31.Ladder
end
