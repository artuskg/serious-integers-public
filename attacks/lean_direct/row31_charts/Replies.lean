import row31_charts.Payment
import row31_charts.Seed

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

open Machine

abbrev Reply := Poly × ℤ
abbrev Address := Datum × List (Reply × ℕ)
abbrev Ticket := ℕ × Address
abbrev Tariff := ℕ × ℕ × ℕ

/-- Source of integer bounds only. No test of geometric propriety or
correctness is given to the transition. -/
structure Budget where
  depth : Datum → ℕ
  quoteAt : Ticket → Reply → Tariff
  depth_comp : Computable depth
  quote_comp : Computable₂ quoteAt

def Budget.root (B : Budget) (d : Datum) : Ticket := (B.depth d,d,[])

def readTicket (n : ℕ) : Ticket := (Encodable.decode n).getD default

@[simp] lemma read_encode (t : Ticket) : readTicket (Encodable.encode t) = t := by
  unfold readTicket
  rw [Encodable.encodek]; rfl

theorem read_comp : Computable readTicket :=
  Computable.option_getD Computable.decode (Computable.const default)

def Budget.roots (B : Budget) (d : Datum) := [Encodable.encode (B.root d)]

theorem Budget.roots_comp (B : Budget) : Computable B.roots :=
  Computable.list_cons.comp
    (Computable.encode.comp (B.depth_comp.pair (Computable.id.pair (Computable.const []))))
    (Computable.const [])

def next (a : Address) (r : Reply) (i : ℕ) : Address := (a.1,(r,i)::a.2)

def children (t : Ticket) (r : Reply) (w : ℕ) :=
  bif decide (t.1 = 0) then [] else
    (List.range w).map fun i => Encodable.encode (t.1 - 1,next t.2 r i)

def work (B : Budget) (t : Ticket) (r : Reply) : Work :=
  let z := B.quoteAt t r
  (limit z.1 z.2.1 r.2, children t r z.2.2)

def respond (B : Budget) : Response := fun n r => Part.some (work B (readTicket n) r)
def rank (n : ℕ) := (readTicket n).1

theorem work_comp (B : Budget) : Computable₂ (work B) := by
  have : Prog B.quoteAt := fromComp₂ B.quote_comp
  have : Prog (Encodable.encode (α := Ticket)) := fromComp Computable.encode
  apply toComp₂
  unfold work limit children next
  simp only [d_eq]
  code_proof

theorem respond_partrec (B : Budget) : Partrec₂ (respond B) :=
  ((work_comp B).comp (read_comp.comp Computable.fst) Computable.snd).partrec.to₂

lemma mem_children {n w j : ℕ} {a : Address} {r : Reply} :
    j ∈ children (n,a) r w ↔
      0 < n ∧ ∃ i < w, Encodable.encode (n-1,next a r i) = j := by
  cases n <;> simp [children,List.mem_map]

/-- Total even on malformed node codes, zero polynomials, aliases, and
nonpositive constants. Rank does not depend on solver correctness. -/
theorem respond_total (B : Budget) (n : ℕ) (r : Reply) :
    ∃ t ∈ respond B n r, (∀ j ∈ t.2, rank j < rank n) ∧ 0 < t.1 := by
  refine ⟨_,Part.mem_some _,?_,Nat.succ_pos _⟩
  intro j hj
  unfold rank
  generalize readTicket n = z at *
  obtain ⟨k,a⟩ := z
  obtain ⟨hk,i,_,rfl⟩ := mem_children.mp hj
  rw [read_encode]
  exact Nat.sub_lt hk Nat.one_pos

/-- The request interpreter is fixed. Its numerical index is chosen once,
not separately for each recurrence or each reply. -/
def ask (e : ℕ) (n : ℕ) : Part Request :=
  (Machine.call e n).map fun a => (Encodable.decode a).getD default

theorem ask_partrec (e : ℕ) : Partrec (ask e) :=
  (Machine.call_part.comp (Computable.const e) Computable.id).map
    ((Computable.option_getD (Computable.decode.comp Computable.snd)
      (Computable.const default)).to₂)

theorem ask_of_code {e n : ℕ} {q : Request} (h : Encodable.encode q ∈ Machine.call e n) :
    q ∈ ask e n := by
  unfold ask
  have hm := Part.mem_map (fun a => (Encodable.decode (α := Request) a).getD default) h
  rw [Encodable.encodek,Option.getD_some] at hm
  exact hm

theorem code_of_comp {f : Ticket → Request} (hf : Computable f) :
    ∃ e, ∀ t : Ticket, Encodable.encode (f t) ∈ Machine.call e (Encodable.encode t) := by
  have hp : Computable (fun n => Encodable.encode (f (readTicket n))) :=
    Computable.encode.comp (hf.comp read_comp)
  obtain ⟨c,he⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp.partrec)
  refine ⟨Encodable.encode c,fun t => ?_⟩
  rw [Machine.call_code,he]
  change Encodable.encode (f t) ∈ Part.some (Encodable.encode (f (readTicket (Encodable.encode t))))
  rw [read_encode]
  exact Part.mem_some _

end Row31.Ladder
end
