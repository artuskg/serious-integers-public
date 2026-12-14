import row31_phasetests.Machines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Row31.Machine
open Encodable

theorem apply_prog {α β : Type} [Model α] [Model β] {f : α → β} {x : α}
    (hf : Prog f) (hx : Prog x) : Prog (f x) := by
  obtain ⟨i,hi⟩ := hf.witness
  obtain ⟨j,hj⟩ := hx.witness
  obtain ⟨r,_,hr⟩ := re_fn.mp hi x j hj
  exact ⟨r,hr⟩

/- The tactic only assembles proofs out of the lemmas in Machines. Its
implementation and the instance search are outside the theorem graph. -/
open Lean Meta Elab Tactic

private def proofOf (e : Expr) : MetaM (Option Expr) := do
  let some ty ← observing? (mkAppM ``Prog #[e]) | return none
  synthInstance? ty

private def deriveProg : ℕ → Option Expr → Expr → MetaM Expr
  | 0, _, _ => throwError "program derivation too deep"
  | fuel+1, ctx, body => do
    let e := body.consumeMData.headBeta
    match ctx with
    | none =>
      if let some p ← proofOf e then return p
      if let .lam n ty b _ := e then
        return ← withLocalDeclD n ty fun x => deriveProg fuel (some x) (b.instantiate1 x)
      if let .app f a := e then
        let hf ← deriveProg fuel none f
        let ha ← deriveProg fuel none a
        return ← mkAppM ``apply_prog #[hf,ha]
      throwError "no closed program lemma for {e} of type {← inferType e}"
    | some x =>
      let X ← inferType x
      if e == x then return ← synthInstance (← mkAppM ``Prog #[← mkLambdaFVars #[x] x])
      if !e.containsFVar x.fvarId! then
        return ← mkAppM ``Row31.Machine.constant #[X,← deriveProg fuel none e]
      if let .lam n ty b _ := e then
        let ctxTy ← mkAppM ``Ctx #[X,ty]
        let p ← withLocalDeclD n ctxTy fun y => do
          let l ← mkAppM ``Ctx.left #[y]
          let r ← mkAppM ``Ctx.right #[y]
          deriveProg fuel (some y) ((b.instantiate1 r).replaceFVar x l)
        return ← mkAppM ``Row31.Machine.curry #[← mkLambdaFVars #[x] e,p]
      if let .app f a := e then
        let hf ← deriveProg fuel ctx f
        let ha ← deriveProg fuel ctx a
        return ← mkAppM ``Row31.Machine.app #[hf,ha]
      throwError "unhandled open program expression {e}"

elab "code_proof" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOf ``Prog do throwError "expected a Prog target"
  let e ← zetaReduce t.appArg!
  let p ← deriveProg 500 none e
  closeMainGoal `code_proof p

end Row31.Machine
