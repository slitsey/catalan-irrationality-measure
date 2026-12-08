module
public meta import Lean.Elab.Tactic.Decide
public meta import Lean.Elab.Command
public meta import Lean.Meta.Reduce
public meta section
open Lean Meta Elab Tactic

/-- Kernel proof generation is unchanged. Full transparency is used only to
diagnose a failed reduction instead of hiding it behind rational inverses. -/
elab "kernel_decide_all" : tactic => withTransparency .all do
  try
    evalTactic (← `(tactic| decide +kernel))
  catch ex =>
    let dec ← mkDecide (← getMainTarget)
    let reduced ← whnf dec
    throwError "Full-transparency decision is {reduced}; original failure: {ex.toMessageData}"

elab "inspect_bool " t:term : command => do
  Elab.Command.liftTermElabM do
    let e ← Term.elabTerm t none
    let e ← instantiateMVars e
    let r ← withTransparency .all (whnf e)
    logInfo m!"Structural diagnostic: {t} = {r}"

elab "inspect_reduced " t:term : command => do
  Elab.Command.liftTermElabM do
    let e ← Term.elabTerm t none
    let e ← instantiateMVars e
    let r ← withTransparency .all (reduce e)
    logInfo m!"Reduced structural data: {t} = {r}"
