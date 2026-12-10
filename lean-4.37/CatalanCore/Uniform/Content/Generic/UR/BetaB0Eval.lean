module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Assemble
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Id
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Rows
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsF1
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0CombFull
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Lines
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Planes

/-! # The B0 fast evaluator of the Beta type

`betaFastEvalV : betaType.FastEvalV` with `run = betaB0Eval`: the shared class integrator on the
padded B0 template (`betaTemplateB0PadOf`).  `run_eval` is the B0 theorem: on every design of the
guard domain the value equals that of `classIntegrateC` on the type's template.  All six domination
statements and the Id identities are built theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

noncomputable section

/-- **B0 for the Beta type.** -/
def betaFastEvalV : betaType.FastEvalV :=
  betaFastEvalV_of_dom (betaB0_domF2)
    (betaB0DomF1_of betaB0IdPure betaB0IdFA betaB0IdFB betaB0IdFC
      (fun p m' => betaB0_domF2 ∅ p m'))
    (betaB0DomCombFull_of betaB0IdPure) (betaB0DomCombMinus_of betaB0IdPure)
    (betaB0DomLine_of betaB0IdPure betaB0IdDP) (betaB0DomPlane_of betaB0IdPure betaB0IdDL)

theorem betaFastEvalV_run : betaFastEvalV.run = betaB0Eval := rfl

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaFastEvalV
