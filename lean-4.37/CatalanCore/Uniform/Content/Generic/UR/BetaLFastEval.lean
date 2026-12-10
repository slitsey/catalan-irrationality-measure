module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailEval
public import CatalanCore.Uniform.Content.Machine.IntEval.NormCongr

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm (classIntegrateF classIntegrateF_eval_of_congr)

/-- The lookup head and lookup tail with the fast post stage (the type's value-equal evaluator, the
combinator of `NormCongr`). -/
def betaB0EvalLTN (I : BetaAIface) (D P : BetaScheme → ℕ) (S : BetaScheme) : Option ClosedExpr :=
  classIntegrateF (fun _ => betaHeadL I S (D S)) (fun _ X => betaTailL I S (D S) (P S) X) 1
    (fun _ => betaTemplateB0PadOf S) (betaWindow S)

/-- The value of the result is the value of the plain B0 evaluator's, which exists. -/
theorem betaB0EvalLTN_eval (I : BetaAIface) (D P : BetaScheme → ℕ) (hD : ∀ S, 0 < D S)
    (hT : ∀ (S : BetaScheme) (X : ℚ),
      betaTailL I S (D S) (P S) X = (betaTemplateB0PadOf S).tailEmit X)
    (S : BetaScheme) (hS : betaGuard S) {e' : ClosedExpr} (he : betaB0EvalLTN I D P S = some e') :
    ∃ e : ClosedExpr, betaB0Eval S = some e ∧ e.eval = e'.eval ∧ e'.WF :=
  classIntegrateF_eval_of_congr (fun _ => betaHeadL I S (D S))
    (fun _ X => betaTailL I S (D S) (P S) X) 1 (fun _ => betaTemplateB0PadOf S)
    (fun _ _ _ => betaTemplateB0PadOf_wfCore S hS)
    (fun _ _ U => betaHeadL_value I S (hD S) (betaWindow S) U)
    (fun _ _ => hT S (betaWindow S)) he

/-- **The Beta evaluator with the lookup head, the lookup tail and the fast post stage.** -/
def betaFastEvalVLTN (I : BetaAIface) (D P : BetaScheme → ℕ) (hD : ∀ S, 0 < D S)
    (hT : ∀ (S : BetaScheme) (X : ℚ),
      betaTailL I S (D S) (P S) X = (betaTemplateB0PadOf S).tailEmit X) :
    betaType.FastEvalV where
  run := betaB0EvalLTN I D P
  run_eval := by
    intro S hS e' he'
    obtain ⟨e, he, hv, hw⟩ := betaB0EvalLTN_eval I D P hD hT S hS he'
    obtain ⟨e2, h2, hv2, -⟩ := betaFastEvalV.run_eval S hS e he
    exact ⟨e2, h2, hv2.trans hv, hw⟩

#print axioms betaFastEvalVLTN

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
