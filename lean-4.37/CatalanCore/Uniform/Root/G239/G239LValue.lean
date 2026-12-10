module

public import CatalanCore.Uniform.Root.G239.G239LTail
public import CatalanCore.Uniform.Root.G239.G239LPost
public import CatalanCore.Uniform.Root.G239.G239LPeriod
public import CatalanCore.Uniform.Content.Generic.UR.BetaLFastEval

/-! # G239: the whole value check -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CatalanCore.Uniform.Root.G239

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.BetaLHead
  CatalanCore.Uniform.Content.Generic.UR.IntEval
  CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

theorem g239_window : betaWindow betaG239 = 315 / 4 := by
  rw [betaWindow_eq betaG239_guard]
  norm_num [betaG239, CatalanCore.Uniform.Content.Generic.HOL.BetaScheme.Hdeg, CatalanCore.Uniform.Content.Generic.HOL.BetaScheme.C, CatalanCore.Uniform.Content.Generic.HOL.BetaScheme.L]

/-- **The root value check.** The lookup head, the lookup tail and the fast post stage give e_G239. -/
theorem g239_value :
    betaB0EvalLTN betaAIface (fun _ => 4) (fun S => TailCompiler.scorePeriod (betaTemplateB0PadOf S))
      betaG239 = some g239E := by
  show classIntegrateF (fun _ => betaHeadL betaAIface betaG239 4)
    (fun _ X => betaTailL betaAIface betaG239 4 (TailCompiler.scorePeriod (betaTemplateB0PadOf betaG239)) X)
    1 (fun _ => betaTemplateB0PadOf betaG239) (betaWindow betaG239) = some g239E
  rw [g239_period, g239_window, classIntegrateF_one,
    integrateF_of_tail _ _ _ _ 4 4 g239TailTerms g239_betaTailL g239HeadRat g239_headL]
  simp only [Option.map_some]
  rw [g239_raw]
  change some (collapseN (ClosedExpr.smul 1 ((collapseF g239E0).add _))) = _
  rw [g239_collapseF, g239_collapseN]

#print axioms g239_value

end CatalanCore.Uniform.Root.G239
