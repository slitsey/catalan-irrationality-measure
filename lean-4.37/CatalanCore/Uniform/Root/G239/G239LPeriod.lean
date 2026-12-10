module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLPeriod
public import CatalanCore.Uniform.Content.Generic.UR.BetaTypeMeasure

/-! # G239: the tail period of the padded B0 template is 4

`BetaLPeriod` reduces the period to guard and leaf divisibilities; they are checked here in
groups (one declaration per dimension `d`), never as one walk over the template.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CatalanCore.Uniform.Root.G239

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.HOL
  CatalanCore.Uniform.Content.Generic.UR.TailCompiler

theorem g239_padP : guardPeriod (betaPadGuard (betaPadN betaG239)) ∣ 4 := by decide +kernel
theorem g239_floorsP : ∀ k : Fin 7, intPeriod (.floor (betaForm betaG239 k).toAffine) ∣ 4 := by
  decide +kernel
theorem g239_aboveP : guardPeriod (betaAboveGuard betaG239) ∣ 4 := by decide +kernel
theorem g239_windowP : guardPeriod (betaWindowGuard betaG239) ∣ 4 := by decide +kernel
theorem g239_poleP : scorePeriod (.scale (-1) (betaPoleExpr betaG239)) ∣ 4 := by decide +kernel
theorem g239_dimsP : ∀ d ∈ betaDims, guardPeriod (betaDimGuard betaG239 d) ∣ 4 := by
  decide +kernel

theorem g239_leaf2 : betaDimPeriodOk betaG239 (fun d π σ => betaGainExprB0 betaG239 d π σ) 4 2 = true := by
  decide +kernel

theorem g239_leaf3 : betaDimPeriodOk betaG239 (fun d π σ => betaGainExprB0 betaG239 d π σ) 4 3 = true := by
  decide +kernel

theorem g239_leaf4 : betaDimPeriodOk betaG239 (fun d π σ => betaGainExprB0 betaG239 d π σ) 4 4 = true := by
  decide +kernel

theorem g239_leaf5 : betaDimPeriodOk betaG239 (fun d π σ => betaGainExprB0 betaG239 d π σ) 4 5 = true := by
  decide +kernel

theorem g239_leaf6 : betaDimPeriodOk betaG239 (fun d π σ => betaGainExprB0 betaG239 d π σ) 4 6 = true := by
  decide +kernel

theorem g239_leaf7 : betaDimPeriodOk betaG239 (fun d π σ => betaGainExprB0 betaG239 d π σ) 4 7 = true := by
  decide +kernel

theorem g239_leaf8 : betaDimPeriodOk betaG239 (fun d π σ => betaGainExprB0 betaG239 d π σ) 4 8 = true := by
  decide +kernel

theorem g239_treeP : scorePeriod (betaTypeTree betaG239 fun d π σ => betaGainExprB0 betaG239 d π σ) ∣ 4 := by
  refine betaTypeTree_period_dvd _ _ 4 g239_dimsP ?_
  intro d hd
  have h : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by simpa [betaDims] using hd
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [g239_leaf2, g239_leaf3, g239_leaf4, g239_leaf5, g239_leaf6, g239_leaf7, g239_leaf8]

theorem g239_slope0 : (betaSlope betaG239 0).den = 4 := by decide +kernel

/-- The tail period of the padded B0 template of G239. -/
theorem g239_period : scorePeriod (betaTemplateB0PadOf betaG239) = 4 :=
  betaB0Pad_period_eq betaG239 4
    (betaB0Pad_period_dvd betaG239 4 g239_padP g239_floorsP g239_aboveP g239_windowP g239_poleP
      g239_treeP) 0 g239_slope0

#print axioms g239_period

end CatalanCore.Uniform.Root.G239
