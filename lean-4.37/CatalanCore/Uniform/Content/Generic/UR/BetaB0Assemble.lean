module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Feas
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Main

/-! # Beta B0: the core statement from the six domination statements

`betaB0_core`: the six domination statements (`BetaB0DomF2`, …, proved in the domination modules)
give `BetaB0Core` (leaf agreement), hence `betaFastEvalV_of_dom : betaType.FastEvalV`.  Feasibility
of the point read from the forms is `betaFeas_of_guards`; the equality of maxima is
`betaB0_main_of_dom`; the bridge from `cont` of the leaves is `betaLeaf_agree_of_main`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL

noncomputable section

theorem betaB0_core (hf2 : BetaB0DomF2) (hf1 : BetaB0DomF1) (hcf : BetaB0DomCombFull)
    (hcm : BetaB0DomCombMinus) (hl : BetaB0DomLine) (hp : BetaB0DomPlane) : BetaB0Core := by
  intro S _ x hx d hd π hπ σ hσ hgd hgc hgp
  refine betaLeaf_agree_of_main S d π σ _ x hx.le ?_
  exact betaB0_main_of_dom hf2 hf1 hcf hcm hl hp d π σ _ _
    (betaFeas_of_guards S x d hd π hπ σ hσ hgd hgc hgp)

/-- **B0 as the type's fast evaluator**, from the six domination statements. -/
def betaFastEvalV_of_dom (hf2 : BetaB0DomF2) (hf1 : BetaB0DomF1) (hcf : BetaB0DomCombFull)
    (hcm : BetaB0DomCombMinus) (hl : BetaB0DomLine) (hp : BetaB0DomPlane) : betaType.FastEvalV :=
  betaFastEvalV_of_core (betaB0_core hf2 hf1 hcf hcm hl hp)

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaB0_core
