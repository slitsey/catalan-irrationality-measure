module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Family
public import CatalanCore.Uniform.Content.Generic.UR.BetaTemplateTail

/-! # Beta B0: the B0 template and its well-formedness

`betaTemplateB0Of S` is `betaTemplateOf S` with the gain leaf `betaGainExpr S d π σ` replaced by
`betaGainExprB0 S d π σ`, the maximum of `0` and the atom expressions of `betaB0Idx` (kernel-form
atoms).  Nothing of `BetaTemplate`/`BetaTemplateWF`/`BetaTemplateTail`/`BetaType` is changed: the
B0 template reuses `betaTypeTree`, `betaPad` and the uniform-data combinators.  `WFCore` follows
from `betaTypeTree_BU` exactly as for the full template.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- The B0 gain expression at the type `(d, π, σ)`. -/
def betaGainExprB0 (S : BetaScheme) (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) : GExpr :=
  let D := betaB0Sig d π σ
  (betaB0Idx D).foldr (fun a acc => .max (betaAtomExpr S π (betaB0Atom D a)) acc) betaZeroE

/-- The B0 template of a design: `betaTemplateOf` with the B0 gain leaves. -/
def betaTemplateB0Of (S : BetaScheme) : GExpr :=
  betaBind S
    (.choose (betaAboveGuard S) betaZeroE
      (.choose (betaWindowGuard S)
        (.add (betaAff (-2 * S.n) 0 0) (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ))
        (.scale (-1) (betaPoleExpr S))))

/-- The padded B0 template (the pad of `betaTemplatePadOf`). -/
def betaTemplateB0PadOf (S : BetaScheme) : GExpr := betaPad (betaPadN S) (betaTemplateB0Of S)

section

variable (S : BetaScheme) {X : ℚ} (hX : 0 < X)
include hX

theorem betaGainExprB0_BU (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    BUExpr (betaGainExprB0 S d π σ) X := by
  simp only [betaGainExprB0]
  exact BUExpr.foldr_max _ (fun a => betaAtomExpr S π (betaB0Atom (betaB0Sig d π σ) a)) _
    (betaZero_BU hX) (fun a _ => betaAtomExpr_BU S hX _ _)

theorem betaBodyB0_BU (hS : betaGuard S) :
    BUExpr (.choose (betaAboveGuard S) betaZeroE
      (.choose (betaWindowGuard S)
        (.add (betaAff (-2 * S.n) 0 0) (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ))
        (.scale (-1) (betaPoleExpr S)))) X := by
  refine BUExpr.choose (BUGuard.affine _ _ (fun env hs _ => ?_)) (betaZero_BU hX)
    (BUExpr.choose (BUGuard.and (BUGuard.affine _ _ (fun env hs _ => ?_))
      (BUGuard.affine _ _ (fun env hs _ => ?_)))
      ((betaAff_BU hX _ _ _).add
        (betaTypeTree_BU S hX hS _ (fun d π σ => betaGainExprB0_BU S hX d π σ)))
      ((betaPoleExpr_BU S hX).scale _))
  · norm_num [betaC, Coeff.eval, ICoeff.eval] at hs
  · norm_num [betaC, Coeff.eval, ICoeff.eval] at hs
  · norm_num [betaC, Coeff.eval, ICoeff.eval] at hs

end

/-- The B0 template, with the seven floors bound, is uniform. -/
theorem betaTemplateB0Of_BU (S : BetaScheme) (hS : betaGuard S) :
    BUExpr (betaTemplateB0Of S) S.Hdeg := by
  have hX := betaGuard_Hdeg_pos hS
  have hb : ∀ (k : Fin 7) (E : GExpr), BUExpr E S.Hdeg →
      BUExpr (.sum (.floor (betaForm S k).toAffine) (.floor (betaForm S k).toAffine) E) S.Hdeg :=
    fun k E h => h.bindFloor _ (betaFree_betaC _) (betaFree_betaC _) (betaForm_floorTie S k)
  have hbody := betaBodyB0_BU S hX hS
  unfold betaTemplateB0Of betaBind
  exact hb 0 _ (hb 1 _ (hb 2 _ (hb 3 _ (hb 4 _ (hb 5 _ (hb 6 _ hbody))))))

/-- `WFCore` of the B0 template. -/
def betaTemplateB0Of_wfCore (S : BetaScheme) (hS : betaGuard S) :
    (betaTemplateB0Of S).WFCore S.Hdeg :=
  (betaTemplateB0Of_BU S hS).toWFCore (betaGuard_Hdeg_pos hS)

/-- `WFCore` of the padded B0 template at the window. -/
def betaTemplateB0PadOf_wfCore (S : BetaScheme) (hS : betaGuard S) :
    (betaTemplateB0PadOf S).WFCore (betaWindow S) := by
  rw [betaWindow_eq hS]
  exact (betaPad_BU _ (betaTemplateB0Of_BU S hS)).toWFCore (betaGuard_Hdeg_pos hS)

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaTemplateB0PadOf_wfCore
